"""Construct a candidate S4-invariant polynomial by Hensel lifting.
The proof is the separate, direct characteristic-zero checker in verify_inv.py.
"""
from bsolve import extension
from flint import nmod_poly,fmpz_mod_poly_ctx,fmpz_poly,fmpq_poly,fmpq
from pathlib import Path
from time import perf_counter
import sys,json,math
from collections import defaultdict
def inv(b,c,t):
    a=1-3*b+3*c;d=b**3-3*b*c+3*c*c
    S=3-t*a
    E=3-2*t*a+t*t*d
    Q=1-t*a+t*t*d-t**3*c**3
    s=S-E/S
    h=-(Q-S*E)**2/(S**3)
    r=-Q/S
    return s,h,r
def groups(p):
    rows=json.loads(Path(f'data/bs_fiber{p}_0.json').read_text())
    sets={}
    for i,row in enumerate(rows):
        if row[0]!='ASY':continue
        _,f,b,c,t=row
        K,R=extension(p,nmod_poly(f,p))
        s,h,r=inv(K(b),K(c),K(t))
        F0=R([1]);z=s
        while True:
            F0*=R([-z,K(1)])
            z=z**p
            if z==s:break
        assert all(all(a==0 for a in t0.to_list()[1:]) for t0 in F0)
        F=tuple(int(t0.to_list()[0]) for t0 in F0)
        assert K.degree()%(len(F)-1)==0
        sets.setdefault(F,[]).append((i,K.degree()))
    out=defaultdict(list)
    for f,arr in sets.items():
        d=len(f)-1
        assert sum(x[1] for x in arr)==4*d
        i,j=min(arr,key=lambda z:z[1])
        out[j//d].append(rows[i][1:])
        print('degree',d,'rows',arr,'using',i)
    assert sum(len(f)-1 for f in sets)==69
    return out
def crt(p,blocks):
    P=nmod_poly([1],p)
    for f,*_ in blocks:P*=nmod_poly(f,p)
    x=[nmod_poly([],p) for i in range(3)]
    for f,*xs in blocks:
        F=nmod_poly(f,p)
        G=P//F
        g,a,b=G.xgcd(F)
        assert g==1
        for i,t in enumerate(xs):
            x[i]+=G*((a*nmod_poly(t,p))%F)
    for f,*xs in blocks:
        F=nmod_poly(f,p)
        assert all(t%F==nmod_poly(a,p) for t,a in zip(x,xs))
    cv=lambda t:list(map(int,t))
    return cv(P),list(map(cv,x))
def ring(P,p,e):
    N=p**e
    R=fmpz_mod_poly_ctx(N)
    M=R(P)
    class E:
        __slots__=('a',)
        def __init__(self,x):
            self.a=x if isinstance(x,type(M)) else R(x if isinstance(x,list) else [x])
        def __add__(s,t):
            if isinstance(t,E):return E(s.a+t.a)
            if isinstance(t,int):return E(s.a+t)
            return NotImplemented
        __radd__=__add__
        def __neg__(s):return E(-s.a)
        def __sub__(s,t):return s+(-t)
        def __rsub__(s,t):return (-s)+t
        def __mul__(s,t):
            if isinstance(t,E):return E(s.a.mul_mod(t.a,M))
            if isinstance(t,int):return E(s.a*t)
            return NotImplemented
        __rmul__=__mul__
        def __pow__(s,n):
            if n==0:return E(1)
            if n==1:return s
            if n==2:return s*s
            if n==3:return s*s*s
            t=s**(n//2)
            return t*t if n%2==0 else t*t*s
        def __eq__(s,t):
            if isinstance(t,E):return s.a==t.a
            if isinstance(t,int):return s.a==t
            return False
        def vals(s):return list(map(int,s.a))
        def inv(s):
            a=nmod_poly([x%p for x in s.vals()],p)
            g,b,_=a.xgcd(nmod_poly(P,p))
            assert g==1,('bad inverse',g)
            r=E(list(map(int,b)))
            k=1
            while k<e:
                r=r*(2-s*r);k*=2
            assert r*s==1
            return r
        def __truediv__(s,t):return s*t.inv()
    return E
def star(b,c,t):
    # Work in E[w]/(w^3-w^2+bw-c).
    zero=b*0
    class W:
        __slots__=('v',)
        def __init__(self,a,d=zero,e=zero):self.v=(zero+a,d,e)
        def __add__(s,z):
            if not isinstance(z,W):return W(s.v[0]+z,*s.v[1:])
            return W(*(x+y for x,y in zip(s.v,z.v)))
        __radd__=__add__
        def __neg__(s):return W(*(-x for x in s.v))
        def __sub__(s,z):return s+(-z)
        def __rsub__(s,z):return (-s)+z
        def __mul__(s,z):
            if not isinstance(z,W):return W(*(x*z for x in s.v))
            u,v,w=s.v;x,y,l=z.v
            a=u*x;d=v*y;e=w*l
            g=(u+v)*(x+y)-a-d
            h=(u+w)*(x+l)-a-e+d
            k=(v+w)*(y+l)-d
            return W(a+k*c,g-k*b+e*c,h+k-e*b)
        __rmul__=__mul__
        def __pow__(s,n):
            if n==2:return s*s
            if n==3:return s*s*s
            if n==1:return s
            raise ValueError(n)
    w=W(zero,1+zero);v=W(zero,zero,1+zero)
    r=b-w+v;S=3-t*(1-3*b+3*c)
    q=t*((1-w)**3-3*(1-w)*r)
    r2=r*r
    h=1-q+t*t*(r2*r)
    K=v*(2-q)*((1-w)**2-2*r-t*(1-w)*r2)-(1-t*w**3)**2*r2
    return (K**3*(S+h)**2-t*t*S*S*(c**6)*(h**3)).v
def cross(x,y):
    return [x[(j+1)%3]*y[(j-1)%3]-x[(j-1)%3]*y[(j+1)%3] for j in range(3)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def lift(p,P,x,k):
    N=p**k
    E=ring(P,p,k*2)
    u=[E(a) for a in x]
    z=star(*u)
    assert all(all(b%N==0 for b in t.vals()) for t in z)
    L=ring(P,p,k)
    def div(a):
        assert all(b%N==0 for b in a.vals())
        return L([b//N for b in a.vals()])
    J=[]
    for i in range(3):
        v=u[:];v[i]+=N
        F=star(*v)
        J.append([div(b-a) for a,b in zip(z,F)])
    rhs=[-div(t) for t in z]
    det=dot(J[0],cross(J[1],J[2]))
    iv=det.inv()
    sol=[dot(rhs,cross(J[(i+1)%3],J[(i-1)%3]))*iv for i in range(3)]
    assert all(sum(y*t[i] for y,t in zip(sol,J))==rhs[i] for i in range(3))
    v=[a+N*E(t.vals()) for a,t in zip(u,sol)]
    assert all(t==0 for t in star(*v))
    return [a.vals() for a in v]
def traces(p,P,x,k):
    E=ring(P,p,k)
    b,c,t=[E(a) for a in x]
    assert all(t==0 for t in star(b,c,t))
    s,h,r=inv(b,c,t)
    d=len(P)-1
    deriv=E([i*a for i,a in enumerate(P) if i])
    out=[]
    v=deriv
    for j in range(70):
        out.append([int(z.a[d-1]) for z in (v,v*h,v*r)])
        v*=s
    assert out[0][0]==d
    return out
def polynomials(T,N):
    h=[1]
    for k in range(1,70):
        h.append((-sum(h[k-j]*T[j][0] for j in range(1,k+1))*pow(k,-1,N))%N)
    assert T[0][0]==69
    G=[h[::-1]]
    for j in (1,2):
        a=[sum(h[k-i]*T[i][j] for i in range(k+1))%N for k in range(69)]
        G.append(a[::-1])
    return G
def rr(t,N):
    a,b=N,t;u,v=0,1
    cutoff=math.isqrt((N-1)//2)
    while b>cutoff:
        q,r=divmod(a,b);a,b=b,r;u,v=v,u-v*q
    if not (0<abs(v)<=cutoff and math.gcd(b,v)==1):return None
    assert (t*v-b)%N==0
    return fmpq(b,v)
def run(p,limit):
    tic=perf_counter()
    blocks={n:crt(p,L) for n,L in groups(p).items()}
    k=1
    while k<limit:
        for key,(P,x) in list(blocks.items()):
            y=lift(p,P,x,k)
            blocks[key]=P,y
            print('lift',len(P)-1,k*2,'elapsed',round(perf_counter()-tic,3))
        k*=2
        if k<8:continue
        N=p**k
        T=[[0,0,0] for _ in range(70)]
        for m,(P,x) in blocks.items():
            tt=traces(p,P,x,k)
            for r,v in zip(T,tt):
                for i,c in enumerate(v):r[i]=(r[i]+pow(m,-1,N)*c)%N
        G=polynomials(T,N)
        path=Path(f'tmp/inv{p}_{k}.json')
        path.write_text(json.dumps(G)+'\n')
        obj={}
        for name,f in zip(['F','H','R'],G):
            q=[rr(a,N) for a in f]
            if None in q:
                print('rr partial',name,len(f)-q.count(None),'/',len(f));continue
            D=math.lcm(*(int(t.q) for t in q))
            A=[int(t.p)*(D//int(t.q)) for t in q]
            bits=max(abs(t).bit_length() for t in A)
            print('reconstruction',name,'num',bits,'denom',D.bit_length(),str(D)[:70])
            if max(bits,D.bit_length())*2+4>=N.bit_length():continue
            obj[name]=[A,D]
        if len(obj)==3:
            Path(f'data/inv{p}.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
            print('candidate ready',k,'elapsed',round(perf_counter()-tic,3))
            return
    raise ArithmeticError('insufficient precision')
if __name__=='__main__':run(*map(int,sys.argv[1:]))

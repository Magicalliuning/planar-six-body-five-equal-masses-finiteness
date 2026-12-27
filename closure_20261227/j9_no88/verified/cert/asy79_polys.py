"""Independent monic integer quotient proof for the F_79 label.
No external algebra packages. Coefficients in ascending degree.
"""
from pathlib import Path
from itertools import combinations
import math,json,sys
HELD=(1000000087,1000000123)
def inputs():
    get=lambda f: json.loads(Path('data/'+f+'.json').read_text())
    a=get('inv1000000009');b=get('inv_aux')
    F,c=a['F'];assert len(F)==70 and F[-1]==c==5**21
    L=math.lcm(a['H'][1],a['R'][1],*(z[1] for z in b.values()))
    D=[(i+1)*e*L for i,e in enumerate(F[1:])]
    def make(t,g):
        z,d=t;assert len(z)==69 and L%d==0
        return [x*g*(L//d) for x in z]
    return F,[D,make(a['H'],c),make(a['R'],c)]+[make(b[i],1) for i in ('Y','B0','B1','B2')]
def evalm(f,x,n):
    t=0
    for r in reversed(f):t=(t*x+r)%n
    return t
def link(n):
    F,f=inputs()
    o=json.loads(Path('data/lift79.json').read_text())
    t=o['seed' if n==1 else 'lift']
    a,b,T,*rr=t
    N=79**n
    v=[1,a,b,-1-a-b]
    q=[T*v[i]*v[j]%N for i,j in combinations(range(4),2)]
    s=sum(q)%N
    assert s%79==47 and evalm(F,s,N)==0
    assert evalm([(i+1)*y for i,y in enumerate(F[1:])],s,79)==14
    d=evalm(f[0],s,N);assert d%79!=0
    H,R,Y,b0,b1,b2=[evalm(g,s,N)*pow(d,-1,N)%N for g in f[1:]]
    assert H==T**3*sum(math.prod(y) for y in combinations(v,3))**2%N and R==T*T*math.prod(v)%N
    assert all(z%79 for z in [H,R,Y,*q,*(1-t for t in q)])
    K=[z*r%N for z,r in zip(q,[1,*rr])]
    w=(K[0]-K[5])*(q[5]-q[0])%N
    assert w%79 and (w**3-Y*(1-q[0])**2)%N==0
    for i in range(3):
        j=5-i;z=(q[i]+q[j])%N;delta=(q[j]-q[i])%N
        assert delta%79!=0 and (q[i]*q[j]-R)%N==0
        assert (z-s)*(z*z-4*R)%N==H
        assert (K[i]-K[j])*delta%N==w
        assert (K[i]+K[j])%N==w*(b0+z*(b1+z*b2))%N
    print('79^',n,'algebraic link with six ratios PASS',flush=True)
def prove(p=None):
    F,vec=inputs()
    # t=125s makes the polynomial monic integral. All seven inputs have
    # degree <=68. Multiply each common numerator by 125^68 after substitution.
    C=125
    basis=[x*C**(69-i) for i,x in enumerate(F)]
    assert all(x%F[-1]==0 for x in basis)
    f=[x//F[-1] for x in basis]
    assert f[-1]==1
    if p:f=[x%p for x in f]
    counts=[0,0]
    def trim(a):
        while a and not a[-1]:a.pop()
        return a
    def con(a,b):
        if not a or not b:return []
        if len(b)<len(a):a,b=b,a
        r=[0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            if v:
                for j,z in enumerate(b):r[i+j]+=v*z
        for k in range(len(r)-1,68,-1):
            if p:r[k]%=p
            z=r.pop()
            if z:
                for i in range(69):r[k-69+i]-=z*f[i]
        counts[0]+=1
        return r
    def cv(a):return a if type(a)==R else R([a])
    class R:
        __slots__=('t',)
        def __init__(a,t):
            a.t=trim([x%p for x in t] if p else t)
            assert len(a.t)<=69
            if a.t and not p:counts[1]=max(counts[1],max(x.bit_length() for x in a.t))
        def __bool__(a):return bool(a.t)
        def __eq__(a,b):return a.t==cv(b).t
        def __neg__(a):return R([-x for x in a.t])
        def __add__(a,b):
            b=cv(b);s,t=a.t,b.t
            if len(s)<len(t):s,t=t,s
            return R([x+y for x,y in zip(s,t)]+s[len(t):])
        __radd__=__add__
        def __sub__(a,b):return a+(-b)
        def __rsub__(a,b):return cv(b)+(-a)
        def __mul__(a,b):return R(con(a.t,cv(b).t))
        __rmul__=__mul__
        def __pow__(a,k):
            if k==0:return cv(1)
            if k==1:return a
            x=a**(k//2)
            return x*x*a if k%2 else x*x
    V=[[x*C**(68-i) for i,x in enumerate(y)] for y in vec]
    assert all(t%C==0 for t in V[0])
    S=R(con([0,1],[v//C for v in V[0]]))
    D,H,R0,Y,B0,B1,B2=map(R,V)
    assert S*C==R([0,1])*D
    # Quotient in Z,W by Z^3=S Z^2+4DR Z+HD^2-4SDR, W^2=Z^2-4DR.
    A=4*D*R0
    g=(H*D**2-S*A,A,S)
    def ml(*args):
        o=[cv(1)]
        for b in args:
            r=[cv(0) for _ in range(len(o)+len(b)-1)]
            for i,x in enumerate(o):
                for j,y in enumerate(b):
                    if x and y:r[i+j]=r[i+j]+x*y
            for i in range(len(r)-1,2,-1):
                u=r.pop()
                if u:
                    for j,t in enumerate(g):r[i-3+j]=r[i-3+j]+t*u
            o=r
        return o
    def pl(a,b):
        return [(a[i] if i<len(a) else cv(0))+(b[i] if i<len(b) else cv(0)) for i in range(max(len(a),len(b)))]
    delta=[-A,cv(0),cv(1)]
    def mul(a,b):
        e,o=a;r,s=b
        return (pl(ml(e,r),ml(o,s,delta)),pl(ml(e,s),ml(o,r)))
    def cub(a):return mul(mul(a,a),a)
    def trace(B):
        return 3*B*D**2+B1*S*D+B2*(S**2+2*A)
    assert not trace(B0) and trace(B0+D)
    assert ml([cv(0),cv(1)],[cv(0),cv(1)],[cv(0),cv(1)])==list(g)
    U=([D**4],[B0*D**2,B1*D,B2])
    V=([2*D,cv(-1)],[cv(1)])
    L=mul(mul(cub(U),mul(V,V)),([Y],[]))
    # W(Z-W)=WZ-Z^2+4DR.
    T=([A,cv(0),cv(-1)],[cv(0),cv(1)])
    Q=mul(cub(T),([4*D**9],[]))
    assert all(len(v)==3 for v in [*L,*Q])
    assert all(x==y for a,b in zip(L,Q) for x,y in zip(a,b))
    assert L[1][1]+1!=Q[1][1]
    print('monic trace and six identities PASS',p or 'Z','products, max bits',counts,flush=True)
    return counts
# Isolate all real parameter roots with independent binary charts.
def hom(f,a,b,p=None):
    n=len(f)-1
    if p:return sum((c%p)*pow(a,i,p)*pow(b,n-i,p) for i,c in enumerate(f))%p
    t=f[-1];v=b
    for z in f[-2::-1]:t=t*a+z*v;v*=b
    return t
def realcount(f):
    n=len(f)-1;assert f[0] and f[-1] and hom(f,1,1) and hom(f,-1,1)
    def shift(a):return [sum(math.comb(i,j)*a[i] for i in range(j,n+1)) for j in range(n+1)]
    def right(a):return [v<<i for i,v in enumerate(shift(a))]
    def visit(a,k,j):
        assert j<48 and a[0] and a[-1]
        s=[v>0 for v in a if v];c=sum(x!=y for x,y in zip(s,s[1:]))
        for p,x in zip(HELD,(7,11)):
            lhs=hom(a,x,1,p)
            rhs=hom(F,k+(k+1)*x,(1+x)<<j,p)
            assert lhs==rhs
        if c<2:return c
        assert sum(a)
        return visit(right(a[::-1])[::-1],2*k,j+1)+visit(right(a),2*k+1,j+1)
    out=[]
    for sign in (-1,1):
        for reverse in (0,1):
            F=[z*sign**i for i,z in enumerate(f)]
            if reverse:F=F[::-1]
            out.append(visit(shift(F[::-1])[::-1],0,0))
    assert sum(out)==3
    return out
class Int:
    __slots__='a','b'
    def __init__(u,a,b=None):
        u.a=a;u.b=b if b is not None else a
        assert u.a<=u.b
    def __neg__(u):return Int(-u.b,-u.a)
    def __add__(u,v):
        if type(v)==int:v=Int(v)
        return Int(u.a+v.a,u.b+v.b)
    __radd__=__add__
    def __sub__(u,v):return u+(-v)
    def __mul__(u,v):
        if type(v)==int:v=Int(v)
        z=[u.a*v.a,u.a*v.b,u.b*v.a,u.b*v.b]
        return Int(min(z),max(z))
    __rmul__=__mul__
    def __pow__(u,k):
        assert k>0
        r=Int(1)
        for j in range(k):r=r*u
        return r
    def sign(u):
        assert u.a>0 or u.b<0
        return 1 if u.a>0 else -1
def isolate():
    F,vec=inputs();c=realcount(F)
    M=1<<164;boxes=[]
    for l in (-6,-3,0):
        a=l*M;b=a+M
        y=hom(F,a,M);assert y*hom(F,b,M)<0
        while b-a>1:
            k=(a+b)//2;z=hom(F,k,M);assert z
            if z*y>0:a=k
            else:b=k
        assert hom(F,a,M)*hom(F,b,M)<0
        for p in HELD:
            for j in (a,b):assert hom(F,j,M)%p==hom(F,j,M,p)
        s=Int(a,b)
        def lift(g):
            assert len(g)==69
            t=Int(g[-1]);q=M
            for x in g[-2::-1]:t=t*s+x*q;q*=M
            return t
        d,h,r=map(lift,vec[:3])
        # Numerator of M^4 d^4 times the pairing-cubic discriminant.
        L=s**2*d-4*M**2*r
        J=36*M**2*r-s**2*d
        delta=16*r*d*L**2+4*s*M*J*h*d**2-27*M**4*h**2*d**2
        tags=[s.sign(),d.sign()*h.sign(),delta.sign()]
        assert tags[2]<0 or tags[:2]==[-1,-1]
        boxes.append([a,b,M,*tags])
    print('three real roots. Four signed reciprocal chart counts',c,'(s,h,disc) signs',[z[-3:] for z in boxes])
    return boxes
def main():
    for n in (1,256):link(n)
    b=isolate()
    h=[prove(p) for p in HELD]
    t=prove()
    return dict(scale=125,held=HELD,counts=h,exact=t,real=b)
if __name__=='__main__':
    assert __debug__
    out=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')

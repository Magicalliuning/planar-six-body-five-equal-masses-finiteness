"""Square obstruction via the four modes of the cyclic shift.
Exact integer numerator vectors in Q[z]/(z^4+1). One run in characteristic
zero and two fresh reductions. Only the standard library is required.
"""
from itertools import product,combinations
from math import gcd,isqrt
from pathlib import Path
import json,sys
p=0
class R:
    __slots__=('u','d')
    def __init__(self,a=0,b=0,c=0,d=0,den=1):
        assert den
        if p:
            f=pow(den,-1,p) if den!=1 else 1
            self.u=(a*f%p,b*f%p,c*f%p,d*f%p)
            self.d=1
        else:
            g=gcd(a,b,c,d,den) if den!=1 else 1
            if den<0:g=-g
            self.u=(a//g,b//g,c//g,d//g)
            self.d=den//g
    def __bool__(s):return any(s.u)
    def __eq__(s,r):
        if type(r)==int:r=R(r)
        return isinstance(r,R) and s.u==r.u and s.d==r.d
    def __neg__(s):
        a,b,c,d=s.u
        return R(-a,-b,-c,-d,s.d)
    def __add__(s,r):
        if type(r)==int:r=R(r)
        if type(r)!=R:return NotImplemented
        if not s:return r
        if not r:return s
        a,b,c,d=s.u;e,f,g,h=r.u
        l=s.d;m=r.d
        return R(m*a+l*e,m*b+l*f,m*c+l*g,m*d+l*h,l*m)
    __radd__=__add__
    def __sub__(s,r):return s+(-r)
    def __rsub__(s,r):return -s+r
    def __mul__(s,r):
        if type(r)==int:r=R(r)
        if type(r)!=R:return NotImplemented
        if not s:return s
        if not r:return r
        a,b,c,d=s.u;e,f,g,h=r.u
        return R(a*e-b*h-c*g-d*f,a*f+b*e-c*h-d*g,a*g+b*f+c*e-d*h,a*h+b*g+c*f+d*e,s.d*r.d)
    __rmul__=__mul__
    def inv(s):
        a,b,c,d=s.u
        u=a*a-c*c+2*b*d
        v=2*a*c-b*b+d*d
        r=R(a,-b,c,-d)*R(u*s.d,0,-v*s.d,0,u*u+v*v)
        assert s*r==1
        return r
    def __truediv__(s,r):
        if type(r)==int:
            a,b,c,d=s.u
            return R(a,b,c,d,s.d*r)
        return s*r.inv()
    def __pow__(s,n):
        if n<0:return s.inv()**(-n)
        if n==0:return R(1)
        if n==1:return s
        h=s**(n//2)
        return h*h*s if n%2 else h*h
    def __repr__(s):return str((s.u,s.d))
    def pack(s):return [*s.u,s.d]

# t and v=t^2 beta_0 have weights 1,2. The retained monomials are
# 1, t, t^2, v, t^3, tv. This represents every coefficient before
# assigning the (possibly complex) exterior scale beta_0.
basis=[(0,0),(1,0),(2,0),(0,1),(3,0),(1,1)]
weight=[a+2*b for a,b in basis]
mult=[]
for i,(a,b) in enumerate(basis):
    for j,(c,d) in enumerate(basis):
        if (a+c,b+d) in basis:mult.append((i,j,basis.index((a+c,b+d))))
def emb(a):
    if type(a)==S:return a
    return atom(0,R(a) if type(a)==int else a)
def atom(k,a):
    assert type(a)==R
    L=[zero]*6;L[k]=a
    return S(L)
class S:
    __slots__=('r',)
    def __init__(s,t):s.r=t
    def __eq__(s,r):return s.r==emb(r).r
    def __neg__(s):return S([-x for x in s.r])
    def __add__(s,r):return S([a+b for a,b in zip(s.r,emb(r).r)])
    __radd__=__add__
    def __sub__(s,r):return s+(-r)
    def __rsub__(s,r):return -s+r
    def __mul__(s,r):
        if type(r)!=S:return S([a*r for a in s.r])
        L=[zero]*6
        for i,j,k in mult:
            if s.r[i] and r.r[j]:L[k]=L[k]+s.r[i]*r.r[j]
        return S(L)
    __rmul__=__mul__
    def __truediv__(s,b):return S([a/b for a in s.r])
    def __pow__(s,n):
        assert n>=1
        a=s
        for j in range(n-1):a=a*s
        return a
    def thru(s,k):return all(not s.r[j] for j in range(6) if weight[j]<=k)
    def __repr__(s):return str(s.r)
def cube_tie(a,d):
    assert a.r[0]==1
    h=a-1
    ans=(1+h*(-12+h*(15-h*R(35)/2))/8)*d
    assert ans**2*a**3==d*d
    return ans

def modes(y):return [sum(y[i]*I**(-i*k) for i in range(4))/4 for k in range(4)]
def synth(y):return [sum(y[k]*I**(i*k) for k in range(4)) for i in range(4)]
def center(g):
    avg=sum(g)/4
    return [r-avg for r in g]
def block(k):
    # Mode k of x couples only to mode k+2 of y, with indices mod 4.
    def q(j):return a*(I**j+I**(-j))+b*(-1)**(j%2)
    return 1+(q(0)-q(k))/2,3*(q(k+1)-q(1))/2,1+(q(0)-q(k+2))/2
def solve(f,g):
    X=modes(f);Y=modes(g)
    assert X[0]==Y[0]==0
    x=[zero]*4;y=[zero]*4
    for k in range(4):
        l=(k+2)%4
        u,h,w=blocks[k];d=u*w-h*h
        if k==3:
            assert u==h==w==R(3)/2 and X[k]==Y[l]
            x[k]=X[k]/u # gauge y[1] fixed
        else:
            assert d
            x[k]=(w*X[k]-h*Y[l])/d
            y[l]=(u*Y[l]-h*X[k])/d
        assert u*x[k]+h*y[l]==X[k] and h*x[k]+w*y[l]==Y[l]
    return synth(x),synth(y)
def jac_check():
    # Test every column against the derivative in point coordinates.
    for col in range(8):
        x=[R(int(i==col)) for i in range(4)]
        y=[R(int(i+4==col)) for i in range(4)]
        X,Y=modes(x),modes(y)
        f=x.copy();g=y.copy()
        for i,j in combinations(range(4),2):
            w=Y0[i]-Y0[j];z=X0[i]-X0[j]
            dx=x[i]-x[j];dy=y[i]-y[j]
            c=(a if (i-j)%2 else b)/2
            e=c*(dx+3*z*dy/w);h=c*(dy+3*w*dx/z)
            f[i]+=e;f[j]-=e;g[i]+=h;g[j]-=h
        F,G=modes(f),modes(g)
        for k,(u,h,w) in enumerate(blocks):
            l=(k+2)%4
            assert (F[k],G[l])==(u*X[k]+h*Y[l],h*X[k]+w*Y[l])
    for k,(u,h,w) in enumerate(blocks):
        if k==3:assert u==h==w==R(3)/2
        else:assert (u*w-h*h).inv()

def residual(x,y,sg,da,db):
    fx=[-d for d in x];fy=[-d for d in y]
    for i,j in combinations(range(4),2):
        z=x[i]-x[j];w=y[i]-y[j]
        d=a if (i-j)%2 else b
        cell=z*w
        lam=cube_tie(cell/cell.r[0],d)
        assert H*lam**2*cell**3==1
        fx[i]+=lam*z;fx[j]-=lam*z
        fy[i]+=lam*w;fy[j]-=lam*w
    G=[emb(0)]*4;J=[emb(0)]*4
    pg=pj=emb(0)
    for i in range(4):
        for j,U in enumerate((-1,1)):
            z=da-U+t**2*H*x[i];w=db+y[i]-V*U
            c=sg[4*j+i]*I**j*Z**(-i)
            cube=cube_tie(c**2*z*w,c**3)
            assert cube**2*(z*w)**3==1
            g=cube*z;h=cube*w
            G[i]+=g;J[i]+=h
            pg+=U*g;pj+=U*h
    fx=[u+t*v for u,v in zip(fx,center(G))]
    fy=[u+t**3*H*v for u,v in zip(fy,center(J))]
    m=sum(y[i]*G[i]-t**2*H*x[i]*J[i] for i in range(4))
    return fx,fy,sum(G),sum(J),pg,pj,m

def compute(sg):
    x=list(map(emb,X0));y=list(map(emb,Y0))
    da=db=emb(0)
    F,G,L,N,_,_,_=residual(x,y,sg,da,db)
    assert all(d.thru(0) for d in F+G)
    da=t**3*H*L*3/4;db=t**3*H*N*3/4
    for k in (1,2,3):
        F,G,*_=residual(x,y,sg,da,db)
        assert all(d.thru(k-1) for d in F+G)
        for n in range(1,6):
            if weight[n]!=k:continue
            dx,dy=solve([u.r[n] for u in F],[u.r[n] for u in G])
            for i in range(4):
                x[i]+=atom(n,dx[i]);y[i]+=atom(n,dy[i])
    F,G,L,N,pg,pj,T=residual(x,y,sg,da,db)
    assert all(d==0 for d in F+G) and sum(x)==sum(y)==0
    assert sum(y[j]*I**(-j) for j in range(4))==4
    assert 4*da==3*t**3*H*L and 4*db==3*t**3*H*N
    # Factor out beta_0, so its normalized series has constant term one.
    lam=1+t**3*H*pg/2;beta=1-t**3*H*pg/3
    assert lam**2*beta**3==1 and V*beta==V
    assert 2*(lam-1)==t**3*H*pg and 2*V*(lam-1)==t**3*H*pj
    assert T==V*pg-pj
    coeff=T.r[4]
    assert coeff and T==t**3*coeff
    # Expand the real coefficient using sqrt(2)=Z-Z^3 and i=Z^2.
    choices=[]
    for sign in (1,-1):
        for tag,(m,n) in enumerate([(13470497,13282282),(9215921,9907594)]):
            if coeff==sign*I*(m*root+n*diag)/1847042:choices.append((sign,tag))
    assert len(choices)==1
    return coeff,choices[0]

def validate_answer(val,line):
    def read(v):
        assert len(v)<=4
        return sum((R(n)*Z**j/d for j,(n,d) in enumerate(v)),zero)
    assert val==read(line[3])
    assert read(line[4])==0 and val**3==read(line[5])
def reject(f):
    try:f()
    except AssertionError:return
    raise AssertionError('mutation went undetected')
def trial(prime,lines):
    global p,zero,I,Z,t,V,X0,Y0,root,diag,a,b,H,blocks
    p=prime
    if p:assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
    zero=R(0);Z=R(0,1);I=Z**2;root=Z-Z**3
    assert root**2==2 and I**2==-1
    t=atom(1,R(1));V=atom(3,R(1))
    assert t**4==t**2*V==V**2==0 and t*V!=0
    X0=[I**(-j) for j in range(4)];Y0=[I**j for j in range(4)]
    sigs={}
    for sg in product((1,-1),repeat=8):
        A=[sg[j]+I*sg[j+4] for j in range(4)]
        ok=sum(A[j]*Z**(-j) for j in range(4))==0
        assert ok==(A[2]==-I*A[0] and A[3]==-I*A[1])
        if ok:
            shift=next(j for j in range(4) if A[1]==I**j*A[0])
            sigs[sg]=shift
    assert len(sigs)==16 and len(lines)==32
    entries={}
    for row in lines:
        assert row[0]==1 and row[1] in (1,-1) and tuple(row[2]) in sigs
        entries[row[1],tuple(row[2])]=row
    assert len(entries)==32
    result={}
    for diag in (1,-1):
        P=root/2+R(diag)/4;H=P**2
        a=root/(4*P);b=R(diag)/(8*P)
        assert 2*(a+b)==1
        blocks=[block(k) for k in range(4)]
        jac_check()
        table={}
        for sg,shift in sigs.items():
            ans,key=compute(sg)
            row=entries[diag,sg]
            validate_answer(ans,row)
            reject(lambda:validate_answer(ans+1,row))
            if shift in table:assert table[shift]==key
            table[shift]=key
        assert len(set(table.values()))==4
        print('field',prime,'diag',diag,'relative quarter-turns',table,'all signed residuals PASS',flush=True)
        result[diag]=[list(table[j]) for j in range(4)]
        u,h,w=blocks[1]
        blocks[1]=(u,h+1,w)
        reject(jac_check)
    print('bad Fourier coupling and modified fourth coefficient rejected',prime,flush=True)
    return result
if __name__=='__main__':
    assert __debug__
    lines=json.loads(Path('data/square.json').read_text())
    fields=[0,1000000087,1000000123]
    records=[trial(q,lines) for q in fields]
    assert records[0]==records[1]==records[2]
    Path(sys.argv[1]).write_text(json.dumps(dict(held=fields[1:],phase_table=records[0],
         compatible=16,signed_cases=32,orders=[0,0,0,1]),sort_keys=True,separators=(',',':'))+'\n')

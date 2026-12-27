"""A repeated stress involving the exceptional point, with distinct spokes.
Exact subresultants over Z[omega][v], omega^2=-omega-1; no modular reconstruction.
"""
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_mpoly_ctx,nmod_poly
from itertools import product
from algebra import quotient,monic,gcd,clean,unit,eval1,strip,modmap,scale,times,plus
from common88 import quad_factory,symmat,coords,rootnorm
from pathlib import Path
from functools import lru_cache
import json,sys
from zero import cuberoots
from projection import grid
class Eis:
    __slots__='a','b'
    def __init__(s,a=0,b=0):
        s.a=a if isinstance(a,fmpz_poly) else fmpz_poly([a])
        s.b=b if isinstance(b,fmpz_poly) else fmpz_poly([b])
    def __neg__(s):return Eis(-s.a,-s.b)
    def __add__(s,x):return Eis(s.a+x.a,s.b+x.b)
    def __sub__(s,x):return Eis(s.a-x.a,s.b-x.b)
    def __eq__(s,x):return s.a==x.a and s.b==x.b
    def __bool__(s):return bool(s.a or s.b)
    def __mul__(s,x):
        u=s.a*x.a;v=s.b*x.b
        return Eis(u-v,(s.a+s.b)*(x.a+x.b)-u-v-v)
    def __pow__(s,n):
        assert n>=0
        if not n:return Eis(1)
        if n==1:return s
        t=s**(n//2);t=t*t
        return t*s if n%2 else t
    def conj(s):return Eis(s.a-s.b,-s.b)
    def norm(s):return s.a*s.a-s.a*s.b+s.b*s.b
    def __floordiv__(s,x):
        assert x
        if not s:return s
        if not x.b:
            z=Eis(s.a//x.a,s.b//x.a)
        else:
            y=s*x.conj();d=x.norm()
            z=Eis(y.a//d,y.b//d)
        assert z*x==s,'non-exact division in Z[omega][v]'
        return z
    def deg(s):return max(s.a.degree(),s.b.degree())
    def reduce(s,p,w):
        return nmod_poly([(int(s.a[i])+w*int(s.b[i]))%p for i in range(s.deg()+1)],p)
    def val(s,x):return Eis(int(s.a(x)),int(s.b(x)))
    def out(s):return [list(map(int,z)) for z in (s.a,s.b)]
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def prem(A,B):
    # Standard fixed-degree pseudodivision; keep the quotient for an exact residual test.
    b=B[-1];t=A[:];d=len(A)-len(B);Q=[]
    assert d>=0 and b
    for j in range(d,-1,-1):
        c=t[j+len(B)-1]
        Q=[z*b for z in Q]+[c]
        t=[z*b for z in t]
        for i,z in enumerate(B):t[i+j]=t[i+j]-c*z
        assert not t[j+len(B)-1]
    u=t[:];h=b**(d+1)
    for j,c in enumerate(reversed(Q)):
        for i,z in enumerate(B):u[i+j]=u[i+j]+c*z
    assert u==[h*z for z in A]
    return trim(t)
def resultant(A,B,trace):
    m=len(A)-1;n=len(B)-1
    assert m>=n>0
    d=m-n
    scale=Eis((-1)**(d+1))
    sign=1
    while n:
        b=B[-1]
        R=[z//scale for z in prem(A,B)]
        k=len(R)-1
        assert k==n-1,(m,n,k)
        # Normal degree drop: Res(A,B)=(-1)^(mn) b^(-(d+1)k) scale^n Res(B,R).
        trace.append([m,n,k,b.deg(),scale.deg()])
        sign*=(-1)**(m*n)
        if len(trace)==1:
            sign*=(-1)**((d+1)*n)
        scale=b**(d+1)
        d=1
        A,B=B,R
        m,n=n,k
    assert m==1 and sign==1
    return B[0]
def form(v,y,a,b):
    A=1-a;B=1-b
    m=-1-v-y
    D=A*B+A*y+B*v
    X=-B*(1+v)+y*(m-1)
    Z=-A*(1+y)+v*(m-1)
    H=v*(D+X+Z)-(m+a)*X
    assert H==y*(D+X+Z)-(m+b)*Z
    l=1-v;n=1-y;h=1-v*y
    U=(v*D)**3-X**3;V=(y*D)**3-Z**3;W=(v*y*D)**3-H**3
    T=U*Z**3;J=V*X**3
    F=(n*n*T-l*l*J)**2-4*l*n*(n-l)*(l*J-n*T)*X**3*Z**3
    G=(v-y)*W*X**3*Z**3+h*(y*T-v*J)*H**3
    return F,G,(D,X,Z,H,m)
def group(c,v,y,w):
    a,b=[(1,w),(w,w),(w,w*w)][c]
    F,G,(D,X,Z,H,m)=form(v,y,a,b)
    d=v+y+1-w
    f,g=[(v**6,v**4*y),((v+y-w)*(v-y)**2,v*y*d**3*(v-y)),(v**0,v*y)][c]
    return F,G,f,g,D,X,Z,H
@lru_cache(None)
def ints(c):
    C=fmpz_mpoly_ctx.get(('y','v','w'))
    y,v,w=C.gens()
    rel=w*w+w+1
    F,G,f,g,D,X,Z,H=group(c,v,y,w)
    def div(P,Q):
        P=P%rel;Q=Q%rel
        R=P*0
        T=P
        if Q==1:return P
        while T:
            h,r=divmod(T,Q)
            R=(R+h)%rel
            assert r%rel!=T,'nonfactor'
            T=r%rel
        assert (P-Q*R)%rel==0
        return R
    # The linear solve determinant D only vanishes for forbidden parameters.
    Y=[0,w-1-v,-(1-w*w)+w*w*v][c]
    if c==0:assert (D-(1-w)*v)%rel==0
    else:
        assert (D-(1-w)*(y-Y))%rel==0
        X0=[0,(1-(1-w))*(1-w+2*v),(v+1)*(v-w+w*w)][c]
        assert (X.compose(Y,v,w)-X0)%rel==0
        if c==1:
            assert (X0-w*(v-Y))%rel==0
            div(H,v+y-w)
            assert (D-(1-w)*(v+y+1-w))%rel==0
        else:
            assert (Y.compose(y,-1*v**0,w)+1)%rel==0
            assert (Y.compose(y,w-w*w,w)+(w-w*w))%rel==0
    return div(F,f),div(G,g)
def as_eis(P):
    dy,dv,dw=P.degrees()
    assert dw<=1
    return [Eis(*[fmpz_poly([int(P[i,j,k]) for j in range(dv+1)]) for k in range(2)]) for i in range(dy+1)]
def modular(c,p,w):
    M=nmod_mpoly_ctx.get(('y','v'),p)
    y,v=M.gens()
    F,G,f,g,D,X,Z,H=group(c,v,y,int(w))
    A=F//f;B=G//g
    assert A*f==F and B*g==G
    return A,B
def shift(R,t):
    x=Eis(fmpz_poly([0,1]),-t)
    z=Eis()
    for i in range(R.deg(),-1,-1):
        z=z*x+Eis(int(R.a[i]),int(R.b[i]))
    return z
PRIMES=(1000000009,1000000033,1000001161)
def split_proj(R0):
    R=shift(R0,3)
    assert R.a.gcd(R.b).degree()==0 and shift(R,-3)==R0
    n=R.norm()
    d=n.gcd(n.derivative())
    a=n//d
    assert a*d==n
    b=a.gcd(d)
    P=a//b
    assert P*b==a and a.gcd(a.derivative()).degree()==0
    print('norm',n.degree(),'squarefree',a.degree(),'multiple',b.degree(),'simple',P.degree())
    return R,P,b
def cvt(E,v,w):
    def subs(P):return eval1(list(map(int,P)),v) if P else 0
    return subs(E.a)+w*subs(E.b)
def fiber(c,R,P,p=0):
    K=quotient(P,p)
    t=K([0,1])
    def mod(f):
        return K([int(a)%p if p else int(a) for a in f])
    w=-mod(R.a)/mod(R.b)
    assert w*w+w+1==0
    v=t-3*w
    a,b=[(K(1),w),(w,w),(w,w*w)][c]
    f,g=map(as_eis,ints(c))
    F=clean([cvt(z,v,w) for z in f])
    G=clean([cvt(z,v,w) for z in g])
    if p:unit(F[-1]);assert len(F)==len(f)
    J=gcd(F,G) if p else F
    if not p:
        assert J
        info=[P.degree(),len(F)-1]
        one=K(1)
        A=1-a;B=1-b
        if v==0 or v==1:return info+[-1]
        # Degree-1 and degree-2 denominators and chart exclusions.
        delta=[A*B+B*v,A]
        X=[-B*(1+v),-2-v,-one]
        Z=[-A-v*(2+v),-A-v]
        m=[-1-v,-one]
        H=plus(scale(plus(plus(delta,X),Z),v),scale(times(plus(m,[a]),X),-1))
        for j,z in enumerate([[0,one],[-one,one],[-v,one],[v,one],m,plus(m,[3]),plus(m,[-1]),delta,X,Z,H]):
            z=clean(z)
            if not z:
                return info+[-2,j]
            if len(J)>1:J=strip(J,z)
        if len(J)>1:
            assert J
            J=monic(J)
            for pp in PRIMES:
                K0=quotient(P,pp)
                j0=modmap(J,K0,pp)
                assert len(j0)==len(J) and j0[-1]==1
                h=gcd(j0,modmap(G,K0,pp))
                assert h==[1]
        return info+[len(J)-1]
    print('ordinary',c,p,'x=%d y=%d'%(P.degree(),len(J)-1))
    assert len(J)==2
    y=-J[0]
    ff,gg,(D,X,Z,H,m)=form(v,y,a,b)
    assert ff==gg==0 and eval1(F,y)==eval1(G,y)==0
    for u in [v,y,1-v,1-y,v-y,m,m+3,m-1,v+y,D,X,Z,H]:unit(u)
    l=1-v;n=1-y
    r=X/(v*D);s=Z/(y*D);h=H/(v*y*D)
    T=1/r**3-1;U=1/s**3-1
    k=(n*n*T-l*l*U)/(2*l*n*(n-l))
    unit(k);unit(1+k)
    q=k/(1+k)
    R=[K(1),r,s,a*r,b*s,h]
    cubes=[1-q*z for z in [1,v,y,v,y,v*y]]
    for z,u in zip(R,cubes):
        unit(z);unit(u)
        assert z**3*u**2==cubes[0]**2
    V=[m,K(1),v,y]
    M=symmat(R)
    re=[sum(z*x for z,x in zip(row,V)) for row in M]
    assert sum(V)==0
    assert all(z==re[0] for z in re)
    masses=[m,1,1,1]
    def qr(e):
        unit(e)
        return quad_factory(e,K(1))
    z,t=coords(masses,R,qr)
    for u in [z,t]:
        assert sum(x*w for x,w in zip(V,u))==0
        for x in u:unit(x.norm())
        C=symmat(cubes)
        for i in range(4):
            assert (m+3)*u[i]==sum(masses[j]*C[i][j]*(u[i]-u[j]) for j in range(4) if i!=j)
        for eps in product((-1,1),repeat=3):
            Y=[(mm**2*e)/x for mm,e,x in zip(masses,(1,)+eps,u)]
            unit(rootnorm(Y).norm())
    # Alter a genuine squared distance; the tie must fail.
    assert (R[0]+1)**3*cubes[0]**2!=cubes[0]**2
    print('all six ties, eight force rows, two directions, all H units, distance tamper PASS',c)
    return [list(map(int,u.a.coeffs())) for u in [w,v,y,m,k]]

def atpoint(F,G,R,x):
    # Direct fraction-free Sylvester determinant over the Eisenstein integers.
    m=len(F)-1;n=len(G)-1;d=m+n
    def row(A):
        return [(int(z.a(x)),int(z.b(x))) for z in A[::-1]]
    z=(0,0)
    M=[]
    for a,k in [(row(F),n),(row(G),m)]:
        for i in range(k):M.append([z]*i+a+[z]*(k-1-i))
    def mul(a,b):
        r,s=a;t,u=b
        return (r*t-s*u,r*u+s*t-s*u)
    def quo(a,b):
        r,s=b
        h=r*r-r*s+s*s
        u,v=mul(a,(r-s,-s))
        out=(u//h,v//h)
        assert mul(out,b)==a
        return out
    sign=1
    base=(1,0)
    for i in range(d-1):
        j=next(k for k in range(i,d) if M[k][i]!=z)
        if j!=i:
            M[i],M[j]=M[j],M[i]
            sign=-sign
        piv=M[i][i]
        for j in range(i+1,d):
            for k in range(i+1,d):
                u,v=mul(piv,M[j][k])
                r,s=mul(M[j][i],M[i][k])
                M[j][k]=quo((u-r,v-s),base)
        base=piv
    det=mul((sign,0),M[-1][-1])
    assert det!=z and det==(int(R.a(x)),int(R.b(x))),'integer residual'
def identities():
    R=fmpz_mpoly_ctx.get(('v','y','a','b','k'))
    v,y,a,b,k=R.gens()
    l=1-v;n=1-y;h=1-v*y
    U=(1+l*k)**2-1;V=(1+n*k)**2-1;W=(1+h*k)**2-1
    assert n*n*U-l*l*V==2*l*n*(n-l)*k
    assert l*V-n*U==l*n*(n-l)*k**2
    assert (v-y)*W+h*(y*U-v*V)==0
    assert (v-y)*(W+1)+h*(y*U-v*V)!=0
    _,_,(D,X,Z,H,m)=form(v,y,a,b)
    A=1-a;B=1-b
    assert (A+v)*X-y*Z==-(1+v)*D
    assert -v*X+(B+y)*Z==-(1+y)*D
    assert D+X+Z==m*D+a*X+b*Z
    assert v*(D+X+Z)==(m+a)*X+H and y*(D+X+Z)==(m+b)*Z+H
    print('original mass and row identities in Z, altered relation rejected')
def run(c):
    A,B=ints(c)
    F,G=map(as_eis,(A,B))
    trace=[]
    R=resultant(F,G,trace)
    assert R.deg()==[358,318,552][c]
    print('exact projection',c,A.degrees(),B.degrees(),R.deg())
    for x in (3,7):atpoint(F,G,R,x)
    try:atpoint(F,G,R+Eis(1),3)
    except AssertionError as e:assert str(e)=='integer residual'
    else:raise AssertionError('altered resultant accepted')
    print('Sylvester residuals 3 and 7 and +1 tamper PASS')
    for p in PRIMES:
        for w in cuberoots(p)[1:]:
            A,B=modular(c,p,w)
            assert len(F)==A.degrees()[0]+1 and len(G)==B.degrees()[0]+1
            H,=grid([A,B],p,(0,None,1))
            assert H==R.reduce(p,w)
        print('both embeddings, all coefficients PASS',p)
    T,P,bad=split_proj(R)
    info=[]
    h=fmpz_poly([1])
    scalar,L=bad.factor()
    for f,e in L:
        assert e==1
        h*=f
        info.append([list(map(int,f)),fiber(c,T,f)])
    assert h*scalar==bad
    info.sort()
    print('exceptional fibers reduced',c,[z[1] for z in info])
    fields={p:fiber(c,T,P,p) for p in PRIMES}
    return dict(case=c,prs=trace,resultant=R.out(),primary=list(map(int,P)),exceptional=info,fields=fields)
if __name__=='__main__':
    assert __debug__
    identities()
    out=[run(c) for c in range(3)]
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')

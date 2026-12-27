"""Kite with nontrivial cube-root phases on repeated spokes and on their opposite edges."""
from zero import Q,om,cv,PRIMES,cuberoots
from algebra import *
from common88 import *
from flint import fmpz_mpoly_ctx
from itertools import product
from functools import lru_cache
import math,json,sys
from pathlib import Path
ctx=fmpz_mpoly_ctx.get(('w','y'))
w,y=ctx.gens()
rel=w*w+w+1
def cvt(P):
    r=P%rel
    if not r:return []
    return clean([Q([int(r[0,i]),int(r[1,i])]) for i in range(r.degrees()[1]+1)])
def mp(A,B):return (A*B)%rel
def cube(A):return A**3%rel
@lru_cache(None)
def build(case):
    # w!=1 primitive, kappa=w or w^2, a=(w-1)/(1-kappa).
    if case<2:
        a=-w**0 if case==0 else w
        k=a*y**2;h2=-1-k
        R=-(1+w)*(1+k)**2 if case==0 else (1+w)*(1+k)
        D=2*k*(1-k) if case==0 else 2*k
        B=2*(1+w)
        J=1-k if case==0 else 1+k
        u2=2*k+h2*y**3
        A=(cube(B)*(u2**2*cube(R)+h2**2*cube(D))-4*k**2*cube(J)*cube(R))%rel
        V=(-2*cube(B)*u2*h2*D*R**2)%rel
        f=cvt(A**2*R-V**2*D)
        remove=[y,k-1,k+1,3*k+1,R,D,J]
        for g in remove:f=strip(f,cvt(g))
        assert gcd(f,cvt(V))==[1],('B zero',case,gcd(f,cvt(V)))
        # x=-A/V. Clear the only remaining forbidden factors.
        xc=-A*D;zd=V*R
        U=h2*xc-2*k*zd
        n2=U-(h2-2*k)*zd*y**3
        m2=h2*k*(xc-zd)
        for g in [U,xc-zd,n2,n2+3*m2]:f=strip(f,cvt(g))
        return monic(f),cvt(-A),cvt(V)
    # k=1 forces kappa=w^2. y=+/- w, h=-1.
    e=1 if case==2 else -1
    f=cvt((2*(1+w)*y**2-1)**3*(1+y**3-e)**2-y**6)
    if case==2:
        # The equal-diagonal twisted rectangle is handled in rectangle.py.
        J=cvt(y**2+w)
        assert not rem(f,J)
        f=strip(f,J)
    # mu=(x^3+1-2 e)/(x^3-1)
    for g in [y,y**3-1,y**3+1,y**3+1-2*e,4*y**3-2-2*e]:
        f=strip(f,cvt(g))
    return monic(f),[],[]
def evaluate(case,p,o,record=False):
    F,A,V=build(case)
    if len(F)<=1:return 0
    G=nmod_poly([cv(a,p,o) for a in F],p)
    assert G.degree()==len(F)-1 and G.leading_coefficient()==1
    K=quotient(G,p)
    t=K([0,1]);om0=K(o)
    if case<2:
        y=t
        x=K([cv(a,p,o) for a in A])/K([cv(a,p,o) for a in V])
        k=y**2*(-1 if case==0 else om0)
        h=-(k+1)/2
    else:
        x=t;y=om0*(1 if case==2 else -1)
        k=K(1);h=-k
    ka=om0 if case==0 else om0**2
    r=1/x**2;s=2*(1+om0)-k**2*r/h**2
    t=1/y**2
    assert 1-om0+k*(1-ka)*t==0
    assert h*((1+om0)-(1+ka)*t-2*r)==2*r
    d=(h-k)/(h*x**3-k)
    T=(x**3-1)/(h*x**3-k)
    mu=(1-d*y**3)/(T*h*k)
    for z in [h,k,d,T,mu,mu+3]:unit(z)
    E=[d,d,d*x**3,1-mu*T*h**2,d*y**3,d*y**3]
    rr=[K(1),om0,r,s,t,ka*t]
    g=[K(1),h,h,k]
    mat=symmat(rr)
    q=[sum(z*v for z,v in zip(row,g)) for row in mat]
    assert all(v==q[0] for v in q)
    assert all(e**2*a**3==d**2 for a,e in zip(rr,E)),('ties',case)
    assert all(1-e==T*g[i]*g[j]*(mu if i else 1) for (i,j),e in zip(EDGES,E))
    assert (s+1)**3*E[3]**2!=d**2
    m=[mu,1,1,1]
    # Avoid division by the discriminant. Use the affine relation Z3=-(h/k)(Z1+Z2).
    v=1+om0-s
    H=quad_factory(v**2-4*om0,K(1))
    z2=(v+H)/2;w2=v-z2
    Z,W=[center([H*0,H*0+1,z2,-(1+z2)*h/k],m),center([H*0,H*0+1,w2,-(1+w2)*h/k],m)]
    for (i,j),a in zip(EDGES,rr):
        assert (Z[i]-Z[j])*(W[i]-W[j])==a
    for U in (Z,W):
        for i,row in enumerate(symmat(E)):
            assert sum(m[j]*row[j]*(U[i]-U[j]) for j in range(4))==(mu+3)*U[i]
    if record:print('case',case,'phase',o,'degree',G.degree(),'mu1',G.gcd((mu-1).a).degree(),'disc',G.gcd((v*v-4*om0).a).degree(),flush=True)
    for e in product([1,-1],repeat=3):
        a=[sig*mass**2*math.prod(W[j] for j in range(4) if j!=i) for i,(sig,mass) in enumerate(zip((1,)+e,m))]
        F0=rootnorm(a)
        if F0.norm().a.gcd(G).degree():
            print('H candidate',case,e,'factor',F0.norm().a.gcd(G),flush=True)
            from check_coll import obs
            det,q2=obs(m,W,E,mu+3,[1,*e],Z,shift=1,projected=True)
            unit(det);unit(q2)
        else:unit(F0)
    return G.degree()
def check(p):
    out=[]
    for case in range(4):
        for o in cuberoots(p)[1:]:
            out.append(evaluate(case,p,o,True))
    print('PASS',p,out,'H or second-order sign norm units, ties and CC residuals zero, tampered distance rejected',flush=True)
    return out
if __name__=='__main__':
    data={p:check(p) for p in PRIMES}
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data)+'\n')

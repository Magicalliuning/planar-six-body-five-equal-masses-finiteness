from collinear import *
from algebra import *
from common88 import center,response,rootnorm,EDGES
def read(ix):
    return [fmpz_poly(x) for x in json.loads(Path(f'data/coll{ix}.json').read_text())['resultants']]
def obs(m,w,cubes,lam,E,z=None,shift=0,projected=False):
    y=[e*t**2/a for e,t,a in zip(E,m,w)]
    assert projected or rootnorm(y)==0
    L,det=response(m,w if z is None else z,w,cubes,lam)
    unit(det)
    # Use the gauge dw0=0; on compatible RHS the missing component is determined.
    # Q only involves r_1,r_2,r_3 with independent squares y_i.
    assert all(x==0 for x in L[0]) and all(x[0]==0 for x in L)
    a=sum(L[i][i]*y[i]/(m[i]*w[i]**2) for i in range(1,4))
    def coeff(i,j):
        return (L[i][j]/m[j]+L[j][i]/m[i])/(w[i]*w[j])
    b=coeff(1,2); cc=coeff(1,3); d=coeff(2,3)
    # Q=a+b*r1*r2+c*r1*r3+d*r2*r3. Eliminate r3, then r1*r2.
    # Add shift*((r1+r2+r3)^2-y0) to remove roots from incompatible signs only.
    a+=shift*(sum(y[1:])-y[0]); b+=2*shift;cc+=2*shift;d+=2*shift
    e=a**2+b**2*y[1]*y[2]-y[3]*(cc**2*y[1]+d**2*y[2])
    f=2*(a*b-cc*d*y[3])
    tau=e**2-f**2*y[1]*y[2]
    unit(tau)
    return det,tau
def test_core(s,eps,x,mu):
    m=[mu,1,1,1]
    unit(mu);unit(mu+3)
    w=center(x,m)
    for t in w:unit(t)
    cubes=[sig/(x[j]-x[i])**3 for (i,j),sig in zip(EDGES,s)]
    lam=sum(cubes[j-1]*(x[0]-x[j]) for j in range(1,4))/w[0]
    unit(lam)
    assert sum(a*b for a,b in zip(m,w))==0
    return obs(m,w,cubes,lam,eps)

def generic(ix,k,P,p):
    s=orbits()[ix];eps=epsof(k)
    A,B,A2,B2,D,c,n,d,X,V=eqs(s)
    K=quotient(P,p)
    t=K([0,1]); C=monic(specialize(c,K,p))
    assert len(C)==10
    Vv=[specialize(a,K,p) for a in V]
    h=Hmod(Vv,eps,C)
    g=gcd(C,h)
    assert len(g)==2,len(g)
    b=-g[0]
    assert eval1(C,b)==0 and eval1(h,b)==0
    vals=lambda f:eval1(specialize(f,K,p),b)
    mu=vals(n)/vals(d)
    assert vals(A)*mu+vals(B)==0 and vals(A2)*mu+vals(B2)==0
    det,tau=test_core(s,eps,[K(0),K(1),t,b],mu)
    return det,tau

def decomp(ix,k,R):
    A,B,A2,B2,D,c,n,d,X,V=eqs(orbits()[ix])
    x=fmpz_poly([0,1])
    g0=x*(x**3-1)
    z=R//R.gcd(R.derivative())
    z=z//z.gcd(g0)
    g1=uni(c.resultant(n*(n+3*d)*(1+u+v),0))
    bad=z.gcd(g1)
    return z//bad,bad


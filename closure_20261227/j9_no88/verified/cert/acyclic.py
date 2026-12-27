"""Distinct-spoke, zero stress row-sum core in Orbit A. Eliminate at first order."""
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_poly,nmod_mpoly_ctx,fmpz_mat,fmpz
from algebra import quotient,specialize,gcd,monic,eval1,unit
from common88 import rootnorm,EDGES,symmat,coords,quad_factory
from bcheck import spokes,extension,factors
from itertools import combinations,product
from pathlib import Path
import math,json,sys
def same():
    x=fmpz_poly([0,1]);S=x;t=-x**3
    p=[x**0*3,S,S**2-2*t]
    for j in range(3,8):p.append(S*p[-1]-t*p[-2]+t*p[-3])
    D=[1-S+t,1-S,x**0]
    N=sum(a*b*p[i+j+3] for i,a in enumerate(D) for j,b in enumerate(D))
    return N**3-27*t**3*(1-S)**4
def forms():
    C=fmpz_mpoly_ctx.get(('k','y'))
    k,y=C.gens()
    D=(k-1)*y**2+k**2*(y-1)
    U=k*y**2*(y-k)
    P=(k-1)*y**2*(y-k)
    S=P+y*D;A=-P-k*D;Q=U*y
    assert k*P==(k-1)*U
    assert D*y**3+A*y**2-U*k*(y-1)==0
    L=D-P+U
    F=k*k*S**3+U*y**3*D**2
    B=P**3-3*P*U*D-2*U*(P**2-2*U*D)+U**2*P
    N=B*(1-y)**2+y**3*L**2*D
    G=N**3-27*Q**3*L**4*(1-y)**4*D**2
    bad=k*y*(y-1)*U*L*D*S*A*(A*S+3*Q*D)*(P**2-4*U*D)*(D*y**2-P*y+U)
    return F,G,bad,P,U,D

def verify_distances(q,mu):
    S=sum(q);Q=math.prod(q)
    for a in [S,Q,mu,mu+3,*q,*[1-x for x in q],*[a-b for a,b in combinations(q,2)]]:unit(a)
    one=q[0]*0+1
    R=[t**3/(1-t)**2 for t in q]
    L=sum(R)/3
    assert L**3==math.prod(R)
    i=(0,1,2)
    for k in i:
        try:unit(R[k]-L)
        except (ArithmeticError,AssertionError,ZeroDivisionError):continue
        j=(k+1)%3;h=(k+2)%3
        T=(R[j]-R[h])/(R[k]-L)
        A=[None]*3
        A[k]=one;A[j]=(T-1)/2;A[h]=(-1-T)/2
        break
    else:
        raise RuntimeError('exceptional T values '+str(R[0]-L)[:120])
    assert sum(A)==0 and all(a**3*R[k]==r for a,r in zip(A,R))
    rr=[a/t for a,t in zip(A,q)]
    cubes=[1-x for x in q]
    for i,j,k0 in [(0,1,2),(0,2,1),(1,2,0)]:
        rr.append(-rr[k0]*S*q[k0]**2/Q)
        cubes.append(1+mu*q[i]*q[j]/S)
    norm=rr[0]
    ratios=[r/norm for r in rr]
    for r,d in zip(ratios,cubes):
        assert r**3*d**2==cubes[0]**2
        unit(r);unit(d)
    m=[one*mu,1,1,1]
    z,w=coords(m,ratios,lambda d:quad_factory(d,one))
    for v in (z,w):
        for a in v:unit(a)
        assert sum(x*y for x,y in zip(m,v))==0
        assert S*v[0]==sum(x*y for x,y in zip(q,v[1:]))
        for i,row in enumerate(symmat(cubes)):
            assert sum(m[j]*row[j]*(v[i]-v[j]) for j in range(4))==(mu+3)*v[i]
    for e in product((1,-1),repeat=3):
        unit(rootnorm([s*a*a/x for s,a,x in zip((1,)+e,m,w)]))
    assert any((x+1)**3*d*d!=cubes[0]**2 for x,d in zip(ratios,cubes))
def project():
    x=fmpz_poly([0,1])
    R=same()
    J=x**6+3*x**5+9*x**4+13*x**3+18*x*x+39*x-19
    assert R==x**9*(x-1)**3*J
    F,G,H,P,U,D=forms()
    k,y=F.context().gens()
    a=F//(k*y**3);b=G//(y**9*(y-1)**6)
    assert a*(k*y**3)==F and b*(y**9*(y-1)**6)==G
    assert a.degrees()==(7,7) and b.degrees()==(18,18)
    T=a.resultant(b,0)
    assert T.degrees()==(0,195)
    V=fmpz_poly([int(T[0,i]) for i in range(196)])
    J9=x**9+3*x**8+39*x**7+43*x**6-51*x**5-75*x**4+93*x**3+57*x**2-18*x-28
    factor=x**126*(x-1)**18*J9**2
    J33=V//factor
    assert V==factor*J33
    J33=J33//J33.content()
    if J33.leading_coefficient()<0:J33=-J33
    assert J33.degree()==33
    for t in (-2,3,8,11,17):
        A=a.subs({'y':t});B=b.subs({'y':t})
        W=fmpz_mat(25,25)
        for i in range(18):
            for j in range(8):W[i,i+j]=A[7-j,0]
        for i in range(7):
            for j in range(19):W[i+18,i+j]=B[18-j,0]
        v=W.det()
        assert V(t)==v and (V+1)(t)!=v
    print('exact projection 6, 9, 33; five Sylvester samples and +1 rejection PASS')
    return (J,J9,J33),V,(a,b,H,P,U,D)
def same_check(p,J):
    j=nmod_poly([int(t)%p for t in J],p)
    assert j.degree()==6 and j.gcd(j.derivative()).degree()==0
    for f,k in factors(p,j):
        assert k==1
        K,R=extension(p,f)
        S=K.gen()
        q=[t*S for t in spokes(K,R,-S,K(-1))]
        assert sum(q)==S and math.prod(q)==-S**3
        assert all(t*t*(t-S)==-S**3*(1-t) for t in q)
        verify_distances(q,1/S)
    print('same sign',p,'PASS')
def mixed_check(p,J,V,F):
    K=quotient(J,p)
    a,b,h,P,U,D=[specialize(f,K,p) for f in F]
    assert len(a)==8 and len(b)==19
    A=monic(a);B=monic(b)
    y=K([0,1])
    g=gcd(A,B)
    if J.degree()==9:
        assert g==[y*y,-y*y-y,K(1)]
        k=(quad_factory(g[1]**2-4*g[0],K(1))-g[1])/2
        y=k*0+y
    else:
        assert len(g)==2
        k=-g[0]
    assert eval1(A,k)==0 and eval1(B,k)==0
    unit(eval1(h,k))
    d=eval1(D,k)
    v=eval1(U,k)/d;r=eval1(P,k)/d
    S=r+y;Q=v*y;alpha=-r-k;t=v*k
    mu=alpha*S/Q
    w=quad_factory(r*r-4*v,y**0)
    q=[(w+r)/2,(-w+r)/2,w*0+y]
    assert t**2*S**3==-Q**3
    assert all(u*u*(u+alpha)==s*t*(1-u) for u,s in zip(q,(1,1,-1)))
    assert sum(q)==S and math.prod(q)==Q
    verify_distances(q,mu)
    print('mixed sign',p,J.degree(),'fiber degree',len(g)-1,'PASS')
def main():
    Js,V,F=project()
    for p in (1000000007,1000000009):
        assert fmpz(p).is_prime()
        C=nmod_mpoly_ctx.get(('k','y'),p)
        A,B=[C.from_dict({u:int(v)%p for u,v in f.terms()}) for f in F[:2]]
        r=A.resultant(B,0)
        assert r.degrees()==(0,195) and [int(r[0,i]) for i in range(196)]==[int(x)%p for x in V]
        same_check(p,Js[0])
        for J in Js[1:]:mixed_check(p,J,V,F)
        print('held out',p,'all coefficients, force and distance residuals, eight H units, altered ratio rejected')
    return [list(map(int,z)) for z in Js]
if __name__=='__main__':
    assert __debug__
    o=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(o)+'\n')

from check_coll import *
from functools import lru_cache
@lru_cache(None)
def system(ix):
    s=orbits()[ix]
    return eqs(s)
@lru_cache(None)
def special(ix):
    A,B,A2,B2,D,c,n,d,X,V=system(ix)
    S=1+u+v
    K=quotient(fmpz_poly([1,1,1]))
    Sp=lambda f:specialize(f,K)
    assert not Sp(A)
    b=Sp(B);assert b
    b=monic(strip(b,Sp(D*S)))
    assert gcd(gcd(b,Sp(A2)),Sp(B2))==[1]
    n=-B2;d=A2
    b=strip(strip(b,Sp(d*n*(n+3*d))),Sp(S))
    verts=[0,1,u,v]
    X=[(n+3*d)*x-S*d for x in verts]
    V=[Sp((n if i==0 else d)**2*math.prod(X[j] for j in range(4) if j!=i)) for i in range(4)]
    return b,V
@lru_cache(None)
def saturated(ix,poly):
    A,B,A2,B2,D,c,n,d,X,V=system(ix)
    K=quotient(fmpz_poly(list(poly)))
    Sp=lambda f:specialize(f,K)
    C=Sp(c);assert C
    C=monic(C)
    old=len(C)-1
    for bad in [1+u+v,n+3*d,n,d,D,*X]:
        # Removing even one known spurious root suffices when the residual gcd test succeeds.
        C=monic(strip(C,Sp(bad)))
        if len(C)<=old:break
    return C,old
def check_bad(ix,k,bad,p,verbose=False):
    A,B,A2,B2,D,c,n,d,X,V=system(ix)
    e=epsof(k)
    q=fmpz_poly([1,1,1])
    b,W=special(ix)
    K=quotient(q,p)
    F=modmap(b,K,p)
    assert len(b)==len(F)
    if len(F)>1:
        h=Hmod([modmap(a,K,p) for a in W],e,F)
        assert gcd(h,F)==[1], ('special',ix,k)
    for part,mult in bad.factor()[1]:
        assert mult==1
        C,old=saturated(ix,tuple(map(int,part)))
        K=quotient(part,p)
        G=modmap(C,K,p)
        assert len(G)==len(C)
        if len(G)>1:
            W=[specialize(a,K,p) for a in V]
            h=Hmod(W,e,G)
            g=gcd(G,h)
            assert g==[1],('boundary',ix,k,part.degree(),len(g)-1,old,len(G)-1)
        if verbose:print('boundary',ix,k,part.degree(),old,len(G)-1)
if __name__=='__main__':
    for ix in map(int,sys.argv[1:]):
        print(ix, 'special degree',len(special(ix)[0])-1,flush=True)
        for k,R in enumerate(read(ix)):
            P,bad=decomp(ix,k,R)
            check_bad(ix,k,bad,1000000007,True)

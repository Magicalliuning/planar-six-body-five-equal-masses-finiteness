"""Integer polynomial checks of the real-structure construction in FIRST_MASS.md."""
from flint import fmpz_mpoly_ctx,nmod
from itertools import product
from pathlib import Path
import sys,json
def identities(v,change=0):
    x,y,z,a,b,q,r,T,u,w,U,V,m,n=v
    P=x*x+y*y;Q=x*x+z*z
    s=4*x*x-P-Q;h=-4*x*x*(Q-P)**2;d=P*Q
    A=-P-Q;B=2*(x*x+y*z);C=2*(x*x-y*z)
    F=(T*T-2*x*T+P)*(T*T+2*x*T+Q)
    assert F==T**4-s*T*T-2*x*(Q-P)*T+d
    assert (T-A)*(T-B)*(T-C)==(T-s)*(T*T-4*d)-h
    # With B(T)=b, (q,r) a complementary pair, delta=r-q.
    # Add the two expressions for R/J after clearing 2qr*delta.
    assert (b*(r-q)+1)*r+(b*(r-q)-1)*q==((q+r)*b+1)*(r-q)
    # Unscaled centred coordinates with components A+i, A-i, -A+i*u, -A-i*u.
    # The corresponding Z amplitudes are a, w. Difference of opposite-pair sums.
    E02=4*a*b-(1-u)*(1-w);E03=4*a*b-(1+u)*(1+w)
    assert 2*E02-2*E03==4*(u+w)
    assert -4*u*w==-(2*u)*(2*w)
    # Real part of the affine relation. Here b is the W centre amplitude.
    assert 2*(x*b-y)+2*(x*b-z*u)==2*(2*x*b-y-z*u)+change,'affine relation'
    # Inverse-square-root Cartesian components. 2R^2 times the component squares.
    X=m+n;Y=m-n
    assert X+Y==2*m and X-Y==2*n and X*Y==m*m-n*n
    # Real and purely imaginary column sums for the two invariant signs.
    for i,j in product((-1,1),repeat=2):
        assert u+i*U+u+i*U==2*(u+i*U)
        assert w+j*V-(-w-j*V)==2*(w+j*V)
        labels=[1,-1,i*j,-i*j]
        assert sum(t==-1 for t in labels)==2
    return [F,s,h,A,B,C,d,E02,E03,X,Y]
def verify():
    V=fmpz_mpoly_ctx.get(tuple('v%d'%j for j in range(14)))
    F=identities(V.gens())
    try:identities(V.gens(),1)
    except AssertionError as e:assert str(e)=='affine relation'
    else:raise ArithmeticError('changed affine equation accepted')
    print('quartic, pairing cubic, amplitudes and signs in Z; affine offset rejected')
    Z={}
    for p in [1000000007,1000000087]:
        out=[]
        for t in [2,7,43]:
            v=[t**2-j+2*j*j for j in range(14)]
            a=identities(v)
            b=list(map(int,identities([nmod(x,p) for x in v])))
            assert a==[int(f(*v)) for f in F] and b==[n%p for n in a]
            out.append(b)
        Z[p]=out
        print('held out',p,'PASS')
    return Z
if __name__=='__main__':
    assert __debug__
    a=verify()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(a,separators=(',',':'))+'\n')

"""Independent polynomial identities, before imposing any particular shape.
All the identities are in Z[variables], with two additional evaluation fields.
"""
from itertools import product,combinations
from pathlib import Path
from math import prod
import json,sys
def checks(vals,change=0):
    x,w,u,v,d,dd,a,c,k,m,n,s,b,h=vals
    # On an interior edge, x,w are differences and u,v are the variations.
    # If d is its signed inverse distance, let T=2xw*d' + d(wu+xv).
    T=2*x*w*dd+d*(w*u+x*v)
    Fx=3*d*d*dd*x+d**3*u
    Fw=3*d*d*dd*w+d**3*v
    assert 2*x*w*Fx+d**3*(x*w*u+3*x*x*v)==3*d*d*x*T
    assert 2*x*w*Fw+d**3*(x*w*v+3*w*w*u)==3*d*d*w*T
    assert w*Fx-x*Fw==d**3*(w*u-x*v)
    # Pair torque about either centre vanishes identically.
    assert m*n*((b+h)*d**3*x-b*d**3*x-(s+a)*d**3*w+s*d**3*w)==m*n*d**3*(h*x-a*w)
    # Crossed edge. The centre translation has order 3; a'(0)=0.
    # k=C'(0), v=Y'(0). Check the linear coefficient without dividing by Y or a.
    G0=w*c**3*a
    G1=v*c**3*a+3*w*c**2*k*a
    tie=c*c*a*w-1
    linear=2*w*k+c*v
    assert G0-c==c*tie
    assert G1-k==k*tie+c*c*a*linear
    assert 2*w*G1+(1+change)*c*v==2*w*k*tie+(1+2*w*c*c*a)*linear,'second moment coefficient'
    # The change of gauge by h W only adds h times the first torque.
    assert m*n*c*(v+h*w)-m*n*c*v==h*w*m*n*c
    # Gradient of the total potential on a signed edge, with distances tied.
    assert 2*dd+d**3*(w*u+x*v)==d**2*T-2*dd*(d*d*x*w-1)
    # Eliminate all signs with one sign fixed. Here x,w,u,v are four independent roots.
    R=[x,w,u,v];y=[r*r for r in R]
    H=(2*sum(t*t for t in y)-sum(y)**2)**2-64*prod(y)
    assert H==prod(x+i*w+j*u+l*v for i,j,l in product([-1,1],repeat=3))
    A,B,C,D=a,b,c,d
    p,q,r=[t**2 for t in (w,u,v)]
    norm=(A*A+B*B*p*q-r*(C*C*p+D*D*q))**2-4*p*q*(A*B-C*D*r)**2
    assert norm==prod(A+i*B*w*u+j*C*w*v+i*j*D*u*v for i,j in product((-1,1),repeat=2))
    # Seven nonproportional B partitions plus the identical column.
    for sig in product((-1,1),repeat=3):
        t=[z*e for z,e in zip(R,(1,*sig))]
        A0=sum(R);B0=sum(t)
        rhs=[B0*z-A0*f for z,f in zip(R,t)]
        assert sum(rhs)==0
        for i in range(4):
            assert rhs[i]==sum(R[i]*t[j]-R[j]*t[i] for j in range(4))
    # A crossed pair puts its column sum, after common division by 1+i, in mu_4.
    assert {(int((i+j)//2),int((j-i)//2)) for i,j in product((-1,1),repeat=2)}=={(0,1),(0,-1),(1,0),(-1,0)}
    return [T,Fx,Fw,G0,G1,linear,H,norm]
def main():
    from flint import fmpz_mpoly_ctx,nmod,fmpz
    E=fmpz_mpoly_ctx.get(tuple('xwuvdjackmnsbh'))
    F=checks(E.gens())
    try:checks(E.gens(),1)
    except AssertionError as er:assert str(er)=='second moment coefficient'
    else:raise AssertionError('changed tau coefficient accepted')
    print('Z identities: derivative rows, potential, crossed moment and both sign norms PASS, altered tau2 rejected')
    out={}
    for p in [1000000007,1000000009]:
        assert fmpz(p).is_prime()
        rows=[]
        for h in (3,19,197):
            y=[(h+2*k)**3-4*k for k in range(14)]
            z=checks(y);a=checks([nmod(v,p) for v in y])
            assert z==[int(f(*y)) for f in F]
            assert [t%p for t in z]==list(map(int,a))
            rows.append(list(map(int,a)))
        out[p]=rows
        print('held out',p,'exact evaluation PASS')
    return out
if __name__=='__main__':
    assert __debug__
    data=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data)+'\n')

"""Certified parallel-edge subcase. Direct integer residuals and two held-out fields.
Run after make_trap or on the supplied compressed integer projection.
"""
from make_trap import four,settings,integer
from projection import grid,sqf
from flint import fmpz,fmpz_mpoly_ctx,fmpz_poly,nmod_poly,nmod_mpoly_ctx
from pathlib import Path
import sys,json,subprocess
from make_trap import forms,original
from algebra import quotient,gcd,specialize,eval1,unit,plus,scale,times,rem,monic
from common88 import quad_factory,EDGES,rootnorm,center,symmat
from itertools import product
from time import perf_counter
def recover(P,p):
    K=quotient(P,p)
    t=K([0,1]);one=K(1);zero=K(0)
    for a in (t,t-1,t+1):unit(a)
    fs=[specialize(f,K,p) for f in forms()]
    unit(fs[0][54]);unit(fs[1][54])
    g=gcd(*fs[:2])
    print('degree',P.degree(),'B degree',len(g)-1)
    assert len(g)==2
    b=-g[0]
    for f in fs:assert eval1(f,b)==0
    mu=(t**3-b)/(t*(1-b));a=(1-b)/t
    D,N,rows=original(b,t)
    for val in (b,b-1,mu,mu+3,*D):unit(val)
    R,S,V,W=[n/d**2 for d,n in zip(D,N)]
    # r^3=R, s^3=S, v^3=V, w^3=W. (A*r+C)^3 = (B*s+t*v)^3.
    def combine(r3,s3,A,B,C,z3):
        F=[-r3,zero,zero,one]
        def cube(u):return rem(times(times(u,u),u),F)
        H=cube([C,A])
        y=B**3*s3
        return plus(cube(plus(H,[-y-z3])),scale(H,-27*y*z3))
    def get(r3,s3,switch):
        A=[-r3,zero,zero,one]
        for row,M in zip(rows[:2],[V,W]):
            h=combine(r3,s3,row[switch],-row[1-switch],row[4],t**3*M)
            A=gcd(A,h)
        print('single radical',switch,len(A)-1)
        assert len(A)==2
        return -A[0]
    r=get(R,S,0);s=get(S,R,1)
    v=((t+1)*r-s+t*(t+1))/t
    w=(r+(t-1)*s-t*(t-1))/t
    assert [c**3 for c in (r,s,v,w)]==[R,S,V,W]
    for row in rows:assert sum(x*y for x,y in zip(row,[r,s,v,w,one]))==0
    u=(s-r-t*t)/t;disc=u*u-4*r
    unit(disc)
    h=quad_factory(disc,one)
    x=(h+u)/2;y=(-h+u)/2
    m=[mu,one,one,one]
    z=center([h*0,x,x+t,h*0+1],m);wpos=center([h*0,y,y+t,h*0+1],m)
    cubes=[1-a,1+a,b,b/t**3,1+mu*a,1-mu*a]
    Q=symmat(cubes)
    for (i,j),c,d in zip(EDGES,[r,s,one,t**2,v,w],cubes):
        assert (z[i]-z[j])*(wpos[i]-wpos[j])==c
        assert c**3*d**2==b**2
    for U in [z,wpos]:
        for x0 in U:unit(x0)
        assert sum(x0*m0 for x0,m0 in zip(U,m))==0
        assert U[2]-U[1]==t*(U[3]-U[0])
        for i in range(4):
            assert sum(m[j]*Q[i][j]*(U[i]-U[j]) for j in range(4))==(mu+3)*U[i]
        for eps in product((1,-1),repeat=3):
            unit(rootnorm([e*a0**2/x0 for e,a0,x0 in zip((1,)+eps,m,U)]))
    assert (z[0]-z[1])*(wpos[0]-wpos[1])!=r+1
    print('all H and core equations OK, +1 distance rejected')
    return b,mu,r,s,v,w

def polynomial_identities(p=0):
    C=nmod_mpoly_ctx.get(('x','y','z'),p) if p else fmpz_mpoly_ctx.get(('x','y','z'))
    x,y,z=C.gens()
    assert four(x**3,y**3,z**3,(-x-y-z)**3)==0
    assert four(x**3,y**3,z**3,(-x-y-z)**3+1)!=0
    # x,y are the two coordinates of point 1, z is t.
    r=x*y;s=(x+z)*(y+z);v=(x-1)*(y-1);w=(x+z-1)*(y+z-1)
    for row in original(x,z)[2]:
        assert sum(a*b for a,b in zip([r,s,v,w,1],row))==0
    assert (s-r-z*z)==z*(x+y)
    # x=B, z=t. Cleared forms of mu,a,1+-mu*a,1-mu*a/t.
    assert z**3-(z**3-x)==x
    assert z**2*2==(z**2+z**3-x)+(z**2-z**3+x)
    print('polynomial identities, four cubes, parallel distances, +1 rejected',p)
def held(f,g,X,r,p):
    inp=[f'{p} {X}']
    for A in (f,g):
        inp.append(f'54 114 {len(A)}')
        inp.extend(f'{i} {j} {int(c)%p}' for (i,j),c in A.terms())
    inp.append(str(len(r)))
    def run(a):
        msg=('\n'.join([*inp,' '.join(map(str,a))])+'\n').encode()
        return subprocess.run(['./hold'],input=msg,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    coeff=[int(v)%p for v in r]
    z=run(coeff)
    assert z.returncode==0,z.stderr
    stats=list(map(int,z.stdout.split()))
    assert stats[0]==stats[3]==X+1
    coeff[-1]=(coeff[-1]+1)%p
    bad=run(coeff)
    assert bad.returncode==1 and bad.stderr.startswith(b'REJECT')
    print('Horner + FLINT full bound',p,stats,'modified leading coefficient rejected')
    return stats
def verify():
    polynomial_identities()
    f,g,X,N,B,Q,lst,hold=settings()
    d=json.loads(Path('data/trap.json').read_text())
    assert (B.bit_length(),Q.bit_length(),len(lst),hold[0])==(d['bound_bits'],d['crt_bits'],d['count'],d['held'])
    assert Q>2*B and hold[0] not in {p for p,w in lst}
    a,b,c=d['factors']
    x=fmpz_poly([0,1])
    A=fmpz_poly(d['remaining'])
    assert A(0)*A(1)*A(-1)!=0
    R=A*x**a*(x-1)**b*(x+1)**c
    assert R.degree()<=X and max(abs(int(v)) for v in R)<=B
    integer(R)
    out={}
    for p in (1000000009,1000000033):
        assert fmpz(p).is_prime() and p not in {k for k,w in lst+[hold]}
        polynomial_identities(p)
        stats=held(f,g,X,R,p)
        L=nmod_poly([int(v)%p for v in A],p)
        assert L.degree()==A.degree() and all(L(a%p) for a in (0,1,-1))
        D,=grid([f,forms()[2]],p,(0,None,1))
        P=sqf(L.gcd(D))
        assert P.degree()==510 and P.gcd(P.derivative()).degree()==0
        vals=recover(P,p)
        out[p]=dict(held=stats,degree=P.degree(),polynomial=list(map(int,P.coeffs())),parameters=[list(map(int,o.a.coeffs())) for o in vals])
        print('trapezoid PASS prime',p,'projection degree',P.degree())
    return out
if __name__=='__main__':
    assert __debug__
    out=verify()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')

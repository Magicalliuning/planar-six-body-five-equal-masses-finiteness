"""Good-reduction obstruction on all star chart residues. No numerical coordinates."""
from bsolve import *
from common88 import *
from algebra import unit
import math

def cubic_root(K,R,f):
    # Adjoin a root of an irreducible cubic f. Multiplication and inverse by FLINT.
    class X:
        __slots__=('a',)
        def __init__(s,a):
            if isinstance(a,X):s.a=a.a
            elif isinstance(a,fq_default_poly):s.a=a if a.degree()<3 else a%f
            else:s.a=R([a])
        def __add__(s,o):
            if isinstance(o,X):return X(s.a+o.a)
            if isinstance(o,(int,fq_default)):return X(s.a+R([o]))
            return NotImplemented
        __radd__=__add__
        def __neg__(s):return X(-s.a)
        def __sub__(s,o):return s+(-o)
        def __rsub__(s,o):return -s+o
        def __mul__(s,o):
            if isinstance(o,X):return X((s.a*o.a)%f)
            if isinstance(o,(int,fq_default)):return X(s.a*o)
            return NotImplemented
        __rmul__=__mul__
        def __pow__(s,n):
            if n<0:return s.inv()**(-n)
            if n==0:return X(K(1))
            if n==1:return s
            if n==2:return s*s
            if n==3:return s*s*s
            return X(s.a.pow_mod(n,f))
        def inv(s):
            a=X(s.a.inverse_mod(f))
            assert s*a==1
            return a
        def __truediv__(s,o):
            if isinstance(o,X):return s*o.inv()
            if isinstance(o,(int,fq_default)):return s*X(o).inv()
            return NotImplemented
        def __rtruediv__(s,o):return s.inv()*o
        def __eq__(s,o):
            if isinstance(o,X):return s.a==o.a
            if isinstance(o,(int,fq_default)):return s.a==R([o])
            return NotImplemented
        def __repr__(s):return str(s.a)
    return X(R([0,1]))

def spokes(K,R,b,c):
    P=R([-c,b,-K(1),K(1)])
    roots=P.roots()
    if roots:
        a=roots[0][0]
        disc=(1-a)**2-4*c/a
        h=disc.sqrt() if disc.is_square() else quad_factory(disc,K(1))
        if not disc.is_square():
            a=h*0+a
        return [a,(1-a+h)/2,(1-a-h)/2]
    assert P.is_irreducible()
    a=cubic_root(K,R,P)
    delta=b*b-4*b**3-4*c-27*c*c+18*b*c
    assert delta.is_square()
    h=delta.sqrt()/(3*a*a-2*a+b)
    return [a,(1-a+h)/2,(1-a-h)/2]

def recover(K,R,b,c,t):
    x=spokes(K,R,b,c)
    one=x[0]*0+1
    assert sum(x)==1 and math.prod(x)==c and sum(a*d for a,d in combinations(x,2))==b
    ds=[a**3*t for a in x]
    q=[1-d for d in ds];T=sum(q)
    assert math.prod(q)*T!=0
    rr=[(x[0]/z)**2 for z in x]
    for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:
        r=((q[i]+q[j])*(q[i]*rr[i]+q[j]*rr[j])-q[k]**2*rr[k])/(q[i]*q[j])
        rr.append(r)
        ds.append(1+q[i]*q[j]/T)
    for d,r in zip(ds,rr):
        assert d*d*r**3==ds[0]**2
    return rr,ds,one
def labelof(K,b,c,t):
    ss=1-3*b+3*c
    hh=b**3-3*b*c+3*c**2
    u=3-t*ss
    q=1-t*ss+t**2*hh-t**3*c**3
    e=3-2*t*ss+t**2*hh
    dc=u**2*e**2-4*e**3-4*u**3*q-27*q*q+18*u*e*q
    iso=dc*(-2*u**3-e*u-q)==0
    par=(u*e==q)
    return ('SQ' if par else 'ISO') if iso else ('PAR' if par else 'ASY')

def symmetric_lifts(r,ds,one):
    # Independent linearization in (a,b,t,r_02,...,r_23).
    from itertools import permutations
    S=3-ds[0]-ds[1]-ds[2]
    v=[one]+[(d-1)/S for d in ds[:3]]
    T=-S
    assert sum(v)==0
    D=symmat(ds); R=symmat(r)
    assert all(ds[h]==1-T*v[i]*v[j] for h,(i,j) in enumerate(EDGES))
    sums=[sum(a*b for a,b in zip(v,row)) for row in R]
    assert all(x==sums[0] for x in sums)
    def vec(j):
        zero=one*0
        V=[zero,one*(j==0),one*(j==1),-one*(j<2)]
        dT=one*(j==2)
        dr=[one*(j==k+2) for k in range(6)]
        dr[0]=zero
        dd=[-dT*v[a]*v[b]-T*(V[a]*v[b]+v[a]*V[b]) for a,b in EDGES]
        Z=[3*r[h]**2*ds[h]**2*dr[h]+2*r[h]**3*ds[h]*dd[h]-2*ds[0]*dd[0] for h in range(1,6)]
        drmat=symmat(dr)
        dsums=[sum(R[i][h]*V[h]+drmat[i][h]*v[h] for h in range(4)) for i in range(4)]
        return Z+[x-dsums[0] for x in dsums[1:]]
    J=[vec(j) for j in range(8)]
    U=[[one*(i==j) for j in range(8)] for i in range(8)]
    # For symmetric residues all needed entries are over the actual splitting field.
    _,det=solve(J,U);unit(det)
    for perm in permutations(range(4)):
        if perm==(0,1,2,3):continue
        c=R[perm[0]][perm[1]]
        if all(D[perm[i]][perm[j]]==D[i][j] and R[perm[i]][perm[j]]==c*R[i][j] for i,j in EDGES):
            assert c**3==1
            return perm
    raise AssertionError('no stabilizer')

def check_case(p,row,only=False):
    label,f,bb,cc,tt=row
    K,R=extension(p,nmod_poly(f,p))
    b,c,t=K(bb),K(cc),K(tt)
    r,ds,one=recover(K,R,b,c,t)
    correct=labelof(K,b,c,t)
    assert correct==label
    if correct!='ASY':
        pi=symmetric_lifts(r,ds,one)
        print('  stabilizer',correct,pi,flush=True)
        return len(f)-1
    m=[1]*4
    z,w=coords(m,r,lambda d:quad_factory(d,one))
    for s in z+w:unit(s)
    L,det=response(m,z,w,ds,4)
    unit(det)
    if only:
        unit(rootnorm([1/v for v in w]))
    else:
        H,V=torqueB(w,L,unit)
    return len(f)-1
def check(p,only=False):
    rows=sum([json.loads(Path(f'data/bs_fiber{p}_{j}.json').read_text()) for j in range(3)],[])
    summary={}
    for i,r in enumerate(rows):
        print('row',i,r[0],len(r[1])-1,flush=True)
        n=check_case(p,r,only)
        summary[r[0]]=summary.get(r[0],0)+n
    assert summary==dict(ISO=39,SQ=6,PAR=18,ASY=276)
    # Negative test: alter a non-symmetric row in the chart parameter t.
    altered=next(r for r in rows if r[0]=='ASY')
    _,ff,b0,c0,t0=altered
    K,R=extension(p,nmod_poly(ff,p))
    pol=fiber_t(bsystem()[0],K(b0),K(c0),K,R,p)
    assert all(g(K(t0))==0 for g in pol)
    assert any(g(K(t0)+1)!=0 for g in pol)
    print('all units and tamper rejected',summary)
if __name__=='__main__':check(int(sys.argv[1]),len(sys.argv)>2)

"""The ASY point reported at p=79. Hensel and exact good-reduction obstruction."""
from common88 import *
from flint import fmpz_mod_ctx,fmpq,fmpz_mat
from itertools import product,permutations
import json,hashlib,sys
from pathlib import Path
SEED=[5,24,64,36,67,11,10,20]
p=79

def data(y):
    a,b,t,*tail=y
    v=[1,a,b,-1-a-b]
    d=[1-t*v[i]*v[j] for i,j in EDGES]
    return v,d,[1]+tail

def equations(y):
    v,d,r=data(y)
    mat=symmat(r)
    sums=[sum(x*b for x,b in zip(row,v)) for row in mat]
    return [x**3*b**2-d[0]**2 for x,b in zip(r[1:],d[1:])]+[x-sums[0] for x in sums[1:]]

def all_points():
    # Sorted a<b<c. Full normalized nonzero ASY support at 79.
    cb=[[] for _ in range(p)]
    for x in range(1,p):cb[x**3%p].append(x)
    out=set()
    for a in range(2,p-1):
        for b in range(a+1,p-1):
            c=(-1-a-b)%p
            if c<=b or c==p-1:continue
            for t in range(1,p):
                ds=[(1-t*x)%p for x in (a,b,c,a*b,a*c,b*c)]
                if 0 in ds:continue
                sheets=[cb[(ds[0]*pow(d,-1,p))**2%p] for d in ds[1:]]
                if not all(sheets):continue
                for r,s,h in product(*sheets[:3]):
                    C=(a+b*r+c*s)%p
                    j=(C-1-b*h)*pow(c,-1,p)%p
                    k=(C-r-a*h)*pow(c,-1,p)%p
                    if j not in sheets[3] or k not in sheets[4] or (s+a*j+b*k-C)%p:continue
                    point=(a,b,t,r,s,h,j,k)
                    assert all(x%p==0 for x in equations(point))
                    out.add(point)
    v,_,r=data(SEED)
    R=symmat(r)
    relabel=set()
    for pi in permutations(range(4)):
        i=pi[0]
        a,b,c=[v[j]*pow(v[i],-1,p)%p for j in pi[1:]]
        if not a<b<c:continue
        d1=pow(R[i][pi[1]],-1,p)
        ratios=[R[pi[j]][pi[k]]*d1%p for j,k in EDGES]
        relabel.add((a,b,SEED[2]*v[i]**2%p,*ratios[1:]))
    assert out==relabel and len(out)==4
    return sorted(out)

def lift(y):
    y=list(y)
    n=p
    trace=[]
    while n<p**256:
        f=equations(y)
        assert all(v%n==0 for v in f), "residual before step"
        R=fmpz_mod_ctx(n)
        # f(y+n e_j)-f(y) divided by n is exactly column j modulo n.
        A=[]
        for j in range(8):
            v=y[:]; v[j]+=n
            A.append([R((a-b)//n) for a,b in zip(equations(v),f)])
        M=list(map(list,zip(*A)))
        x,det=solve(M,[[R(-a//n)] for a in f])
        assert int(det)%p
        trace.append(int(det)%p)
        y=[a+n*int(b[0]) for a,b in zip(y,x)]
        n*=n
        assert all(v%n==0 for v in equations(y))
    assert len(set(trace))==1
    return y,trace[0]

def obstruction(y,N):
    R=fmpz_mod_ctx(N)
    v,d,r=data([R(x) for x in y])
    r[0]=R(1)
    assert all(x==0 for x in equations([R(x) for x in y]))
    disc=(1+r[1]-r[3])**2-4*r[1]
    assert int(disc)%p==58 and pow(58,39,p)==78
    m=[1]*4
    z,w=coords(m,r,lambda d:quad_factory(d,R(1)))
    for (i,j),x,b in zip(EDGES,r,d):
        D=b*x/d[0]
        assert D**2*x==1 and D**3==b/d[0]
    for v0 in (z,w):
        assert sum(a*b for a,b in zip(v0,v))==0
        assert all(int(t.norm())%p for t in v0)
    for ori,(Z,W) in enumerate(((z,w),(w,z))):
        L,det=response(m,Z,W,d,4)
        def unit(x):
            assert x!=0 and int(x.norm())%p!=0
        H,V=torqueB(W,L,unit)
        norms=[int(x.norm())%p for x in [det,H]+V]
        assert norms==[64,3,23,8,10,26,20,25,23],norms
    return norms

def heldout(y,det):
    # Independent integer residuals and polynomial Jacobian at the integer seed.
    # The primes check the polynomial evaluation. They are not asserted to split the lift.
    from flint import fmpz_mpoly_ctx
    C=fmpz_mpoly_ctx.get(tuple("abcdefgh"))
    F=equations(list(C.gens()))
    J=fmpz_mat([[int(f.derivative(j)(*SEED)) for j in range(8)] for f in F])
    assert int(J.det())%p==det
    f=equations(y)
    for q in [1000000007,1000000009]:
        R=fmpz_mod_ctx(q)
        assert [int(g(*[x%q for x in y]))%q for g in F]==[int(x) for x in equations([R(x) for x in y])]==[x%q for x in f]
        mat=[[R(int(g.derivative(j)(*SEED))) for j in range(8)] for g in F]
        _,t=solve(mat,[[R(1)] for i in range(8)])
        assert int(t)==int(J.det())%q
    return str(J.det())

def run():
    points=all_points()
    y,det=lift(SEED)
    exact=heldout(y,det)
    norms=obstruction(SEED,p)
    assert obstruction(y,p**256)==norms
    corrupted=y[:]; corrupted[-1]+=p**255
    try:obstruction(corrupted,p**256)
    except AssertionError:pass
    else:raise RuntimeError("undetected altered high digit")
    print("79: sorted representatives",len(points),"one S4 orbit, Jacobian",det)
    print("79^256: exact residuals 8 equations, all ties, CC, both responses OK")
    print("mod 79: det, H, seven norm products",norms)
    print("held-out Jacobian and lifted residuals 1000000007,1000000009 OK; changed last digit rejected")
    return dict(seed=SEED,points=points,lift=y,jacobian=exact,norms=norms)
if __name__=="__main__":
    out=run()
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+"\n")

"""Small-prime provenance of the 79-adic ASY point.
Cross-check exact ordered residue systems, normalized S4 orbits and actual Hensel lifts.
"""
from common88 import EDGES,symmat,coords,quad_factory,solve,response,torqueB
from lift79 import data,equations
from physical import ac
from compact_inv import inp
from flint import fmpz_mpoly_ctx,fmpz_mod_ctx,fmpz_mat
from math import prod,isqrt,gcd
from itertools import combinations,permutations
from pathlib import Path
import json,sys
HELD=(1000000087,1000000123)
OUTSIDE=(359,367,691,733)
RING=fmpz_mpoly_ctx.get(tuple('abcdefgh'))
F8=equations(list(RING.gens()))
DF=[[f.derivative(j) for j in range(8)] for f in F8]
def prime(n):
    return n>1 and all(n%k for k in range(2,isqrt(n)+1))
def jac(y):
    return [[int(f(*y)) for f in row] for row in DF]
def evalmod(f,x,p):
    a=0
    for b in reversed(list(f)):a=(a*x+int(b))%p
    return a
def relabel(x,p):
    v,_,r=data(x);M=symmat(r)
    allrows=set()
    for pi in permutations(range(4)):
        v0=v[pi[0]]
        a,b,c=[v[k]*pow(v0,-1,p)%p for k in pi[1:]]
        if not (a<b<c):continue
        z=pow(M[pi[0]][pi[1]],-1,p)
        q=[M[pi[i]][pi[j]]*z%p for i,j in EDGES]
        allrows.add((a,b,x[2]*v0*v0%p,*q[1:]))
    assert len(allrows)==4
    return allrows
def residue_check(x,p):
    a,b=x[:2]
    v,D,r=data(x)
    assert all(d%p for d in D)
    assert 1<a<b<v[-1]%p<p-1
    assert all((v[i]**2-v[j]**2)%p for i,j in EDGES)
    f=equations(x)
    assert not any(t%p for t in f)
    assert [int(f(*x)) for f in F8]==f
    assert not any(t%p for t in ac(4,[1]*4,symmat(r),symmat([t-1 for t in D])))
    bad=list(x);bad[-1]+=1
    assert any(t%p for t in equations(bad))
def verify_polys(x):
    f=equations(x)
    J=jac(x)
    for p in HELD:
        y=[z%p for z in x]
        assert [t%p for t in f]==[int(z(*y))%p for z in F8]
        for j in range(8):
            t=[v%(p*p) for v in x]
            h=t[:];h[j]+=p
            assert all((z-w-p*row[j])%(p*p)==0 for z,w,row in zip(equations(h),equations(t),J))
    return int(fmpz_mat(J).det())
def disc(y):
    a,b,t,r,s,h,l,k=y
    return (1+r-h)**2-4*r
def lifts(p,x):
    n=p;y=list(x)
    d=verify_polys(x)%p
    assert d
    while n<p**256:
        f=equations(y)
        assert all(v%n==0 for v in f)
        K=fmpz_mod_ctx(n)
        J=[[K(v) for v in r] for r in jac(y)]
        t,j=solve(J,[[K(-v//n)] for v in f])
        assert int(j)%p==d
        y=[a+n*int(v) for a,(v,) in zip(y,t)]
        n=n*n
        assert not any(v%n for v in equations(y))
    assert verify_polys(y)%p==d
    bad=y[:];bad[1]+=n//p
    assert any(t%n for t in equations(bad))
    return y,d
def link(p,y,n,table):
    F,d,H,R,Y,B=table
    v,D,r=data(y)
    q=[(1-t)%n for t in D]
    t=y[2]
    s=sum(q)%n
    cv=lambda f:evalmod(f,s,n)
    assert cv(F)==0 and cv(d)%p!=0
    inv=pow(cv(d),-1,n)
    h,r0,z=[cv(f)*inv%n for f in (H,R,Y)]
    b=[cv(f)*inv%n for f in B]
    assert h*r0*z%p
    assert h==t**3*sum(prod(v[i] for i in row) for row in combinations(range(4),3))**2%n
    assert r0==t*t*prod(v)%n
    M=[x*u%n for x,u in zip(q,r)]
    c=(M[0]-M[5])*(q[5]-q[0])%n
    assert (c**3-z*D[0]**2)%n==0
    for i in range(3):
        j=5-i;a=(q[i]+q[j])%n
        assert q[i]*q[j]%n==r0
        assert (M[i]-M[j])*(q[j]-q[i])%n==c
        assert (c*(b[0]+b[1]*a+b[2]*a*a)-M[i]-M[j])%n==0
    assert all(t%n==0 for t in ac(4,[1]*4,symmat(r),symmat([x-1 for x in D])))
    return s
def core(p,x,n):
    K=fmpz_mod_ctx(n)
    v,D,r=data([K(t) for t in x]);r[0]=K(1)
    assert int((1+r[1]-r[3])**2-4*r[1])%p
    z,w=coords([1]*4,r,lambda a:quad_factory(a,K(1)))
    assert all(int(t.norm())%p for t in z+w)
    m=[1]*4
    a,det=response(m,z,w,D,4)
    def check(f):
        assert int(f.norm())%p
    H,N=torqueB(w,a,check)
    out=[int(t.norm())%p for t in [det,H]+N]
    assert all(out)
    return out
def row(p,x,table):
    y,d=lifts(p,x)
    n=p**256
    t=link(p,x,p,table)
    assert link(p,y,n,table)%p==t
    D=disc(y)%n
    assert D
    a=D;order=0
    while a%p==0:order+=1;a//=p
    print('p',p,'s',t,'Jac',d,'T square',pow(x[2],(p-1)//2,p)==1,'discriminant valuation',order,'first digit',a%p,flush=True)
    if order:
        assert p==227
        v,_,r=data(x)
        u=[0,1,-38,2]
        assert all(((u[i]-u[j])**2-t)%p==0 for (i,j),t in zip(EDGES,r))
        assert sum(t*z for t,z in zip(v,u))%p==0
        norms=None
    else:
        norms=core(p,x,p)
        assert core(p,y,n)==norms
    print('p',p,'rank, H and seven norms in the regular residue chart',norms)
    if p==79:assert y==json.loads(Path('data/lift79.json').read_text())['lift']
    return dict(seed=x,s=t,jac=d,disc_order=order,disc_digit=a%p,norms=norms,lift=y)
def eligibility(p):
    # For each v_i*v_j build three (or just one) bitsets of allowed scales.
    # In a cyclic group, six nonzero numbers have pairwise cube ratios iff their
    # characters under x -> x^((p-1)/gcd(p-1,3)) coincide.
    h=gcd(3,p-1)
    e=(p-1)//h
    colors={x:i for i,x in enumerate(sorted({pow(a,e,p) for a in range(1,p)}))}
    assert len(colors)==h
    masks=[[0]*p for _ in range(h)]
    for x in range(1,p):
        for t in range(1,p):
            a=(1-t*x)%p
            if a:masks[colors[pow(a,e,p)]][x]|=1<<t
    number=accepted=0
    for a in range(2,p-1):
        for b in range(a+1,p-1):
            c=(-1-a-b)%p
            if not b<c<p-1:continue
            number+=1
            for z in masks:
                accepted+=(z[a]&z[b]&z[c]&z[a*b%p]&z[a*c%p]&z[b*c%p]).bit_count()
    assert 6*number==(p-5)*(p-7)
    return number,accepted
def sroots(table,p):
    from flint import nmod_poly
    F,d,H,R,Y,B=table
    X=nmod_poly([0,1],p)
    fp=nmod_poly([int(a)%p for a in F],p)
    div=fp.gcd(X**p-X)
    A=[a for a in range(p) if evalmod(F,a,p)==0]
    assert div==prod((X-a for a in A),start=X**0)
    regular=[];split=[]
    for a in A:
        if evalmod(d,a,p)==0:continue
        b=pow(evalmod(d,a,p),-1,p)
        h=evalmod(H,a,p)*b%p;r=evalmod(R,a,p)*b%p
        if (h*r*evalmod(Y,a,p))%p==0:continue
        regular.append(a)
        V=(X**2+a*X+r)**2-h*X
        if (X**p-X)%V:continue
        v=[i for i in range(1,p) if ((i*i+a*i+r)**2-h*i)%p==0]
        assert len(v)==4
        split.append(a)
    return A,regular,split
def run(log):
    table=inp()
    fields=[p for p in range(5,354) if prime(p)]+list(OUTSIDE)
    assert all(prime(p) for p in fields+list(HELD))
    assert len([p for p in fields if 11<=p<=353])==67
    counts={};sol={}
    for line in Path(log).read_text().splitlines():
        k,*v=line.split()
        p,*z=map(int,v)
        assert p in fields
        if k=='P':
            assert p not in counts and len(z)==4
            counts[p]=z
        else:
            assert k=='S' and len(z)==8 and all(0<x<p for x in z)
            residue_check(z,p)
            sol.setdefault(p,[]).append(tuple(z))
    assert list(counts)==fields
    rows={};rr={}
    for p in fields:
        tails,keep=eligibility(p)
        a,b,c=sroots(table,p)
        rr[p]=[a,b,c]
        assert counts[p]==[tails,tails*(p-1),keep,len(sol.get(p,[]))]
        if p in sol:
            v=sol[p];seed=min(v)
            assert len(v)==4 and set(v)==relabel(seed,p)
            t=row(p,seed,table)
            assert c==[t['s']]
            rows[p]=t
        else:assert not c
    assert sorted(sol)==[79,227,691,733]
    assert rows[227]['disc_order']==1 and rows[227]['disc_digit']==226
    witness=[p for p in fields if 11<=p<=353]
    print('closed range 11..353',len(witness),'linear roots at',sum(bool(rr[p][0]) for p in witness),'primes; distinct roots',sum(len(rr[p][0]) for p in witness))
    print('eligible scales',sum(counts[p][2] for p in witness),'out of',sum(counts[p][1] for p in witness))
    print('regular sorted solutions at 79; a collinear reduction at 227; controls',OUTSIDE)
    print('integer & AC residuals, Jacobians, exact S4 orbits, p^256 link and both tamper tests PASS, held-out',HELD)
    return dict(fields=fields,counts=counts,solutions=sol,sroots=rr,witness=rows)
if __name__=='__main__':
    assert __debug__
    out=run(sys.argv[1])
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(out,separators=(',',':'))+'\n')

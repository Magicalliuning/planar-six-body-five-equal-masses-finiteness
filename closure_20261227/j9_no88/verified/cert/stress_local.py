"""Integral witnesses for the valuation argument of GOOD_REDUCTION.md.
w is an indeterminate subject to w^2+w+1=0. No finite-field linear solves are trusted.
"""
import json,sys,math
from pathlib import Path
from itertools import product,permutations
from functools import lru_cache
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx,fmpq_mat,fmpz
from common88 import symmat
from zero import cuberoots
PRIMES=(1000000009,1000000033,1000001161)
K=fmpz_mpoly_ctx.get(('w','x0','x1','x2','x3'))
w,*X=K.gens()
one=w**0;rel=w*w+w+1
keys=list(product(range(2),repeat=4))
def det(M):
    n=len(M)
    return sum((-1)**sum(a>b for i,a in enumerate(s) for b in s[i+1:])*
            math.prod(M[i][j] for i,j in enumerate(s)) for s in permutations(range(n)))
def pair(t):
    t=t%rel
    a,b=[int(t[i,0,0,0,0]) for i in (0,1)]
    assert a+b*w==t
    return [a,b]
def norm(t):
    a,b=pair(t)
    return a*a-a*b+b*b
def mm(t,p,o):
    R=nmod_mpoly_ctx.get(('x0','x1','x2','x3'),p)
    d={}
    for (e,*idx),a in t.terms():
        t0=tuple(idx)
        d[t0]=(d.get(t0,0)+int(a)*pow(o,e,p))%p
    return R.from_dict(d)
def encode(t):
    return sorted([list(map(int,k))+[int(v)] for k,v in t.terms()])
def primes(z):
    assert z
    ans=[];q=1
    for p,e in fmpz(abs(z)).factor():
        assert p.is_prime()
        ans.append(int(p));q*=int(p)**e
    assert q==abs(z)
    return ans
def grams():
    N={}
    for k in product(range(3),repeat=5):
        R=symmat([one]+[w**j for j in k])
        G=[[R[0][i]+R[0][j]-R[i][j] for i in (1,2,3)] for j in (1,2,3)]
        a=det(G)
        h=norm(a);assert h
        N[h]=N.get(h,0)+1
        for p in PRIMES:
            for o in cuberoots(p)[1:]:
                r=symmat([1]+[pow(o,j,p) for j in k])
                g=[[r[0][i]+r[0][j]-r[i][j] for i in (1,2,3)] for j in (1,2,3)]
                aa,bb=pair(a)
                assert det(g)%p==(aa+bb*o)%p!=0
    assert sum(N.values())==243
    print('243 Gram determinants, norms with multiplicities',N)
    return N
def lin(T):
    t=det(T)
    if norm(t):return [4,pair(t),norm(t)]
    for a in range(4):
        z=[(-1)**b*det([[T[i][j] for j in range(4) if j!=b] for i in range(4) if i!=a]) for b in range(4)]
        h=sum(c**3 for c in z)
        if not norm(h):continue
        assert all(not sum(t*u for t,u in zip(row,z))%rel for row in T)
        return [3,[pair(u) for u in z],norm(h)]
    raise ArithmeticError('no linear witness')
def rotate(s,r):
    a,b=s
    return [(a,b),(-b,a-b),(b-a,-a)][r%3]
def combine(u,v):
    return tuple((a+c,b+d) for (a,b),(c,d) in zip(u,v))
def find_h(E):
    # Proposal only. The final polynomial equality is verified by cross-multiplication.
    null=((0,0),)*16
    @lru_cache(None)
    def reduce(m):
        if max(m)<=1:return tuple((int(n==m),0) for n in keys)
        i=next(i for i,v in enumerate(m) if v>=2)
        a=null
        for j in range(4):
            if j==i:continue
            t=list(m);t[i]-=2;t[j]+=1
            a=combine(a,tuple(rotate(s,E[i][j]) for s in reduce(tuple(t))))
        return a
    def flat(u):return [x for z in u for x in z]
    cols=[]
    for m in keys:
        v=null
        for i in range(4):
            t=list(m);t[i]+=3
            v=combine(v,reduce(tuple(t)))
        cols.append(flat(v));cols.append(flat([rotate(z,1) for z in v]))
    cols.append(flat(reduce((1,1,1,1))))
    M=fmpq_mat(list(map(list,zip(*cols))))
    Z,r=M.rref()
    u=[0]*32
    den=1
    for i in range(r):
        j=next(j for j in range(32) if Z[i,j])
        assert Z[i,j]==1
        u[j]=Z[i,32];den=math.lcm(den,int(Z[i,32].q))
    q=[int(t*den) for t in u]
    mon=lambda a:math.prod(x**b for x,b in zip(X,a))
    H=sum((q[2*i]+w*q[2*i+1])*mon(a) for i,a in enumerate(keys))
    return den,H
def build(a,b):
    E=symmat([0,0,0,0,a,b])
    T=symmat([one,one,one,one,w**a,w**b])
    linear=lin(T)
    d,H=find_h(E)
    F=[X[i]**2-sum(t*x for t,x in zip(T[i],X)) for i in range(4)]
    U=sum(x**3 for x in X)
    P=d*math.prod(X)-H*U
    S=P
    G=[0*w for j in range(4)]
    # Reverse reduction order using homogeneous layers. Keep all cofactors.
    for degree in range(7,1,-1):
        r=[{} for _ in range(4)]
        for (z,*k),c in (S%rel).terms():
            if sum(k)!=degree or max(k)<2:continue
            i=max(i for i,x in enumerate(k) if x>=2)
            k[i]-=2
            r[i][(z,*k)]=int(c)
        for i,x in enumerate(r):
            u=K.from_dict(x)
            S=S-u*F[i]
            G[i]=G[i]+u
    L=S//rel
    assert P==sum(g*f for g,f in zip(G,F))+L*rel
    assert P!=sum(g*f for g,f in zip(G,F))+L*rel+F[0]
    for p in PRIMES:
        assert d%p and linear[-1]%p
        for o in cuberoots(p)[1:]:
            f=[mm(t,p,o) for t in F]
            g=[mm(t,p,o) for t in G]
            rhs=sum(t*u for t,u in zip(f,g))+mm(H,p,o)*mm(U,p,o)
            lhs=(d%p)*math.prod(mm(x,p,o) for x in X)
            assert lhs==rhs and lhs!=rhs+f[0]
            t=[[pow(o,E[i][j],p) if i!=j else 0 for j in range(4)] for i in range(4)]
            if linear[0]==4:assert det(t)%p
            else:
                v=[(m+n*o)%p for m,n in linear[1]]
                assert det(t)%p==0 and sum(x**3 for x in v)%p
                assert all(sum(u*x for u,x in zip(row,v))%p==0 for row in t)
                assert any(det([[t[i][j] for j in range(4) if j!=b0] for i in range(4) if i!=a0])%p for a0,b0 in product(range(4),repeat=2))
    print('phases',a,b,'rank',linear[0],'norm',linear[-1],'D',d,'terms',len(H),sum(map(len,G)))
    return dict(phase=[a,b],linear=linear,D=d,H=encode(H),G=[encode(g) for g in G],L=encode(L))
def cycle():
    x,y,e,u=X
    assert (x*x-y*y)+x*x*y*y*(x-y)==(x-y)*(x+y+x*x*y*y)
    assert (x+y)**2-(x-y)**2==4*x*y
    z=-x-x**4+x**6*e
    h=(1-x**3)*(1-z**3)-1-2*x**6
    assert h==x**8*(h//x**8) and (h+x**6)%x**8
    # Distinct leading ratios squared -1 must have sixth power -1.
    assert u**6+1==(u**4-u**2+1)*(u**2+1)
    for p in PRIMES:
        o=cuberoots(p)[1]
        h0=mm(h,p,o);x0=mm(x,p,o)
        assert h0==x0**8*mm(h//x**8,p,o) and (h0+x0**6)%x0**8
    print('four-cycle sixth-order coefficient 2, exact remainder, modified coefficient rejected')
def run():
    cycle()
    gram=grams()
    rows=[build(a,b) for a,b in product(range(3),repeat=2)]
    exclude={2,3,5}
    for q in gram:exclude.update(primes(q))
    for t in rows:
        exclude.update(primes(t['D']))
        exclude.update(primes(t['linear'][-1]))
    assert not exclude.intersection(PRIMES)
    print('sufficient prime exclusions',sorted(exclude))
    print('all nine exact ideal witnesses, both embeddings, held-out',PRIMES,'and altered coefficients PASS')
    return dict(omitted=sorted(exclude),grams=gram,witnesses=rows)
if __name__=='__main__':
    assert __debug__
    result=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(result,separators=(',',':'))+'\n')

"""Resultants over F_p via tensor-grid interpolation and fixed-degree Sylvester checks."""
from flint import nmod_poly,nmod_mpoly_ctx,nmod_mat,fmpz
from itertools import combinations
from time import perf_counter
import subprocess
def code(P,p,order):
    return [(tuple(int(idx[i]) if i is not None else 0 for i in order),int(c)%p) for idx,c in P.terms() if int(c)%p]
def grid(F,p,order):
    assert fmpz(p).is_prime() and p<2**31
    data=[code(f,p,order) for f in F]
    lines=[f"{p} {len(F)}"]
    for A in data:
        deg=tuple(map(max,zip(*(e for e,c in A))))
        assert deg[0]>0
        lines.append(' '.join(map(str,[len(A),*deg])))
        lines.extend(f"{i} {j} {k} {c}" for (i,j,k),c in A)
    rr=subprocess.run(["./grid"],input=('\n'.join(lines)+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout.splitlines()
    X,Y=map(int,rr[0].split())
    pairs=list(combinations(range(len(data)),2))
    assert len(rr)==1+(Y+1)*len(pairs)
    B=nmod_mpoly_ctx.get(('x','y'),p)
    out=[]
    for l,(i,j) in enumerate(pairs):
        d={}
        for h in range(Y+1):
            a=list(map(int,rr[1+l*(Y+1)+h].split()))
            assert len(a)==X+1
            if Y:
                d.update({(k,h):c for k,c in enumerate(a) if c})
        out.append(B.from_dict(d) if Y else nmod_poly(a,p))
    def spec(A,x,y):
        n=max(e[0] for e,c in A)
        v=[0]*(n+1)
        for (i,j,k),c in A:v[i]=(v[i]+c*pow(x,k,p)*pow(y,j,p))%p
        return v
    for x,y in [(p-1,p-3),(7,11),(0,0),(p-32541,559879)]:
        Ks=[spec(A,x,y) for A in data]
        for R,(i,j) in zip(out,pairs):
            f=Ks[i];g=Ks[j]
            a=len(f)-1;b=len(g)-1
            D=nmod_mat(a+b,a+b,p)
            for r in range(b):
                for k,v in enumerate(f[::-1]):D[r,r+k]=v
            for r in range(a):
                for k,v in enumerate(g[::-1]):D[b+r,r+k]=v
            chk=int(R(x,y) if Y else R(x))
            assert int(D.det())==chk, ('Sylvester check',i,j,x,y,chk,int(D.det()))
    return out
def monic_n(f):
    p=f.modulus()
    return f*pow(int(f.leading_coefficient()),-1,p)
def sqf(f):
    assert f and f.degree()<f.modulus()
    return monic_n(f//f.gcd(f.derivative()))
def strip_n(a,b):
    while True:
        g=a.gcd(b)
        if g.degree()<=0:return monic_n(a)
        a=a//g

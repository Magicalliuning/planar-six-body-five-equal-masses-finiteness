"""Exact polynomial checks for cut sums averaged over directions.
Only the support sizes 3,4,6 used for this diagram are instantiated.
"""
from fractions import Fraction as Q
from itertools import combinations
from flint import fmpz_mpoly_ctx,fmpz,nmod
from pathlib import Path
import json,sys
def identities(vals,change=0):
    g=vals[:5];edges=vals[5:20];x,c,h=vals[20:23]
    results=[]
    for n in (3,4,6):
        p=list(combinations(range(n),2));z=dict(zip(p,edges))
        D={(i,j):sum(g[i:j]) for i,j in p}
        W={(i,j):sum(u*u for u in g[i:j]) for i,j in p}
        for i,j in p:
            assert D[i,j]**2-W[i,j]==2*sum(a*b for a,b in combinations(g[i:j],2))
            assert (j-i)*W[i,j]-D[i,j]**2==sum((a-b)**2 for a,b in combinations(g[i:j],2))
        # z_ij denotes the coefficient b_ij(1-sign/r^3).
        row=[x*0 for j in range(n)]
        for i,j in p:
            a=z[i,j]*D[i,j];row[i]-=a;row[j]+=a
        q=sum(g[k]**2*sum(row[k+1:]) for k in range(n-1))
        assert q==sum(W[e]*D[e]*z[e] for e in p)
        results.append(q)
    # Integral of (1-u^2) from 0 to 1, in the first quadrant u=sin(theta).
    assert 3*(x+c)-(x+c)**3-(3*x-x**3)==3*c*(1-x*x)-3*x*c*c-c**3
    # Cleared 1-variable majorant.
    A=27*c*c*(c-x*x-c*(1-x**3))+4
    assert A==(3*c*x-2)**2*(3*c*x+1)+change,'majorant'
    # Compare the two endpoints when 27 c^3=4h(h+1).
    assert (27*c**3+4)*h-(27*c**3+4*h**3)==(h-1)*(27*c**3-4*h*(h+1))
    # Negative derivative numerator for ((m+2)/(m+1))^3 (m+3)/(m+5).
    assert 3*(x+3)*(x+5)-2*(x+1)*(x+2)==x**2+18*x+41
    # Sign of derivative of (m+3)/(m+1)^3.
    assert 3*(x+3)-(x+1)==2*x+8
    results.extend([A,(27*c**3+4*h**3)])
    return results
def run():
    c3={}
    for n in (3,4,6):
        h=n-1;N=n*h
        cube=Q(4*N,27)
        value=cube*(1+1/Q(N))**3
        assert value==Q(4*(N+1)**3,27*N**2)
        assert cube*(1+Q(h**3,N))**3/h**3==value
        c3[n]=value
    assert 1<c3[3]<Q(31,27)**3
    assert 27*c3[4]==Q(13**3,36)<Q(107,27)**3<4**3
    assert c3[6]==Q(31**3,6075)<Q(17,10)**3
    assert Q(3,5)<Q(17,20)**3 and Q(3,2)<Q(23,20)**3
    assert 17*Q(17,20)+Q(23,20)<16
    C=fmpz_mpoly_ctx.get(tuple('v%d'%j for j in range(23)))
    F=identities(C.gens())
    try:identities(C.gens(),1)
    except AssertionError as exc:assert str(exc)=='majorant'
    else:raise ArithmeticError('altered majorant accepted')
    print('cuts n=3,4,6 exact; (3C4)^3=2197/36 < 64, C6 < 17/10; +1 rejected')
    check={}
    for p in [1000000007,1000000009]:
        assert fmpz(p).is_prime()
        check[p]=[]
        for t in (0,1,7,123):
            u=[(j+1)**3+(t-3*j)**2 for j in range(23)]
            r=identities(u)
            assert r==[int(f(*u)) for f in F]
            v=list(map(int,identities([nmod(a,p) for a in u])))
            assert v==[a%p for a in r]
            check[p].append(v)
        print('held out',p,'PASS')
    return dict(cubes={n:str(v) for n,v in c3.items()},exact_mod=check)
if __name__=='__main__':
    assert __debug__
    result=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(result,separators=(',',':'))+'\n')

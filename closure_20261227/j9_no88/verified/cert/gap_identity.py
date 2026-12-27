"""Cleared identities of the no-grid projection proof, not using the interval engines."""
import json,sys,math
from pathlib import Path
from itertools import combinations
def verify(v,corrupt=False):
    x,c,u=v[:3];g=v[3:6];ev=v[6:]
    # Multiply the scalar bound by 27 c^2.
    P=27*c**3+4-27*c*c*x*x-27*c**3*(1-x**3)
    assert P==(3*c*x-2)**2*(3*c*x+1)+int(corrupt),'scalar bound'
    out=[P]
    for n in (3,4):
        pair=list(combinations(range(n),2))
        vals=dict(zip(pair,ev))
        rows=sum(g[k]**2*sum(vals[i,j] for i,j in pair if i<=k<j) for k in range(n-1))
        regroup=sum(sum(t*t for t in g[i:j])*h for (i,j),h in vals.items())
        assert rows==regroup
        out.append(rows)
        for i,j in pair:
            H=g[i:j];L=sum(t*t for t in H);T=sum(H)
            assert T*T-L==2*sum(a*b for a,b in combinations(H,2))
            assert len(H)*L-T*T==sum((a-b)**2 for a,b in combinations(H,2))
        for idx in range(4):
            b={(i,j):(u if idx in (i,j) else 1-u) for i,j in combinations(range(4),2)}
            assert sum(b.values())==3
            assert 31*sum(b.values())+(45-31)*b[0,3]==93+14*b[0,3]
        # Weighted differences of residual rows vs cut sums.
        f=[x*0 for _ in range(n)]
        for i,j in pair:
            f[i]=f[i]-vals[i,j];f[j]=f[j]+vals[i,j]
        for k in range(n-1):
            assert sum(f[k+1:])==sum(vals[i,j] for i,j in pair if i<=k<j)
    return out
def run():
    from flint import fmpz_mpoly_ctx,nmod
    from fractions import Fraction as Q
    E=fmpz_mpoly_ctx.get(tuple('xcughkABCDEF'))
    F=verify(E.gens())
    assert [q+4/(27*q*q) for q in [Q(1),Q(1,2),Q(1,3)]]==[Q(31,27),Q(59,54),Q(5,3)]
    assert Q(59,54)<Q(31,27) and 3*Q(31,27)+Q(5,3)-Q(31,27)==Q(107,27)<Q(46,10)
    try:verify(E.gens(),True)
    except AssertionError as exc:assert str(exc)=='scalar bound'
    else:raise AssertionError('altered numerator accepted')
    print('exact polynomial cut regrouping, quadratic bounds, 107/27 < 23/5, altered +1 rejected')
    out={}
    for p in (1000000007,1000000009):
        S=[]
        for t in (0,13,333):
            a=[(t+19*j)**3-7 for j in range(12)]
            val=verify(a)
            assert val==[int(f(*a)) for f in F]
            assert [z%p for z in val]==list(map(int,verify([nmod(q,p) for q in a])))
            S.append([z%p for z in val])
        out[p]=S
        print('held out',p,'PASS')
    return out
if __name__=='__main__':
    d=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(d)+'\n')

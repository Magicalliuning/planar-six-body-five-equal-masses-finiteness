"""Real ASY impossibility: integer polynomial identities and independent finite reductions."""
from flint import fmpz_mpoly_ctx,nmod,fmpz
from itertools import combinations
from pathlib import Path
import json,sys,math
def identities(A,B,C,L,U,V,T,alter=0):
    # a,b > 0 and c,d are the magnitudes in the opposite pair.
    a,b,c=A,B,C
    d=a+b-c
    X=[a,b,-c,-d]
    assert sum(X)==0
    assert 2*sum(X[i]*X[j] for i,j in combinations(range(4),2))==-sum(x*x for x in X)
    # Row difference after clearing the signed node separation.
    f,g,h,j,k=U,V,T,L,C
    row0=b*f+X[2]*g+X[3]*h
    row1=a*f+X[2]*j+X[3]*k
    assert row0-row1==(b-a)*f+X[2]*(g-j)+X[3]*(h-k)
    # 1-z^2 < 1-z^3 for z in (0,1), z^3=(1+by)/(1+ay).
    z=L
    assert (1-z**3)-(1-z**2)==z**2*(1-z)
    assert (1+a*U)-(1+b*U)==(a-b)*U
    # Strict convexity of t^2/(1+a t), in cleared four-point form.
    r=[a,b,c,d]
    den=[1+a*t for t in r]
    lhs=sum((1 if i<2 else -1)*t**2*math.prod(den[j] for j in range(4) if j!=i) for i,t in enumerate(r))
    rhs=(2+a*(a+b))*(a-c)*(c-b)
    assert lhs==rhs+alter,'convex comparison'
    assert c*d-a*b==(a-c)*(c-b)
    gap=(1+a*a)*(1+a*b)-a*a*(1+a*b)-b*b*(1+a*a)
    assert gap==b*(a-b)+(1-a*b)*(1+a*b)
    # q R = q + q(R-1); for R=x^2 and d=1/x:
    # x^3 (1-d^3)(R-1) = (x-1)^2 (x+1) (x^2+x+1).
    x=T
    assert (x**3-1)*(x**2-1)==(x-1)**2*(x+1)*(x*x+x+1)
    return [lhs,gap,row0-row1,(x**3-1)*(x**2-1)]
def main():
    M=fmpz_mpoly_ctx.get(tuple('abcLUvt'))
    identities(*M.gens())
    try:identities(*M.gens(),alter=1)
    except AssertionError as exc:assert str(exc)=='convex comparison'
    else:raise AssertionError('failed to detect altered identity')
    print('integer polynomial identities PASS; altered convexity numerator +1 rejected')
    out={}
    for p in (1000000007,1000000009):
        assert fmpz(p).is_prime()
        rows=[]
        for k in [2,13,37]:
            x=[k+3,k,k+1,k**3-19,2*k+5,-3*k**5,k**2+11]
            a=[v%p for v in identities(*x)]
            b=[int(v) for v in identities(*(nmod(v,p) for v in x))]
            assert a==b
            rows.append(a)
        out[p]=rows
        print('held out',p,'exact to modular residual comparison PASS')
    return out
if __name__=='__main__':
    obj=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(obj)+'\n')

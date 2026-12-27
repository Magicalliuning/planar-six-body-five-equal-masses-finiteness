from flint import *
from projection import grid, sqf, strip_n,monic_n
from pathlib import Path
import json,sys
from time import perf_counter
def star_eqs(a0=1,mu0=1):
    ctx=fmpz_mpoly_ctx.get(('w','x','y','t','m'))
    w,b,c,L,m=ctx.gens()
    a=a0
    mu=m if mu0 is None else mu0
    poly=w**3-a*w**2+b*w-c
    r=b-a*w+w**2
    S=3-L*(a**3-3*a*b+3*c)
    P=1-L*((a-w)**3-3*(a-w)*r)+L**2*r**3
    A=2-L*((a-w)**3-3*(a-w)*r)
    B=(a-w)**2-2*r-L*(a-w)*r**2
    N=(w**2*A*B-(1-L*w**3)**2*r**2)%poly
    P=P%poly
    # over lex w first
    E=(((N**3)%poly)*((S+mu*P)**2%poly) - L**2*S**2*c**6*(P**3%poly))%poly
    ans=[]
    for j in range(3):
        f=ctx.from_dict({(0,)+idx[1:]:z for idx,z in E.terms() if idx[0]==j})
        ans.append(f)
    return ans
def bsystem():
    F=star_eqs(1,1)
    w,b,c,L,m=F[0].context().gens()
    s3=1-3*b+3*c
    b3=b**3-3*b*c+3*c**2
    S=3-L*s3
    E=3-2*L*s3+L**2*b3
    Q=1-L*s3+L**2*b3-L**3*c**3
    f=lambda z:z**3-S*z**2+E*z-Q
    disc=S**2*E**2-4*E**3-4*S**3*Q-27*Q**2+18*S*E*Q
    G=c*L*S*Q
    big=disc*f(S)*f(-S)
    return F,G,big

def project(p):
    F,G,big=bsystem()
    t0=perf_counter()
    R=grid(F,p,(3,2,1))
    print('first step',perf_counter()-t0,[r.degrees() for r in R])
    b,c=R[0].context().gens()
    s=1-3*b+3*c;B=b**3-3*b*c+3*c**2
    G1=(b*b-2*c)*s-3*c*c
    G2=-2*s**3+9*s*B-27*c**3
    g=c**30*G1**6*G2**4
    assert all(not r%g for r in R)
    A=[r//g for r in R]
    print('residual',[(a.degrees(),len(a)) for a in A])
    assert A[0].gcd(A[1]).gcd(A[2]).is_constant()
    t0=perf_counter()
    C=grid(A,p,(1,None,0))
    Q=C[0].gcd(C[1]).gcd(C[2])
    print('second step',perf_counter()-t0,[z.degree() for z in C], Q.degree())
    P=sqf(Q)
    print('sqf',P.degree(),[(z.degree(),e) for z,e in Q.factor_squarefree()[1]],flush=True)
    out=dict(p=p,Q=list(map(int,Q)),P=list(map(int,P)),A=[[(int(i),int(j),int(c)) for (i,j),c in a.terms()] for a in A])
    Path(f'data/bs{p}.json').write_text(json.dumps(out,default=int,separators=(',',':'))+'\n')
    return A,P
if __name__=='__main__':
    for p in sys.argv[1:]:project(int(p))

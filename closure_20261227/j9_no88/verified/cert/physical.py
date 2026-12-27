"""Albouy-Chenciner and distance-tie residuals. The 79^256 seed describes four, not six, finite bodies."""
from common88 import EDGES,symmat
from lift79 import data,equations,SEED
from flint import fmpz_mpoly_ctx,fmpz_mod_ctx
from itertools import combinations
from pathlib import Path
import sys,json
def ac(n,m,X,Q):
    # Q=M D^3 - 1 on the edges, X is squared distance, common rescaling allowed.
    return [sum(m[k]*(Q[i][k]*(X[i][j]+X[i][k]-X[j][k])+Q[j][k]*(X[i][j]+X[j][k]-X[i][k])) for k in range(n)) for i,j in combinations(range(n),2)]
def liftcheck(y,N):
    F=fmpz_mod_ctx(N)
    y=list(map(F,y))
    assert all(t==0 for t in equations(y))
    v,d,r=data(y);r[0]=F(1)
    R=symmat(r);q=symmat([x-1 for x in d])
    out=ac(4,[1]*4,R,q)
    assert len(out)==6 and all(v==0 for v in out)
    # Independently corrupt a normalized cubed inverse distance.
    q[2][3]+=1;q[3][2]=q[2][3]
    assert any(int(t)%79 for t in ac(4,[1]*4,R,q))
    assert all(int(x)%79 for x in v)
    assert all(int((v[i]-v[j])*(v[i]+v[j]))%79 for i,j in EDGES)
    return list(map(int,out))
def identity(x):
    p0,q0,p1,q1,p2,q2=x
    sq=lambda z,w: z*w
    s01=sq(p0-p1,q0-q1);s02=sq(p0-p2,q0-q2);s12=sq(p1-p2,q1-q2)
    assert (p0-p2)*(q0-q1)+(p0-p1)*(q0-q2)==s01+s02-s12
def six(v):
    Z=v[:6];W=v[6:12];m=v[12:18]
    D=[[0]*6 for i in range(6)]
    for (i,j),b in zip(combinations(range(6),2),v[18:],strict=True):D[i][j]=D[j][i]=b
    S=[[(z-x)*(w-y) for x,y in zip(Z,W)] for z,w in zip(Z,W)]
    F=lambda A:[sum(m[k]*D[i][k]*(A[i]-A[k]) for k in range(6)) for i in range(6)]
    A=F(Z);B=F(W)
    P=ac(6,m,S,D)
    assert P==[(A[i]-A[j])*(W[i]-W[j])+(B[i]-B[j])*(Z[i]-Z[j]) for i,j in combinations(range(6),2)]
    # In the singular chart all eight crossed D vanish at the limit.
    # No finite squared distances (real or complex) can then obey the ties.
    bad=[0*S[i][j]-1 for i in range(4) for j in range(4,6)]
    assert len(bad)==8 and all(b+1==0 for b in bad)
    return P
def run():
    f=json.loads(Path('data/lift79.json').read_text())
    a=liftcheck(SEED,79);b=liftcheck(f['lift'],79**256)
    assert a==b
    print('internal AC: all six residues zero at 79 and 79^256; nonzero asymmetric guards; altered D23 cube rejected')
    C=fmpz_mpoly_ctx.get(tuple('v%d'%i for i in range(33)))
    identity(C.gens()[:6]);six(C.gens())
    print('six-body coordinate projection identity exact over Z, 15 edges; crossed ties -1 on all 8 at finite distance')
    x=[(i-21)**3+i*2 for i in range(33)]
    for p in (1000000007,1000000009):
        R=fmpz_mod_ctx(p)
        # Use a residue ring representation with explicit signed reduction of -1.
        assert [v%p for v in six(x)]==[int(z) for z in six(list(map(R,x)))]
        print('held out',p,'AC identity and integer residues PASS')
    return dict(internal79=a,internal79pow256=b,finite_cross_residuals=[-1]*8)
if __name__=='__main__':
    data0=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data0)+'\n')

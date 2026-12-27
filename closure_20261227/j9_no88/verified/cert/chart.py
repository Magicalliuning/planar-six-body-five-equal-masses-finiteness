"""No.88 diagram, mass orbits, centre transfer and torque before specialization.
The input is just entry '88' of the locally supplied diagrams_117.json.
"""
from itertools import combinations,permutations,product
from pathlib import Path
from fractions import Fraction as Q
import json,sys
def check_graph(g):
    K=range(4);P=range(4,6)
    assert set(g)=={'W','Z'}
    for name,block in [('W',K),('Z',P)]:
        M=g[name]
        assert len(M)==6 and all(len(row)==6 for row in M)
        for i,j in product(range(6),repeat=2):
            assert M[i][j]==int(i in block and j in block),'graph entry'
    def picture(pi,flip):
        return tuple(g[s][pi[i]][pi[j]] for s in ('WZ' if not flip else 'ZW') for i in range(6) for j in range(6))
    base=picture(tuple(range(6)),0)
    orbit={};stab=[]
    for pi in permutations(range(6)):
        for c in (0,1):
            label=picture(pi,c)
            orbit[label]=orbit.get(label,0)+1
            if base==label:stab.append(pi)
    assert len(orbit)==30 and set(orbit.values())=={48}
    assert len(stab)==48
    assert {tuple(sorted({pi[i] for pi in stab})) for i in range(6)}=={tuple(K),tuple(P)}
    # Order bounds after the third-vertex argument of FIRST_LIMIT.md
    def ords(z,w):
        delta=Q(-z-w,2)
        return [delta,z+3*delta,w+3*delta]
    assert ords(2,-2)==[0,2,-2] and ords(-2,2)==[0,-2,2]
    assert ords(-2,-2)==[2,4,4] and 3*2-2==4
    return [len(orbit),len(stab),4,2]
def equations(v,corrupt=0):
    m=v[:6];x=v[6:12];y=v[12:18]
    s,A,B,dx,dy=v[18:23]
    K=range(4);P=range(4,6)
    pairs=list(combinations(K,2))+[(4,5)]
    q=dict(zip(pairs,v[23:30],strict=True))
    cross=dict(zip(product(K,P),v[30:],strict=True))
    X=[(s*s*t if j<4 else t) for j,t in enumerate(x)]
    Y=[(t if j<4 else s*s*t) for j,t in enumerate(y)]
    J=[0]*6;G=[0]*6
    for (i,a),c in cross.items():
        u=X[i]-X[a]+A;w=Y[i]-Y[a]+B
        gx=c**3*u;jy=c**3*w
        assert gx*w==jy*u
        G[i]+=m[a]*gx;J[i]+=m[a]*jy
        G[a]-=m[i]*gx;J[a]-=m[i]*jy
    def total(V,ind):return sum(m[i]*V[i] for i in ind)
    def row(U,L):
        V=U.copy()
        for (i,j),d in q.items():
            h=d*(U[i]-U[j])
            V[i]-=m[j]*h;V[j]+=m[i]*h
        return [v0-s**3*f for v0,f in zip(V,L)]
    R=row(X,G);S=row(Y,J)
    g,j=total(G,K),total(J,K)
    for U,L,H in [(X,G,R),(Y,J,S)]:
        assert total(L,K)+total(L,P)==0
        for grp in [K,P]:assert total(H,grp)==total(U,grp)-s**3*total(L,grp)
    # dy and dx denote arbitrary group-centre variables before enforcing the mass sums.
    M=sum(m[:4]);N=sum(m[4:])
    for h,a,d in [(g,dx,A),(j,dy,B)]:
        r1=M*a-s**3*h;r2=N*(a-d)+s**3*h
        assert N*r1-M*r2==M*N*d-(M+N)*s**3*h
    T=sum(m[i]*(Y[i]*G[i]-X[i]*J[i]) for i in K)
    T2=sum(m[a]*(X[a]*J[a]-Y[a]*G[a]) for a in P)
    assert T-T2==A*j-B*g,'two moments'
    assert M*N*(T-T2)==(M*N*A-(M+N)*s**3*g)*j-(M*N*B-(M+N)*s**3*j)*g
    assert sum(m[i]*(Y[i]*R[i]-X[i]*S[i]) for i in K)==-(1+corrupt)*s**3*T,'internal torque'
    assert sum(m[a]*(Y[a]*R[a]-X[a]*S[a]) for a in P)==s**3*T2
    # Project out the mass mean. The clearing identity does not require already-centred test data.
    Y0=total(Y,K);X0=total(X,K)
    assert sum(m[i]*(Y[i]*(M*G[i]-g)-X[i]*(M*J[i]-j)) for i in K)==M*T-Y0*g+X0*j
    return [g,j,T,T2,M*N*(T-T2)]
def thresholds():
    for theta,goal,cosine in [(Q(1,2),Q(49,10),Q(86,100)),(Q(27,50),Q(23,5),Q(83,100))]:
        assert Q(3,4)**3 < 1-theta < 1+theta < Q(5,4)**3
        assert 27<goal**3*theta**2 and 3+Q(6,4)<goal
        assert cosine**2<1-theta**2
    assert Q(107,27)<Q(23,5)<Q(49,10)
    assert (Q(5)-Q(100,33))**3>Q(11,2)
def verify():
    from flint import fmpz_mpoly_ctx,nmod,fmpz
    g=json.loads(Path('cert/diagram88.json').read_text())
    orbit=check_graph(g)
    g['W'][0][3]=0
    try:check_graph(g)
    except AssertionError as exc:assert str(exc)=='graph entry'
    else:raise AssertionError('removed stroke accepted')
    print('mass orbits',orbit,'removed stroke rejected')
    thresholds()
    C=fmpz_mpoly_ctx.get(tuple('v%d'%j for j in range(38)))
    F=equations(C.gens())
    try:equations(C.gens(),1)
    except AssertionError as exc:assert str(exc)=='internal torque'
    else:raise AssertionError('doubled torque accepted')
    print('centroids, torque from each group, leading constants, altered torque rejected')
    rows={}
    for p in [1000000007,1000000009]:
        assert fmpz(p).is_prime()
        rows[p]=[]
        for i in (4,13,23):
            v=[(i-4*j)**3+5*j*j+1 for j in range(38)]
            direct=equations(v)
            mod=list(map(int,equations([nmod(x,p) for x in v])))
            assert direct==[int(f(*v)) for f in F] and [x%p for x in direct]==mod
            rows[p].append(mod)
        print('held out',p,'exact coefficient and six-row torque identities PASS')
    return dict(diagram=orbit,residues=rows)
if __name__=='__main__':
    assert __debug__
    out=verify()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')

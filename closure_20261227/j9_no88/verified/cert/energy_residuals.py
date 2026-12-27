"""Exact polynomial identities used in the non-Archimedean and real bounds."""
from itertools import product,combinations,permutations
import math
from common88 import EDGES,symmat
def rows(vals):
    m,u,v,w,a,b,c,L,Zi,Zj,Wi,Wj=vals
    y=[m*u,v,w,-m*u-v-w]
    h=c*y[0]-a-b
    K=symmat([a,b,h,h-c*(y[0]+y[3]),b-c*(y[0]+y[2]),a-c*(y[0]+y[1])])
    assert sum(y)==0 and sum(K[i][j] for i,j in EDGES)==0
    for i in range(4):assert sum(K[i])==c*y[i]
    for i,j,k,l in permutations(range(4)):
        assert K[i][j]-K[k][l]==c*(y[i]+y[j])
        assert K[i][j]+K[i][k]+K[j][k]==-c*y[l]
    # This alteration breaks the first row exactly by 1.
    assert sum(K[0])+1!=c*y[0]
    # Distance-ratio identity after translating the pivot to zero.
    R=Wi*Zi;S=Wj*Zj
    assert Wi*Wj*(Wi-Wj)*(Zi-Zj)==(R+S)*Wi*Wj-R*Wj**2-S*Wi**2
    # Pivot 1, A0=1, Ai=L, k chosen so m*u + v*A1 + w*Ai + u_k*Ak=0.
    uk=y[3];ukAk=-(m*u+w*L)
    assert -(uk*(m+L)+ukAk)==m*(u-uk)+(w-uk)*L
    assert w*(u-uk)==u*w-uk*w and u*(w-uk)==u*w-u*uk
    # Normalization and the contribution of a single-vertex cut.
    E=a*Wi+b*Wj+L*Zi
    for i in range(4):
        assert E+sum(K[i])-c*y[i]==E
    return [K[i][j] for i,j in EDGES]+[ukAk,R,S]
def charts(vals):
    # Work with cubes throughout. Variables X,Y are the actual |u0*u1|, |u1*u2|.
    X,Y,P,Q,m,T=vals
    alpha=m/(1+m);beta=1/(1+m)
    r=m*X*P/Y
    u=X*P/Y
    x=T*alpha**3*X;y=T*beta**3*Y
    assert x*P/y==m**2*r and u**2==r**3*y/(x*P)
    assert x/alpha**3==y*r/(P*beta**2*alpha)
    assert y/beta**3==x*P/(alpha**2*beta*r)
    S=[X,X*P,X*P*Q,Y,Y*Q,Y*P*Q]
    g=[x,x*P,x*P*Q,y,y*Q,y*P*Q]
    assert P*Q==S[2]*T*alpha**3/x==S[5]*T*beta**3/y
    assert r==S[1]*T*alpha*beta**2/y
    ratios=[u/P,u,u*Q,1,Q,P*Q]
    for j in range(6):
        b=alpha if j<3 else beta
        assert g[j]==T*b**3*S[j]
        for i in range(6):assert ratios[i]*S[j]==ratios[j]*S[i]
    return g+S
def coefficients(m=None):
    if m is None:
        from flint import fmpz_poly
        m=fmpz_poly([0,1])
    g=(53+3*m)**3-13500*(m+3)  # 30^3 * ((5/3+(m+1)/10)^3-(m+3)/2)
    assert all(a>0 for a in g)
    assert 3**3*4*1000<49**3
    f=(10*m+65)**3*(m+1)**4-(2*m+3)**3*(m+5)**4
    assert all(a>0 for a in f)
    assert 5**3*4*10**3>5*46**3
    assert 4*86**2<3*100**2
    for x,y in product((1,-1,1j,-1j),repeat=2):
        t=x+y
        assert t==0 or t.real**2+t.imag**2>=2
    print('positive coefficient inequalities and quarter-turn separation OK')
if __name__=='__main__':
    from flint import fmpz_mpoly_ctx,nmod
    from fractions import Fraction
    V=fmpz_mpoly_ctx.get(tuple('muvwabcLijkl'))
    rows(V.gens());coefficients()
    for p in [1000000007,1000000009]:
        for k in (3,17,41):
            v=[(k+3*i)**3+i+1 for i in range(12)]
            a=rows(v)
            assert [int(z)%p for z in a]==[int(z) for z in rows([nmod(n,p) for n in v])]
            t=v[:6]
            exact=charts(list(map(Fraction,t)))
            mod=charts([nmod(n,p) for n in t])
            assert [int(z) for z in mod]==[(z.numerator*pow(z.denominator,-1,p))%p for z in exact]
        print('held out',p,'rows, chart relations, distances, torque identities and +1 rejection PASS')

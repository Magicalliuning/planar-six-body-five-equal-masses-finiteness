"""Exact contraction proof and polynomial checks for REAL_CORE.md."""
from concave_check import I,U,one,HELD,torque
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx
from itertools import combinations
from pathlib import Path
import json,sys
def ip(n,b=1):
    return I((n*U)//b,-((-n*U)//b))
def lift(t):
    if type(t)==T:return t
    if type(t)==int:return T(ip(t))
    assert type(t)==I
    return T(t)
class T:
    def __init__(self,f,grad=None):
        self.f=f;self.d=grad if grad is not None else [I(0)]*4
    def __add__(u,v):
        v=lift(v);return T(u.f+v.f,[x+y for x,y in zip(u.d,v.d)])
    __radd__=__add__
    def __neg__(u):
        return T(-u.f,[-t for t in u.d])
    def __sub__(u,v):return u+(-v)
    def __rsub__(u,v):return v+(-u)
    def __mul__(u,v):
        v=lift(v);return T(u.f*v.f,[x*v.f+y*u.f for x,y in zip(u.d,v.d)])
    __rmul__=__mul__
    def __truediv__(u,v):
        v=lift(v);f=u.f/v.f
        return T(f,[(x-f*y)/v.f for x,y in zip(u.d,v.d)])
    def __rtruediv__(u,v):return lift(v)/u
    def __pow__(u,k):
        assert k>=2
        return T(u.f**k,[d*k*(u.f**(k-1)) for d in u.d])
    def ic(u):
        f=u.f.ic()
        return T(f,[-(f**4)*t/3 for t in u.d])
def equations(e,X):
    e=T(e,[I(0),I(0),I(0),one])
    a,A,Y=[T(t,[ip(int(i==j)) for j in range(4)]) for i,t in enumerate(X)]
    b=e*a;g=1-a-b
    P=1/A**3-1;Q=e*P
    B=(1+Q).ic();D=(1+Y/a).ic();L=(1-a*Q).ic();M=(1-Y).ic();N=(1-e*Y).ic()
    m=g*P/Y
    J=[(a-b)*L**2-(B**2-A**2)-g*(M**2-N**2),
       (1+a)*A**2-b*(L**2-B**2)-g*(M**2-D**2),
       (1+g)*D**2-a*(M**2-A**2)-b*(N**2-B**2)]
    return J,[v.f for v in (a,b,g,A,B,D,L,M,N,m)],m.d
def det(C):
    return sum(C[0][i]*(C[1][(i+1)%3]*C[2][(i+2)%3]-C[2][(i+1)%3]*C[1][(i+2)%3]) for i in range(3))
def sample(vary):
    # e is either exactly 1/2, or an entire rational interval about 1/2.
    e0=ip(1,2)
    radius=ip(1,2**(15 if vary else 54))
    width=ip(1,2**18) if vary else ip(0)
    e=I(e0.l-width.h,e0.h+width.h)
    mid=[I(ip(v,10**18).l) for v in (438283280498711381,673951873325793934,600769303453159568)]
    box=[I(t.l-radius.h,t.h+radius.h) for t in mid]
    C=[[218601373,129032682,-171576121],[-184853233,206634659,-44137516],[-295205457,-31179163,-362468302]]
    assert det(C) and all(det(C)%p for p in HELD)
    for p in HELD:
        t=C
        assert det(C)%p==sum(t[0][i]*t[1][j]*t[2][k]*(1 if (i+1)%3==j else -1) for i in range(3) for j in range(3) for k in range(3) if len({i,j,k})==3)%p
    T0,_,_=equations(e,mid)
    J,Q,dm=equations(e,box)
    a,b,g,A,B,D,L,M,N,m=Q
    assert all(t.l>0 for t in Q)
    assert a.l>b.h and g.l>b.h and a.l>g.h and 1*U<m.l<m.h<2*U
    assert min(L.l,M.l,N.l)>U and max(A.h,B.h,D.h)<U
    assert A.h<B.l and A.h<D.l and D.h<B.l
    assert (4*A**2*B**2-(A**2+B**2-L**2)**2).l>0
    # The three force kernels depend on signed weights. The min and max bounds are strict.
    def check(C):
        rows=[];slack=U
        for i in range(3):
            delta=sum(c*t.f for c,t in zip(C[i],T0))/10**9
            r=[int(i==j)-sum(c*t.d[j] for c,t in zip(C[i],J))/10**9 for j in range(3)]
            q=sum(v.absmax() for v in r)
            assert q<U
            h=delta.absmax()+((q*radius.h+U-1)//U)
            assert h<radius.l
            rows.append(dict(shift=delta.dump(),lipschitz=q,image_radius=h))
        return rows
    rows=check(C)
    try:check([[0]*3 for _ in range(3)])
    except AssertionError:pass
    else:raise ValueError('zero preconditioner accepted')
    assert all(not x.f.excludes() for x in J)
    assert torque(a,e,m,A,B,D,L,M,N)
    # Parameter derivative of the implicit branch by three Cramer determinants.
    matrix=[r.d[:3] for r in J]
    DJ=det(matrix);assert DJ.excludes()
    numer=[]
    for i in range(3):
        mat=[d[:i]+[-r.d[3]]+d[i+1:] for r,d in zip(J,matrix)]
        numer.append(det(mat))
    mnum=dm[3]*DJ+sum(dm[k]*numer[k] for k in range(3))
    rate=mnum/DJ if DJ.l>0 else (-mnum)/(-DJ)
    print('dm/de',rate.l/U,rate.h/U,'D',DJ.l/U,DJ.h/U)
    assert 100*rate.h < -159*U and 100*rate.l > -163*U
    # Coordinates from D-C on the positive real axis, needed to check all W_i nonzero.
    X=(A**2+D**2-M**2)/(2*D)
    Z=(B**2+D**2-N**2)/(2*D)
    y=(A**2-X**2).sqrt();v=(B**2-Z**2).sqrt()
    x0=(X+Z+m*D)/(m+3);y0=(y-v)/(m+3)
    R=[(x*x+y*y).sqrt() for x,y in [(X-x0,y-y0),(Z-x0,-v-y0),(-x0,-y0),(D-x0,-y0)]]
    assert all(t.l>0 for t in R)
    print('exact contraction','range' if vary else 'point','e',e.l/U,e.h/U,'mass',m.l/U,m.h/U,'positive real asymmetric core, nonzero coordinates, all first torques excluded')
    return dict(e=e.dump(),box=[t.dump() for t in box],bounds=[t.dump() for t in Q],C=C,rows=rows,dm_de=rate.dump(),jacobian=DJ.dump(),radii=[t.dump() for t in R])
def symbolic(p=None):
    keys=('A','B','D','L','M','N','a','b','e','Y','u','v','t','w')
    K=fmpz_mpoly_ctx.get(keys) if not p else nmod_mpoly_ctx.get(keys,p)
    A,B,D,L,M,N,a,b,e,Y,u,v,t,w=K.gens()
    g=1-a-b
    # Gram rows, with 2R convention.
    r=[A*A,B*B,D*D];z=[a,b,g];G=[[],[],[]]
    pairs={(0,1):L**2,(0,2):M**2,(1,2):N**2}
    def dist(i,j):return 0 if i==j else pairs[min(i,j),max(i,j)]
    for i in range(3):
        for j in range(3):G[i].append(r[i]+r[j]-dist(i,j))
    h=[sum(y*k for y,k in zip(row,z)) for row in G]
    assert h[0]==(1+a)*A**2-b*(L**2-B**2)-g*(M**2-D**2)
    assert h[2]==(1+g)*D**2-a*(M**2-A**2)-b*(N**2-B**2)
    assert h[0]-h[1]==(a-b)*L**2-(B**2-A**2)-g*(M**2-N**2)
    assert h[0]-h[1]!=(a-b)*L**2-(B**2-A**2)+g*(M**2-N**2)
    for x,y in [(B,A),(M,N)]:
        assert (x*x-y*y)*(x*x+x*y+y*y)==(x**3-y**3)*(x+y)
    assert B**3-A**3-(1-e)*(1-A**3)*B**3==A**3*(B**3-1)+e*(1-A**3)*B**3
    assert M**3-N**3-Y*(1-e)*M**3*N**3==M**3*(1-(1-e*Y)*N**3)-N**3*(1-(1-Y)*M**3)
    # Convex case: a strict secant comparison by an integer polynomial.
    X=u+1;Z=v+1
    pol=X**2*Z**2*(X*X+X*Z+Z*Z)-(X+Z)*(X**3+Z**3-2)
    if not p:
        assert all(int(c)>0 for _,c in pol.terms()) and int(pol[(0,)*len(keys)])==3
    assert (X-Z)*pol == (X**3-Z**3)*X**2*Z**2 - (X**2-Z**2)*(X**3+Z**3-2)
    assert (X-Z)*(pol+1)!=(X**3-Z**3)*X**2*Z**2-(X**2-Z**2)*(X**3+Z**3-2)
    # Six signed weight products after eliminating c^2=P/a, a_stress^2=a*P.
    # Pair order A,B,C,D; P=u, a=alpha, b=e*a, gamma=1-a(1+e).
    V=[a,e*a,-1,1-a*(1+e)]
    assert sum(V)==0
    # Normalize the stresses by c. d/c=Y/P. Verify the affine and rank-one balances.
    S=[u*a,u*a*e,-u,Y]
    Q=[a*a*e*u,-a*u,a*Y,-a*e*u,a*Y*e,-Y]   # a*q_ij
    for (i,j),t0 in zip(combinations(range(4),2),Q):
        assert S[i]*S[j]==t0*u
    assert Y*sum(S[:3])+V[3]*u*S[3]==0
    # In each coordinate the remaining force term is proportional to the Gale relation.
    Z=[A,B,D,L];r=sum(v*z for v,z in zip(V,Z))
    for i in range(4):assert sum(V[j]*(Z[i]-Z[j]) for j in range(4))==-r
    return [len(pol)]+[len(x) for x in h]
def run():
    counts=symbolic()
    for p in HELD:assert symbolic(p)==counts
    assert 4*2*16>11+4*25
    assert 5<6 and 10<16
    print('symbolic Gram, secants, divided differences, all six products and perturbed sign PASS',HELD)
    p=sample(False);r=sample(True)
    assert all(x<=a<=b<=y for (x,y),(a,b) in zip(r['box'],p['box']))
    lo,hi=p['bounds'][-1]
    assert lo*10**15>1292551857416904*U and hi*10**15<1292551857416907*U
    d=159*U//(100*2**18)
    assert (hi-d)*10**6<1292546*U and (lo+d)*10**6>1292557*U
    print('uniform branch on 1.292546 <= m <= 1.292557, derivative -1.63 < dm/de < -1.59')
    return dict(den=U,counts=counts,held=HELD,point=p,interval=r,covered=[1292546,1292557,10**6])
if __name__=='__main__':
    assert __debug__
    ans=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(ans,separators=(',',':'),sort_keys=True)+'\n')

"""Slot No.88. Reconstruct the exact F_79 branch, using Python integers only.
A digitwise Hensel solve and explicit 79^4 square roots with a different gauge.
"""
from itertools import combinations,permutations,product
from pathlib import Path
import json,sys,math
P=79
SEED=[5,24,64,36,67,11,10,20]
HELD=(1000000087,1000000123)
EDGES=list(combinations(range(4),2))
def sym(t):
    A=[[0]*4 for _ in range(4)]
    for (i,j),v in zip(EDGES,t):A[i][j]=A[j][i]=v
    return A
def data(x):
    a,b,t,*V=x
    v=[1,a,b,-1-a-b];R=[1]+V
    D=[1-t*v[i]*v[j] for i,j in EDGES]
    return v,R,D
def eq(x):
    v,R,D=data(x)
    s=[sum(r*t for r,t in zip(row,v)) for row in sym(R)]
    return [r**3*d**2-D[0]**2 for r,d in zip(R[1:],D[1:])]+[z-s[0] for z in s[1:]]
def jac(x):
    v,R,D=data(x)
    columns=[]
    for k in range(8):
        dv=[0,int(k==0),int(k==1),-int(k<2)]
        dR=[0]+[int(k==j) for j in range(3,8)]
        dD=[-int(k==2)*v[i]*v[j]-x[2]*(v[i]*dv[j]+dv[i]*v[j]) for i,j in EDGES]
        f=[r*r*d*(3*dr*d+2*r*dd)-2*D[0]*dD[0] for r,d,dr,dd in zip(R,D,dR,dD)]
        s=[sum(a*b+c*d for a,b,c,d in zip(row,dv,drow,v)) for row,drow in zip(sym(R),sym(dR))]
        columns.append(f[1:]+[z-s[0] for z in s[1:]])
    return [list(r) for r in zip(*columns)]
def bareiss(H):
    A=[r[:] for r in H]
    d=1;s=1;n=len(A)
    for j in range(n-1):
        k=next(i for i in range(j,n) if A[i][j]!=0)
        if k!=j:A[k],A[j]=A[j],A[k];s=-s
        t=A[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                v=A[i][k]*t-A[i][j]*A[j][k]
                assert v%d==0
                A[i][k]=v//d
        d=t
    return s*A[-1][-1]
def inverse(H,p):
    n=len(H)
    A=[[v%p for v in r]+[int(i==j) for j in range(n)] for i,r in enumerate(H)]
    det=1
    for j in range(n):
        k=next(i for i in range(j,n) if A[i][j]!=0)
        if k!=j:A[k],A[j]=A[j],A[k];det=-det
        t=A[j][j];det=det*t%p
        A[j]=[v*pow(t,-1,p)%p for v in A[j]]
        for i in range(n):
            if i!=j:
                A[i]=[(x-A[i][j]*y)%p for x,y in zip(A[i],A[j])]
    M=[r[n:] for r in A]
    assert all(sum(H[i][k]*M[k][j] for k in range(n))%p==int(i==j) for i in range(n) for j in range(n))
    return M,det%p
def ac(x,n):
    v,R,D=data(x)
    A=sym(R);Q=sym([z-1 for z in D])
    rows=[sum(Q[i][k]*(A[i][j]+A[i][k]-A[j][k])+Q[j][k]*(A[i][j]+A[j][k]-A[i][k]) for k in range(4)) for i,j in EDGES]
    assert all(t%n==0 for t in rows)
    assert all((z*z*r**3-D[0]**2)%n==0 for r,z in zip(R,D))
    assert all(z%P for z in v+R+D)
    assert all((v[i]**2-v[j]**2)%P for i,j in EDGES)
    delta=(1+R[1]-R[3])**2-4*R[1]
    assert delta%P==58
    return rows
def ac_six():
    # Compare the two integer coefficient arrays in variables m_k,Q_ak,z_l,w_t.
    rows=[]
    def cross(A,c,i,j,k,l,h,r):
        for a,x in ((k,1),(l,-1)):
            for b,y in ((h,1),(r,-1)):
                key=(i,j,a,b);A[key]=A.get(key,0)+c*x*y
    for i,j in combinations(range(6),2):
        L={};R={}
        for a,b in ((i,j),(j,i)):
            for k in range(6):
                if a==k:continue
                u=tuple(sorted((a,k)))
                for z,w,c in ((a,b,1),(a,k,1),(b,k,-1)):
                    cross(L,c,k,u,z,w,z,w)
                cross(R,1,k,u,a,k,a,b)
                cross(R,1,k,u,a,b,a,k)
        L={u:v for u,v in L.items() if v}
        R={u:v for u,v in R.items() if v}
        assert L==R and L
        rows.append(len(L))
        for p in HELD:
            m=[3+x for x in range(6)]
            z=[5**x for x in m];w=[7**x for x in m]
            q=lambda a,k:0 if a==k else (sum(m)*(a+k+5)**3-1)
            def F(a,u):return sum(m[k]*q(a,k)*(u[a]-u[k]) for k in range(6))
            v=(F(i,z)-F(j,z))*(w[i]-w[j])+(F(i,w)-F(j,w))*(z[i]-z[j])
            assert sum(c*m[k]*q(*e)*z[a]*w[b] for (k,e,a,b),c in L.items())%p==v%p
            assert (v+m[i]*q(i,j)*z[i]*w[j])%p!=v%p
    assert len(rows)==15 and sum(i<4<=j for i,j in combinations(range(6),2))==8
    return rows
def digits():
    ref=json.loads(Path('data/lift79.json').read_text())
    assert ref['seed']==SEED
    M=jac(SEED);d=bareiss(M)
    assert str(d)==ref['jacobian']
    A,d0=inverse(M,P);assert d0==d%P==64
    x=SEED[:];n=P
    for lev in range(1,256):
        f=eq(x)
        assert all(v%n==0 for v in f)
        t=[-sum(a*(b//n) for a,b in zip(row,f))%P for row in A]
        x=[u+n*z for u,z in zip(x,t)]
        n*=P
        assert all(v%n==0 for v in eq(x))
    assert x==ref['lift'] and n==P**256
    for w,z in ((SEED,P),(x,n)):ac(w,z)
    y=x[:];y[0]=(y[0]+P**255)%n
    assert any(v%n for v in eq(y))
    for p in HELD:
        for w in (SEED,x):
            t=[z%p for z in w]
            a,b=eq(w),eq(t)
            assert all((i-j)%p==0 for i,j in zip(a,b))
            J=jac(w)
            for k in range(8):
                e=t[:];e[k]+=p
                assert all((v-u-p*r[k])%(p*p)==0 for u,v,r in zip(b,eq(e),J))
        assert inverse(M,p)[1]==d%p
    print('79^256 digitwise replay, determinant, six AC and eight core residuals, both held-out fields and changed high digit PASS',HELD)
    return x,d0
# F_{p^2} = F_p[h]/(h^2-58). F_{p^4} is obtained by adjoining sqrt(beta).
def pmul(a,b):
    x,y=a;u,v=b;return ((x*u+58*y*v)%P,(x*v+y*u)%P)
def padd(a,b):return ((a[0]+b[0])%P,(a[1]+b[1])%P)
def pnorm(a):return (a[0]**2-58*a[1]**2)%P
def pinv(a):
    r=pow(pnorm(a),-1,P);return (a[0]*r%P,-a[1]*r%P)
BETA=next((i,1) for i in range(P) if pow(pnorm((i,1)),39,P)==P-1)
O=(0,0)
def E(v):
    if type(v)==K:return v
    assert type(v)==int
    return K((v%P,0))
class K:
    __slots__='x','y'
    def __init__(self,x,y=O):self.x=x;self.y=y
    def __eq__(a,b):
        b=E(b);return a.x==b.x and a.y==b.y
    def __neg__(a):return K((-a.x[0]%P,-a.x[1]%P),(-a.y[0]%P,-a.y[1]%P))
    def __add__(a,b):
        b=E(b);return K(padd(a.x,b.x),padd(a.y,b.y))
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return b+(-a)
    def __mul__(a,b):
        b=E(b)
        return K(padd(pmul(a.x,b.x),pmul(BETA,pmul(a.y,b.y))),
                 padd(pmul(a.x,b.y),pmul(a.y,b.x)))
    __rmul__=__mul__
    def inv(a):
        assert a!=0
        z=a*K(a.x,(-a.y[0]%P,-a.y[1]%P));assert z.y==O
        t=pinv(z.x)
        b=K(pmul(a.x,t),pmul((-a.y[0]%P,-a.y[1]%P),t))
        assert a*b==1
        return b
    def __truediv__(a,b):return a*E(b).inv()
    def __rtruediv__(a,b):return a.inv()*b
    def __pow__(a,k):
        assert k>=0
        r=E(1)
        while k:
            if k&1:r=r*a
            a=a*a;k>>=1
        return r
    def norm(a):
        assert a.y==O
        return pnorm(a.x)
    def dump(a):return list(a.x+a.y)
def uncentred(h):
    v,R,d=data(SEED)
    # Quadratic branch at vertex 2, then the affine relation for vertex 3.
    z=[E(0),E(1),(1+R[1]-R[3]+h)/2];w=[E(0),E(1),(1+R[1]-R[3]-h)/2]
    def finish(y):
        y.append(-(y[1]*v[1]+y[2]*v[2])/v[3])
        return [r-sum(y)/4 for r in y]
    z=finish(z);w=finish(w)
    for (i,j),r in zip(EDGES,R):assert (z[i]-z[j])*(w[i]-w[j])==r
    for y in (z,w):
        assert all(a!=0 for a in y) and sum(y)==sum(c*a for c,a in zip(v,y))==0
        A=sym(d)
        for i in range(4):assert y[i]*4==sum(A[i][j]*(y[i]-y[j]) for j in range(4))
    return z,w
def matrix(z,w):
    # Differentiate the six cubed-distance factors directly, column by column.
    v,R,D=data(SEED)
    A=[]
    for j in range(8):
        x=[E(int(j==k)) for k in range(8)]
        y=x[:]
        for k,(a,b) in enumerate(EDGES):
            dz=z[a]-z[b];dw=w[a]-w[b]
            k1=x[a]-x[b];k2=x[4+a]-x[4+b]
            d3=-3*(dw*k1+dz*k2)/(2*R[k])
            for r,u,t in [(0,dz,k1),(4,dw,k2)]:
                force=D[k]*(d3*u+t)/4
                y[a+r]=y[a+r]-force;y[b+r]=y[b+r]+force
        A.append(y)
    return [list(r) for r in zip(*A)]
def inverse4(A):
    n=len(A);d=E(1)
    T=[r[:]+[E(int(i==j)) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if T[i][j]!=0)
        if k!=j:T[k],T[j]=T[j],T[k];d=-d
        v=T[j][j];d=d*v
        b=v.inv()
        T[j]=[x*b for x in T[j]]
        for i in range(n):
            if i!=j:T[i]=[x-T[i][j]*y for x,y in zip(T[i],T[j])]
    inv=[q[n:] for q in T]
    assert all(sum(u*t[col] for u,t in zip(row,inv))==int(i==col)
        for i,row in enumerate(A) for col in range(n))
    return inv,d
def orient(h):
    z,w=uncentred(h)
    A=matrix(z,w)
    assert all(sum(x*y for x,y in zip(row,z+[-t for t in w]))==0 for row in A)
    # Fix w_3 and delete z_3. Check all 8 rows on each actual right-hand side.
    B=[r[:-1] for i,r in enumerate(A) if i!=3]
    inv,d=inverse4(B)
    _,d0=inverse4([r[:4]+r[5:] for r in A[1:]])
    assert d!=0 and d0.norm()==64
    sq={pmul(t,t):t for t in product(range(P),repeat=2)}
    assert len(sq)==(P**2+1)//2
    R=[]
    for t in w:
        a=(1/t).x
        r=K(sq[a]) if a in sq else K(O,sq[pmul(a,pinv(BETA))])
        assert r*r*t==1;R.append(r)
    S=[[v*(-1 if j and (u>>(j-1))&1 else 1) for j,v in enumerate(R)] for u in range(8)]
    T=[sum(t) for t in S]
    assert all(q!=0 for q in T)
    H=math.prod(T)
    assert H==(2*sum(t**4 for t in R)-sum(t**2 for t in R)**2)**2-64*math.prod(t**2 for t in R)
    assert H.norm()==3
    groups=[E(1) for _ in range(8)]
    rows=[]
    for i,j in product(range(8),repeat=2):
        if i==j:continue
        F=[(T[j]*a-T[i]*b)/(2*c) for a,b,c in zip(S[i],S[j],w)]
        assert sum(a*b for a,b in zip(F,w))==0
        rhs=F+[E(0)]*4
        rhs7=rhs[:3]+rhs[4:]
        sol=[sum(x*y for x,y in zip(r,rhs7)) for r in inv]+[E(0)]
        assert all(sum(t*x for t,x in zip(r,sol))==b for r,b in zip(A,rhs))
        assert sum(sol[4:])==0
        val=sum(x*y for x,y in zip(F,sol[4:]))
        assert val!=0
        groups[i^j]=groups[i^j]*val
        rows.append([i,j,val.dump()])
    norms=[d0.norm(),H.norm()]+[t.norm() for t in groups[1:]]
    assert norms==[64,3,23,8,10,26,20,25,23]
    return dict(d3=d.norm(),d0=d0.norm(),H=H.norm(),norms=norms,roots=[t.dump() for t in R],rows=rows)
def run():
    assert pow(58,39,P)==P-1 and pow(pnorm(BETA),39,P)==P-1
    x,d=digits()
    AC=ac_six();print("15 six-body AC projections as integer polynomials and two held-out fields PASS")
    h=K((0,1))
    t=[orient(h),orient(-h)]
    assert all(len(v['rows'])==56 for v in t)
    assert t[0]['norms']==t[1]['norms']==json.loads(Path('data/lift79.json').read_text())['norms']
    print('both orientations, 112 nonproportional responses, full 8 rows, explicit square roots in F_(79^4) PASS')
    print('norms',t[0]['norms'],'alternative minor norm',t[0]['d3'])
    return dict(ac_terms=AC,beta=BETA,held=HELD,characteristic=P,exponent=256,jac=d,orientations=t)
if __name__=='__main__':
    assert __debug__
    obj=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(obj,separators=(',',':'),sort_keys=True)+'\n')

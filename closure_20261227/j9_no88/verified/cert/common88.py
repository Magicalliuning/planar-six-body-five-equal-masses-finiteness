"""No.88 exact linearization and sign elimination. Caller supplies a field or a product algebra."""
from itertools import combinations

EDGES=list(combinations(range(4),2))
def symmat(values):
    M=[[0]*4 for i in range(4)]
    for (i,j),v in zip(EDGES,values,strict=True):
        M[i][j]=M[j][i]=v
    return M

def center(v,m):
    c=sum(x*y for x,y in zip(v,m))/sum(m)
    return [x-c for x in v]

def rootnorm(u):
    e1=sum(u)
    e2=sum(u[i]*u[j] for i,j in EDGES)
    return (e1**2-4*e2)**2-64*u[0]*u[1]*u[2]*u[3]

def coords(m,ratios,quad):
    # Coordinates uncentered at body 0. First oriented base (1,1).
    r=ratios
    assert r[0]==1
    S=1+r[1]-r[3]
    d=S*S-4*r[1]
    h=quad(d)
    one=h*0+1
    z2=(S+h)/2
    w2=(S-h)/2
    # (z2-z3)(w2-w3)=r[5]. z2*w3+w2*z3=r[1]+r[2]-r[5]
    K=1+r[2]-r[4]
    z3=(z2*K-(r[1]+r[2]-r[5]))/h
    w3=K-z3
    z=center([one-1,one,z2,z3],m)
    w=center([one-1,one,w2,w3],m)
    for (i,j),b in zip(EDGES,r):
        assert (z[i]-z[j])*(w[i]-w[j])==b
    return z,w

def jac(m,z,w,cubes,lam):
    # P_ij=cubes_ij/lam. e.g. stress-normalized cubes with lam=sum(m).
    one=w[0]*0+1
    M=[[one*(i==j) for j in range(8)] for i in range(8)]
    P=symmat([one*x/lam for x in cubes])
    for v in (z,w):
        assert sum(a*b for a,b in zip(v,m))==0
        for i in range(4):
            assert sum(m[j]*P[i][j]*(v[i]-v[j]) for j in range(4))==v[i]
    for i,j in EDGES:
        r=(z[i]-z[j])/(w[i]-w[j])
        for a,b in ((i,j),(j,i)):
            p=P[a][b]*m[b]/2
            for s,t,c in [(0,0,p),(4,4,p),(0,4,3*p*r),(4,0,3*p/r)]:
                M[s+a][t+a]+=c
                M[s+a][t+b]-=c
    kernel=z+[-x for x in w]
    left=[x*y for x,y in zip(m,w)]+[-x*y for x,y in zip(m,z)]
    for i in range(8):
        assert sum(M[i][j]*kernel[j] for j in range(8))==0
        assert sum(left[j]*M[j][i] for j in range(8))==0
    return M

def solve(M,B):
    n=len(M)
    R=[a+b for a,b in zip(M,B,strict=True)]
    det=1
    for j in range(n):
        k=next((i for i in range(j,n) if R[i][j]!=0),None)
        assert k is not None, "rank drop"
        if k!=j:R[j],R[k]=R[k],R[j];det=-det
        t=R[j][j]
        det*=t
        iv=1/t
        R[j]=[x*iv for x in R[j]]
        for i in range(n):
            if i!=j and R[i][j]!=0:
                t=R[i][j]
                R[i]=[a-t*b for a,b in zip(R[i],R[j])]
    X=[a[n:] for a in R]
    for i in range(n):
        for k in range(len(B[i])):
            assert sum(M[i][j]*X[j][k] for j in range(n))==B[i][k]
    return X,det

def response(m,z,w,cubes,lam):
    # Compatible basis F_e, e=1..3, gauge delta w_0=0. No projection of F needed.
    M=jac(m,z,w,cubes,lam)
    K=[row[:4]+row[5:] for row in M[1:]]
    basis=[[-m[j]*w[j]/(m[0]*w[0]) for j in range(1,4)]]
    one=w[0]*0+1
    basis.extend([[one*(i==j) for j in range(1,4)] for i in range(1,8)])
    X,d=solve(K,basis[1:])
    X.insert(4,[one-1]*3)
    for e in range(3):
        assert sum(M[0][j]*X[j][e] for j in range(8))==basis[0][e]
        assert sum(m[i]*X[4+i][e] for i in range(4))==0
    return [[one-1]+r for r in X[4:]],d

def torqueB(w,L,unit):
    """7 nontrivial partitions, each norm over 8 simultaneous sign flips.
    No square roots are selected. unit(a) must certify a is a unit."""
    u=[1/x for x in w]
    H=rootnorm(u)
    unit(H)
    weights=[1]
    for x in u:weights.extend([y*x for y in weights])
    def mul(a,b):
        out={}
        for i,x in a.items():
            for j,y in b.items():
                k=i^j
                out[k]=out.get(k,0)+x*y*weights[i&j]
        return {k:x for k,x in out.items() if x!=0}
    values=[]
    for subset in range(2,16,2):
        f=[]
        for i in range(4):
            side=subset>>i&1
            f.append({(1<<i)|(1<<j):(-1 if side else 1)*u[i] for j in range(4) if (subset>>j&1)!=side})
        compat={}
        for i in range(4):
            for k,x in f[i].items():compat[k]=compat.get(k,0)+w[i]*x
        assert all(x==0 for x in compat.values())
        Q={}
        for i in range(4):
            for j in range(i,4):
                t=L[i][i] if j==i else L[i][j]+L[j][i]
                if t!=0:
                    for k,x in mul(f[i],f[j]).items():Q[k]=Q.get(k,0)+t*x
        for bit in [2,4,8]:
            Q=mul(Q,{k:(-x if k&bit else x) for k,x in Q.items()})
        assert set(Q)<= {0}
        val=Q.get(0,0)
        unit(val)
        values.append(val)
    return H,values

def quad_factory(d,one):
    class Q:
        __slots__=('a','b')
        height=1+getattr(one,'height',0)
        def __init__(self,a,b=0):
            self.a=a if isinstance(a,type(one)) else one*a
            self.b=b if isinstance(b,type(one)) else one*b
        def __add__(s,o):
            if getattr(o,'height',0)>s.height:return NotImplemented
            return Q(s.a+o.a,s.b+o.b) if isinstance(o,Q) else Q(s.a+o,s.b)
        __radd__=__add__
        def __neg__(s):return Q(-s.a,-s.b)
        def __sub__(s,o):return s+(-o)
        def __rsub__(s,o):return -s+o
        def __mul__(s,o):
            if getattr(o,'height',0)>s.height:return NotImplemented
            return Q(s.a*o.a+d*s.b*o.b,s.a*o.b+s.b*o.a) if isinstance(o,Q) else Q(s.a*o,s.b*o)
        __rmul__=__mul__
        def __pow__(s,n):
            if n<0:return s.inv()**(-n)
            if n==0:return Q(1)
            if n==1:return s
            p=s**(n//2)
            return p*p if not n%2 else p*p*s
        def norm(s):return s.a*s.a-d*s.b*s.b
        def inv(s):
            n=s.norm()
            return Q(s.a/n,-s.b/n)
        def __truediv__(s,o):
            if getattr(o,'height',0)>s.height:return NotImplemented
            return s*o.inv() if isinstance(o,Q) else Q(s.a/o,s.b/o)
        def __rtruediv__(s,o):return s.inv()*o
        def __eq__(s,o):
            if getattr(o,'height',0)>s.height:return NotImplemented
            return (s.a==o.a and s.b==o.b) if isinstance(o,Q) else (s.a==o and s.b==0)
        def __repr__(s):return f'({s.a},{s.b})'
    return Q(0,1)

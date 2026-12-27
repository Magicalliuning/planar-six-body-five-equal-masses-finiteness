"""Outward binary integer arithmetic for the positive FIRST-order ASY mass candidates.
Definitions and exact combinatorial coverage in FIRST_MASS.md. No approximate zero tests.
"""
from real_inv import read,cover,hom
from common88 import EDGES,symmat
from flint import fmpz_mpoly_ctx,nmod
from pathlib import Path
from itertools import product
import sys,json,math
N=1<<232
def ceil(a,b):return -((-a)//b)
def irt(n,k):
    if k==2:r=math.isqrt(n)
    else:
        assert k==3 and n>0
        r=1<<((n.bit_length()+2)//3)
        while True:
            y=(2*r+n//(r*r))//3
            if y>=r:break
            r=y
    assert r**k<=n<(r+1)**k
    return r
class E:
    __slots__=('l','h')
    def __init__(s,a=0,b=None):
        if b is None:
            if isinstance(a,E):s.l=a.l;s.h=a.h
            else:
                assert isinstance(a,int)
                s.l=s.h=a*N
        else:
            assert isinstance(a,int) and isinstance(b,int) and a<=b
            s.l=a;s.h=b
    def __neg__(s):return E(-s.h,-s.l)
    def __add__(s,b):
        if isinstance(b,C):return NotImplemented
        b=E(b);return E(s.l+b.l,s.h+b.h)
    __radd__=__add__
    def __sub__(s,b):return s+(-b)
    def __rsub__(s,b):return (-s)+b
    def __mul__(s,b):
        if isinstance(b,C):return NotImplemented
        b=E(b);a=(s.l*b.l,s.l*b.h,s.h*b.l,s.h*b.h)
        return E(min(a)//N,ceil(max(a),N))
    __rmul__=__mul__
    def __pow__(s,n):
        assert n>=0
        if n==0:return E(1)
        if n==2 and s.l<=0<=s.h:return E(0,ceil(max(-s.l,s.h)**2,N))
        return s*(s**(n-1))
    def inv(s):
        assert s.h*s.l>0
        return E((N*N)//s.h,ceil(N*N,s.l))
    def __truediv__(s,b):
        if isinstance(b,C):return NotImplemented
        b=E(b)
        assert b.l*b.h>0
        pairs=[(i*N,j) for i in (s.l,s.h) for j in (b.l,b.h)]
        return E(min(i//j for i,j in pairs),max(ceil(i,j) for i,j in pairs))
    def __rtruediv__(s,b):return E(b)/s
    def root(s,k=2):
        assert s.l>0
        w=N**(k-1)
        return E(irt(s.l*w,k),irt(s.h*w,k)+1)
    def sign(s):
        assert s.h*s.l>0
        return 1 if s.l>0 else -1
    def zero(s):return s.l<=0<=s.h
    def box(s):return [s.l,s.h]
    def __repr__(s):return f'[{s.l/N:.14g},{s.h/N:.14g}]'
class C:
    __slots__=('r','i')
    def __init__(s,x=0,y=0):
        if isinstance(x,C):s.r=x.r;s.i=x.i;return
        s.r=E(x);s.i=E(y)
    def __neg__(s):return C(-s.r,-s.i)
    def __add__(s,t):
        t=C(t);return C(s.r+t.r,s.i+t.i)
    __radd__=__add__
    def __sub__(s,t):return s+(-t)
    def __rsub__(s,t):return (-s)+t
    def __mul__(s,t):
        t=C(t);return C(s.r*t.r-s.i*t.i,s.i*t.r+s.r*t.i)
    __rmul__=__mul__
    def __pow__(s,k):
        assert k>=0
        if k==0:return C(1)
        return s*(s**(k-1))
    def bar(s):return C(s.r,-s.i)
    def norm(s):return s.r**2+s.i**2
    def inv(s):
        r=s.norm()
        assert r.l>0
        return s.bar()*r.inv()
    def __truediv__(s,t):return s*C(t).inv()
    def __rtruediv__(s,t):return s.inv()*t
    def zero(s):return s.r.zero() and s.i.zero()
    def __repr__(s):return str(s.r)+'+i'+str(s.i)
def ev(f,s):
    a=E(0)
    for x in reversed(f):a=a*s+x
    return a
def initial():
    obj=read()
    f,c=obj['F']
    A=json.loads(Path('data/inv_aux.json').read_text())
    o=json.loads(Path('data/inv_real.json').read_text())
    coarse,nodes=cover(f)
    assert nodes==o['nodes'] and len(o['roots'])==len(coarse)==3
    mid=None
    for j,((a,b,t),row) in enumerate(zip(coarse,o['roots'])):
        lo,hi,d=row['box']
        assert t>0 and d>0 and lo<hi and (hi-lo)<<200<d
        assert a*d<=lo*t<hi*t<=b*d and hom(f,lo,d)*hom(f,hi,d)<0
        for p in (1000000007,1000000087):
            for x in [lo,hi]:assert hom(f,x,d)%p==hom(f,x,d,p)
        s=E(lo*N//d,ceil(hi*N,d))
        assert ev(f,s).zero()
        Fp=ev([i*w for i,w in enumerate(f)][1:],s)
        h,r=[ev(obj[k][0],s)*c/(Fp*obj[k][1]) for k in 'HR']
        Y,*B=[ev(A[k][0],s)/(Fp*A[k][1]) for k in ['Y','B0','B1','B2']]
        disc=16*r*(s*s-4*r)**2+4*s*(36*r-s*s)*h-27*h*h
        assert disc.sign()==(-1,1,-1)[j]
        if j==1:
            assert h.sign()==-1 and s.sign()==-1 and r.sign()==1
            mid=s,h,r,Y,B
    return mid
def form(vals):
    s,h,r,Y,b=vals
    def G(z):return (z-s)*(z**2-4*r)-h
    a=E(-27)/10;d=E(-26)/10
    assert G(a).sign()==-1 and G(d).sign()==1
    for j in range(104):
        u=(a+d)/2
        if G(u).sign()<0:a=u
        else:d=u
    z0=E(a.l,d.h)
    assert G(z0).zero() and z0.h<s.l
    x=(s-z0).root()/2
    g=(z0*z0-4*r).root()
    P=(-z0-g)/2;Q=(-z0+g)/2
    y=(P-x*x).root();z=(Q-x*x).root()
    w=[C(x,y),C(x,-y),C(-x,z),C(-x,-z)]
    for t in w:assert (t**4-s*t**2-(-h).root()*t+r).zero()
    q=[-w[i]*w[j] for i,j in EDGES]
    def B(t):return b[0]+b[1]*t+b[2]*t*t
    def S(t):return (t*B(t)+1)/(2*r)
    u=2*(x*x+y*z);v=2*(x*x-y*z)
    assert G(u).zero() and G(v).zero() and z0.h<v.l and v.h<u.l
    assert (q[0]+q[-1]-z0).zero() and (q[1]+q[4]-u).zero() and (q[2]+q[3]-v).zero()
    R01=(B(z0)+1/(P-Q))/(-2*P)
    R23=(B(z0)-1/(P-Q))/(-2*Q)
    scale=-4/R01
    D=R23/R01
    e=scale*(S(u)-S(v))/8
    det=e*e-D
    assert det.l>0 and D.l>0
    print('real form x,y,z',x,y,z,'D,e,e^2-D',D,e,det)
    result=dict(z0=z0.box(),x=x.box(),y=y.box(),z=z.box(),D=D.box(),e=e.box(),discriminant=det.box())
    return x,y,z,w,q,D,e,det,scale,B,Y,result
def check_geometry(Z,W,w,q,c,B,Y):
    for V in [Z,W]:
        assert sum(V).zero() and sum(a*b for a,b in zip(V,w)).zero()
        for t in V:assert t.norm().l>0
    for k,(i,j) in enumerate(EDGES):
        a=q[k];b=q[5-k]
        R=(Z[i]-Z[j])*(W[i]-W[j])/c
        assert (2*a*R-B(a+b)-1/(b-a)).zero()
        assert (Y*R**3*(1-a)**2-1).zero()
    D=symmat([1-a for a in q])
    for V in [Z,W]:
        for i in range(4):
            assert (4*V[i]-sum(D[i][j]*(V[i]-V[j]) for j in range(4))).zero()
def torque(Z,W,q,F):
    T=[[C(int(i==j)) for j in range(8)] for i in range(8)]
    for (i,j),a in zip(EDGES,q):
        z=(Z[i]-Z[j])/(W[i]-W[j])
        p=(1-a)/8
        for k,l in [(i,j),(j,i)]:
            for u,v,c in [(0,0,p),(4,4,p),(0,4,3*p*z),(4,0,3*p/z)]:
                T[k+u][k+v]+=c;T[k+u][l+v]-=c
    rhs=F+[C(0)]*4
    rows=[t[:4]+t[5:]+[h] for t,h in zip(T[1:],rhs[1:])]
    for i in range(7):
        j=max(range(i,7),key=lambda j:rows[j][i].norm().l)
        rows[i],rows[j]=rows[j],rows[i]
        v=rows[i][i].inv()
        rows[i]=[t*v for t in rows[i]]
        for k in range(i+1,7):
            z=rows[k][i]
            rows[k]=[a-z*b for a,b in zip(rows[k],rows[i])]
    r=[C(0)]*7
    for i in reversed(range(7)):
        r[i]=rows[i][7]-sum(rows[i][j]*r[j] for j in range(i+1,7))
    r.insert(4,C(0))
    for a,b in zip(T,rhs):assert (sum(x*y for x,y in zip(a,r))-b).zero()
    assert sum(r[4:]).zero()
    return -sum(x*y for x,y in zip(F,r[4:]))/2
def check_mass(k,m,f):
    assert m.l>0 and k.l>0 and (m**3-k).zero(),'mass bracket'
    assert (m.h-m.l)<<64<N
    assert f.l*25000>N,'nonzero torque'
def run():
    x,y,z,w,q,D,e,d,c,B,Y,info=form(initial())
    sides=[]
    for j in (-1,1):
        l=e+j*d.root();A=(y+z*l)/(2*x)
        V=[C(A,1),C(A,-1),C(-A,l),C(-A,-l)]
        sides.append(V)
    Z,W=sides
    check_geometry(Z,W,w,q,c,B,Y)
    vals=[]
    for side,(Z,W) in enumerate((sides,sides[::-1])):
        def invsqrt(v):
            t=v.norm().root()
            a=((t+v.r)/(2*t*t)).root()
            b=((t-v.r)/(2*t*t)).root()
            s=C(a,-v.i.sign()*b)
            assert (s*s*v-1).zero()
            return s
        a,b=invsqrt(W[0]),invsqrt(W[2])
        for h,k in product((-1,1),repeat=2):
            s=[a,a.bar(),h*b,h*b.bar()]
            t=[a,-a.bar(),k*b,-k*b.bar()]
            P=sum(s);Q=sum(t)
            assert P.i.zero() and Q.r.zero()
            val=(P.r/Q.i)**2
            F=[(Q*u-P*v)/w0 for u,v,w0 in zip(s,t,W)]
            assert sum(u*v for u,v in zip(W,F)).zero()
            tau=torque(Z,W,q,F)
            nt=tau.norm()
            for rev in (0,1):
                u=val if not rev else 1/val
                m=u.root(3)
                check_mass(u,m,nt)
                vals.append([m,side,h,k,rev,u,nt])
    vals.sort(key=lambda z:z[0].l)
    assert len(vals)==16
    assert all(a[0].h<b[0].l for a,b in zip(vals,vals[1:]))
    assert vals[7][0].h<N<vals[8][0].l
    for v,w0 in zip(vals,reversed(vals)):assert (v[0]*w0[0]-1).zero()
    m,*_,u,nt=vals[0]
    for m0,f,key in [(m+1,nt,'mass bracket'),(m,E(0),'nonzero torque')]:
        try:check_mass(u,m0,f)
        except AssertionError as bad:assert str(bad)==key
        else:raise AssertionError('tamper accepted')
    out=[]
    print('16 disjoint mass intervals of width below 2^-64; scaled |tau|^2 > 1/25000; shifted mass and zero torque rejected')
    for m,side,h,k,rev,u,nt in vals:
        print('mu',m,'o,h,k,rev',side,h,k,rev,'|tau|^2',nt)
        out.append(dict(mass=m.box(),orientation=side,signs=[h,k],inverse=rev,ratio=u.box(),norm=nt.box()))
    return dict(den=N,chart=info,values=out)
if __name__=='__main__':
    assert __debug__
    table=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(table,separators=(',',':'))+'\n')

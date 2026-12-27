"""An independent energy checker. Integer intervals at fixed absolute resolution 2^-160.
The tree is a list of hints for subdivision only. No reported leaf classification is assumed.
Uses a different arithmetic model from dyad.hpp; all root bounds checked by integer powers.
"""
from math import isqrt
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
import sys,json
try:
    from gmpy2 import iroot
except ImportError:
    def iroot(n,k):
        assert k==3
        z=1<<((n.bit_length()+2)//3)
        while z:
            q=(2*z+n//(z*z))//3
            if q>=z:return z,z**3==n
            z=q
        return 0,True
PREC=160
N=1<<PREC
INF=1<<1800
# Whenever finite endpoints are stored, they are far below INF.
def highprod(a,b):
    if not a or not b:return 0
    if a==INF or b==INF:return INF
    return (a*b+N-1)>>PREC
def lowprod(a,b):
    if not a or not b:return 0
    assert a<INF and b<INF
    return a*b>>PREC
def qlo(a,b):
    assert a<INF
    if b==INF:return 0
    if b==0:raise Empty
    return (a<<PREC)//b
def qhi(a,b):
    return INF if b==0 or a==INF else ((a<<PREC)+b-1)//b
def pos(a):return max(0,a)
def addh(*x):return min(INF,sum(x))
def root(n,k,upper=False):
    if n==INF:
        assert upper
        return INF
    if n==0:return 0
    assert 0<n<INF
    v=n<<((k-1)*PREC)
    r=isqrt(v) if k==2 else int(iroot(v,3)[0])
    assert r**k<=v<(r+1)**k
    return r+(upper and r**k!=v)
class Empty(Exception):pass
class I:
    __slots__='l','h'
    def __init__(self,l=0,h=INF):
        if h<l:raise Empty
        assert 0<=l<INF and h<=INF
        self.l=l;self.h=h
    def cut(self,r):
        lo=max(self.l,r.l);hi=min(self.h,r.h)
        if hi<lo or hi==0:raise Empty
        return I(lo,hi)
    def times(self,b):return I(lowprod(self.l,b.l),highprod(self.h,b.h))
    def over(self,b):return I(qlo(self.l,b.h),qhi(self.h,b.l))
    def power(self,k):
        a=self.l**k;b=1<<((k-1)*PREC)
        return I(a//b,INF if self.h==INF else (self.h**k+b-1)//b)
    def rad(self,k):return I(root(self.l,k),root(self.h,k,True))
    def dist(self,b):
        return I(max(0,self.l-b.h,b.l-self.h),addh(self.h,b.h))
    def __mul__(self,b):return self.times(b)
    def __truediv__(self,b):return self.over(b)
    def __pow__(self,k):return self.power(k)
    def __add__(self,b):return I(self.l+b.l,addh(self.h,b.h))
    def __repr__(self):
        return f'[{self.l/N:.7g},{self.h/N if self.h<INF else "inf"}]'
def point(n):return I(n,n)
one=point(N)
def const(n):return point(n*N)
def frac(a,b):return const(a)/const(b)
def check_labels():
    assert 4*86**2<3*100**2
    assert 83**2*2500<(2500-729)*100**2
    assert 27*4*1000<49**3
    assert 3**3*50**2*10**3<46**3*27**2
    assert 2*3**3<4**3 and 2*5**3>=3*4**3
edges=list(combinations(range(4),2))
ix={e:i for i,e in enumerate(edges)}
ix.update({(j,i):z for (i,j),z in list(ix.items())})
incident=[[ix[i,j] for j in range(4) if i!=j] for i in range(4)]
comps=[tuple(k for k in range(4) if k not in e) for e in edges]
triples=[a for i in range(4) for a in [incident[i], [5-j for j in incident[i]]]]
def tcheck(R,A,S,m,small):
    # Pivot 0 tests a pair of nearly identical centred coordinates.
    # Pivot 1 tests domination of the torque by the exceptional mass.
    v=0 if small else 1
    if small and m.h*5>=3*N:return False
    if not small and m.l<3*N:return False
    indices=[i for i in range(4) if i!=v]
    band={}
    for i,j in permutations(indices,2):
        a,b,c=R[ix[i,v]],R[ix[j,v]],R[ix[i,j]]
        hi=min(N,qhi(a.h,pos(c.l-a.h-2*b.h)))
        lo=qlo(a.l,addh(c.h,a.h,2*b.h))
        band[i,j]=(lo,hi)
    for i,j,k in permutations(indices):
        a,b=band[i,j];c,d=band[j,k];f,g=band[i,k]
        if a>b or c>d or f>g or highprod(b,d)<f or lowprod(a,c)>g:continue
        if small:
            g=min(g,highprod(b,d))
            if g+d>=N:return False
            e=qhi(m.h+3*N,N-g-d)
            k1,k2=highprod(g,e),highprod(d,e)
            if max(k1,k2)>=N:return False
            err=qhi(N,root(N-k1,2))+qhi(N,root(N-k2,2))-2*N
            if err+m.h>=qlo(N,root(2*N+m.h+k1+k2,2,True)):return False
            if err+m.h+qhi(N,root(2*N+m.l-k1-k2,2))>=root(2*N,2):return False
        else:
            if j!=0:return False
            ai=A[ix[0,i]]**3;ak=A[ix[0,k]]**3;ik=A[ix[i,k]]**3
            z=ai.dist(ik)/S[ix[i,k]]
            loss=qhi(highprod(b,((ai+ak)/S[ix[0,k]]).h),m.l+3*N)
            lower=lowprod(z.l,qlo(m.l,m.l+3*N))-loss
            upper=addh(z.h,loss)
            if lower<=b or highprod(d,upper)>=N:return False
            if upper==INF:return False
            rhs=root(qhi(N+upper,lower),2,True)+root(qhi(N+upper,lower-b),2,True)
            rhs+=root(qhi(highprod(N+upper,d),N-highprod(d,upper)),2,True)
            if rhs>=m.l:return False
    return True

def power(a,k):return a**k if k>0 else one if k==0 else one/(a**(-k))
def ratios(p,q,u,x,y):
    # Independent factorization of s_j^(1/3) into factors u,p,q; same for g_j.
    a=(1,1,1,0,0,0);b=(-1,0,0,0,0,1);c=(0,0,1,0,1,1);d=(0,1,1,0,0,1)
    def f(j,k,weighted=False):
        if weighted:
            t=one if a[j]==a[k] else (x/y if a[j] else y/x)
            return t*power(p,d[j]-d[k])*power(q,c[j]-c[k])
        return power(u,a[j]-a[k])*power(p,b[j]-b[k])*power(q,c[j]-c[k])
    return f
def enforce(P,side,second,anchor):
    p,q,r,v,a,z,t=P
    x,y=(v,one) if side else (one,v)
    cap=highprod((p**3).h,N+(q**3).h)
    r=r.cut(I(pos(N-cap),N+cap))
    m=(((x*p/y)**3)/r).rad(2)
    k=one/m if second else m
    a=a.cut(I(qlo(k.l,N+k.l),qhi(k.h,addh(N,k.h))))
    a0=I(N-a.h,N-a.l)
    alpha,beta=(a0,a) if second else (a,a0)
    m=m.cut(alpha/beta)
    r=r.cut(((x*p/y)**3)/(m**2))
    u=((r/m).rad(3)).cut(x*p/(y*m)).cut((r*y/(x*p)).rad(2))
    L=(r*(m**2)).rad(3)
    va=L/p
    x=x.cut(y*va);y=y.cut(x/va)
    p=p.cut(y*L/x)
    g=[x,x*p,x*p*q,y,y*q,y*p*q]
    w=[alpha]*3+[beta]*3
    t=t.cut(g[anchor]/(z*w[anchor]))
    z=z.cut(g[anchor]/(t*w[anchor]))
    X=x/alpha;Y=y/beta
    X=X.cut(u*Y/p);Y=Y.cut(X*p/u)
    X=X.cut((((y/p)**3)*r/((beta**2)*alpha)).rad(3))
    Y=Y.cut((((x*p)**3)/((alpha**2)*beta*r)).rad(3))
    raw=[X,X*p,X*p*q,Y,Y*q,Y*p*q]
    F=ratios(p,q,u,x,y)
    S=[]
    for i in range(6):
        b=(z*F(i,anchor)).cut(raw[i]/t).cut(g[i]/(t*w[i]))
        S.append(b**3)
        g[i]=g[i].cut(t*w[i]*b)
    p=p.cut((S[1]/S[0]).rad(3)).cut((S[5]/S[4]).rad(3))
    q=q.cut((S[2]/S[1]).rad(3)).cut((S[4]/S[3]).rad(3))
    r=r.cut(m*S[1]/S[3])
    W=[r,one,p**3,(p*q)**3]
    V=[b/t for b in W]
    V[3]=V[3].cut(S[2]*(t**2)*(alpha**3)/(x**3)).cut(S[5]*(t**2)*(beta**3)/(y**3))
    V[0]=V[0].cut(S[1]*(t**2)*alpha*(beta**2)/(y**3))
    P[:]=[p,q,r,y if not side else x,a,z,t]
    return g,w,t,z,W,V,m,S,ratios(p,q,u,x,y)
def check_cell(state,anchor,equal,safe=frozenset()):
    g,w,t,z,W,V,m,S,F=state
    S=S.copy()
    # K is the triangle coefficient |(R-d) b t|, with b the edge weight.
    cutoff=frac(27,50) if equal else frac(1,2)
    if anchor in safe:return 9
    A=[];R=[];D=[];B=[];D0=[];B0=[];K=[];potential=set()
    for i in range(6):
        f=one.dist(S[i])
        if i==anchor:
            f=f.cut(I(0,cutoff.h))
        if i in safe:f=f.cut(I(cutoff.l,INF))
        elif f.l<=cutoff.h:potential.add(i)
        a=f.rad(3);b=one/(a**2)
        l=t*w[i]
        d=(l*a).cut(((l**3).dist(g[i]**3)).rad(3))
        val=(l*b).cut((l**3)/(d**2))
        k=(l*S[i]*b).cut((g[i]**3)/(d**2)).cut(d.dist(val))
        dist=(g[i]/t).cut(z*w[anchor]*F(i,anchor,True))
        d0=(w[i]*a).cut(((w[i]**3).dist(dist**3)).rad(3))
        q0=(w[i]*b).cut((w[i]**3)/(d0**2))
        A.append(a);R.append(b);D.append(d);B.append(val);K.append(k)
        D0.append(d0);B0.append(q0)
    goal=frac(46 if equal else 49,10).l
    if m.h<8*N and not equal:
        mm=point(m.h)
        z0=const(10)*(mm+const(2))/(const(3)*(mm+const(3)))+((mm+const(3))/const(2)).rad(3)
        goal=max(goal,5*N+qlo(pos(5*N-z0.h),N+m.h))
    def too_small():
        for Y,Y1,Y0 in ((A,D,D0),(R,B,B0)):
            a=addh(*(f.h for f in Y[:3]));b=addh(*(f.h for f in Y[3:]))
            if max(highprod(c,a)+highprod(N-c,b) for c in (w[0].l,w[0].h))<goal:return True
            if sum(f.h for f in Y0)<goal:return True
            if sum(f.h for f in Y1)<lowprod(goal,t.l):return True
        return False
    if too_small():return 3
    if not equal:
        for j in range(6):
            for Z in [D,B]:
                e=min(INF,252*t.h+sum(Z[i].h for i in range(6) if i!=j))
                Z[j]=Z[j].cut(I(0,e))
            K[j]=K[j].cut(I(0,addh(D[j].h,B[j].h)))
    # Interval propagation for the 8 triples and 3 complementary pairs.
    C=I()
    for iteration in range(3):
        for v in range(4):
            C0=W[v]
            for row in (incident[v],[5-i for i in incident[v]]):
                C=I(C.l,min(C.h,qhi(addh(*(K[j].h for j in row)),C0.l)))
                for a in row:
                    b,c=[i for i in row if i!=a]
                    s=K[b].dist(K[c])
                    C=I(max(C.l,qlo(pos(K[a].l-s.h),C0.h)),C.h)
                    K[a]=K[a].cut(s.dist(C*C0))
        for j,(i,k) in enumerate(edges):
            r=W[i].dist(W[k])
            c=K[j].dist(K[5-j])
            C=I(max(C.l,qlo(c.l,r.h)),min(C.h,qhi(c.h,r.l)))
            K[j]=K[j].cut(K[5-j].dist(C*r))
            K[5-j]=K[5-j].cut(K[j].dist(C*r))
        for j in range(6):
            B[j]=B[j].cut(D[j].dist(K[j])).cut(K[j]/S[j])
            D[j]=D[j].cut(B[j].dist(K[j])).cut(((g[j]**3)/K[j]).rad(2))
            R[j]=R[j].cut(B[j]/(t*w[j])).cut(K[j]/(t*w[j]*S[j]))
            A[j]=A[j].cut((one/R[j]).rad(2))
            S[j]=S[j].cut(one.dist(A[j]**3))
        for j in range(6):
            for k in range(6):
                if j!=k and j//3==k//3:S[j]=S[j].cut(S[k]*(F(j,k)**3))
        m=m.cut(W[0]*S[3]/S[1])
        for j in range(6):
            A[j]=A[j].cut((one.dist(S[j])).rad(3))
            R[j]=R[j].cut(one/(A[j]**2))
            D[j]=D[j].cut(t*w[j]*A[j])
            B[j]=B[j].cut(t*w[j]*R[j]).cut(K[j]/S[j])
            D0[j]=D0[j].cut(w[j]*A[j]).cut(D[j]/t)
            B0[j]=B0[j].cut(w[j]*R[j]).cut(B[j]/t)
        if too_small():return 6
        for v in range(4):
            total=sum((D0[j] if j in incident[v] else B0[j]).h for j in range(6))
            if total+highprod(C.h,V[v].h)<goal:return 8
    if not equal:
        if tcheck(R,A,S,m,False):return 7
        if tcheck(R,A,S,m,True):return 10
    split=None
    for v in range(4):
        for k in (1,2,3):
            for subset in combinations([i for i in range(4) if i!=v],k):
                E=[ix[i,v] for i in subset]
                if not potential.issuperset(E):continue
                if (83 if equal else 86)*sum(W[i].l for i in subset)>100*sum(W[i].h for i in range(4) if i not in subset):
                    split=E;break
            if split:break
        if split:break
    if not split:
        for j,k in combinations(sorted(potential),2):
            h=F(j,k)**3
            ratio=frac(77,23) if equal else const(3)
            if h.l>ratio.h or h.h<(one/ratio).l:
                split=[j,k];break
    if split:
        for j in split:
            try:
                if not check_cell(state,anchor,equal,safe|{j}):return 0
            except Empty:pass
        return 9
    return 0
def verify(path,save,first=0,last=24):
    check_labels()
    lines=Path(path).read_text().splitlines()
    name,bits=lines[0].split()
    assert name in ['J988','J988B'] and int(bits) in [40,42]
    equal=name=='J988B'
    start=[i for i,s in enumerate(lines) if s.startswith('C ')]+[len(lines)]
    assert len(start)==1+(12 if equal else 24)
    out={}
    for chart in range(first,min(last,len(start)-1)):
        assert lines[start[chart]]==f'C {chart}'
        iterator=iter(lines[start[chart]+1:start[chart+1]])
        side=chart//(6 if equal else 12)
        second=False if equal else (chart//6)%2
        anchor=chart%6
        count=Counter()
        P=[I(0,N),I(0,N),I(0,3*N),I(0,N),I(N//2 if equal else 0,N//2),I(3*N//4,5*N//4),I(0,4*N)]
        def aux(A,depth=0):
            # The original tree may be sharper at a few places; refine independently if needed.
            try:
                state=enforce(A,side,second,anchor)
                tag=check_cell(state,anchor,equal)
            except Empty:tag=1
            if tag:
                count[str(tag)]+=1;return
            assert depth<30,('unresolved',chart,A)
            j=max(range(7),key=lambda k:((A[k].h-A[k].l)*N)//(N//6+A[k].h))
            m=(A[j].l+A[j].h)//2
            assert A[j].l<m<A[j].h
            a,b=A.copy(),A.copy()
            a[j]=I(A[j].l,m);b[j]=I(m,A[j].h)
            count['extra_cuts']+=1;aux(a,depth+1);aux(b,depth+1)
        def walk(A):
            tok=next(iterator).split()
            if tok[0]=='L':
                count['raw_leaves']+=1
                if A is not None:aux(A)
                return
            assert tok[0]=='M'
            j,man,ex=map(int,tok[1:])
            assert 0<=j<7 and ex>=-PREC
            cut=man<<(PREC+ex)
            if A is not None:
                try:
                    enforce(A,side,second,anchor)
                except Empty:
                    count['early']+=1;A=None
            l=r=None
            if A is not None:
                if cut>=A[j].l:
                    l=A.copy();l[j]=I(A[j].l,min(cut,A[j].h))
                if cut<=A[j].h:
                    r=A.copy();r[j]=I(max(cut,A[j].l),A[j].h)
            walk(l);walk(r)
        walk(P)
        assert next(iterator,None) is None
        out[chart]=dict(count)
        Path(save+'.partial').write_text(json.dumps(dict(binary_places=PREC,charts=out),sort_keys=True)+'\n')
        print('independent PASS',chart,count['raw_leaves'],'early',count['early'],'extra splits',count['extra_cuts'],flush=True)
    Path(save+'.partial').replace(Path(save))
if __name__=='__main__':
    assert __debug__
    verify(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))

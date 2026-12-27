"""Independent real four-body check, on a 2^-112 integer lattice.
Uses the subdivision axes only. It does not trust the leaf labels.
"""
from math import isqrt,prod
from itertools import product
from collections import Counter
from pathlib import Path
import sys,json
K=112
U=1<<K
HELD=(1000000087,1000000123)
def icbrt(n):
    if n==0:return 0
    r=1<<((n.bit_length()+2)//3)
    while True:
        a=(2*r+n//(r*r))//3
        if a>=r:return r
        r=a
def root(x,j,upper):
    t=x<<((j-1)*K)
    r=isqrt(t) if j==2 else icbrt(t)
    assert r**j<=t<(r+1)**j
    return r+int(upper and r**j<t)
class I:
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=l;self.h=h if h!=None else l
        assert self.l<=self.h
    def __add__(a,b):
        if type(b)==int:return I(a.l+b*U,a.h+b*U)
        if type(b)!=I:return NotImplemented
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        if type(b)==int:
            if b<0:return I(a.h*b,a.l*b)
            return I(a.l*b,a.h*b)
        if type(b)!=I:return NotImplemented
        if a.l>=0 and b.l>=0:return I((a.l*b.l)>>K,-((-a.h*b.h)>>K))
        m=[a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l]
        return I(min(m)>>K,-((-max(m))>>K))
    __rmul__=__mul__
    def __truediv__(a,b):
        if type(b)==int:
            assert b>0
            return I(a.l//b,-(-a.h//b))
        if type(b)!=I:return NotImplemented
        assert b.l>0
        return I((a.l<<K)//(b.h if a.l>0 else b.l),-((-a.h<<K)//(b.l if a.h>0 else b.h)))
    def __rtruediv__(a,b):
        return I(b*U)/a
    def __pow__(a,n):
        if n<0:return 1/a**(-n)
        assert n>=1
        hi=max(a.l**n,a.h**n)
        lo=0 if n%2==0 and a.l<=0<=a.h else min(a.l**n,a.h**n)
        return I(lo>>((n-1)*K),-((-hi)>>((n-1)*K)))
    def cap(a,l,h):
        lo=max(a.l,l);hi=min(a.h,h)
        if lo>=h or hi<=l:raise Empty
        return I(lo,hi)
    def sqrt(a):
        if a.h<0:raise Empty
        return I(root(max(a.l,0),2,False),root(a.h,2,True))
    def ic(a):
        assert a.l>0
        t=1/a
        return I(root(t.l,3,False),root(t.h,3,True))
    def absmax(a):return max(abs(a.l),abs(a.h))
    def excludes(a):return a.l>0 or a.h<0
    def dump(a):return [a.l,a.h]
class Empty(Exception):pass
one=I(U)
def lengths(e,a,A,Y):
    P=1/A**3-1
    Q=(e*P).cap(0,7*U)
    X=(a*Q).cap(0,7*U//8)
    B=(1+Q).ic();D=(1+Y/a).ic()
    L=(1-X).ic();M=(1-Y).ic();N=(1-e*Y).ic()
    return P,B,D,L,M,N
def torque(a,e,m,A,B,D,L,M,N):
    # Use an independent orientation with D on the positive real axis.
    # C is the origin. The barycentric relation puts A and B in opposite half-planes.
    X=(A**2+D**2-M**2)/(2*D)
    Z=(B**2+D**2-N**2)/(2*D)
    y=(A**2-X**2).sqrt();v=(B**2-Z**2).sqrt()
    if not y.h or not v.h:raise Empty
    b=a*e;g=1-a-b
    if (a*X+b*Z+g*D).excludes() or (a*y-b*v).excludes():raise Empty
    if ((X-Z)**2+(y+v)**2-L**2).excludes():raise Empty
    x0=(X+Z+m*D)/(m+3);y0=(y-v)/(m+3)
    positions=[(X-x0,y-y0),(Z-x0,-v-y0),(-x0,-y0),(D-x0,-y0)]
    mass=[one,one,one,m]
    mag=[(x**2+y**2).sqrt() for x,y in positions]
    if any(not x.h for x in mag):raise Empty
    if any(not x.l for x in mag):
        for i,x in enumerate(mag):
            if x.l or any(not t.l and i!=j for j,t in enumerate(mag)):continue
            if (mass[i]/I(x.h).sqrt()-sum(mass[j]/t.sqrt() for j,t in enumerate(mag) if j!=i)).l>0:raise Empty
        return False
    # Compute 1/sqrt(z) as conjugate(sqrt(z))/abs(z).
    r=[]
    for (x,y),u,q in zip(positions,mag,mass):
        ar=((u+x)/2).sqrt();ai=((u-x)/2).sqrt()
        if x.l>=0 and ar.l:ai=y/(2*ar)
        elif x.h<=0 and ai.l:ar=y/(2*ai)
        elif y.h<0:ai=-ai
        elif y.l<0:ai=I(-ai.h,ai.h)
        a=q*ar/u;b=-q*ai/u
        r.append([(a,b),(-b,a),(-a,-b),(b,-a)])
    x0,y0=r[0][0]
    for x1,y1 in r[1]:
        for x2,y2 in r[2]:
            x=x0+x1+x2;y=y0+y1+y2
            if any(not (x+i).excludes() and not (y+j).excludes() for i,j in r[3]):return False
    return True
def test(box):
    e,a,A,Y=box
    b=e*a;g=(1-a-b).cap(0,U)
    P,B,D,L,M,N=lengths(e,a,A,Y)
    if L.l>A.h+B.h or M.l>A.h+D.h or N.l>B.h+D.h:return 1
    mt=g*P
    if mt.l>=Y.h*8:return 1
    R=a*(A**2)+b*(B**2)+g*(D**2)
    for t,x,y,z,w in ((A,b,L,g,M),(B,a,L,g,N),(D,a,M,b,N)):
        if (t**2+R-x*y**2-z*w**2).excludes():return 2
    t=(1-A**3)*B**3*(A+B)/(A**2+A*B+B**2)
    u=(Y*M**3*N**3)*(M+N)/(M**2+M*N+N**2)
    if (a*(L**2)-t-g*u).excludes():return 3
    if Y.l and torque(a,e,(mt/Y).cap(0,8*U),A,B,D,L,M,N):return 4
    return 0
def split(box,j):
    x=box[j];m=(x.l+x.h)//2
    assert x.l<m<x.h
    l,r=box.copy(),box.copy()
    l[j]=I(x.l,m);r[j]=I(m,x.h)
    return l,r
def shape(tree,p=None):
    assert len(tree)==8
    out=[]
    for i,line in enumerate(tree):
        it=iter(line)
        def visit(d):
            k=next(it,'')
            assert len(k)==1 and k in 'abcd123'
            if k in '123':return (1,d,1<<(80-d))
            left=visit(d+1);right=visit(d+1)
            num=left[2]+right[2]
            if p:num%=p
            return left[0]+right[0],max(left[1],right[1]),num
        n,d,v=visit(0)
        assert v==((1<<80)%p if p else 1<<80)
        assert next(it,None) is None
        out.append([n,d])
    return out
def cover(tree):
    summary=shape(tree)
    for p in HELD:assert shape(tree,p)==summary
    for k in ('delete','badcut','trailing'):
        bad=tree.copy()
        if k=='delete':bad[2]=bad[2][:-1]
        if k=='badcut':bad[1]='e'+bad[1][1:]
        if k=='trailing':bad[6]+='1'
        try:shape(bad)
        except AssertionError:pass
        else:raise AssertionError('accepted bad tree')
    branches=[]
    for i,line in enumerate(tree):
        it=iter(line)
        count=Counter()
        def extra(b,d):
            try:k=test(b)
            except Empty:k=1
            if k:count[str(k)]+=1;return
            assert d<45,(i,d,[a.dump() for a in b])
            j=max(range(4),key=lambda j:b[j].h-b[j].l)
            count['extra']+=1
            for x in split(b,j):extra(x,d+1)
        def walk(box):
            k=next(it)
            if k in '123':
                extra(box,0)
                return
            for z in split(box,ord(k)-97):walk(z)
        walk([I(U*i//8,U*(i+1)//8),I(U//8,U),I(U//4,U),I(0,7*U//8)])
        assert next(it,None) is None
        assert sum(count[str(k)] for k in range(1,5))==summary[i][0]+count['extra']
        print('chart',i,summary[i],dict(count),flush=True)
        branches.append(dict(count))
    print('held-out volumes, modified tree and all direct integer intervals PASS',HELD)
    return dict(bits=K,summary=summary,branches=branches)
if __name__=='__main__':
    assert __debug__
    out=cover(Path('data/concave.tree').read_text().splitlines())
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')

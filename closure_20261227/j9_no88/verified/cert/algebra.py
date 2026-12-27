"""Small quotient algebras and univariate polynomials over them. All divisions require units."""
from flint import nmod_poly,fmpq_poly,fmpz_poly
from functools import lru_cache
def quotient(P,p=0):
    if p:
        base=lambda a:nmod_poly(a,p)
        mod=base([int(c)%p for c in P])
    else:
        base=fmpq_poly
        mod=base(P)
    assert mod.degree()==P.degree()>0
    class Elem:
        __slots__=('a',)
        modulus=mod
        def __init__(self,a):
            if isinstance(a,Elem):self.a=a.a
            elif isinstance(a,(nmod_poly,fmpq_poly)):self.a=a if a.degree()<mod.degree() else a%mod
            elif isinstance(a,list):self.a=base(a)%mod
            else:self.a=base([int(a)%p if p else a])
        def __add__(s,o):
            if isinstance(o,Elem):return Elem(s.a+o.a)
            if isinstance(o,int):return Elem(s.a+o)
            return NotImplemented
        __radd__=__add__
        def __neg__(s):return Elem(-s.a)
        def __sub__(s,o):return s+(-o)
        def __rsub__(s,o):return -s+o
        def __mul__(s,o):
            if isinstance(o,Elem):return Elem(s.a*o.a)
            if isinstance(o,int):return Elem(s.a*o)
            return NotImplemented
        __rmul__=__mul__
        def __pow__(s,n):
            if n<0:return s.inv()**(-n)
            if n==0:return Elem(1)
            if n==1:return s
            if n==2:return s*s
            a=s**(n//2)
            return a*a if n%2==0 else a*a*s
        def inv(s):
            g,b,_=s.a.xgcd(mod)
            if g!=1:raise ArithmeticError(f"non-unit degree {g.degree()}/{mod.degree()}: {str(g)[:100]}")
            t=Elem(b)
            assert s*t==1
            return t
        def __truediv__(s,o):
            if isinstance(o,Elem):return s*o.inv()
            if isinstance(o,int):return s*Elem(o).inv()
            return NotImplemented
        def __rtruediv__(s,o):return s.inv()*o
        def __bool__(s):return bool(s.a)
        def __eq__(s,o):
            if isinstance(o,Elem):return s.a==o.a
            if isinstance(o,int):return s.a==o
            return NotImplemented
        def __repr__(s):return str(s.a)
    return Elem

def clean(a):
    while a and a[-1]==0:a.pop()
    return a
def plus(a,b):
    A=a[:] if len(a)>=len(b) else b[:]
    B=b if len(a)>=len(b) else a
    for j,x in enumerate(B):A[j]+=x
    return clean(A)
def scale(a,b):return clean([x*b for x in a])
def times(a,b):
    if not a or not b:return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x!=0:
            for j,y in enumerate(b):
                if y!=0:r[i+j]+=x*y
    return clean(r)
def monic(a):
    if not a:return []
    return scale(a,1/a[-1]) if a[-1]!=1 else a[:]
def divrem(a,b):
    assert b
    if len(a)<len(b):return [],a[:]
    r=a[:];q=[0]*(len(a)-len(b)+1)
    v=1/b[-1] if b[-1]!=1 else 1
    for i in range(len(a)-len(b),-1,-1):
        h=r.pop()*v;q[i]=h
        if h!=0:
            for j,c in enumerate(b[:-1]):r[i+j]-=h*c
    return clean(q),clean(r)
def rem(a,b):return divrem(a,b)[1]
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return monic(a)
def strip(a,b):
    while len(a)>1:
        g=gcd(a,b)
        if len(g)<=1:break
        a,r=divrem(a,g)
        assert not r
    return a
def eval1(A,v):
    r=0
    for x in reversed(A):r=r*v+x
    return r
def specialize(f,K,p=0):
    # Polynomial in v with coefficients in K = k[u]/P.
    if not f:return []
    dv,du=f.degrees()
    arr=[[0]*(du+1) for _ in range(dv+1)]
    for (i,j),x in f.terms():arr[i][j]=int(x)%p if p else int(x)
    return clean([K(a) for a in arr])
def modmap(A,K,p):
    def tr(c):
        if isinstance(c,int):return K(c)
        return K([(int(x.p)*pow(int(x.q),-1,p))%p for x in c.a])
    return clean([tr(c) for c in A])
def unit(z):
    assert z!=0
    assert z*(1/z)==1

def Hmod(V,eps,c):
    W=[scale(rem(a,c),b) for a,b in zip(V,eps)]
    def prod(a,b):return rem(times(a,b),c)
    s=[];sq=[]
    for a in W:
        s=plus(s,a);sq=plus(sq,prod(a,a))
    B=plus(scale(sq,2),scale(prod(s,s),-1))
    return plus(prod(B,B),scale(prod(prod(W[0],W[1]),prod(W[2],W[3])),-64))

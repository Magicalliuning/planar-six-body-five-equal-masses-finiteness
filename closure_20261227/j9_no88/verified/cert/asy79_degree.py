"""One-prime irreducibility certificate for the ASY invariant F.
Rabin tests with two additional small primes. Only integer arithmetic.
"""
from pathlib import Path
import math,json,sys
def check(F,p):
    assert all(p%a for a in range(2,math.isqrt(p)+1))
    n=len(F)-1
    assert n==69 and F[-1]%p
    def trim(v):
        while v and v[-1]==0:v.pop()
        return v
    def normal(f):
        u=pow(f[-1],-1,p);return [(c*u)%p for c in f]
    f=normal(F)
    def minus(a,b):
        r=a+[0]*max(0,len(b)-len(a))
        for i,c in enumerate(b):r[i]=(r[i]-c)%p
        return trim(r)
    def mod(a,b):
        assert b[-1]==1
        r=a[:]
        while len(r)>=len(b):
            i=len(r)-len(b);a0=r.pop()%p
            for j,z in enumerate(b[:-1]):r[i+j]-=a0*z
        return trim([x%p for x in r])
    def gcd(a,b):
        while b:a,b=b,mod(a,normal(b))
        return normal(a)
    def mul(a,b):
        z=[0]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):z[i+j]+=c*d
        return mod(z,f)
    def power(a,r):
        t=[1]
        while r:
            if r&1:t=mul(t,a)
            r>>=1
            if r:a=mul(a,a)
        return t
    # Build Frobenius on the power basis.
    t=[0,1];w=power(t,p)
    col=[[1]]
    for i in range(1,n):col.append(mul(col[-1],w))
    def phi(a):
        v=[0]*n
        for c,b in zip(a,col):
            for j,h in enumerate(b):v[j]+=c*h
        return trim([u%p for u in v])
    y=t;mark=[]
    for j in range(1,n+1):
        old=y;y=phi(old)
        if j in (3,23,69):
            assert y==power(old,p)
            if j<69:assert gcd(f,minus(y,t))==[1],'proper factor'
            mark.append(y)
    assert y==t
    return mark
def run():
    F,c=json.loads(Path('data/inv1000000009.json').read_text())['F']
    assert c==F[-1] and math.gcd(*F)==1
    obj={}
    for p in (97,223,419):
        obj[p]=check(F,p)
        corrupt=F[:];corrupt[0]-=sum(F)
        assert sum(corrupt)==0
        try:check(corrupt,p)
        except AssertionError as e:assert str(e)=='proper factor'
        else:raise ValueError('reducible input accepted')
        print('irreducible degree 69 mod',p,'Frobenius 3,23,69; inserted linear factor rejected',flush=True)
    return obj
if __name__=='__main__':
    assert __debug__
    out=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')

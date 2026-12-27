"""Galois and separation certificate for the possible first-order B ASY mass ratios.
Only the supplied invariant tables and fresh independent primes are used.
"""
from compact_inv import inp
from verify_inv import irred
from common88 import coords,EDGES,rootnorm,symmat,response
from flint import nmod_poly,fmpz,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import product,permutations,combinations
from pathlib import Path
import json,sys,math
TESTS=[(1000004249,8,99935177,691853383),(1000004849,8,216629543,530955864),(1000004717,16,128721934,314547291)]
def cycles(L,n):
    return sorted(q//math.gcd(q,n) for q in L for _ in range(math.gcd(q,n)))
def group(F):
    degrees=irred(F)
    t=cycles(degrees[1000000007],55)
    c=cycles(degrees[1000000033],170)
    assert t==[1]*67+[2] and c==[1]*28+[41]
    assert [a for a in range(2,69) if 69%a==0]==[3,23]
    print('Galois: degree 69 irreducible, transposition and 41-cycle, both possible block systems impossible')
    return degrees
def field(p,n):
    assert fmpz(p).is_prime() and p%4==1 and n in [8,16]
    R=fmpz_mod_poly_ctx(p);x=R([0,1])
    a=2
    while pow(a,(p-1)//2,p)==1:a+=1
    f=x**n-a
    z=x
    for i in range(1,n+1):
        z=z.pow_mod(p,f)
        if i==n//2:assert (z-x).gcd(f).degree()==0
    assert z==x and f.is_irreducible()
    K=fq_default_ctx(p,modulus=f,fq_type='FQ_NMOD',check_modulus=False)
    assert K.degree()==n
    return K,fq_default_poly_ctx(K),a
def ensure_sep(f,g):
    assert f.degree()==g.degree()==112 and f.gcd(f.derivative()).degree()==g.gcd(g.derivative()).degree()==0
    assert f.gcd(g).degree()==0,'cross-parameter overlap'
    assert f(0)*g(0)*f(1)*g(1)*f(-1)*g(-1)!=0
def values(p,K,T,s,table):
    F,d,H,R,Y,U=table
    def ev(f):
        z=nmod_poly([int(c)%p for c in f],p)
        a=0
        for c in reversed(list(f)):a=a*s+int(c)
        assert a%p==int(z(s))
        return K(int(z(s)))
    assert ev(F)==0 and ev(F.derivative())!=0
    D=ev(d);assert D!=0
    h,r,y=ev(H)/D,ev(R)/D,ev(Y)/D
    b=[ev(j)/D for j in U]
    def B(z):return b[0]+b[1]*z+b[2]*z*z
    assert h*r*y!=0
    x=T([0,1])
    quart=(x*x+s*x+r)**2-h*x
    roots=quart.roots()
    assert len(roots)==4 and all(m==1 for v,m in roots)
    v=[w for w,_ in roots]
    assert math.prod(x-w for w in v)==quart
    u=[w*w+s*w+r for w in v] # e3 times the signed factor
    assert sum(u)==0 and all(l*l==h*z for l,z in zip(u,v))
    q=[u[i]*u[j]/h for i,j in EDGES]
    assert sum(q)==s and all(t*(1-t)!=0 for t in q)
    Rho=[]
    for a,v1 in enumerate(q):
        v2=q[5-a];z=v1+v2;delta=v2-v1
        assert v1*v2==r and (z-s)*delta**2==h
        w=(B(z)+1/delta)/(2*v1)
        assert y*w**3*(1-v1)**2==1
        Rho.append(w)
    ratios=[w/Rho[0] for w in Rho]
    shape=symmat(ratios)
    c0=sum(shape[0][j]*u[j] for j in range(4))
    assert all(sum(shape[i][j]*u[j] for j in range(4))==c0 for i in range(4))
    def sq(a):
        b=a.sqrt()
        assert b*b==a and a!=0
        return b
    z,w=coords([K(1)]*4,ratios,sq)
    assert all(t!=0 for t in z+w)
    forces=symmat([1-t for t in q])
    poly=T([1])
    nt=0
    for U,V in [(z,w),(w,z)]:
        assert sum(V)==sum(a*b0 for a,b0 in zip(u,V))==0
        for i in range(4):
            assert sum(forces[i][j]*(V[i]-V[j]) for j in range(4))==4*V[i]
        Lin,det=response([K(1)]*4,U,V,[1-t for t in q],4)
        assert det!=0
        L=[sq(1/t) for t in V]
        signs=[[L[0]]+[s*j for s,j in zip(e,L[1:])] for e in product((-1,1),repeat=3)]
        A=list(map(sum,signs))
        assert math.prod(A)==rootnorm([1/t for t in V])!=0
        for i,j in permutations(range(8),2):
            m=-(A[i]/A[j])**2
            assert m*A[j]**2+A[i]**2==0
            rhs=[(A[j]*a-A[i]*b0)/y0 for a,b0,y0 in zip(signs[i],signs[j],V)]
            assert sum(u*w0 for u,w0 in zip(rhs,V))==0
            w2=[sum(u*v for u,v in zip(row,rhs)) for row in Lin]
            assert sum(w2)==0 and sum(u*v for u,v in zip(w2,rhs))!=0
            nt+=1
            poly*=x-m
    assert nt==112
    assert poly.degree()==112 and all(a**p==a for a in poly)
    coeff=[int(a) for a in poly]
    assert T(coeff)==poly
    print('prime',p,'s',s,'quartic, both force columns, 112 first-order pairs and second-order obstructions verified')
    return nmod_poly(coeff,p)
def verify():
    obj=inp()
    degrees=group(obj[0])
    checks={}
    for p,n,s,t in TESTS:
        assert p not in degrees and 0<s<t<p
        K,T,a=field(p,n)
        f=values(p,K,T,s,obj);g=values(p,K,T,t,obj)
        ensure_sep(f,g)
        try:ensure_sep(f,f)
        except AssertionError as e:assert str(e)=='cross-parameter overlap'
        else:raise AssertionError('copied first polynomial accepted')
        print('disjoint separable masses, same-polynomial tamper rejected',p)
        checks[p]=dict(extension=[n,a],tau_nonzero=224,first=[s,list(map(int,f))],second=[t,list(map(int,g))])
    return dict(degrees=degrees,tests=checks)
if __name__=='__main__':
    assert __debug__
    data=verify()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data,separators=(',',':'))+'\n')

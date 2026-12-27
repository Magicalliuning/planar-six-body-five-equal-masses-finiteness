"""No.88 zero stress stars (both orbits) and the zero-constant four-body residue test."""
from algebra import *
from common88 import *
from flint import fmpq,nmod_mat,nmod,fmpz
from itertools import product
from functools import lru_cache
import math,json,sys
from pathlib import Path

PRIMES=[1000000009,1000000033]
def cuberoots(p):
    assert fmpz(p).is_prime() and p%3==1
    r=2
    while pow(r,(p-1)//3,p)==1:r+=1
    w=pow(r,(p-1)//3,p)
    assert (w*w+w+1)%p==0
    return [1,w,w*w%p]
def cm(p):
    roots=cuberoots(p)
    for e in product(roots,repeat=5):
        t=symmat([1,*e])
        G=nmod_mat([[(t[0][i]+t[0][j]-t[i][j])%p for j in range(1,4)] for i in range(1,4)],p)
        assert G.det()!=0
    return 243

def zero_lambda(p):
    roots=cuberoots(p)
    results=[]
    for a,b in product(roots,repeat=2):
        T=symmat([1,1,1,1,a,b])
        rank=nmod_mat(T,p).rank()
        if rank<4:
            assert rank==3
            null,n=nmod_mat(T,p).nullspace()
            assert n==1 and sum(int(null[i,0])**3 for i in range(4))%p
        @lru_cache(None)
        def nf(key):
            # Reduce x_i^2 by the linear row T_i x.
            if max(key)<2:
                bits=sum(k<<i for i,k in enumerate(key))
                return tuple(int(j==bits) for j in range(16))
            i=next(j for j,k in enumerate(key) if k>=2)
            out=[0]*16
            for j in range(4):
                if j!=i:
                    idx=list(key);idx[i]-=2;idx[j]+=1
                    z=nf(tuple(idx))
                    out=[(u+T[i][j]*v)%p for u,v in zip(out,z)]
            return tuple(out)
        A=[]
        for key in product((0,1),repeat=4):
            vals=[0]*16
            for i in range(4):
                t=list(key);t[i]+=3
                vals=[(x+y)%p for x,y in zip(vals,nf(tuple(t)))]
            A.append(vals)
        B=nmod_mat(A,p)
        # All-nonzero solution would make (x0*x1*x2*x3)^k nonzero.
        for k in range(1,17):
            if nmod_mat(A+[list(nf((k,)*4))],p).rank()==B.rank():break
        else:raise AssertionError(('zero_lambda',a,b,rank,B.rank()))
        results.append([rank,B.rank(),k])
    return results

Q=quotient(fmpz_poly([1,1,1]))
om=Q([0,1])
def cv(x,p,w):
    if isinstance(x,int):return x%p
    return sum(int(c.p)*pow(int(c.q),-1,p)*pow(w,i,p) for i,c in enumerate(x.a))%p
def powp(a,k):
    out=[Q(1)]
    for i in range(k):out=times(out,a)
    return out
def zero_eqs(e,i,j,special):
    o=Q(1)
    u=om**i;v=om**j
    l=clean([1-v,u-1])
    if not l:return []
    if special:
        assert e==-1
        H=eval1(l,-1)
        if H==0:return []
        rho=-2/H
        P=[-rho**3,Q(0),o]
        P=strip(P,[-o,o])
        return monic(P)
    xn=[Q(0),o,-o]
    num=[Q(0),Q(0),o,o];den=[o*e,Q(0),o]
    P=plus(times(powp(xn,3),powp(den,2)),scale(times(powp(num,2),powp(l,3)),-1))
    assert P
    for bad in ([Q(0),o],[-o,o],[o,o],den,l,plus(num,scale(den,-1))):
        P=strip(P,bad)
    return monic(P)

def direct(p,e,i,j,w,sp):
    # Recompute the admissible residue projection over F_p, including
    # branches which would be lost if a characteristic-zero division dropped degree.
    from projection import strip_n,monic_n
    y=nmod_poly([0,1],p)
    u=pow(w,i,p);v=pow(w,j,p)
    l=(1-v)+(u-1)*y
    if sp:
        if l(-1)==0:return y**0
        r=-2*pow(int(l(-1)),-1,p)%p
        g=y**2-(r**3%p)
        return strip_n(g,y-1)
    num=y**2*(1+y);den=y*y+e
    g=(y*(1-y))**3*den**2-num**2*l**3
    assert g
    return strip_n(g,y*(y-1)*(y+1)*den*l*(num-den))
def zero_shapes(p,detail=False):
    roots=cuberoots(p);hits=[]
    counts=[0,0];tallies=0
    for e,i,j in product((1,-1),range(3),range(3)):
        for sp in range(1+(e==-1)):
            P=zero_eqs(e,i,j,sp)
            for w in roots[1:]:
                # leading one, all rational coordinates p-integral on the selected monic cover
                coeffs=[cv(c,p,w) for c in P] or [1]
                assert coeffs[-1]==1
                G=nmod_poly(coeffs,p)
                eq=direct(p,e,i,j,w,sp)
                assert G==eq
                if G.degree()<1:continue
                assert eq%(G+1)!=0
                K=quotient(G,p)
                u=pow(w,i,p);v=pow(w,j,p)
                y=K([0,1])
                x=K(-1) if sp else y
                a=y if sp else (1+x)*x**2/(x**2+e)
                rho=x*(1-x)/(1-v-(1-u)*x)
                assert a**2==rho**3 and a*(1+e/x**2)==1+x
                unit(a);unit(a-1);unit(rho);unit(x);unit(x-1)
                B=1+(1-u)*rho
                disc=B**2-4*rho
                zeta=quad_factory(disc,K(1))
                Z=(B+zeta)/2;W=(B-zeta)/2
                for z,h in zip([0,1,x],[1,u,v]):
                    assert (Z-z)*(W-z)==rho*h
                for f in (1,-1):
                    mu=(f*a/(x-1)**2-(x-1))/(a-1)
                    # A zero star at the exceptional body leaves three equal masses.
                    # The check rules this out and also handles B.
                    unit(mu-1)
                    unit(mu);unit(mu+3)
                    assert mu*(a-1)+(1-x)*(a*f/(x-1)**3-1)==0
                    assert x*mu*(a*e/x**3-1)+(x-1)*(a*f/(x-1)**3-1)==0
                    m=[mu,1,1,1]
                    ds=[a,e*a/x**3,K(1),f*a/(x-1)**3,K(1),K(1)]
                    r=[K(1),x*x,rho,(x-1)**2,u*rho,v*rho]
                    assert all(z0*z0*w0**3==a**2 for z0,w0 in zip(ds,r))
                    for root in (Z,W):
                        z0=root*0
                        co=center([z0,z0+1,z0+x,root],m)
                        L=symmat(ds)
                        for ii in range(4):
                            assert sum(m[jj]*L[ii][jj]*(co[ii]-co[jj]) for jj in range(4))==sum(m)*co[ii]
                    W0=Z*0
                    pos=center([W0,W0+1,W0+x,W],m)
                    for eps in product((1,-1),repeat=3):
                        V=[b*t**2*math.prod(pos[j] for j in range(4) if j!=r) for r,(b,t) in enumerate(zip((1,)+eps,m))]
                        H=rootnorm(V)
                        try:unit(H)
                        except Exception:
                            print('bad',e,i,j,sp,w,f,'eps',eps,'poly degree',len(P)-1,'divisor',H.norm().a.gcd(G))
                            raise
                        tallies+=1
                    counts[sp]+=len(P)-1
    print('zero stars',p,counts,'H norm checks',tallies)
    assert counts==[312,64] and tallies==768
    print('original ties and CC rows, direct residue projections OK, +1 tamper rejected')
    return counts,tallies
if __name__=='__main__':
    result={}
    for p in PRIMES:
        print('prime',p,'CM',cm(p))
        a=zero_lambda(p)
        print('zero constant',a)
        b=zero_shapes(p)
        result[p]=[a,b]
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(result)+'\n')

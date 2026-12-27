"""Direct verification of each proposed pair (c(b),h(b)) in the four input equations.
Avoid modular reconstruction, including for the two cubics with repeated spoke cubes.
Work over Z[b] by clearing denominators *before* the substitutions.
"""
from n7_verify import factor_data,guard,modpoly
from flint import fmpz_poly,fmpz,nmod_poly
from n7sym import system
from fractions import Fraction
from pathlib import Path
import json,math
PRIMES=(1699999997,1699999991)
POINTS=(2,-3,5)

def rat(v):
    v=[Fraction(a) for a in v]
    d=math.lcm(*(a.denominator for a in v))
    return fmpz_poly([int(a*d) for a in v]),d

def setup(f):
    # Retain monomials separately for the point and finite-field tests.
    _,m,n,s=map(int,f.degrees())
    terms=[(int(i),int(j),int(k),int(a)) for (_,i,j,k),a in f.terms()]
    return m,n,s,terms

def check(t,H,C,D,V,E):
    # H is the parameter factor, c=C/D, h=V/E. The result has no denominators.
    m,n,s,terms=t
    high=max(i*V.degree()+j+k*C.degree() for i,j,k,_ in terms)
    row={}
    for i,j,k,a in terms:
        row.setdefault((i,k),[0]*(n+1))[j]=a
    P=sum(fmpz_poly(r)*V**i*C**k*E**(m-i)*D**(s-k) for (i,k),r in row.items())
    assert P.degree()<=high
    Q,R=divmod(P,H)
    assert not R and H*Q==P
    def at(b,c,h,p=None):
        if p:
            return sum(a*pow(h,i,p)*pow(b,j,p)*pow(c,k,p)*pow(E,m-i,p)*pow(D,s-k,p)
                       for i,j,k,a in terms)%p
        return sum(a*h**i*b**j*c**k*E**(m-i)*D**(s-k) for i,j,k,a in terms)
    for z in POINTS:
        exact=at(z,int(C(z)),int(V(z)))
        assert exact==P(z)==H(z)*Q(z)!=(P+1)(z)
    bad=[]
    for p in PRIMES:
        assert fmpz(p).is_prime() and p>high+5 and D*E*int(H.leading_coefficient())%p
        f=modpoly(P,p); g=modpoly(H,p)
        assert not f%g and (f+1)%g
        # Full polynomial equality, using four points more than the degree bound.
        for z in range(2,high+6):
            assert f(z)==at(z,int(C(z))%p,int(V(z))%p,p)
        # Repeat in the quotient ring with an independent change to c or h.
        x=nmod_poly([0,1],p)
        def altered(dc,dh):
            c=modpoly(C+dc*D,p)%g;h=modpoly(V+dh*E,p)%g
            xs=[x**j%g for j in range(n+1)]
            cs=[(c**k*pow(D,s-k,p))%g for k in range(s+1)]
            hs=[(h**i*pow(E,m-i,p))%g for i in range(m+1)]
            return sum(hs[i]*xs[j]*cs[k]*(a%p) for i,j,k,a in terms)%g
        assert not altered(0,0)
        bad.extend([bool(altered(1,0)),bool(altered(0,1))])
    return high,P.degree(),P.height_bits(),bad

def main():
    print(guard(),'coordinate verification',PRIMES,POINTS,flush=True)
    data=json.loads(Path('n7_coordinates.json').read_text())
    S=[setup(f) for f in system(1)[0]]
    seen=set()
    for e,H in factor_data():
        if e not in (3,4,6,8):continue
        seen.add(str(H))
        pair=data[str(H)]
        C,D=rat(pair[0]);V,E=rat(pair[1])
        assert max(C.degree(),V.degree())<H.degree()
        ans=[check(f,H,C,D,V,E) for f in S]
        assert all(any(r[-1][i] for r in ans) for i in range(4))
        print('factor',e,H.degree(),'bounds, degrees, heights',[a[:3] for a in ans],
              'both coordinates +1 rejected at each prime',flush=True)
    assert len(seen)==7 and seen==set(data)
    print(guard(),'ALL 7 WITNESS PAIRS VERIFIED',flush=True)

if __name__=='__main__':main()

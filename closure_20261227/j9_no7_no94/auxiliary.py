"""Independent checks on the irreducibility argument and mass squarefree parts.
Does not call a polynomial factorization routine.
"""
from pathlib import Path
from flint import fmpz, fmpz_poly, nmod_poly
from crt_audit import guard,modpoly,load_poly
import json,sys

def power(x,n,g):
    r=x**0
    while n:
        if n&1:r=(r*x)%g
        n//=2
        if n:x=x*x%g
    return r

def frobenius(H,p):
    # For squarefree H, deg gcd(H, X^(p^i)-X)=sum_{j|i} j*c_j.
    assert fmpz(p).is_prime()
    g=modpoly(H,p);x=nmod_poly([0,1],p)
    d=H.degree()
    assert g.degree()==d and not g.gcd(g.derivative()).degree()
    v=x;c={};degs=[]
    for i in range(1,d+1):
        v=power(v,p,g)
        count=(v-x).gcd(g).degree()
        new=count-sum(k*n for k,n in c.items() if i%k==0)
        assert new>=0 and new%i==0
        if new:
            c[i]=new//i
            degs.extend([i]*(new//i))
        if sum(degs)==d:break
    assert sum(degs)==d
    return degs

def B4():
    H=load_poly('b_part1.bin')
    assert H.degree()==259 and H.content()==1
    can=set(range(1,130))
    for p in (1000000021,1000000033,1000000087,1000000093,1000000097):
        degrees=frobenius(H,p)
        bits=1
        for d in degrees:bits|=bits<<d
        can={k for k in can if (bits>>k)&1}
        print('B4 Frobenius',p,degrees,'surviving degrees <=129',sorted(can),flush=True)
    assert not can
    print('B4 irreducible by direct Frobenius gcds',guard(),flush=True)

def C():
    primes=(1000000007,1000000009,2147352577,2145976321)
    data=json.loads(Path('mass_screen.json').read_text())
    assert set(data)=={'C2','C4a','C4b'}
    n=0
    for lab,rows in data.items():
        count=0
        for row in rows:
            if row['origin']=='open':continue
            K=fmpz_poly(row['mass_cube_polynomial'])
            Q=fmpz_poly(row['squarefree'])
            G=K.gcd(K.derivative())
            assert K==G*Q and Q.gcd(Q.derivative()).degree()==0
            for p in primes:
                k,q,g=(modpoly(z,p)for z in (K,Q,G))
                assert (k.degree(),q.degree(),g.degree())==(K.degree(),Q.degree(),G.degree())
                assert k==q*g!=(q+1)*g and k!=q*(g+1)
                assert k.gcd(k.derivative())*g.leading_coefficient()==g
                assert q.gcd(q.derivative()).degree()==0
            pts=[i for i in (2,-3,5,7,-11,13,-17,19,23) if K(i)][:3]
            assert len(pts)==3
            for i in pts:
                assert K(i)==Q(i)*G(i)!=(Q(i)+1)*G(i)
                assert K(i)!=Q(i)*(G(i)+1)
            if pts!=[2,-3,5]:print('nonzero test points',lab,row['factor'],pts)
            count+=1
        print(lab,'squarefree and repeated parts',count,'four full modular tests',primes,'three exact values and tamper OK')
        n+=count
    assert n==34
    print(guard(),'MASS SQUAREFREE PARTS VERIFIED')

if __name__=='__main__':
    print(guard(),flush=True)
    for part in sys.argv[1:] or ('B4','C'):{'B4':B4,'C':C}[part]()

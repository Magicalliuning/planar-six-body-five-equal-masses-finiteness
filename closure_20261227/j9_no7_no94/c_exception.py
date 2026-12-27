"""Exact residual fibres of the small possible parameter factors in orbit C."""
from c_mprobe import *
from flint import nmod_mpoly_ctx, fq_default_ctx, fq_default_poly_ctx
from torque import lower_shapes
from itertools import product,combinations
from crt_job import guard
HELD=(1000000007,1000000009)
def verify_mass(lab,h):
 k=masses(lab,h);n,d=mass(lab)
 assert k.degree()==h.degree()
 for z in (2,-3,5):
  assert k(z)==h.resultant(z*d-n)
  assert (k+1)(z)!=h.resultant(z*d-n)
 for p in HELD:
  R=nmod_mpoly_ctx.get(['t','z'],p)
  def cast(a):return R.from_dict({(i,0):int(v)%p for i,v in enumerate(a.coeffs())})
  a=cast(h).resultant(R.gen(1)*cast(d)-cast(n),0)
  b=R.from_dict({(0,i):int(v)%p for i,v in enumerate(k.coeffs())})
  assert a==b and a!=b+1
 return k,sturmpoly(k)
def qdiv(f,g,H):
 k,v,w=g.xgcd(H)
 assert k.degree()==0
 return (v*f)%H
def modq(f,z,p):
 return sum(int(a.numerator)*pow(int(a.denominator),-1,p)*pow(z,i,p) for i,a in enumerate(f.coeffs()))%p
def power_common(fs,h,lab,cause):
 H=fmpq_poly(h)
 if cause=='infinity':return 0,0,None
 if cause=='D0':
  # x^3=1. Recover the unique cube root of unity from a quadratic remainder.
  def folded(F,k):
   return [fmpq_poly(sum((j**k*F[j]for j in range(i,len(F),3)),fmpz_poly()))%H for i in range(3)]
  for F in fs:
   a,b,c=folded(F,0)
   if (b*b-a*c)%H:break
  lam=qdiv(c*c-a*b,b*b-a*c,H)
  assert not (lam**3-1)%H
  for f in fs:
   for j in (0,1):
    a,b,c=folded(f,j)
    assert not (a+lam*b+lam*lam*c)%H
  return 1,2,lam
 assert cause.startswith('isotropic')
 sign=-1 if cause[len('isotropic')]=='-' else 1
 t=fmpq_poly([0,1]);B=t*t
 A=B+(-1 if lab=='C4b' else 1)
 n,d=map(fmpq_poly,mass(lab))
 lam=qdiv(-sign*A**3*d,B**3*n,H)
 # (x^3-lam)^3 divides both via exact synthetic division in Q[t]/H.
 for F in fs:
  for j in range(3):
   V=[fmpq_poly(q)%H for q in F[j::3]]
   for i in range(3):
    r=V[-1];L=[r]
    for a in V[-2:0:-1]:
     r=(a+lam*r)%H;L.append(r)
    assert not (V[0]+lam*r)%H
    V=L[::-1]
 return 3,3,lam
def original(lab,t,p,lv):
 K=fq_default_ctx(p,6 if p%3==1 else 4,'r')
 P=fq_default_poly_ctx(K)
 X=P.gen()
 def cuberoots(a):
  rs=[v for v,i in (X**3-P([a])).roots()]
  assert len(rs)==3 and all(z**3==a for z in rs)
  return rs
 n,d=mass(lab)
 B=K(t)**2;C=K(-1 if lab=='C4b'else 1)
 M=K(int(n(t)%p))/K(int(d(t)%p))
 lam=K(lv);Y=C*(B+C-B*lam)
 vs=[K(1),lam,Y]
 assert all(v!=0 for v in vs) and all(v!=w for v,w in combinations(vs,2))
 roots=list(map(cuberoots,(M,lam,Y)))
 count=0
 for m,x,y in product(*roots):
  w=[-(B+C)/m,B,C]
  W=[a/w[0]for a in w]
  r=[K(1),x,y]
  assert not list(lower_shapes([m,K(1),K(1)],W,r))
  count+=1
 assert count==27
 return count
def fibre(lab,h,cause,fs):
 degrees=[exactdeg(F,h)for F in fs]
 k,j,lam=power_common(fs,h,lab,cause)
 ans=[]
 for p,t in smallroot(h,80):
  a,b=[spec(F,t,p)for F in fs]
  if a.degree()!=degrees[0]or b.degree()!=degrees[1]:continue
  g=a.gcd(b)
  if g.degree()!=k*j:continue
  if k:
   try:lv=modq(lam,t,p)
   except ValueError:continue
   X=nmod_poly([0,1],p)
   assert g==(X**k-lv)**j
   if k==3:
    assert original(lab,t,p,lv)==27
  ans.append((p,t,lv if k else None))
  if len(ans)==2:break
 assert len(ans)==2
 print(' fibre',degrees,'divisor (x^k-lambda)^j',k,j,'primes',ans,'original triples checked',54 if k==3 else 0,flush=True)
def main(lab):
 print(guard(),lab,'mass audit held',HELD,'evaluations 2,-3,5 + tamper',flush=True)
 fs=[readm(lab,i)for i in [0,3]]
 t=fmpz_poly([0,1])
 n,d=mass(lab)
 for h,e,c in catalogue(lab):
  if c=='open':continue
  k,num=verify_mass(lab,h)
  print(lab,c,h.degree(),e,'positive roots in mass cube',num,flush=True)
  if not num:continue
  if lab=='C2' and c=='special':
   assert k==(t-1)**2
   print(' equal mass -> B4');continue
  if lab=='C4b' and c=='w01':
   assert h==t*t+t-1 and not (n-d*(t+1)**3)%h
   assert not (t**2-1+(t+1)*t*t)%h
   print(' real t and positive mass -> W0=W1');continue
  fibre(lab,h,c,fs)
 print('SMALL CASES VERIFIED',lab,guard(),flush=True)
if __name__=='__main__':
 for l in sys.argv[1:]:main(l)

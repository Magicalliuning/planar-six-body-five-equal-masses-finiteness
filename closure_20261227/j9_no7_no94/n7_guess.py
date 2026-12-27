"""Discover small factors. Guesses are untrusted until n7_verify.py checks exact division."""
from crt_audit import *
from fractions import Fraction
def rr(n,M):
 k=math.isqrt(M//2)
 r0,r1=M,n;s0,s1=0,1
 while abs(r1)>k:
  q,r=divmod(r0,r1)
  r0,r1,s0,s1=r1,r,s1,s0-q*s1
 if s1==0 or abs(s1)>k or math.gcd(s1,r1)!=1:return None
 return Fraction(r1,s1)
def prim(vals):
 l=math.lcm(*(v.denominator for v in vals))
 return [int(l*v)for v in vals]
def main():
 md=json.loads(Path('crt7/params.json').read_text())
 A={};M=1
 guesses={}
 for i,p in enumerate(md['primes'][:32]):
  r=nmod_poly(np.fromfile('crt7/raw/%d.bin'%p,dtype='<u4').tolist(),p)
  fs={v:[int(t)for t in h.coeffs()] for h,v in r.factor_squarefree()[1] if v>1}
  if {k:len(a)-1 for k,a in fs.items()}!={24:1,284:1,948:2,15:3,6:5,3:6,4:6,8:24}:continue
  inv=pow(M,-1,p)
  for e,a in fs.items():
   if e not in A:A[e]=[0]*len(a)
   A[e]=[z+M*(((t-z)*inv)%p) for z,t in zip(A[e],a)]
  M*=p
  for e,a in A.items():
   if e in guesses:continue
   v=[rr(z,M)for z in a]
   if None not in v:
    cand=prim(v)
    if all(abs(a).bit_length()*2+30<M.bit_length() for a in cand):
     print(i,e,cand,flush=True)
     guesses[e]=cand
  if len(guesses)==len(A):break
 assert len(guesses)==8
 Path('n7_factors.json').write_text(json.dumps(guesses,sort_keys=True,indent=1))
if __name__=='__main__':main()

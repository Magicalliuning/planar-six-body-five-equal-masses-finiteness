"""Find rational coordinates over Q[b]/(H) by modular reconstruction.
All output is provisional. n7_verify.py proves it independently.
"""
from n7_probe import *
from n7_guess import rr
def combineCRT(a,A,v,mod):
 g,inv,_=A.xgcd(mod)
 assert g.degree()==0
 return a+A*((v-a)*inv%mod)
def guess(p,Hs,rs,J):
 C=[rows(r,p)for r in rs]
 for H in Hs:
  Cbar=nmod_poly([],p);Tbar=Cbar;P=nmod_poly([1],p)
  H0=modpoly(H,p)
  assert H0.degree()==H.degree()
  for f,d in H0.factor()[1]:
   assert d==1
   K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(v)for v in f.coeffs()]),check_modulus=False)
   Q=fq_default_poly_ctx(K)
   def lift(t):return K([int(k)for k in (t%f).coeffs()])
   def lower(t):return nmod_poly([int(k)for k in t.to_list()],p)%f
   E=[Q([lift(x)for x in r])for r in C]
   g=E[0].gcd(E[1]).gcd(E[2])
   deg=g.degree()
   assert deg in (1,2)
   z=-g[deg-1]/deg
   assert g==(Q.gen()-Q([z]))**deg
   cb=lower(z)
   Cbar=combineCRT(Cbar,P,cb,f)
   bb=lift(nmod_poly([0,1],p))
   def spec(R):
    vals=[K(0)]*(int(R.degrees()[1])+1)
    for (_,i,j,k),a in R.terms():vals[i]+=int(a)*bb**j*z**k
    return Q(vals)
   F=[spec(r)for r in J]
   t=F[0].gcd(F[1]).gcd(F[2]).gcd(F[3])
   assert t.degree()==1
   Tbar=combineCRT(Tbar,P,lower(-t[0]),f)
   P*=f
  yield [int(R[i])for R in (Cbar,Tbar)for i in range(H.degree())]
def main():
 print(guard())
 rs=load7()
 Hs=[H for e,H in exc() if e in (3,4,6,8)]
 J,_=system()
 A=[[0]*(2*H.degree())for H in Hs];M=1
 for i,p in enumerate(primes(2,1550000001)):
  vv=list(guess(p,Hs,rs,J))
  inv=pow(M,-1,p)
  A=[[z+M*(((v-z)*inv)%p)for z,v in zip(a,u)]for a,u in zip(A,vv)]
  M*=p
  done=True
  D={}
  for H,a in zip(Hs,A):
   r=[rr(t,M)for t in a]
   if None in r or any(2*max(abs(t.numerator).bit_length(),t.denominator.bit_length())+28>M.bit_length() for t in r):
    done=False;continue
   D[str(H)]=[[str(t)for t in r[:H.degree()]],[str(t)for t in r[H.degree():]]]
  print(i,p,'bits',M.bit_length(),'guesses',len(D),flush=True)
  if done:
   Path('n7_coordinates.json').write_text(json.dumps(D,sort_keys=True,indent=1));return
  assert i<64
if __name__=='__main__':main()

from c_catalogue import *
from c_mnorm import readm
from flint import fmpq_poly
from itertools import count
def smallroot(h,lim=1):
 n=0
 for p in count(1000000021,2):
  if not fmpz(p).is_prime()or not h.leading_coefficient()%p:continue
  q=nmod_poly([int(z)%p for z in h.coeffs()],p)
  for t,e in q.roots():
   if e==1:
    yield p,int(t)
    n+=1;break
  if n==lim:break
def needed(lab):
 for h,e,c in catalogue(lab):
  if c=='open' or c in ('special','w01','w02'):continue
  if not sturmpoly(masses(lab,h)):continue
  yield h,e,c
def spec(G,t,p):return nmod_poly([int(g(t)%p)for g in G],p)
def exactdeg(G,h):
 H=fmpq_poly(h)
 return max(j for j in range(len(G))if fmpq_poly(G[j])%H)
def probe(lab):
 print(lab,flush=True)
 fs=[readm(lab,i)for i in (0,3)]
 for h,e,c in needed(lab):
  degs=[exactdeg(F,h) for F in fs]
  for p,t in smallroot(h):
   f,g=[spec(F,t,p)for F in fs]
   k=f.gcd(g)
   X=nmod_poly([0,1],p)
   print(lab,h.degree(),c,'deg',degs,[f.degree(),g.degree()],'p,t',p,t,'gcd',k.degree(),str(k.factor())[:350],flush=True)
   A=(t*t+(-1 if lab=='C4b'else 1))%p;B=t*t%p
   n,d=mass(lab); M=int(n(t))*pow(int(d(t)),-1,p)%p
   D=(-A**3)*pow(M*B**3,-1,p)%p
   print('projection',[(i,k.gcd(X**3-i).degree())for i in (0,1,D,p-D,A*pow(B,-1,p)%p)],flush=True)
if __name__=='__main__':
 for l in sys.argv[1:]:probe(l)

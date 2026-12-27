"""Small determinant, specialization, NTT, extension and negative tests."""
from c_modscan import enable_grid
from c_reference import evaluate_plain,HELD
from c_eval import data,do,degs,cf,modarray,Ucoeff,candidates
from c_bounds import pairbounds
from c_system import ctx4,x,v,u
from crt_job import guard
from fastres import bounds, primes, nttsize, ntteval, evaluate
from flint import fmpz_mat,fmpz_poly,nmod_poly,fmpz
import random,sys
rng=random.Random(20261227)
def determinant(f,g,m,n):
 rows=[]
 for k,a in ((n,f),(m,g)):
  for j in range(k):
   rows.append([0]*j+a[::-1]+[0]*(k-1-j))
 return int(fmpz_mat(rows).det())
def bivar():
 print(guard(),'test fixed-degree Sylvester including drops and zero butterflies',flush=True)
 for m,n in [(1,1),(1,3),(4,2),(7,7),(3,6),(7,4)]:
  for job in range(5):
   def generate(d,top):
    a=0*x
    for i in range(d+1):
     h=sum(rng.randint(-2,2)*v**j for j in range(5))+(i+1)
     a+=x**i*h
    return a*top+x**d*(v-1)*(v-2)*top
   F=generate(m,(v-1) if job in (1,3) else 1)
   G=generate(n,(v-1) if job in (2,3) else 1)
   if job==4:
    F=F*(v-1)+1
    G=G*(v-1)+x*(v-2)
   if m!=F.degrees()[-2] or n!=G.degrees()[-2]:raise ValueError('test degrees')
   H=F.resultant(G,2)
   bd=bounds(F,G)
   assert bd[0]>=0
   for z0 in (1,2,3,-5):
    def evalx(f,d):
     a=[0]*(d+1)
     for (r,s,i,j),t in f.terms():a[i]+=int(t)*z0**j
     return a
    assert determinant(evalx(F,m),evalx(G,n),m,n)==H(0,0,0,z0)
   for p in (next(primes(nttsize(F,G,bd))),*HELD):
    if (p-1)%nttsize(F,G,bd):continue
    a=ntteval(F,G,p,bd)
    b=evaluate(F,G,p,bd)
    H0=nmod_poly([int(H[(0,0,0,k)])%p for k in range(bd[0],bd[1]+1)],p)
    assert a==b==H0 and a+1!=b
 print(guard(),'30 bivariate cases vs explicit matrices OK',flush=True)
def cubic():
 enable_grid()
 for label in ['C2','C4a','C4b']:
  co=Ucoeff(label)
  w=sum(z*v**k for k,z in enumerate(co))
  for m,n in [(3,5),(4,3),(4,4)]:
   def make(d):
    h=sum(rng.randint(-2,2)*x**j*u**i*v**k for i in range(3)for j in range(d)for k in range(4))
    return h+x**d*(v-3)*(v+2*u**2)
   F,G=make(m),make(n)
   g=F.resultant(G,2)%(u**3-w)
   a,b=data(F),data(G)
   lo,hi,_,_=pairbounds(degs(label,a),degs(label,b))
   assert all(lo<=k<=hi and r==0 and i<3 and j==0 for (r,i,j,k),z in g.terms())
   for p in (next(candidates()),)+HELD:
    s=do(label,a,b,p,lo,hi)
    t=evaluate_plain(label,a,b,p,lo,hi)
    assert (s==t).all()
    for i,z in enumerate(modarray(s,p)):
     q=nmod_poly([int(g[(0,i,0,k)])%p for k in range(lo,hi+1)],p)
     assert q==z and q!=z+1
  print(guard(),label,'3 cubic instances on 3 primes vs exact multivariate determinant OK',flush=True)
if __name__=='__main__':
 assert __debug__
 bivar()
 cubic()
 print(guard(),'KERNEL TESTS PASSED',flush=True)

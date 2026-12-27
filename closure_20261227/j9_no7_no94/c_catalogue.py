"""Candidate factors for the *first* norm, including full powers even when
the second projection has a smaller exponent. These claims must pass exact
integer polynomial division before use."""
from flint import fmpz_poly,nmod_poly,fmpz
from pathlib import Path
import json,math,sys
def catalogue(label):
 t=fmpz_poly([0,1])
 A=json.loads(Path('cdiag',label+'_exact.json').read_text())
 def pick(k,lo):
  return [fmpz_poly(a)for a,e in A[k]if len(a)>lo]
 def add(q,e,cause):
  for z,r in q.factor()[1]:
   assert z.factor()==(1,[(z,1)])
   assert all(z!=q for q,j,c in out),z
   out.append((z,r*e,cause))
 out=[]
 if label=='C4a':
  for q,e in [(t,4680),(t-1,2640),(t+1,7392),(t*t+1,8226)]:add(q,e,'open')
  add(t*t+t+1,96,'special')
  add(pick('w01',6)[0],304,'w01')
  add(pick('w02',6)[0],840,'w02')
 elif label=='C2':
  for q,e in [(t,4736),(t-1,7240),(t+1,8458),(t*t+1,6392)]:add(q,e,'open')
  add(t*t+t+1,1205,'special')
  add(pick('w01',3)[0],246,'w01')
  add(pick('w02',3)[0],850,'w02')
 else:
  for q,e in [(t,6036),(t-1,7728),(t+1,1152),(t*t+1,2568)]:add(q,e,'open')
  add(t*t+2*t+2,252,'special')
  add(t*t+t-1,304,'w01')
  add(t*t-t+1,422,'w01')
  add(t**4-2*t**3+t**2+1,840,'w02')
 add(fmpz_poly([1,0,3 if label=='C4b' else -3,0,33,0,61 if label=='C4b'else -61,0,33,0,3 if label=='C4b'else -3,0,1]),12,'infinity')
 for k in A:
  if k.startswith('isotropic'):
   for q in pick(k,4):add(q,36,k)
 for q in pick('D0',10):add(q,8,'D0')
 return out
def mass(lab):
 t=fmpz_poly([0,1])
 if lab=='C4b':return (1+t)**3*(1-t),t**2
 return (1 if lab=='C4a'else -1)*(1+t**2)*(1+t)**2,t**2
def sturmpoly(h):
 from flint import fmpq_poly
 seq=[fmpq_poly(h),fmpq_poly(h.derivative())]
 while seq[-1].degree()>0:
  r=-(seq[-2]%seq[-1])
  if not r:break
  seq.append(r)
 def changes(A):
  s=[int(a>0)for a in A if a]
  return sum(a!=b for a,b in zip(s,s[1:]))
 return changes([a[0]for a in seq])-changes([a.leading_coefficient()for a in seq])
def masses(label,h):
 from flint import fmpz_mpoly_ctx
 n,d=mass(label)
 R=fmpz_mpoly_ctx.get(['t','z']);t,z=R.gens()
 def convert(a):return R.from_dict({(j,0):k for j,k in enumerate(a.coeffs())})
 P=convert(h).resultant(z*convert(d)-convert(n),0)
 k=fmpz_poly([int(P[(0,j)])for j in range(int(P.degrees()[1])+1)])
 assert k and k.degree()==h.degree()
 for a in (2,-3,5):assert k(a)==h.resultant(a*d-n)
 return k
def status(lab):
 import numpy as np
 p=4293230593
 for h,e,c in catalogue(lab):
  a=nmod_poly([int(z)%p for z in h.coeffs()],p)
  r=nmod_poly(np.load(f'cdiag/{lab}_{p}_3_e{e}.npy').tolist(),p)
  assert not r%a,(a,e,c)
  if c=='open':continue
  k=masses(lab,h)
  n=sturmpoly(k)
  print(lab,e,c,h.degree(),'positive',n,'mass',str(k.factor())[:140]if h.degree()<8 else '-',flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:status(lab)

"""Exploratory norm projections and diagnostic factors. A degree sample alone proves nothing."""
from ccrt import *
import c_eval
def enable_grid():
 Cset=ct.CDLL('./libgrid.so')
 Cset.cresult.argtypes=c_eval.C.cresult.argtypes
 c_eval.C=Cset
def fetch(label,i,p,reuse=True,verbose=True):
 f=Path('cdiag')/f'{label}_{i}_{p}.npy';f.parent.mkdir(exist_ok=True)
 if i==3 and (Path('crt'+label)/f'raw/{p}.bin').exists():
  a=np.fromfile('crt'+label+f'/raw/{p}.bin',dtype='<u4').reshape(3,-1)
 elif reuse and (Path('crt'+label)/f'extra/G{i}_{p}.bin').exists():
  a=np.fromfile(Path('crt'+label)/f'extra/G{i}_{p}.bin',dtype='<u4').reshape(3,-1)
 elif reuse and f.exists():a=np.load(f)
 else:
  F,G,md=cfg(label,i)
  if i==2 and p==4293230593 and label=='C4a':
   a=np.load('test_C4a_2.npy')
  else:a=do(label,F,G,p,md['lo'],md['hi'],verbose)
  assert a.shape==(3,md['hi']-md['lo']+1)
  quick(label,F,G,p,md['lo'],a)
  np.save(f,a)
 return modarray(a,p)
def desc(h):
 p=h.modulus()
 return [int(v)if int(v)*2<=p else int(v)-p for v in h.coeffs()]
def report(label,p,idx=(3,2),full=False):
 enable_grid()
 t=time.monotonic()
 g=None
 for i in idx:
  A=fetch(label,i,p)
  r=norm(A,p,nmod_poly(Ucoeff(label),p))
  g=r if g is None else g.gcd(r)
  print(guard(),label,p,i,'degrees',[w.degree()for w in A],r.degree(),g.degree(),flush=True)
  if i!=idx[-1] and not full:continue
  for q,j in g.factor_squarefree()[1]:
   print('sqf',j,q.degree(),end=' ',flush=True)
   if q.degree()<110:
    print([(f.degree(),desc(f)if f.degree()<=8 else None) for f,k in q.factor()[1]],flush=True)
   else:print('reciprocal',q.reverse()==q*q[0],flush=True)
   np.save(f'cdiag/{label}_{p}_{i}_e{j}',np.array([int(z)for z in q.coeffs()],dtype='<u4'))
 print('elapsed',time.monotonic()-t,flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:report(lab,4293230593,(3,2),True)

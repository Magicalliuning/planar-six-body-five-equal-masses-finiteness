"""Recompute the auxiliary projection by plain FLINT evaluation. Save the
all-root polynomial for each prime. Its degree is checked again after exact CRT.
"""
from c_project import *
from c_ring import polylist
def second_proj(lab,primes,compute):
 print(guard(),lab,'auxiliary',primes,flush=True)
 f,g,md=cfg(lab,2)
 lo=md['lo'];hi=md['hi']
 print('G2 bound',lo,hi,hi-lo+4,flush=True)
 for p in primes:
  guard()
  path=extra(lab,2,p)
  if compute:
   a=evaluate_plain(lab,f,g,p,lo,hi)
   if path.exists():assert np.array_equal(read_vector(path,p,hi-lo+1),a)
   else:a.tofile(path)
  a=read_vector(path,p,hi-lo+1)
  quick(lab,f,g,p,lo,a)
  print('verified',path,digest(path),flush=True)
  H=preliminary(lab,p)
  fn=Path(f'cdiag/{lab}_{p}_2_e1.npy')
  if fn.exists():assert np.array_equal(np.load(fn),polylist(H))
  else:np.save(fn,polylist(H))
  assert H[0]!=0 and H.degree()<p
  print('all-root modulus',fn,digest(fn),flush=True)
if __name__=='__main__':
 for lab in sys.argv[2:]:
  sel={'base':(MAIN,),'extra':HELD,'all':(MAIN,)+HELD,'verify':(MAIN,)+HELD}
  second_proj(lab,sel[sys.argv[1]],sys.argv[1]!='verify')

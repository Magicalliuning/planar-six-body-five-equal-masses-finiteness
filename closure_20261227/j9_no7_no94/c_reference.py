if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
"""Full independent held-out-prime replay using plain integer v points,
FLINT resultants and FLINT interpolation. The pre-bound CRT uses none of these primes.
"""
from ccrt import *
import itertools
HELD=tuple(itertools.islice(candidates(2**31-1),2))
def evaluate_plain(label,F,G,p,lo,hi):
 c=ct.CDLL('./libcref.so')
 c.ccheck.argtypes=[sz,sz,up,sz,up,sz,sz,up,sz,sz,sz,sz,up,up]
 w=next(a for a in (pow(k,(p-1)//3,p)for k in range(2,2000))if a!=1)
 U=np.array([a%p for a in Ucoeff(label)],dtype=np.uint64)
 f,g=arr(F,p),arr(G,p)
 n=hi-lo+4
 a=np.zeros((3,n),dtype=np.uint64)
 r=np.zeros(4,dtype=np.uint64)
 t=time.monotonic()
 h=c.ccheck(p,w,U.ctypes.data,len(U)-1,f.ctypes.data,F[0],F[1],g.ctypes.data,G[0],G[1],n,lo,a.ctypes.data,r.ctypes.data)
 assert h==0 and not a[:,-3:].any()and a.any()
 a=a[:,:-3].astype(np.uint32)
 z=quick(label,F,G,p,lo,a)
 print(guard(),label,'independent',p,'n',n,'last t, CPU us',r.tolist(),'quick',z,'wall',round(time.monotonic()-t,3),flush=True)
 return a
def held(label,idx=3):
 F,G,md=cfg(label,idx)
 folder=Path('crt'+label)/'extra';folder.mkdir(exist_ok=True)
 assert not set(md['primes']).intersection(HELD)
 for p in HELD:
  print(guard(),label,idx,'start check',p,flush=True)
  assert fmpz(p).is_prime()and p>md['hi']+10
  h=evaluate_plain(label,F,G,p,md['lo'],md['hi'])
  file=folder/f'G{idx}_{p}.bin';h.tofile(file)
  print('file',file,digest(file),flush=True)
if __name__=='__main__':
 print('HELD',HELD,flush=True)
 for lab in sys.argv[2:]:held(lab,int(sys.argv[1]))

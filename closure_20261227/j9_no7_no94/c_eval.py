if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
from c_system import *
from c_bounds import dual,pairbounds
from fastres import ct,up,sz,np,primes,summary
from math import isqrt
C=ct.CDLL('./libcfast.so')
C.cresult.argtypes=[sz,sz,sz,up,sz,up,sz,up,sz,sz,up,sz,sz,sz,sz,up,up]
def Ucoeff(label):
 if label=='C4b':return [0,1,-1]
 return [0]+[k*(1 if label=='C4a'else -1)for k in (1,2,2,2,1)]
def cf(label,i):
 f=read_sparse(Path('cgen')/saved(label,i,'K' if label=='C2' else 'N'))
 if label=='C4b':
  # z=v-1 keeps U quadratic with low coefficients; v=1 was already excluded.
  pairs={}
  for (_,i,j,k),a in f.terms():pairs.setdefault((i,j),[0]*256)[k]=a
  coeff={}
  X=fmpz_poly([1,1])
  for (i,j),A in pairs.items():
   for k,a in enumerate(fmpz_poly(A)(X).coeffs()):
    if a:coeff[0,i,j,k]=a
  H=ctx4.from_dict(coeff)
  for t0 in (2,-1,5):assert f(0,3,t0,1+t0)==H(0,3,t0,t0)
  return H
 return f
def data(f):
 a,b=map(int,f.degrees()[-2:])
 return (a,b,[(i,j,k,int(v))for (_,i,j,k),v in f.terms()])
def arr(f,p):
 a,b,L=f
 h=np.zeros((a+1,3,b+1),dtype=np.uint64)
 for i,j,k,v in L:h[j,i,k]=v%p
 return h
def degs(label,f):
 co=Ucoeff(label)
 r=next(i for i in range(1,20) if i**3>=sum(map(abs,co)))
 n,d,terms=f
 a=[-10**7]*(n+1);b=a.copy();w=[0]*(n+1)
 for i,j,k,z in terms:
  a[j]=max(a[j],3*k+(len(co)-1)*i)
  b[j]=max(b[j],-3*k-i)
  w[j]+=abs(z)*r**i
 return n,a,b,sum(k*k for k in w)
def candidates(start=2**32-1):
 for p in primes(32768,start):
  if p%9 in [4,7]:yield p
def do(label,F,G,p,lo,hi,verbose=False):
 t=time.monotonic()
 W=next(a for a in (pow(k,(p-1)//32768,p) for k in range(2,1000)) if pow(a,16384,p)==p-1)
 om=next(a for a in (pow(k,(p-1)//3,p)for k in range(2,1000)) if a!=1)
 vals={}
 for k in range(1,50):
  vals.setdefault(pow(k,32768,p),k)
  if len(vals)==6:break
 assert len(vals)==6
 shifts=np.array(list(vals.values()),dtype=np.uint64)
 U=np.array([v%p for v in Ucoeff(label)],dtype=np.uint64)
 length=hi-lo+4
 ff,gg=arr(F,p),arr(G,p)
 out=np.zeros((3,length),dtype=np.uint64);tim=np.zeros(3,dtype=np.uint64)
 d=C.cresult(p,W,om,shifts.ctypes.data,len(shifts),U.ctypes.data,len(U)-1,ff.ctypes.data,F[0],F[1],gg.ctypes.data,G[0],G[1],length,lo,out.ctypes.data,tim.ctypes.data)
 if verbose:print('perf',p,d,'cpu_us',tim.tolist(),'wall',time.monotonic()-t,'last',out[:,-3:].tolist(),flush=True)
 assert d>=0 and not out[:,-3:].any()
 return out[:,:-3].astype(np.uint32)
def norm(A,p,U):
 a,b,c=A
 return a**3+U*b**3+(U*U)*c**3-3*U*a*b*c
def modarray(a,p):
 return [nmod_poly(r.tolist(),p)for r in a]
def check(label,F,G,p,lo,R):
 co=Ucoeff(label)
 for z in (2,-3,5,-7,11,13,17,23,29,35):
  t=sum(k*z**i for i,k in enumerate(co))%p
  if not t:continue
  h=pow(t,(2*p+1)//9 if p%9==4 else (p+2)//9,p)
  if h**3%p!=t:continue
  def spec(V):
   arr=[0]*(V[0]+1)
   pw=[pow(z,i,p)for i in range(V[1]+1)]
   for i,j,k,a in V[2]:arr[j]=(arr[j]+a*pw[k]*h**i)%p
   return nmod_poly(arr,p)
  f,g=spec(F),spec(G)
  if f.degree()!=F[0] or g.degree()!=G[0]:continue
  assert int(f.resultant(g))==pow(z,lo,p)*sum(int(fmp(z))*h**i for i,fmp in enumerate(R))%p
  return z
 raise ValueError(('no test v',p))
if __name__=='__main__':
 label=sys.argv[1];f=data(cf(label,0));p=next(candidates())
 for idx,i in enumerate(map(int,sys.argv[2:])):
  g=data(cf(label,i))
  lo,hi,L,H=pairbounds(degs(label,f),degs(label,g))
  print(label,i,'bounds',lo,hi,L,H,flush=True)
  a=do(label,f,g,p,lo,hi,True);A=modarray(a,p)
  np.save(f'test_{label}_{i}',a)
  print('check',check(label,f,g,p,lo,A))
  R=norm(A,p,nmod_poly(Ucoeff(label),p))
  print('norm',R.degree(),'low',next(k for k,z in enumerate(R.coeffs())if z),flush=True)
  if not idx:common=R
  else:common=common.gcd(R)
  print('gcd',common.degree(),flush=True)
  summary(common)


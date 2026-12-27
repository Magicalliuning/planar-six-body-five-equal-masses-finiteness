"""Optional discovery of x(t) by an FFT-interpolated first subresultant.
No coefficient of this auxiliary calculation is trusted by verification.
"""
from c_ring import *
from c_bounds import linear_sum_assignment
import c_eval
C=ct.CDLL('./libsub.so')
C.cresult.argtypes=c_eval.C.cresult.argtypes
def sub(label,F,G,p,lo,hi,start=2,verbose=True):
 t=time.monotonic()
 W=next(a for a in (pow(k,(p-1)//32768,p) for k in range(2,1000)) if pow(a,16384,p)==p-1)
 om=next(a for a in (pow(k,(p-1)//3,p)for k in range(2,1000)) if a!=1)
 vals={}
 for k in range(start,start+60):
  vals.setdefault(pow(k,32768,p),k)
  if len(vals)==6:break
 assert len(vals)==6
 shifts=np.array(list(vals.values()),dtype=np.uint64)
 U=np.array([v%p for v in Ucoeff(label)],dtype=np.uint64)
 length=hi-lo+4
 ff,gg=arr(F,p),arr(G,p)
 out=np.zeros((6,length),dtype=np.uint64);tim=np.zeros(3,dtype=np.uint64)
 d=C.cresult(p,W,om,shifts.ctypes.data,len(shifts),U.ctypes.data,len(U)-1,ff.ctypes.data,F[0],F[1],gg.ctypes.data,G[0],G[1],length,lo,out.ctypes.data,tim.ctypes.data)
 if verbose:print('perf',p,d,'cpu_us',tim.tolist(),'wall',time.monotonic()-t,'last',out[:,-3:].tolist(),flush=True)
 if d==-9:return None
 assert d>=0 and not out[:,-3:].any()
 return out[:,:-3].astype(np.uint32)

def subdual(U,V,drop):
 m=len(U)-1;n=len(V)-1
 D=np.full((m+n-2,m+n-1),-10**7,dtype=np.int64)
 for t,k,a in [(0,n-1,U),(n-1,m-1,V)]:
  for i in range(k):D[t+i,i:i+len(a)]=a
 D=np.delete(D,drop,axis=1)
 ii,jj=linear_sum_assignment(D,maximize=True)
 assert np.min(D[ii,jj])>-10**7
 W=D-D[ii,jj,None];u=np.zeros(m+n-2,dtype=np.int64)
 for _ in range(m+n):
  v=np.maximum(u,(W+u[jj,None]).max(axis=0))
  if (u==v).all():break
  u=v
 row=D[ii,jj]-u[jj]
 assert (D<=row[:,None]+u).all()
 return int(row.sum()+u.sum())

def candidate(lab,p):
 H=geth(lab,p,2,1)
 R=Ring(H);A=fetch(lab,3,p)
 U=R.red(nmod_poly(Ucoeff(lab),p))
 u=R.rescue(*[a%H for a in A],U,'u')
 f,g=data(cf(lab,0)),data(cf(lab,3))
 m,a,b,_=degs(lab,f);n,c,d,_=degs(lab,g)
 lo=min(-subdual(b,d,j)//3 for j in (0,1))
 hi=max(subdual(a,c,j)//3 for j in (0,1))
 print(guard(),lab,p,lo,hi,hi-lo+4,flush=True)
 assert hi-lo+4<32768
 for k in [2,10,30,60]:
  w=sub(lab,f,g,p,lo,hi,k)
  if w is not None:break
 assert w is not None
 B=[z%H for z in modarray(w,p)]
 a,b0=[R.red(B[j]+B[j+1]*u+B[j+2]*R.mul(u,u))for j in [0,3]]
 x=R.div(-a,b0,'subres')
 np.save(f'cdiag/{lab}_{p}_x1.npy',polylist(x))
 print(guard(),'candidate',lab,x.degree(),flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:candidate(lab,4293230593)

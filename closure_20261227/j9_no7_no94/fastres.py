if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
import ctypes as ct
import numpy as np
from scipy.optimize import linear_sum_assignment
from flint import *
import time,sys
ctx.threads=1
fl=ct.CDLL('libflint.so.22',mode=ct.RTLD_GLOBAL)
fast=ct.CDLL('./libfastres.so')
up=ct.c_void_p
sz=ct.c_long
fast.bivar.argtypes=[sz,sz,up,up,sz,sz,up,sz,sz,up,up,sz]
def array(f,p):
 a=np.zeros(tuple(int(i)+1 for i in f.degrees()[-2:]),dtype=np.uint64)
 for e,c in f.terms(): a[e[-2:]]=int(c)%p
 return a
def bounds(f,g):
 # For each sign maximize the Sylvester assignment. Coefficients absent are -infinity.
 m,n=[int(a.degrees()[-2]) for a in (f,g)]
 db=[]
 for sign in (-1,1):
  D=np.full((m+n,m+n),-10**7,dtype=np.int64)
  for t,k,a,deg in [(0,n,f,m),(n,m,g,n)]:
   c=np.full(deg+1,-10**7,dtype=np.int64)
   for e,l in a.terms():
    i,j=e[-2:];c[i]=max(c[i],sign*j)
   for i in range(k):D[t+i,i:i+deg+1]=c
  ii,jj=linear_sum_assignment(D,maximize=True)
  assert np.min(D[ii,jj])>-10**7
  # Exact integer dual from longest paths in the residual graph.
  W=D-D[ii,jj,None]
  u=np.zeros(m+n,dtype=np.int64)
  for _ in range(m+n):
   v=np.maximum(u,(W+u[jj,None]).max(axis=0))
   if (u==v).all():break
   u=v
  row=D[ii,jj]-u[jj]
  assert (D<=row[:,None]+u).all()
  db.append(int((row.sum()+u.sum())*sign))
 return db
def evaluate(f,g,p,bd=None,debug=False):
 t=time.monotonic()
 lo,hi=bd or bounds(f,g)
 n=hi-lo+1+3
 F,G=array(f,p),array(g,p)
 xx=np.arange(2,2+n,dtype=np.uint64)
 out=np.zeros(n,dtype=np.uint64);raw=out.copy()
 if debug:print('eval',p,lo,hi,'time',time.monotonic()-t)
 s=fast.bivar(p,n,xx.ctypes.data,F.ctypes.data,*[v-1 for v in F.shape],G.ctypes.data,*[v-1 for v in G.shape],out.ctypes.data,raw.ctypes.data,lo)
 assert not s and not out[-3:].any(),(s,out[-3:])
 r=nmod_poly([int(i) for i in out],p)
 for i in (0,1,n//2,n-1):assert int(r(int(xx[i])))==int(raw[i])
 if debug:print('result',r.degree(),lo,hi,time.monotonic()-t)
 return r
def summary(r):
 print('degree',r.degree(),'sqf',[(h.degree(),k) for h,k in r.factor_squarefree()[1]])
def showf(r):
 print([(str(h) if h.degree()<=4 else h.degree(),e) for h,e in r.factor()[1]])
if __name__=='__main__':
 from probe_b import build
 p=1000000007
 if sys.argv[1]=='B':
  fs=build(False)[0]
 else:
  from n7sym import get
  fs=[get(f'r7_{i}.txt') for i in range(3)]
  fs=[z//z.term_content() for z in fs]
  if sys.argv[1]=='7c':
   fs=[f.compose(*[f.context().gen(i) for i in (0,1,3,2)]) for f in fs]
 for i in range(1,len(fs)):
  r=evaluate(fs[0],fs[i],p,debug=True);summary(r)
  if i==1:g=r
  else:g=g.gcd(r);print('gcd');summary(g)
 showf(g)


fast.bntt.argtypes=[sz,sz,sz,up,sz,sz,up,sz,sz,up,sz]
def primes(n,start=2**32-1):
 for i in range((start-1)//n,0,-1):
  p=1+i*n
  if fmpz(p).is_prime():yield p
def nttsize(f,g,bd):
 return 1<<int(max(bd[1]-bd[0]+2,int(f.degrees()[-1]),int(g.degrees()[-1]))).bit_length()
def ntteval(f,g,p,bd,return_array=False):
 n=nttsize(f,g,bd)
 assert (p-1)%n==0
 w=next(a for a in (pow(i,(p-1)//n,p)for i in range(2,2000)) if pow(a,n//2,p)==p-1)
 F,G=array(f,p),array(g,p)
 out=np.zeros(n,dtype=np.uint64)
 s=fast.bntt(p,n,w,F.ctypes.data,*[v-1 for v in F.shape],G.ctypes.data,*[v-1 for v in G.shape],out.ctypes.data,bd[0])
 assert not s and not out[bd[1]-bd[0]+1:].any(),(s,n,bd,p)
 if return_array:return out[:bd[1]-bd[0]+1].astype(np.uint32)
 return nmod_poly(out.tolist(),p)


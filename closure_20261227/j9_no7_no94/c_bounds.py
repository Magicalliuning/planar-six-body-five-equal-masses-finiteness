if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
from c_system import *
from fastres import linear_sum_assignment,np
from math import isqrt
def dual(U,V):
 m=len(U)-1;n=len(V)-1
 D=np.full((m+n,m+n),-10**7,dtype=np.int64)
 for t,k,a in [(0,n,U),(n,m,V)]:
  for i in range(k):D[t+i,i:i+len(a)]=a
 ii,jj=linear_sum_assignment(D,maximize=True)
 assert np.min(D[ii,jj])>-10**7
 W=D-D[ii,jj,None];u=np.zeros(m+n,dtype=np.int64)
 for _ in range(m+n):
  v=np.maximum(u,(W+u[jj,None]).max(axis=0))
  if (u==v).all():break
  u=v
 row=D[ii,jj]-u[jj]
 assert (D<=row[:,None]+u).all()
 return int(row.sum()+u.sum())
def support(label,F):
 U=chart(label)[-1]
 e=max(j for (*_,j),a in U.terms())
 q=min(j for (*_,j),a in U.terms())
 l=sum(abs(int(a))for a in U.coeffs())
 r=next(i for i in range(1,10) if i**3>=l)
 n=int(F.degrees()[2])
 high,low,W=[-10**7]*(n+1),[-10**7]*(n+1),[0]*(n+1)
 for (_,i,j,k),a in F.terms():
  high[j]=max(high[j],3*k+e*i)
  low[j]=max(low[j],-3*k-q*i)
  W[j]+=r**i*abs(int(a))
 return n,high,low,sum(w*w for w in W)
def pairbounds(f,g):
 m,u,a,w=f;n,v,b,z=g
 lo=-dual(a,b)//3;hi=dual(u,v)//3
 return lo,hi,hi-lo+1,isqrt(w**n*z**m).bit_length()
if __name__=='__main__':
 os.chdir('cgen')
 for label in sys.argv[1:]:
  fs=[support(label,load(label,i)) for i in range(4) if saved(label,i).exists()]
  print(label,[pairbounds(fs[0],t)for t in fs[1:]])


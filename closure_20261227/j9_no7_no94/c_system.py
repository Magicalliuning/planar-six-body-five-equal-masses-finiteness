if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
"""C2 / C4 incidence. Coordinates y^3=Y, u^3=U monic over Z[x,v]."""
from flint import *
import time,sys,os
from pathlib import Path
ctx.threads=1
ctx4=fmpz_mpoly_ctx.get(['y','u','x','v'])
y,u,x,v=ctx4.gens()
one=v**0
def inf(f):
 return [tuple(int(i)for i in f.degrees()),len(f),max((int(abs(z)).bit_length()for z in f.coeffs()),default=0)]
def chart(label):
 # m=mN/mD, w=(-A/m, B, C); for A/C2 exchange the unit wings
 if label in ['C2','C4a']:
  B,C=v*v,one
  mN,mD=u,v
  U=(1 if label=='C4a' else -1)*(1+v*v)*v*(1+v)**2
 elif label=='C4b':
  B,C=(v-1)**2,-one
  mN,mD=u*v,v-1
  U=(2-v)*(v-1)
 else:raise ValueError
 A=B+C
 Y=C*(A-B*x**3)
 return A,B,C,mN,mD,Y,U
class Incidence:
 def __init__(self,label,verbose=True):
  self.label=label;self.verbose=verbose
  self.tt=time.monotonic()
  A,B,C,n,d,self.Y,self.U=chart(label)
  self.Py=y**3-self.Y;self.Pu=u**3-self.U
  self.guards=v*(v-1)*(v+1)*A*B*self.U
  self.A=A;self.B=B;self.C=C
  # U0,U1,U2 clear w_i r_i^2 denominators, then multiply by d
  a0=-n*B*C*x*x*y*y
  a1=d*A*C*y*y
  a2=d*A*B*x*x
  # D is (M <q,U> - <1,q><1,U>)/(x^3-1) times common denominator C*d.
  self.D=self.red(C*((n+2*d)*(C*a1-B*a2)-(C-B)*(n*a0+d*(a1+a2))))
  self.N=self.red(-d*A*(C*a1-B*a2))
  self.L=self.red(B*(C*n*a0+d*A*a2))
  # N/D,L/D still to be multiplied by x^3-1
  self.H=[self.red(f**3) for f in (-(d*A+n*B*x*x)*(d*A+n*B),-(d*A+n*C*y*y)*(d*A+n*C),(C*y*y-B*x*x)*(B-C))]
  self.K=[self.red(f**3) for f in (-n*d*A*B*x*x,-n*d*A*C*y*y,B*C*x*x*y*y)]
  if verbose:print('chart',label, 'Y',self.Y,'U',self.U)
 def red(self,f):return (f%self.Py)%self.Pu
 def mul(self,*args):
  t=one
  for a in args:t=self.red(t*a)
  return t
 def eqs(self):
  mul=self.mul
  N,L,D,H,K=self.N,self.L,self.D,self.H,self.K
  d2=mul(D,D)
  q=(x**3-1)**2
  # F divided by x^3-1 (on the distinct spoke torus)
  F=mul(q,N,L,N-L,H[0],H[1],H[2])+mul(d2,mul(L-N,K[0],H[1],H[2])-mul(L,K[1],H[0],H[2])+mul(N,K[2],H[0],H[1]))
  yield F
  for i,j,n in [(0,1,N),(0,2,L),(1,2,L-N)]:
   J=mul(q,n,n,H[i],H[j])-mul(d2,mul(K[i],H[j])+mul(K[j],H[i]))
   G=mul(J,J)-4*mul(d2,d2,K[i],K[j],H[i],H[j])
   yield G
 def normY(self,T):
  hs=[ctx4.from_dict({(0,i,j,k):a for (r,i,j,k),a in T.terms()if r==s}) for s in range(3)]
  a,b,c=hs
  return (a*a*a+self.Y*(b*b*b)+self.Y**2*(c*c*c)-3*self.Y*a*b*c)%self.Pu
 def strip(self,f,g):
  factors=one
  while True:
   a=f.gcd(g)
   if a.is_constant():break
   f=f//a;factors*=a
  if self.verbose:print('stripped',factors.factor(),inf(f),'time',round(time.monotonic()-self.tt,2),flush=True)
  return f//f.content()
 def gen(self,limit=4):
  for i,F in enumerate(self.eqs()):
   if i>=limit:break
   if self.verbose:print('raw',inf(F),flush=True)
   F=self.strip(F,self.guards*x*(x**3-1)*self.Y)
   N=self.normY(F)
   if self.verbose:print('norm',inf(N),flush=True)
   N=self.strip(N,self.guards*x*(x**3-1)*self.Y)
   yield F,N
def saved(label,i,typ='N'):
 return Path(f'{label}_{typ}{i}.txt')
def load(label,i,typ='N'):
 return fmpz_mpoly(saved(label,i,typ).read_text(),ctx4)
if __name__=='__main__':
 for label in sys.argv[1:]:
  chart0=Incidence(label)
  for i,(f,n)in enumerate(chart0.gen()):
   saved(label,i,'F').write_text(str(f))
   saved(label,i,'N').write_text(str(n))


def read_sparse(path):
 raw=path.read_text()
 vv={}
 for term in raw.replace(" - "," + -").split(" + "):
  k=-1 if term.startswith('-') else 1
  d=[0]*4
  for t in term.lstrip('-').split('*'):
   if t[0].isnumeric():k*=int(t)
   else:d['yuxv'.index(t[0])]=int(t[2:]) if len(t)>1 else 1
  vv[tuple(d)]=k
 f=ctx4.from_dict(vv)
 assert str(f)==raw
 return f
def load(label,i,typ='N'):
 return read_sparse(saved(label,i,typ))


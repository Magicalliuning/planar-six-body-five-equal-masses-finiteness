"""Finite-etale arithmetic for all residue roots at once. The exact support and
specialization arguments are separate obligations (PROOF94.md)."""
from c_ring import *
from itertools import product,combinations
import torque
class Reject(Exception):pass
class Elt:
 def __init__(self,R,a):
  self.R=R;self.a=a if isinstance(a,nmod_poly) else R.i*int(a)
 def raw(self,b):
  if isinstance(b,Elt):
   assert self.R is b.R
   return b.a
  return b
 def __add__(self,b):return Elt(self.R,self.a+self.raw(b))
 __radd__=__add__
 def __sub__(self,b):return Elt(self.R,self.a-self.raw(b))
 def __rsub__(self,b):return -self+b
 def __neg__(self):return Elt(self.R,-self.a)
 def __mul__(self,b):
  if isinstance(b,Elt):return Elt(self.R,self.R.mul(self.a,self.raw(b)))
  return Elt(self.R,self.a*b)
 __rmul__=__mul__
 def __pow__(self,e):return Elt(self.R,self.R.pow(self.a,e))
 def inverse(self):return Elt(self.R,self.R.inv(self.a))
 def __truediv__(self,b):
  if isinstance(b,Elt):return self*b.inverse()
  return self*pow(int(b),-1,self.R.p)
 def __rtruediv__(self,b):return self.inverse()*b
 def __eq__(self,b):return self.a==self.raw(b)
 def __repr__(self):return '<elt degree='+str(self.a.degree())+'>'
 def unit(self,name):self.R.unit(self.a,name);return self
 def vanishes(self,name):
  if not self.a:return True
  g=self.R.h.gcd(self.a)
  if g.degree()>0:raise Split(name,g)
  return False
 def need(self,name):
  if not self.vanishes(name):raise Reject(name)
def normalized(R,pos):
 t,u,x,y,m,w=pos
 w=[Elt(R,v)for v in w]
 w=[v/w[0]for v in w]
 r=[Elt(R,1),Elt(R,x),Elt(R,y)]
 m=[Elt(R,m),Elt(R,1),Elt(R,1)]
 return m,w,r
pairs=list(combinations(range(3),2))
def lower(R,m,w,r):
 for i in range(3):
  w[i].unit('w');m[i].unit('m');r[i].unit('r')
 q=[x**3 for x in r]
 U=[1/(z*a*a)for z,a in zip(w,r)]
 for i,j in pairs:
  (w[i]-w[j]).unit('W diff');(q[i]-q[j]).unit('q diff');(U[i]-U[j]).unit('U diff')
 def dot(v):return sum(a*b for a,b in zip(m,v))
 assert dot(w)==0 and dot([a*b for a,b in zip(w,q)])==0
 alpha=dot(U);beta=dot([a*b for a,b in zip(U,q)])
 D=(sum(m)*beta-dot(q)*alpha).unit('D')
 N=(q[1]-q[2])*(alpha-beta)
 L=(1-q[2])*(q[1]*alpha-beta)
 J=[1/((U[i]-U[j])*(w[i]-w[j]))**3 for i,j in pairs]
 t=N/D;z=L/D
 if t.vanishes('t'):
  A=(J[0]-J[2]+z*z)/(2*z.unit('l'))
 else:A=(J[0]-J[1]+t*t)/(2*t)
 T=dict(zip(pairs,[A,A-t,A-z]))
 for (i,j),a in zip(pairs,J):
  T[j,i]=T[i,j]
  (T[i,j]**2-a).need('tie%d%d'%(i,j))
 def lap(i,k):return sum(m[j]*T[i,j]*(k[i]-k[j])for j in range(3)if j!=i)
 B=[q[i]+lap(i,w)/w[i]for i in range(3)]
 for t0 in B[1:]:(t0-B[0]).need('wrow')
 S=1/B[0].unit('scale')
 Z=[S*((q[i]-B[0])*U[i]+lap(i,U))for i in range(3)]
 for z0 in Z[1:]:(z0-Z[0]).need('zrow')
 p={k:t0*S for k,t0 in T.items()}
 p.update({(i,3):q[i]*S for i in range(3)})
 return U,Z[0],S,p
def csecond(m,w,shape,f,solve):
 U,z,S,p=shape
 one=m[0]**0
 zero=0*one
 v=solve([a/b for a,b in zip(f,w)]+[zero]*4)
 V=[zero,v[4],v[5]]
 L=sum(a*b*c/d for a,b,c,d in zip(m,f,V,w))/2
 G=sum(a*b for a,b in zip(m,U))+(sum(m)+3)*z
 # k=1.  P != 0.  f is normalized to f0=1, hence L=0 still necessary.
 L.unit('phase 1')
 # k^2+k+1=0.  R^2=R/3-1/12 and (1-k)^6=-27.
 # f_true^2 / f^2 = +-2i. Squaring (3) covers both choices.
 def mul(Q,T):
  a,b=Q;c,d=T
  return a*c-b*d/12,a*d+b*c+b*d/3
 P=(one,-2*one);Z=(z,-G)
 P2=mul(P,P);Z3=mul(mul(Z,Z),Z)
 a,b=[64*S**8*L**6*g-27*h for g,h in zip(mul(P2,P2),mul(Z3,Z3))]
 (a*a+a*b/3+b*b/12).unit('phases k != 1')
def allsigns(R,m,w,shape,ver=True):
 count=0
 solve=torque.response(m,w,shape[0],shape[3])
 for s,t in product((1,-1),repeat=2):
  d=[m[0]**2,s/w[1],t/w[2]]
  test=(d[0]-d[1]-d[2])**2-4*d[1]*d[2]
  if not test.vanishes('sign%d%d'%(s,t)):continue
  count+=1
  a=(d[2]-d[0]-d[1])/(2*m[0]);b=-m[0]-a
  assert a*a==d[1] and b*b==d[2]
  f=[Elt(R,1),a,b]
  csecond(m,w,shape,f,solve)
  if ver:print('sign',s,t,'excluded by both phase tests',flush=True)
 if not count:raise Reject('T1')
 return count
def check(R,pos,ver=True):
 try:
  m,w,r=normalized(R,pos)
  shape=lower(R,m,w,r)
  if ver:print(guard(),'lower solved',R.n,flush=True)
  return 'T2',allsigns(R,m,w,shape,ver)
 except Reject as e:return str(e),0
def restrictpos(pos,h):return tuple(z%h if not isinstance(z,list) else [v%h for v in z] for z in pos)
def exhaust(h,pos):
 R=Ring(h)
 try:
  a,b=check(R,restrictpos(pos,h))
  print(guard(),'excluded',h.degree(),a,b,flush=True)
  return {a:h.degree()}
 except Split as s:
  print('split',s.name,s.h.degree(),h.degree(),flush=True)
  out=exhaust(s.h,pos)
  for k,v in exhaust(h//s.h,pos).items():out[k]=out.get(k,0)+v
  return out
def main(lab,p):
 h=geth(lab,p,2,1); A=fetch(lab,3,p)
 assert h.gcd(norm(A,p,nmod_poly(Ucoeff(lab),p)).derivative()).degree()==0
 pos=xyz(lab,Ring(h),A,Path(f'cdiag/{lab}_{p}_x1.npy'))
 d=exhaust(h,pos);assert sum(d.values())==h.degree()
 print('RESULT',lab,p,d,flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:main(lab,4293230593)

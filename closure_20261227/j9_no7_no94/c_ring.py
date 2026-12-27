"""Exact calculations in products of finite fields. No enumeration of rational points."""
from c_modscan import *
import functools
def polylist(a):
 return np.array([int(x)for x in a.coeffs()],dtype='<u4')
def fromarray(a,p):return nmod_poly(a.tolist(),p)
def mon(a):return a*pow(int(a.leading_coefficient()),-1,a.modulus())
class Split(Exception):
 def __init__(self,name,h):
  super().__init__(name,h.degree());self.name=name;self.h=h
class AllZero(Exception):pass
class Ring:
 def __init__(self,h):
  self.h=mon(h);self.n=h.degree();self.p=h.modulus()
  self.ri=self.h.reverse().inverse_series_trunc(self.n)
  self.x=nmod_poly([0,1],self.p)%h
  self.o=nmod_poly([],self.p);self.i=nmod_poly([1],self.p)
  assert h.gcd(h.derivative()).degree()==0
 def red(self,f):
  d=f.degree()-self.n+1
  if d<=0:return f
  if d>self.n or self.n<150:return f%self.h
  q=f.reverse().mul_low(self.ri,d).reverse(d-1)
  r=f-q*self.h
  assert r.degree()<self.n
  return r
 def mul(self,a,b,*args):
  c=self.red(a*b)
  for t in args:c=self.red(c*t)
  return c
 def pow(self,a,e):
  if e<0:return self.pow(self.inv(a),-e)
  b=self.i
  while e:
   if e&1:b=self.mul(b,a)
   e//=2
   if e:a=self.mul(a,a)
  return b
 def inv(self,a,n='inv'):
  g,b,_=a.xgcd(self.h)
  if g.degree()>0:
   if g.degree()==self.n:raise AllZero(n)
   raise Split(n,g)
  return b
 def unit(self,a,n='unit'):
  g=self.h.gcd(a)
  if g.degree()==self.n:raise AllZero(n)
  if g.degree()>0:raise Split(n,g)
  return True
 def div(self,a,b,n='div'):return self.mul(a,self.inv(b,n))
 def mustzero(self,a,n='zero'):
  if a:
   g=self.h.gcd(a)
   if g.degree():raise Split(n,g)
   raise ValueError(('no zero',n))
 def rescue(self,a,b,c,U,n):
  r=self.div(self.red(c*c*U-a*b),self.red(b*b-a*c),n)
  self.mustzero(self.pow(r,3)-U,n+'cube')
  self.mustzero(self.red(a+b*r+c*self.mul(r,r)),n+'quadr')
  return r
 def euclid(self,a,b,verbose=False):
  t=time.monotonic()
  while b:
   if verbose and (len(b)%20==0 or len(b)<4):print('euclid',len(a),len(b),round(time.monotonic()-t,2),flush=True)
   inv=self.inv(b[-1],'lc '+str(len(b)))
   while len(a)>=len(b):
    q=self.mul(a[-1],inv)
    for j in range(2,len(b)+1):a[-j]-=self.mul(b[-j],q)
    a.pop()
    while a and not a[-1]:a.pop()
   a,b=b,a
  return a
 def eval(self,a,t):
  y=self.o
  for i in range(len(a)-1,-1,-1):y=self.mul(y,t)+a[i]
  return y
 def extract(self,label,i,u,original=False):
  p=self.p;one=self.i
  a2=self.mul(u,u)
  v=self.x+(1 if label=='C4b'else 0)
  def turn(K):
   a=nmod_poly([int(c)%p for c in K],p)
   if label=='C4b':a=a.compose(nmod_poly([1,1],p))
   return self.red(a)
  def val(L):
   a,b,c=map(turn,L)
   return self.red(a+b*u+c*a2)
  F=tables(label,i,original)
  return [[val(L) for L in section]for section in F]
@functools.lru_cache(maxsize=14)
def tables(label,i,original):
 path=Path('cgen')/saved(label,i,'F'if original else 'K'if label=='C2'else 'N')
 f=read_sparse(path)
 n,d=map(int,f.degrees()[-2:])
 A=[[[[0]*(d+1)for _ in range(3)] for j in range(n+1)]for r in range(3 if original else 1)]
 for (r,k,j,l),a in f.terms():A[r][j][k][l]=int(a)
 return A
def position(label,t,u,E):
 q=E.mul
 if label=='C4b':B=t*t;C=-1;n=u*(t+1);d=t
 else:B=t*t;C=1;n=u;d=t
 B=E.red(B);n=E.red(n)
 m=E.div(n,d,'mass')
 A=B+C
 w=[E.div(-A,m,'W0'),B,E.i*C]
 return m,w
def xyz(label,E,A,path=None,verbose=True):
 p=E.p; q=E.mul; t=E.x
 U=E.red(nmod_poly(Ucoeff(label),p))
 u=E.rescue(*[a%E.h for a in A],U,'u')
 m,w=position(label,t,u,E)
 for i,j in [(0,1),(0,2),(1,2)]:E.unit(w[i]-w[j],'W%d%d'%(i,j))
 if verbose:print('u',u.degree(),'load x equations',flush=True)
 f,g=[E.extract(label,i,u)[0]for i in (0,3)]
 E.unit(f[-1],'nf lead')
 E.unit(g[-1],'ng lead')
 if path is not None and path.exists():
  x=fromarray(np.load(path),p)
 else:
  d=E.euclid(list(f),list(g),verbose)
  print('x gcd degree',len(d)-1,flush=True)
  if len(d)!=2:raise ArithmeticError('x gcd degree %d'%(len(d)-1))
  x=E.div(-d[0],d[1],'x gcd')
  if path is not None:np.save(path,polylist(x))
 assert not E.eval(f,x) and not E.eval(g,x)
 E.unit(x,'x')
 r=E.pow(x,3)
 E.unit(r-1,'x^3-1')
 Y=q(w[2],w[1]+w[2]-q(w[1],r))
 E.unit(Y,'Y')
 coef=[E.eval(a,x)for a in E.extract(label,0,u,True)]
 y=E.rescue(*coef,Y,'y')
 print('x and y',x.degree(),y.degree(),flush=True)
 return t,u,x,y,m,w
def geth(label,p,i,e):
 return fromarray(np.load(f'cdiag/{label}_{p}_{i}_e{e}.npy'),p)
def runmain(label,p,e=1):
 H=geth(label,p,2,e)
 A=fetch(label,3,p)
 print(guard(),label,'e',e,'degree',H.degree(),flush=True)
 data=xyz(label,Ring(H),A,Path(f'cdiag/{label}_{p}_x{e}.npy'))
 print('computed',guard())
if __name__=='__main__':
 runmain(sys.argv[1],4293230593,int(sys.argv[2]))

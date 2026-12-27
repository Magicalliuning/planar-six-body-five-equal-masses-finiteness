from torque import *
from b_sym import bread,build,strip,Sctx,t,c,b,x
from crt_audit import load_poly,modpoly
import math,sys,itertools
def nf(z,H):
 # integer reduction via FLINT rational coefficients when H is nonmonic
 C=fmpq_mpoly_ctx.get(['b','c','t'])
 def cast(a):return C.from_dict({(j,i,k):v for (k,i,j),v in a.terms()})
 return cast(z)%cast(H)
def lift_poly(H):
 return Sctx.from_dict({(0,0,i):v for i,v in enumerate(H.coeffs())})
def small(fs):
 e=1-3*b+3*c
 h=b**3-3*b*c+3*c**2
 discr=e**2*h**2-4*h**3-4*e**3*c**3-27*c**6+18*e*h*c**3
 col=27*c**3-9*e*h+2*e**3
 for v,num,d,order in [(21,0*b,1,12),(102,1+0*b,27,7),(324,b,3,12),(12,3*b-1,4,3)]:
  H=load_poly('b_part'+str(v)+'.bin')
  E=lift_poly(H)
  assert len(H.factor()[1])==1
  def shifted(F):return nf(F.compose(t,c*d+num,b) if d==1 else Sctx.from_dict({(0,0,0):0})+sum(a*(c*d+num)**i*b**j*d**(int(F.degrees()[1])-i)for (_,i,j),a in F.terms()),E)
  A=[shifted(F) for F in fs]
  assert all(not h or min(i for (_,i,k),_a in h.terms())>=order for h in A)
  if v!=12:assert all(i>0 for (j,i,k),_a in shifted(c*discr*col).terms())
  ok=[]
  for p in large_primes():
   roots=modpoly(H,p).roots()
   if not roots:continue
   u=int(roots[0][0])
   ff=[]
   unit=False
   for F in A:
    if not F:continue
    dmax=int(F.degrees()[1])
    vals=[0]*(dmax+1-order)
    for (j,i,k),a in F.terms():
     vals[i-order]=(vals[i-order]+pow(u,j,p)*int(a.numerator)*pow(int(a.denominator),-1,p))%p
    h=nmod_poly(vals,p)
    unit|=h.degree()==dmax-order
    ff.append(h)
   g=ff[0]
   for h in ff[1:]:g=g.gcd(h)
   if unit and g.degree()==0:ok.append([p,u])
   if len(ok)==2:break
  assert len(ok)==2
  print('exact exceptional',H,'c centre',num,'/',d,'ord',order,'coquotient gcd=1 at',ok,flush=True)
 ff=build(False)[0]
 W=[f.compose(-1-x,x)for f in ff]
 g=W[0]
 for f in W[1:]:g=g.gcd(f)
 assert strip(g,x*(1+x)*(1-x**3)*(1-(-1-x)**3)*(x**3-(-1-x)**3))[0].is_constant()
 print('e1=0 exact GCD',g.factor(),flush=True)
def large_primes():
 for p in range(1000000021,1000040000,2):
  if fmpz(p).is_prime():yield p
def c_gcd(fs,u,p):
 h=None;unit=False
 for i,f in enumerate(fs):
  n=int(f.degrees()[1]);v=[0]*(n+1)
  for (_,a,j),z in f.terms():v[a]=(v[a]+int(z)*pow(u,j,p))%p
  q=nmod_poly(v,p)
  unit|=q.degree()==n
  h=q if h is None else h.gcd(q)
 return h,unit
def goodpoint(P,fs,p,u,special=False,verbose=False):
 if P.leading_coefficient()%p==0 or modpoly(P,p)(u)!=0:return None
 h,ok=c_gcd(fs,u,p)
 if special:
  v=(3*u-1)*pow(4,-1,p)%p
  if h(v)!=0:return None
 else:
  if not ok or h.degree()!=1:return None
  v=-int(h[0])*pow(int(h[1]),-1,p)%p
 q=nmod_poly([-v,u,-1,1],p)
 roots=[int(k) for k,d in q.roots()]
 if len(roots)!=3 or not v:return None
 roots.sort()
 r=[z*pow(roots[0],-1,p)%p for z in roots]
 cubes=[pow(t,3,p)for t in r]
 if len(set(cubes))!=3:return None
 K=fq_default_ctx(p,6,'s')
 r=list(map(K,r))
 w=[r[(i+2)%3]**3-r[(i+1)%3]**3 for i in range(3)]
 w=[z/w[0]for z in w]
 if any(w[i]==w[j] or w[i]*r[i]**2==w[j]*r[j]**2 for i,j in pairs):return None
 m=[K(1)]*3
 shapes=list(lower_shapes(m,w,r))
 if verbose:print('point',p,u,v,'r',r,'w',w,'shapes',shapes,flush=True)
 if special:
  assert not shapes
  return p,u,v,roots,'empty'
 assert len(shapes)==1
 checks,fail=b_torque(K,m,w,shapes[0])
 if fail:return None
 return p,u,v,roots,checks
def transitive(P):
 d=P.degree()
 possible=set(range(1,d//2+1))
 logged=[]
 for p in large_primes():
  q=modpoly(P,p)
  if q.degree()!=d or q.gcd(q.derivative()).degree()!=0:continue
  ds=[h.degree()for h,k in q.factor()[1] for _ in range(k)]
  sums={0}
  for v in ds:sums|={i+v for i in sums}
  possible &= sums
  logged.append((p,ds))
  if not possible:break
 assert not possible
 print('irreducibility by incompatible degree subsets',logged,flush=True)
def main():
 fs=bread()
 small(fs)
 for level in (12,1):
  P=load_poly('b_part'+str(level)+'.bin')
  transitive(P)
  if level==1:
   print('known small point',goodpoint(P,fs,113,59,False,True))
  good=[]
  for p in large_primes():
   for r,d in modpoly(P,p).roots():
    if d!=1:continue
    pt=goodpoint(P,fs,p,int(r),level==12,True)
    if pt is not None:good.append(pt);break
   if len(good)>=2:break
  assert len(good)==2
  print('B checked',level,good,flush=True)
if __name__=='__main__':main()


"""Independent exact integer-value audit of a resultant in a monic cubic algebra.
Only FLINT's integer univariate resultant and ordinary integer differences are used.
"""
from ccrt import *
from math import factorial
def at_t(F,t):
 m,d,L=F
 row=[[0,0,0]for _ in range(m+1)]
 pw=[t**j for j in range(d+1)]
 for i,j,k,a in L:row[j][i]+=a*pw[k]
 return [fmpz_poly([r[i] for r in row])for i in range(3)]
def xyz_value(F,n):
 a,b,c=F
 return a+n*(b+n*c)
def fixed_res(a,b,m,n):
 r=a.degree();s=b.degree()
 if min(r,s)<0 or (r<m and s<n):return fmpz(0)
 v=a.resultant(b)
 if r<m:v*=(-1)**((m-r)*n)*b.leading_coefficient()**(m-r)
 if s<n:v*=a.leading_coefficient()**(n-s)
 return v
def exact(label,F,G,t,verbose=True):
 m,n=F[0],G[0]
 A=at_t(F,t);B=at_t(G,t)
 U=int(fmpz_poly(Ucoeff(label))(t))
 d=2*(m+n)
 # Interpolate before reducing modulo u^3-U. Three extra points check the bound.
 low=-(d//2)
 vals=[];start=time.monotonic()
 for k in range(d+4):
  if not k%40:
   now=guard()
   if verbose:print(now,label,t,'point',k,d+4,'time',round(time.monotonic()-start,2),flush=True)
  a=xyz_value(A,k+low);b=xyz_value(B,k+low)
  vals.append(fixed_res(a,b,m,n))
 c=[];fact=fmpz(1)
 while vals:
  q,r=divmod(vals[0],fact)
  assert not r
  c.append(q)
  fact*=len(c)
  vals=[v-u for u,v in zip(vals,vals[1:])]
 assert not any(c[d+1:])
 v=[fmpz(0)]*3
 for i in reversed(range(d+1)):
  a,b,h=v;j=low+i
  v=[U*h-j*a+c[i],a-j*b,b-j*h]
 assert all(v)
 return v
def generate(label,ts):
 F,G=data(cf(label,0)),data(cf(label,3))
 for t in ts:
  dest=Path('crt'+label)/('value_%d.json'%t)
  r=exact(label,F,G,t)
  dest.write_text(json.dumps([hex(int(k))for k in r],indent=1))
  print(guard(),'DONE',label,t,[int(v).bit_length()for v in r],digest(dest),flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:generate(lab,[2,-3,5])

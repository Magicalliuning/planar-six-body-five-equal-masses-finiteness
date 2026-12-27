"""Check the bivariate u-norm, content and chart substitution along the other axis.
The principal projected polynomials are certified separately by c_audit.py.
"""
from c_mnorm import readm
from c_eval import cf,read_sparse,saved,ctx4,chart,Ucoeff
from crt_audit import modpoly,guard
from c_reference import HELD
from flint import fmpz_poly, nmod_poly
from functools import reduce
from pathlib import Path
import sys
T=fmpz_poly([0,1])
def content(lab,i):
 if lab=='C2':
  return (T**19*(T*T+1)**2*(T+1)**11*(T-1)**24 if i==0 else T**23*(T+1)**13*(T-1)**30)
 if i==3:return T**0
 return (T*T+1)**2 if lab=='C4a' else (T-1)**2
def main(lab,i):
 print(guard(),lab,i,'check norm by packing in t instead of x',flush=True)
 f=cf(lab,i)
 Y=chart(lab)[-1]
 if lab=='C4b':
  raw=read_sparse(Path('cgen')/saved(lab,i))
  y,u,x,v=ctx4.gens()
  # Recompose the shifted Taylor expansion in the original v chart.
  assert f.compose(y,u,x,v-1)==raw
  Y=Y.compose(y,u,x,v+1)
 assert Y==ctx4.from_dict({(0,0,0,k):j for k,j in enumerate(Ucoeff(lab)) if j})
 m,d=map(int,f.degrees()[-2:])
 stride=3*m+1
 arrays=[[0]*(stride*d+m+1)for _ in range(3)]
 for (b,r,j,k),a in f.terms():
  assert not b
  arrays[r][j+stride*k]=int(a)
 u0=fmpz_poly(Ucoeff(lab))
 w=u0(T**stride)
 a,b,c=map(fmpz_poly,arrays)
 H=content(lab,i);A=readm(lab,i)
 assert len(A)<=stride
 assert reduce(lambda x,y:x.gcd(y),A)==1
 vec=[0]*(stride*(max(z.degree()for z in A)+1))
 for j,poly in enumerate(A):
  for k,z in enumerate(poly.coeffs()):vec[j+stride*k]=int(z)
 Z=fmpz_poly(vec)
 # The multiplication matrix determinant and a checked univariate specialization.
 Q=a*(a*a-w*b*c)-c*w*(a*b-w*c*c)+b*w*(b*b-a*c)
 assert Q==Z*H(T**stride) and Q!=Z*(H(T**stride)+1)
 for p in HELD:
  a1,b1,c1,w1,Z1,h1=[modpoly(R,p)for R in (a,b,c,w,Z,H(T**stride))]
  q=a1**3+w1*b1**3+w1**2*c1**3-3*w1*a1*b1*c1
  assert q==Z1*h1==modpoly(Q,p)
  assert q!=Z1*(h1+1) and q!=(Z1+1)*h1
 for xx,t in [(2,3),(-3,5),(5,-7)]:
  vals=[0,0,0]
  for (_,r,j,k),z in f.terms(): vals[r]+=int(z)*xx**j*t**k
  a1,b1,c1=vals
  u1=u0(t)
  z=fmpz_poly([v(t)for v in A])(xx)
  q=a1**3+u1*b1**3+u1*u1*c1**3-3*u1*a1*b1*c1
  assert z*H(t)==q!=z*(H(t)+1) and q!=(z+1)*H(t)
 print(guard(),lab,i,'verified degree x',m,'stride',stride,'content',H.factor(),'held',HELD,'3 exact points + tamper',flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:
  for i in (0,3):main(lab,i)

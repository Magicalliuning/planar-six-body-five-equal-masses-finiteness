"""Check the coordinate changes without using sampling as an identity test.
The CRT verification and the specialization arguments are separate.
"""
from crt_audit import HELD,guard,modpoly
from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_poly, ctx
import math,sys
from functools import reduce
from pathlib import Path
ctx.threads=1

def seven():
 import n7sym as n
 print(guard(),'No.7 direct symmetric identities',flush=True)
 r,s,h=n.u,n.b,n.h
 for a in (0,1):
  pol,G=n.system(a)
  R=[r,s,a-r-s]
  c=math.prod(R);b=sum(R[i]*R[(i+1)%3]for i in range(3))
  Q=[h-x**3 for x in R];S=sum(Q);U=3*h-S
  A=[R[(i+1)%3]*R[(i+2)%3] for i in range(3)]
  def cv(f):return f.compose(0*r,h,b,c)
  assert [cv(z)for z in G]==[c,math.prod(Q),S,h]
  a0,a1,a2,F=map(cv,pol)
  fat=c**4*math.prod(Q)**2*(441*h*h+84*h*U-32*U**2)
  for i in range(3):
   j,k=(i+1)%3,(i+2)%3
   n0=(Q[j]+Q[k])*(Q[j]*A[j]**2+Q[k]*A[k]**2)-(Q[i]*A[i])**2
   g=Q[j]*Q[k]
   E=n0**3*(4*S*h+9*g)**2-16*c**6*S**2*g**3
   assert a0+a1*R[i]+a2*R[i]**2==E
   # Direct delta after clearing denominators, not the alternating sum in n7sym.
   discr=(g*(A[j]**2+A[k]**2)-n0)**2-4*(g*A[j]*A[k])**2
   fat-=36*(R[j]*R[k])**5*Q[i]**2*discr
  assert F==fat
  print('chart',a,'E (all 3), F and guards match direct expressions in Z[r,s,h]',flush=True)
 print(guard(),'No.7 input identities OK',flush=True)

def bfour():
 from b_sym import build,bread,x,y
 print(guard(),'B4 inverse symmetric substitution',flush=True)
 f=build(False)[0];e=bread()
 L=1+x+y;B=x+y+x*y;C=x*y
 # Clear L^d in the final reduced polynomials. The distinguished root is 1/L.
 for original,coeffs in ((f[0],e[:1]),(f[1],e[1:])):
  d=int(original.total_degree())
  ans=0*x
  for i,pol in enumerate(coeffs):
   for (z,k,j),v in pol.terms():
    a=d-i-3*k-2*j
    assert a>=0 and not z
    ans+=v*L**a*B**j*C**k
  assert ans==original
  print('exact homogeneous inverse',d,'OK',flush=True)
 def as1(t):
  A=[0]*(int(t.degrees()[1])+1)
  for (i,j),k in t.terms():
   assert i==0
   A[j]=int(k)
  return fmpz_poly(A)
 polys=[as1(t.compose(-1-x,x))for t in f]
 X=fmpz_poly([0,1])
 g=reduce(lambda a,b:a.gcd(b),polys)
 assert g==6561*X**3*(X+1)**3*(X*X+X+1)**33
 for t in (2,-3,5):
  for z,h in zip(polys,f):
   assert z(t)==h(-1-t,t)!=(z+1)(t)
   assert (z//g)(t)*g(t)==z(t)!=(z//g)(t)*(g+1)(t)
 for p in HELD:
  A=[modpoly(z,p)for z in polys]
  P=modpoly(g,p)
  assert reduce(lambda a,b:a.gcd(b),A)*P.leading_coefficient()==P
  for z,Q in zip(polys,A):
   assert modpoly(z//g,p)*P==Q!=modpoly(z//g,p)*(P+1)
 print(guard(),'B4 sum-zero chart exact, held',HELD,'three integer points and tamper OK',flush=True)

def incidence(label):
 from c_system import Incidence,chart,x,y,u,v,read_sparse,saved,ctx4
 from c_remove import c2kill
 I=Incidence(label,False)
 A,B,C,n,d,Y,U=chart(label)
 print(guard(),'C direct rows',label,flush=True)
 # Represent W,V over a common denominator n and U by pair products.
 W=[-d*A,n*B,n*C];V=[W[0],W[1]*x*x,W[2]*y*y]
 q=[x**0,x**3,Y]
 mm=[n,d,d]
 AU=[-n*B*C*x*x*y*y,d*A*C*y*y,d*A*B*x*x]
 assert sum(mm[i]*W[i]for i in range(3))==0
 assert sum(mm[i]*W[i]*q[i]for i in range(3))==0
 assert all(z*a==n*d*A*B*C*x*x*y*y for z,a in zip(V,AU))
 alpha=sum(m*z for m,z in zip(mm,AU))
 beta=sum(m*z*q0 for m,z,q0 in zip(mm,AU,q))
 D0=sum(mm)*beta-sum(m*z for m,z in zip(mm,q))*alpha
 N0=(q[1]-q[2])*(alpha-beta)
 L0=(1-q[2])*(q[1]*alpha-beta)
 delta=x**3-1
 assert I.red(D0-d*delta*I.D)==0
 assert I.red(N0-delta**2*I.N)==0
 assert I.red(L0-delta**2*I.L)==0
 for i,(j,k)in enumerate(((0,1),(0,2),(1,2))):
  l=(V[j]*V[k])**3
  r=((V[k]-V[j])*(W[j]-W[k]))**3
  assert I.red(l*I.H[i]-r*I.K[i])==0
 print('mass, q, U, D,N,L and all three signed tie ratios OK',flush=True)
 # Exact verification of every removed factor in F and its norm.
 allowed=I.guards*x*delta*Y
 def check(large,small):
  h,rem=divmod(large,small)
  assert not rem and h*small==large
  z=h
  while not z.is_constant():
   b=z.gcd(allowed)
   assert not b.is_constant()
   z,rem=divmod(z,b)
   assert not rem
  assert z
  return h
 for j,raw in enumerate(I.eqs()):
  def read(tag):return read_sparse(Path('cgen')/saved(label,j,tag))
  F=read('F');N=read('N')
  h=check(raw,F)
  # Compute norm by the determinant of the multiplication-by-F matrix.
  a,b,c=[ctx4.from_dict({(0,d0,e,g):z for (r,d0,e,g),z in F.terms()if r==i})for i in range(3)]
  det=I.red(a*(a*a-b*c*Y)-c*Y*(a*b-c*c*Y)+b*Y*(b*b-c*a))
  n0=check(det,N)
  if label=='C2':assert c2kill(N)==read('K')
  print(guard(),label,j,'removed F:',h.factor(),'removed N:',n0.factor(),flush=True)
 print(guard(),label,'ALL GUARD IDENTITIES VERIFIED',flush=True)

if __name__=='__main__':
 for name in sys.argv[1:]:
  if name=='7':seven()
  elif name=='B4':bfour()
  else:incidence(name)

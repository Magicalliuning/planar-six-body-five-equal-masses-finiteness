"""Exact B4 factor products; signed first-order rows evaluated independently."""
from b_fiber import *
from b_sym import sympolys
from crt_audit import HELD,guard
from functools import reduce
def factor_check():
 inputs=bread()
 assert inputs==sympolys()
 pol=[load_poly('crtB%d/bounded.bin'%i) for i in (1,2,3)]
 gcd=reduce(lambda a,b:a.gcd(b),pol)
 gcd=gcd//gcd.content()
 pieces=[(load_poly('b_part%d.bin'%e),e)for e in (1,12,21,102,324)]
 P=math.prod(F**e for F,e in pieces)
 assert P==gcd and P.degree()==1054
 for h,e in pieces:
  q,r=divmod(P,h**e)
  assert not r and q.gcd(h).degree()==0
  for z in (2,-3,5):
   assert P(z)==q(z)*h(z)**e
   assert P(z)!=q(z)*(h(z)+1)**e
  for p in HELD:
   a,b=modpoly(q,p),modpoly(h,p)
   assert a*(b**e)==modpoly(P,p)!=a*(b+1)**e
   assert b.degree()==h.degree() and b.gcd(a).degree()==0
  print('exact factor, evals + tamper, held',HELD,h.degree(),e,flush=True)
 for p in HELD:
  g=reduce(lambda a,b:a.gcd(b),[modpoly(F,p) for F in pol])
  g=g*modpoly(P,p).leading_coefficient()
  assert g==modpoly(P,p)
 print('exact gcd and both specializations agree',flush=True)
def verify_matrix(p,b,c):
 # Substitute a general first-order tangent into the tied rows and test
 # the columns of the left inverse. No use of the expanded entries in response().
 K=fq_default_ctx(p,6,'j')
 roots=sorted(int(r)for r,k in nmod_poly([-c,b,-1,1],p).roots())
 r=[K(s)/K(roots[0])for s in roots]; m=[K(1)]*3
 q=[a**3 for a in r]
 w=[q[(i+2)%3]-q[(i+1)%3]for i in range(3)];w=[a/w[0]for a in w]
 (U,z,S,P),=lower_shapes(m,w,r)
 solve=response(m,w,U,P)
 def linear(delta):
  u=U+[K(0)];v=w+[K(0)]
  du=delta[:3]+[K(0)];dw=[K(0)]+delta[4:]+[K(0)]
  A=[a+delta[3]for a in du[:3]];B=dw[:3]
  for i in range(3):
   for j in range(4):
    if i==j:continue
    a=u[i]-u[j];da=du[i]-du[j]
    b=v[i]-v[j];db=dw[i]-dw[j]
    # d^2*a*b=const -> dot(d^3)/d^3 = -(3/2)*(da*b+a*db)/(a*b)
    dp=-3*P[i,j]*(da*b+a*db)/(2*a*b)
    A[i]-=dp*a+P[i,j]*da;B[i]-=dp*b+P[i,j]*db
  return A+B+[sum(dw)]
 for i in range(6):
  e=[K(int(j==i))for j in range(6)]
  assert solve(linear(e))==e
 I=K(-1).sqrt()
 signs0=[[a*b.sqrt().inverse() for a,b in zip(s,w)]for s in signs]
 T=fq_default_poly_ctx(K);X=T.gen()
 phase=[v for v,j in (X**3-1).roots()]
 count=0
 for a,b in product(signs0,repeat=2):
  if a==b:continue
  rho=-(sum(b)/sum(a))**2
  masses=[v for v,j in (X**3-T([rho])).roots()]
  for ell in masses:
   C5=[I*t for t in a];C6=[-I*ell*sum(a)/sum(b)*t for t in b]
   for j in range(3):
    assert C5[j]**2*w[j]==-1 and C6[j]**2*w[j]*ell==1
   h=[ell*u+v for u,v in zip(C5,C6)]
   assert sum(h)==0
   rhs=[-ell*u**3+ell*v**3 for u,v in zip(C5,C6)]+[K(0)]*4
   assert all(rhs[j]==h[j]/w[j] for j in range(3))
   sol=solve(rhs)
   assert linear(sol)==rhs
   wdot=[K(0)]+sol[4:]
   DT=-sum(h[j]*wdot[j]/w[j]for j in range(3))/2
   G=sum(U)+(5+ell)*z
   for k in phase:
    A=X**2*((1+ell)*(1+k/ell))**3-(1-X*(1+ell))**2
    # DT is dot(T)/d^2, so the coefficient of P^2 after cubing is S^4*DT^3.
    B=(1-X*(1+ell))**2*(S**4*DT**3)+(T([z])-X*G)**3*(ell-k/ell)**3
    assert A.gcd(B).degree()==0 and (A.degree()==2 or B.degree()==3)
    count+=1
 assert count==108
 print('direct differentiated ties and signed phases',p,count,flush=True)
if __name__=='__main__':
 print(guard());factor_check()
 for args in [(113,59,35),(1000000223,594658539,134335425),(1000000241,479216896,221077396)]:verify_matrix(*args)

"""Fixed-characteristic specialization of algebraic necessary conditions.
No finite-field counting argument. Admission requires a separate lifting/
transitivity argument for every characteristic-zero point being excluded.
"""
from flint import *
from itertools import product,combinations
pairs=list(combinations(range(3),2))
signs=[(1,)+v for v in product((1,-1),repeat=2)]
def solver(M):
 # Return the left inverse of a full-column-rank matrix over a field.
 rows=len(M);cols=len(M[0])
 one=M[0][0]**0
 R=[row+[one*(i==j) for j in range(rows)]for i,row in enumerate(M)]
 for j in range(cols):
  k=next((i for i in range(j,rows) if R[i][j]!=0),None)
  if k is None:raise ArithmeticError(('deficient',j))
  R[j],R[k]=R[k],R[j]
  t=R[j][j].inverse()
  R[j]=[a*t for a in R[j]]
  for i in range(rows):
   if i!=j and R[i][j]!=0:
    z=R[i][j]; R[i]=[a-z*b for a,b in zip(R[i],R[j])]
 def solve(v):
  y=[sum(a*b for a,b in zip(r[cols:],v))for r in R]
  assert all(z==0 for z in y[cols:])
  return y[:cols]
 return solve
def lower_shapes(m,w,r):
 # d_i4 = d*r_i. U_i is the relative z lead times d^2, w_1=1.
 one=m[0]**0
 assert w[0]==r[0]==one
 assert sum(a*b for a,b in zip(m,w))==0
 q=[a**3 for a in r]
 assert sum(a*b*c for a,b,c in zip(m,w,q))==0
 U=[one/(a*b*b) for a,b in zip(w,r)]
 assert all(w[i]!=w[j] and q[i]!=q[j] and U[i]!=U[j] for i,j in pairs)
 roots=[]
 for i,j in pairs:
  t=one/((U[i]-U[j])*(w[i]-w[j]))**3
  assert t.is_square()
  roots.append(t.sqrt())
 for s in product((1,-1),repeat=3):
  L={pair:z*e for pair,z,e in zip(pairs,roots,s)}
  L.update({(j,i):L[i,j] for i,j in pairs})
  def lap(i,V):return sum(m[j]*L[i,j]*(V[i]-V[j]) for j in range(3) if i!=j)
  T=[q[i]+lap(i,w)/w[i]for i in range(3)]
  if not T[0]==T[1]==T[2]: continue
  Z=[(q[i]-T[0])*U[i]+lap(i,U)for i in range(3)]
  if not Z[0]==Z[1]==Z[2]: continue
  assert T[0]!=0,'nonunit scale denominator'
  S=one/T[0];z=Z[0]*S
  p={(i,j):L[i,j]*S for i,j in L}
  p.update({(i,3):q[i]*S for i in range(3)})
  yield U,z,S,p
def response(m,w,U,p):
 # columns U1,U2,U3,z0,W2,W3. Physical z leads multiplied by d^2.
 one=m[0]**0
 z=one*0
 M=[[z for _ in range(6)]for j in range(7)]
 for i in range(3):
  M[i][i]=one;M[i][3]=one
  if i:M[i+3][i+3]=one;M[6][i+3]=m[i]
  for j in range(4):
   if i==j:continue
   t=(m[j]if j<3 else one)*p[i,j]/2
   h=(U[i]-(U[j]if j<3 else z))/(w[i]-(w[j]if j<3 else z))
   for a,s in [(i,1),(j,-1)]:
    if a==3:continue
    M[i][a]+=s*t; M[3+i][a]+=3*s*t/h
    if a:M[i][3+a]+=3*s*t*h;M[3+i][3+a]+=s*t
 return solver(M)
def second(m,w,shape,f,l,k,Pctx,sign=1):
 # h_i= i*l*f_i.  X5=1, X6=-l, k^3=1. P=d45^3; R=d56^3.
 U,z,S,p=shape
 one=m[0]**0
 z0=one*0
 assert sum(a*b for a,b in zip(m,f))==0
 solve=response(m,w,U,p)
 v=solve([a/b for a,b in zip(f,w)]+[z0]*4)
 V=[z0,v[4],v[5]]
 L=sum(a*b*c/d for a,b,c,d in zip(m,f,V,w))/2
 G=sum(a*b for a,b in zip(m,U))+(sum(m)+l+2)*z
 R=Pctx.gen()
 P=1-R*(l+1)
 assert l+1!=0 and 1+k/l!=0
 quad=R**2*((1+l)**3*(1+k/l)**3)-P**2
 # Raising to a cube includes every d14 and d45 phase.
 cub=P**2*(l**6*S**4*L**3)+(Pctx([z])-R*G)**3*((l-k/l)**3*sign)
 return quad.gcd(cub).degree()==0 and (quad.degree()==2 or cub.degree()==3)
def b_torque(K,m,w,shape):
 # Enumerate all first-torque-compatible sign ratios and ALL m5 cube roots.
 Pctx=fq_default_poly_ctx(K)
 one=K(1); zero=K(0)
 ks=[x for x,j in (Pctx.gen()**3-1).roots()]
 assert len(ks)==3
 W=[z.sqrt().inverse()for z in w]
 vals=[[s*z for s,z in zip(e,W)] for e in signs]
 a=[sum(x*y for x,y in zip(m,v))for v in vals]
 assert all(t!=0 for t in a)
 n=0;fail=[]
 for j,k in product(range(4),repeat=2):
  if j==k:continue # rho=-1, impossible at positive mass
  rho=-(a[k]/a[j])**2
  f=[x-(a[j]/a[k])*y for x,y in zip(vals[j],vals[k])]
  masses=[z for z,h in (Pctx.gen()**3-Pctx([rho])).roots()]
  assert len(masses)==3 and rho!=-1
  for l,phase in product(masses,ks):
   n+=1
   if not second(m,w,shape,f,l,phase,Pctx):fail.append((j,k,l,phase))
 return n,fail


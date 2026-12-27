"""Verify the entire squarefree fibre over the algebraic closure, including
auxiliary held-out primes. Discovery of x(t) is separate and optional.
"""
from c_shape import *
from c_project import MAIN,HELD,preliminary,readG
from pathlib import Path
import sys
EXPECTED={'C2':(1,1),'C4a':(-1,-1),'C4b':(1,-1)}
def direct_phase(m,w,shape,f):
 # Differentiate p^2*((U_i-U_j)*(W_i-W_j))^3 = const
 # before substituting into the original rows. No use of response's matrix.
 U,z,S,p=shape
 O=m[0]**0;Z=O*0
 N=[*m,O]
 u=[*U,Z];v=[*w,Z]
 edges=[]
 for i,j in combinations(range(4),2):
  a,b=u[i]-u[j],v[i]-v[j]
  edges.append((i,j,a,b,p[i,j],-3*p[i,j]/(2*a*b)))
 def linear(t):
  du=t[:3]+[Z];dw=[Z]+t[4:]+[Z]
  A=[t[3]+a for a in du[:3]];B=list(dw[:3])
  for i,j,a,b,P,r in edges:
   da=du[i]-du[j];db=dw[i]-dw[j]
   dp=r*(da*b+a*db)
   ra=dp*a+P*da;rb=dp*b+P*db
   A[i]-=N[j]*ra;B[i]-=N[j]*rb
   if j!=3:A[j]+=N[i]*ra;B[j]+=N[i]*rb
  return A+B+[sum(m[i]*dw[i]for i in range(3))]
 cols=[linear([O*int(i==j)for i in range(6)])for j in range(6)]
 M=[list(row)for row in zip(*cols)]
 # Column rank, compatibility, and an independent multiplication check.
 solve=torque.solver(M)
 rhs=[a/b for a,b in zip(f,w)]+[Z]*4
 sol=solve(rhs)
 assert linear(sol)==rhs
 dw=[Z]+sol[4:]
 # h_i=ell*C_i5+C_i6, h_i/h_0=f_i, h_0^2=s, s^2=-4.
 # dot(T)/d^2=s*B. For k=1, P not zero.
 B=-sum(a*b*c/d for a,b,c,d in zip(m,f,dw,w))/2
 B.unit('direct k=1')
 G=sum(a*b for a,b in zip(m,U))+(sum(m)+3)*z
 def mul(a,b):
  c=[Z]*(len(a)+len(b)-1)
  for j,d in enumerate(a):
   for h,e in enumerate(b):c[j+h]+=d*e
  return c
 def sub(a,b):
  c=list(a)+[Z]*max(0,len(b)-len(a))
  for j,t in enumerate(b):c[j]-=t
  return c
 def scale(a,s):return [t*s for t in a]
 def rem(a,b):
  a=list(a)
  assert b and b[-1].unit('Euclidean lc')
  inv=b[-1].inverse()
  while len(a)>=len(b):
   c=a[-1]*inv
   for j,t in enumerate(b):a[len(a)-len(b)+j]-=c*t
   assert a[-1]==0
   while a and a[-1]==0:a.pop()
  return a
 P=[O,-2*O];D=[z,-G]
 # Nontrivial k: k^2+k+1=0, (1-k)^3=-3(1+2k).
 # Take the norm in s of -4s*A - 3(1+2k)*D^3.
 A=scale(mul(P,P),S**4*B**3)
 d3=mul(mul(D,D),D)
 eq=sub(scale(mul(A,A),64),scale(mul(d3,d3),27))
 quad=sub(mul(P,P),[Z,Z,-8*O])
 a,b=eq,quad
 while len(b)>1:
  a,b=b,rem(a,b)
 assert len(b)==1 and b[0].unit('direct k primitive')
 print(guard(),'direct signed derivative rank 6, compatibility and both upper tests OK',flush=True)
def test(label,p,find=False,direct=False,checkH=True):
 print(guard(),label,p,'begin all-root check',flush=True)
 path=Path(f'cdiag/{label}_{p}_x1.npy')
 h=geth(label,p,2,1)
 if checkH:assert h==preliminary(label,p)
 if not path.exists():
  assert find
  from c_sub import candidate
  candidate(label,p)
 A=readG(label,3,p)
 assert h.gcd(norm(A,p,nmod_poly(Ucoeff(label),p)).derivative()).degree()==0
 R=Ring(h)
 pos=xyz(label,R,A,path)
 assert pos[2].degree()<h.degree()
 # Detect a modification of the proposed x coordinate. At most one common x.
 bad=pos[2]+1
 assert any(R.eval(R.extract(label,i,pos[1])[0],bad) for i in (0,3))
 m,w,r=normalized(R,pos)
 shape=lower(R,m,w,r)
 print(guard(),'lower rows and coordinate tamper OK',flush=True)
 if direct:
  accepted=[]
  for s,t in product((1,-1),repeat=2):
   d1=s/w[1];d2=t/w[2]
   a=(d2-m[0]**2-d1)/(2*m[0]);b=-m[0]-a
   if (a*a-d1).vanishes('squared first torque'):
    assert b*b==d2
    accepted.append((s,t))
    direct_phase(m,w,shape,[Elt(R,1),a,b])
  assert accepted==[EXPECTED[label]]
 else:
  assert allsigns(R,m,w,shape)==1
  s,t=EXPECTED[label];a,b,c=m[0]**2,s/w[1],t/w[2]
  assert (a-b-c)**2-4*b*c==0
 print(guard(),'ALL ROOTS VERIFIED',label,p,h.degree(),EXPECTED[label],'direct',direct,flush=True)
if __name__=='__main__':
 for lab in sys.argv[2:]:
  if sys.argv[1]=='held':
   for p in HELD:test(lab,p,True,False,False)
  elif sys.argv[1]=='direct':test(lab,MAIN,False,True,False)
  elif sys.argv[1]=='verify':
   for p in (MAIN,)+HELD:test(lab,p,False,p==MAIN,True)
  else:raise ValueError(sys.argv[1])

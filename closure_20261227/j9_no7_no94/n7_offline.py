"""No. 7.  A wing off a line through the central mass and two other wings.
This is the q_i=0 guard on the distinct-cube chart, checked independently.
"""
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_poly,fmpz
from itertools import product
from functools import reduce
X=fmpz_mpoly_ctx.get(['w','t']);w,t=X.gens();h=w*w+w+1
HELD=(1000000007,1000000009)
def to1(f):
 v=[0]*(int(f.degrees()[1])+1)
 for (i,j),a in f.terms():
  assert i==0
  v[j]=int(a)
 return fmpz_poly(v)
def mod(f,p):return nmod_poly([int(x)%p for x in f.coeffs()],p)
def check():
 count=0
 for s,r in product((1,-1),repeat=2):
  J=t*t+s;K=t*t*(1+t)
  P=9*(K-J)*(t-1)**2-4*r*K+4*J*(t-1)**3
  B=t*(t-1)*(t+1)*J*(t**3-s)*(J-K)*(t**3*J-s*K)
  P1=to1(P)
  for a,b in product(range(3),repeat=2):
   W=w**b-1-t*(w**a-1)
   V=J**2*t**3*(t-1)**3-K**2*W**3
   U=V%h
   N=(U*U.compose(-1-w,t))%h
   assert N==V.resultant(h,0)
   N1=to1(N)
   for z in (2,-3,5):
    p0=V.subs({'t':z}).resultant(h,0)
    assert p0==N1(z) and p0!=(N1+1)(z)
    assert P1(z)==9*((1+z)*z*z-z*z-s)*(z-1)**2-4*r*(1+z)*z*z+4*(z*z+s)*(z-1)**3
   g=N1.gcd(P1); bad=to1(B);q=g
   while q.degree()>0:
    z=q.gcd(bad)
    if z.degree()<1:break
    q=q//z
   for p in HELD:
    assert fmpz(p).is_prime()
    from flint import nmod_mpoly_ctx
    M=nmod_mpoly_ctx.get(['w','t'],p)
    def cv(f):return M.from_dict({ij:int(v)%p for ij,v in f.terms()})
    assert cv(V).resultant(cv(h),0)==cv(N)!=cv(N+1)
    a0,b0=mod(P1,p),mod(N1,p)
    assert a0.gcd(b0)*int(g.leading_coefficient())==mod(g,p)
   print('signs',s,r,'phases',a,b,'gcd',g.degree(),'residual',q,flush=True)
   assert q.degree()==0
   count+=1
 print(count,'collinearity tests OK, integer evaluations, held',HELD,'and tamper OK')
if __name__=='__main__':check()

from flint import fmpz_mpoly_ctx, fmpz_mpoly, fmpz_poly, nmod_poly, ctx
from time import perf_counter as now
import sys
ctx.threads=1
R=fmpz_mpoly_ctx.get(['u','h','b','c'])
u,h,b,c=R.gens()
def system(a=1):
 P=u**3-a*u**2+b*u-c
 def tr(f):
  f=f%P
  return (3*f.subs({'u':0})+a*f.derivative(0).subs({'u':0})+(a**2-2*b)*(f.derivative(0).derivative(0)//2))
 q=h-u**3
 g=u**2-a*u+b
 U=tr(u**3)
 S=3*h-U
 Q=h**3-U*h**2+tr(g**3)*h-c**3
 G=(h**2-(U-u**3)*h+g**3)%P
 T=tr(q*g**2)
 D=2*tr(q**4*g**4)-tr(q**2*g**2)**2
 N=((S-q)*T-S*q*g**2)%P
 E=((N**3%P)*( (4*S*h+9*G)**2%P)-16*c**6*S**2*(G**3%P))%P
 F=c**4*Q**2*(441*h**2+84*h*U-32*U**2)-36*D*tr(g**5*q**2)
 pol=[E.subs({'u':0}),E.derivative(0).subs({'u':0}),E.derivative(0).derivative(0)//2,F]
 assert E==sum(pol[i]*u**i for i in range(3))
 return pol,[c,Q,S,h]
def stats(f):return (f.degrees(),f.total_degree(),len(f),max(int(abs(x)).bit_length() for x in f.coeffs()))
def save(f,name):
 with open(name,'w') as out: out.write(str(f))
def get(name):
 return fmpz_mpoly(open(name).read(),R)
if __name__=='__main__':
 J,guards=system()
 print([stats(f) for f in J])
 for i in range(3):
  t=now()
  r=J[i].resultant(J[3],1)
  print('res',i,stats(r),now()-t)
  save(r,f'r7_{i}.txt')
  if i==0: g=r
  else:
   g=g.gcd(r)
   print('gcd',stats(g),g.factor() if len(g)<1000 else '')
 print('fac',g.factor())


from c_system import *
from math import comb
def c2kill(f,verbose=False):
 # Divide by linear factors in Q(v)[u]/(u^3-U)[x]. All factors at x=-u/(v*(1+v))
 # have forbidden V0=V1 independently of y. The Laurent denominator is explicitly tracked.
 d=fmpz_poly([0,1,1]);U=fmpz_poly([0,-1,-2,-2,-2,-1])
 P=u**3-chart('C2')[-1];D=v*(1+v)
 t=0;g=f
 while True:
  dx,dv=map(int,g.degrees()[-2:])
  A=[[[0]*(dv+1) for i in range(3)]for j in range(dx+1)]
  for (_,i,j,k),a in g.terms():A[j][i][k]=a
  A=[[fmpz_poly(h)for h in rows]for rows in A]
  out={}
  r=A[-1]
  # descending quotient in powers of d; divide by the monic (x+u/d)
  # each step: q[j-1] = g[j] - (u/d) q[j]
  n=0
  quot=[]
  for j in range(dx,0,-1):
   quot.append((j-1,n,r))
   v0=[U*r[2],r[0],r[1]]
   n+=1
   qd=d**n
   r=[qd*a-b for a,b in zip(A[j-1],v0)]
   while n and all(not a%d for a in r):
    r=[a//d for a in r];n-=1
  if any(r):break
  e=max(k for j,k,r in quot)
  for j,k,r in quot:
   for i,a in enumerate(r):
    for l,z in enumerate((a*d**(e-k)).coeffs()):
     if z:out[0,i,j,l]=z
  h=ctx4.from_dict(out)
  assert (g*D**(e+1)-h*(D*x+u))%P==0
  g=h;t+=1
  if verbose:print('remove',t,'mul by d^',e,inf(g))
 assert t>=1
 if verbose:print('valuation',t)
 return g
if __name__=='__main__':
 for i in range(4):
  f=read_sparse(Path('cgen')/saved('C2',i))
  g=c2kill(f,True)
  (Path('cgen')/saved('C2',i,'K')).write_text(str(g))


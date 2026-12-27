from c_bad import norm3
from c_eval import *
from crt_job import guard,digest
def main(label,idx=(0,3)):
 dest=Path('cnorm');dest.mkdir(exist_ok=True)
 for i in idx:
  print(guard(),label,i,flush=True)
  f=cf(label,i);us=Ucoeff(label)
  U=ctx4.from_dict({(0,0,0,j):a for j,a in enumerate(us)if a})
  m,d=map(int,f.degrees()[-2:])
  step=3*d+2*(len(us)-1)+1
  E=[[0]*(step*m+d+1)for _ in range(3)]
  for (r,k,s,t),a in f.terms():
   assert r==0;E[k][s*step+t]=int(a)
  a,b,c=map(fmpz_poly,E)
  u0=fmpz_poly(us)
  h=a**3+u0*(b**3+u0*c**3-3*a*b*c)
  print('degree',m,d,step,h.degree(),h.height_bits(),guard(),flush=True)
  A=h.coeffs(); L=[fmpz_poly(A[j:j+step])for j in range(0,len(A),step)]
  for xx,tt in [(2,3),(-3,5),(5,-7)]:
   aa,bb,cc=[fmpz_poly([r[step*j:step*j+d+1]and fmpz_poly(r[step*j:step*j+d+1])(tt) for j in range(m+1)])(xx)for r in E]
   assert fmpz_poly([v(tt)for v in L])(xx)==aa**3+u0(tt)*(bb**3+u0(tt)*cc**3-3*aa*bb*cc)
  g=L[-1]
  for R in L:g=g.gcd(R)
  print('content',g.degree(),g.factor(),flush=True)
  path=dest/f'{label}_{i}.txt'
  with open(path,'w')as out:
   for R in L:
    Q,r=divmod(R,g)
    assert r==0 and g*Q==R
    print(' '.join(str(a)for a in Q.coeffs()),file=out)
  print('saved',digest(path),guard(),flush=True)
def readm(label,i):
 return [fmpz_poly([int(z)for z in s.split()])for s in (Path('cnorm')/f'{label}_{i}.txt').read_text().splitlines()]
if __name__=='__main__':
 for lab in sys.argv[1:]:main(lab)

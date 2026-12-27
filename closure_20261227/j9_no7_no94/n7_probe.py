from crt_audit import *
from n7sym import system, R, u,h,b,c
def as_univ(f,idx):
 v=[0]*(int(f.degrees()[idx])+1)
 for I,t in f.terms():
  assert sum(I)==I[idx]
  v[I[idx]]=int(t)
 return fmpz_poly(v)
def exc():
 for e,a in json.loads(Path('n7_factors.json').read_text()).items():
  H=fmpz_poly(a)
  for t,k in H.factor()[1]:yield int(e)*k,t
def rows(r,p):
 # coefficients of c-polynomial, evaluated b in Fp
 D=[[] for j in range(int(r.degrees()[-2])+1)]
 for (_,_,i,j),a in r.terms():
  if len(D[i])<=j:D[i].extend([0]*(1+j-len(D[i])))
  D[i][j]=int(a)%p
 return [nmod_poly(t,p)for t in D]
def main():
 print(guard(),flush=True)
 J,g=system(0);J=[f.subs({'c':1}) for f in J]
 rj=[as_univ(f.resultant(J[3],1),2)for f in J[:3]]
 print('a0',[(t.degree(),t.height_bits())for t in rj],rj[0].gcd(rj[1]).gcd(rj[2]).factor(),flush=True)
 rs=load7(); J,g=system()
 for e,H in exc():
  print('EXC',e,H,flush=True)
  for p in itertools.islice(primes(2,1000000097),80):
   roots=modpoly(H,p).roots()
   if not roots:continue
   A=[rows(f,p)for f in rs]
   for z,_ in roots[:1]:
    z=int(z)
    fs=[nmod_poly([int(f(z))for f in L],p)for L in A]
    gcd=fs[0].gcd(fs[1]).gcd(fs[2])
    print('at',p,z,[t.degree()for t in fs],gcd.factor(),flush=True)
    for x,k in gcd.roots():
     x=int(x)
     P=[modpoly(as_univ(f.subs({'b':z,'c':x}),1),p)for f in J+g]
     gg=P[0].gcd(P[1]).gcd(P[2]).gcd(P[3])
     print(' c',x,k,'hdeg',[t.degree()for t in P[:4]],'h',gg.factor(),'guards',[gg.gcd(t).degree()for t in P[4:]],flush=True)
   break
if __name__=='__main__':main()

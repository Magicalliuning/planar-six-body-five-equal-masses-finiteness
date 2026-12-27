"""Exact exceptional parameter polynomials over Z, derived independently of CRT."""
from c_system import *
import functools
def to1(f,label):
 assert not any(f.degrees()[:3]) or f.is_constant()
 v=fmpz_poly([int(f[(0,0,0,j)])for j in range(int(f.degrees()[-1])+1)])
 return v(fmpz_poly([1,1])) if label=='C4b' else v
def norm3(f,idx,Z):
 co=[{}for _ in range(3)]
 for e,a in f.terms():
  assert e[idx]<3
  ix=list(e);ix[idx]=0;co[e[idx]][tuple(ix)]=a
 a,b,c=[ctx4.from_dict(S) for S in co]
 return a**3+Z*b**3+Z**2*c**3-3*Z*a*b*c
def exact(lab):
 C=Incidence(lab,False)
 A,B,C0,n,d,Y,U=chart(lab)
 Pu=C.Pu
 def normu(f):return to1(norm3(f%Pu,1,U),lab)
 out={}
 def save(name,f):
  if not f:print(name,'ZERO');return
  k,h=f.factor()
  assert f==k*functools.reduce(lambda x,y:x*y,[q**j for q,j in h],fmpz_poly([1]))
  out[name]=h
  print(lab,name,f.degree(),[(z.degree(),e,str(z)if z.degree()<11 else z.height_bits())for z,e in h],flush=True)
 save('guard',normu(C.guards*(B-C0)))
 save('w01',normu(A*d+n*B))
 save('w02',normu(A*d+n*C0))
 save('m+2',normu(n+2*d))
 save('m-1',normu(n-d))
 save('D0',normu(norm3(C.normY(C.D)%(x**3-1),2,one)))
 for i in [-1,1]:
  for j in [-1,1]:
   f=n**3*B**2*C0**2+A**2*d**3*(i*C0**2+j*B**2)
   save('isotropic%d%d'%(i,j),normu(f))
 return out
if __name__=='__main__':
 import json
 for l in sys.argv[1:]:
  hs=exact(l)
  Path('cdiag').mkdir(exist_ok=True)
  Path(f'cdiag/{l}_exact.json').write_text(json.dumps({k:[[[int(z)for z in q.coeffs()],e]for q,e in v]for k,v in hs.items()},sort_keys=True,indent=1))

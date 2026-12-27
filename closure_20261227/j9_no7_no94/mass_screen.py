"""Independent exact confirmation of every small mass-cube screen by
Descartes subdivision on the positive axis, after square-free reduction.
"""
import sys,json
from pathlib import Path
from flint import fmpz_poly,fmpz,nmod_poly
from c_catalogue import catalogue,mass,masses,sturmpoly
X=fmpz_poly([0,1])
HELD=(2147352577,2145976321)
def changes(f):
 s=[1 if v>0 else -1 for v in f.coeffs()if v]
 return sum(a!=b for a,b in zip(s,s[1:]))
def split(f,path,leaves,roots):
 assert f and len(path)<256
 v=changes(f)
 if v<=1:
  leaves.append((path,int(v)))
  return
 d=f.degree()
 # Partition x>0 into x=y/(2+y), x=1, x=1+2*y, y>0.
 L=sum(c*X**j*(2+X)**(d-j)for j,c in enumerate(f.coeffs()))
 R=f(1+2*X)
 if not f(1):
  assert R[0]==0 and L.degree()<d
  R,r=divmod(R,X);assert not r
  roots.append(path)
 assert L[0] and R[0]
 split(L,path+'0',leaves,roots);split(R,path+'1',leaves,roots)
def as_list(f):return [int(x)for x in f.coeffs()]
def cert(lab):
 out=[]
 n,d=mass(lab);tested=0;positive=0;maxdepth=0
 for h,e,kind in catalogue(lab):
  row=dict(factor=as_list(h),multiplicity=int(e),origin=kind)
  out.append(row)
  if kind=='open':
   assert not (X*(X*X-1)*(X*X+1))%h
   continue
  K=masses(lab,h)
  assert K[0] and K.degree()==h.degree()
  G=K.gcd(K.derivative())
  Q,r=divmod(K,G);assert not r and Q.gcd(Q.derivative()).degree()==0
  leaves=[];roots=[]
  split(Q,'',leaves,roots)
  num=sum(i for _,i in leaves)+len(roots)
  assert num==sturmpoly(K)==sturmpoly(Q)
  for p in HELD:
   assert fmpz(p).is_prime()
   def cv(f):return nmod_poly([int(x)%p for x in f.coeffs()],p)
   a,b,c,k=map(cv,[h,n,d,K])
   assert a.degree()==h.degree() and k.degree()==K.degree()
   # More than the determinant's degree many evaluations in the mass variable.
   for t in range(2,K.degree()+6):
    j=t*c-b
    assert j.degree()==n.degree()
    assert a.resultant(j)==k(t)!=(k+1)(t)
  for t in (2,-3,5):
   assert h.resultant(t*d-n)==K(t)!=(K+1)(t)
  tested+=1;positive+=int(num>0)
  maxdepth=max(maxdepth,max(len(a)for a,b in leaves))
  row.update(mass_cube_polynomial=as_list(K),squarefree=as_list(Q),positive=num,
             leaves=leaves,split_point_roots=roots)
 print(lab,'tested',tested,'positive factors',positive,'max depth',maxdepth,
       'Descartes = Sturm, held',HELD,'three exact values and tamper OK',flush=True)
 return out
if __name__=='__main__':
 labels=sys.argv[1:]or ['C2','C4a','C4b']
 data={lab:cert(lab)for lab in labels}
 Path('mass_screen.json').write_text(json.dumps(data,indent=1,sort_keys=True)+'\n')

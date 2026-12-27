from c_modscan import *
from c_catalogue import catalogue
def to_mod(a,p):return nmod_poly([int(z)%p for z in a.coeffs()],p)
def valuations(x,H,e):
 out=0
 for j in range(e.bit_length()-1,-1,-1):
  k=1<<j
  if k+out>e:continue
  t,r=divmod(x,H**k)
  if not r:out+=k;x=t
 return out
def analyze(lab,p=4293230593):
 A=fetch(lab,3,p)
 D=A[0].gcd(A[1]).gcd(A[2])
 print(guard(),lab,'content degree',D.degree())
 ans=[]
 for H,e,n in catalogue(lab):
  h=to_mod(H,p)
  v=valuations(D,h,e//3)
  print(n,H.degree(),e,'content power',v,'residual',e-3*v,'lc',H.leading_coefficient(),flush=True)
  ans.append(v)
 r=sum(q.degree()*v for (q,e,c),v in zip(catalogue(lab),ans))
 b=sum(q.degree()*(e-3*v)for(q,e,c),v in zip(catalogue(lab),ans))
 print('detected',r,'remaining',b,'D hidden',D.degree()-r)
 Path('cdiag',lab+'_valuation.json').write_text(json.dumps(ans))
 return ans
if __name__=='__main__':
 for lab in sys.argv[1:]:analyze(lab)

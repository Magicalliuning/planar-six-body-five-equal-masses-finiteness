"""Produce and check explicit integer dual certificates, without trusting
a floating point assignment bound.  Each row/column datum has an integer witness.
"""
import math,sys,json,hashlib,itertools
from pathlib import Path
from crt_job import load7,guard,primes
from b_sym import bread
from c_eval import cf,Ucoeff
from scipy.optimize import linear_sum_assignment
from flint import fmpz
import numpy as np

def rows(f,C):
 degree=int(f.degrees()[-2])
 a=[None]*(degree+1);b=a.copy();w=[0]*len(a)
 e=(2 if C=='C4b'else 5) if C else 0
 scale=3 if C else 1
 rho=2 if C else 1
 if C:
  u=Ucoeff(C)
  assert u[-1] and len(u)==e+1 and not u[0] and u[1] and sum(map(abs,u))<=rho**3
 for exp,z in f.terms():
  i,j=map(int,exp[-2:]);k=int(exp[1]) if C else 0
  assert 0<=k<=2
  p,q=j*scale+k,j*scale+e*k
  a[i]=min(a[i],p)if a[i]is not None else p
  b[i]=max(b[i],q)if b[i]is not None else q
  w[i]+=abs(int(z))*rho**k
 return {'m':degree,'sq':sum(t*t for t in w),'low':a,'high':b,
         'sha256':hashlib.sha256(str(f).encode()).hexdigest()}
def dual(f,g,key,sgn):
 m,n=f['m'],g['m'];M=m+n
 edges=[]
 for obj,size in [(f,n),(g,m)]:
  for i in range(size):edges.append({i+j:sgn*v for j,v in enumerate(obj[key])if v is not None})
 costs=np.full((M,M),-10**8,dtype=np.int64)
 for i,row in enumerate(edges):
  for j,z in row.items():costs[i,j]=z
 ii,jj=linear_sum_assignment(costs,maximize=True)
 assert list(ii)==list(range(M))
 pair=list(map(int,jj))
 assert sorted(pair)==list(range(M))
 c=[0]*M
 for _ in range(M):
  changed=False
  for a,j0 in zip(edges,pair):
   d=c[j0]-a[j0]
   for j,k in a.items():
    if c[j]<d+k:c[j]=d+k;changed=True
  if not changed:break
 r=[a[j]-c[j] for a,j in zip(edges,pair)]
 # Verify each inequality using only Python integers and original nonzero entries.
 assert all(r[i]+c[j]>=v for i,row in enumerate(edges)for j,v in row.items())
 val=sum(r)+sum(c)
 assert val==sum(a[j] for a,j in zip(edges,pair))
 return {'sign':sgn,'row':r,'column':c,'permutation':pair,'total':sgn*val}
def proof(name,F,G,C,primary):
 f,g=rows(F,C),rows(G,C)
 a,b=dual(f,g,'low',-1),dual(f,g,'high',1)
 m,n=f['m'],g['m']
 scale=3 if C else 1
 lo,hi=a['total']//scale,b['total']//scale
 mult=2*(m+n)//3+1 if C else 1
 H=mult*math.isqrt(f['sq']**n*g['sq']**m)
 paths=[]
 ans=dict(label=name,f=f,g=g,scale=scale,lower=a,upper=b,lo=lo,hi=hi,
          multiplier=mult,height_hex=hex(H),height_bits=H.bit_length(),crt=primary)
 if primary:
  md=json.loads((Path(name)/'params.json').read_text())
  assert (m,n)==(md['m'],md['n'])
  assert [f['sha256'],g['sha256']]==md['sha'if C else 'sha256_inputs']
  assert [lo,hi]==([md['lo'],md['hi']]if C else md['bd'])
  assert H==int(md['height_hex'if C else 'height_bound_hex'],16)
  ps=md['primes']
  assert len(set(ps))==len(ps) and all(fmpz(p).is_prime()for p in ps)
  P=math.prod(ps)
  assert P==int(md['modulus_hex'],16) and P>2*H
  ans.update(P_bits=P.bit_length(),P_hex=hex(P),count=len(ps),first=ps[0],last=ps[-1])
  held=[2147352577,2145976321]if C else [1000000007,1000000009,1699999997,1699999991]
  assert not set(held).intersection(ps)
 else:
  held=[4293230593,2147352577,2145976321] if C else [1000000007,1000000009]
 assert all(fmpz(p).is_prime()and p>hi+10 for p in held)
 ans.update(extra_or_auxiliary=held,points=hi-lo+4)
 print(guard(),name,'m n',m,n,'support',lo,hi,'points',hi-lo+4,'Hbits',H.bit_length(),'CRT',primary,flush=True)
 return ans
def emit(args):
 out=[]
 if '7' in args:
  f,g,h=load7()
  out+=[proof('crt7',f,g,None,True),proof('7_R02',f,h,None,False)]
 if 'B4' in args:
  a=bread()
  out.extend(proof('crtB'+str(i),a[0],a[i],None,True)for i in (1,2,3))
 for lab in ['C2','C4a','C4b']:
  if lab not in args:continue
  f=cf(lab,0)
  out.extend(proof(('crt'+lab)if k==3 else lab+'_G2',f,cf(lab,k),lab,k==3)for k in (3,2))
 return out
if __name__=='__main__':
 print(guard(),'start bounds',flush=True)
 L=emit(sys.argv[1:] or ['B4','7','C2','C4a','C4b'])
 Path('limits.json').write_text(json.dumps(L,indent=1,sort_keys=True)+'\n')
 print('VERIFIED',len(L),'integer dual certificates',guard(),flush=True)

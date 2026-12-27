if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
"""Bounded integer reconstruction of the first resultant in the cubic algebra."""
from c_reference import *
from crt_audit import combine,save_poly,load_poly,modpoly
import math,gc,json
def _reject_bool(root):
    stack=[root]
    while stack:
        obj=stack.pop()
        if isinstance(obj,bool):raise ValueError('bool rejected in strict JSON')
        if isinstance(obj,list):stack.extend(obj)
        elif isinstance(obj,dict):stack.extend(obj.values())
    return root
def _strict_pairs(pairs):
    d={}
    for k,v in pairs:
        if k in d:raise ValueError(f'duplicate JSON key: {k!r}')
        d[k]=v
    return d
def _reject_float(s):raise ValueError(f'float rejected in strict JSON: {s}')
def _reject_const(s):raise ValueError(f'constant rejected in strict JSON: {s}')
def _load_strict_json(text):
    return _reject_bool(json.loads(text,object_pairs_hook=_strict_pairs,parse_float=_reject_float,parse_constant=_reject_const))
def extra(label,i,p):
 return Path('crt'+label)/'extra'/f'G{i}_{p}.bin'
def read_vector(path,p,n):
 a=np.fromfile(path,dtype='<u4')
 assert len(a)==n*3 and int(a.max())<p
 return a.reshape(3,n)
def file_hashes(d,md):
 rows=[s.split() for s in (d/'hashes.txt').read_text().splitlines()]
 assert [int(s[1])for s in rows]==md['primes']
 return {int(s[1]):s[0]for s in rows}
def pathA(label,j):
 return Path('crt'+label)/f'bounded_{j}.bin'
def readA(label):
 d=Path('crt'+label)
 a=_load_strict_json((d/'audit.json').read_text())
 out=[]
 for j in range(3):
  f=pathA(label,j);assert digest(f)==a['sha256'][j]
  out.append(load_poly(f))
 return out
def audit(label):
 print(guard(),'AUDIT',label,flush=True)
 d=Path('crt'+label);md=_load_strict_json((d/'params.json').read_text())
 f,g,m2=cfg(label,3)
 assert md==m2
 ps=md['primes']
 assert len(set(ps))==len(ps) and not set(ps).intersection(HELD)
 assert all(fmpz(p).is_prime() and p%9 in (4,7) and (p-1)%32768==0 for p in ps)
 h0=isqrt(md['sqa']**md['n']*md['sqb']**md['m'])
 bound=h0*(2*(md['m']+md['n'])//3+1)
 prod0=math.prod(ps)
 assert prod0>2*bound and prod0==int(md['modulus_hex'],16)
 assert bound==int(md['height_hex'],16)
 lo,hi=md['lo'],md['hi'];length=hi-lo+1
 print('bits and degree',bound.bit_length(),prod0.bit_length(),lo,hi,'primes',len(ps),flush=True)
 hsh=file_hashes(d,md)
 A=np.empty((len(ps),3,length),dtype='<u4')
 for i,p in enumerate(ps):
  q=d/f'raw/{p}.bin'
  assert digest(q)==hsh[p]
  A[i]=read_vector(q,p,length)
 print(guard(),'residues verified',flush=True)
 result=dict(held=list(HELD),degree=[],low=[],height=[],sha256=[],exact={},tamper='independent +1 in every component')
 for z in [2,-3,5]:
  path=d/f'value_{z}.json';result['exact'][str(z)]=digest(path)
 for j in range(3):
  coeffs=[]
  for k in range(0,length,4000):
   guard()
   coeffs.extend(combine(ps,A[:,j,k:k+4000],prod0.bit_length()))
  assert max(map(abs,coeffs))<=bound
  q=fmpz_poly(coeffs)
  assert q and q.degree()<=hi-lo
  result['degree'].append(q.degree()+lo)
  result['low'].append(next(i for i,a in enumerate(coeffs) if a)+lo)
  result['height'].append(q.height_bits())
  print(guard(),'component',j,'degrees',result['low'][-1],result['degree'][-1],'height',q.height_bits(),flush=True)
  bad=q+1
  for z in [2,-3,5]:
   t=int(_load_strict_json((d/f'value_{z}.json').read_text())[j],16)
   assert t and q(z)*fmpz(z)**lo==t and bad(z)*fmpz(z)**lo!=t
  for p in HELD:
   assert fmpz(p).is_prime() and p>hi+10
   a=read_vector(extra(label,3,p),p,length)
   b=nmod_poly(a[j].tolist(),p)
   assert b==modpoly(q,p) and b!=modpoly(bad,p)
   print('component',j,'held',p,'OK, integer evaluations and tamper OK',flush=True)
  path=pathA(label,j)
  save_poly(path,q)
  assert q==load_poly(path)
  result['sha256'].append(digest(path))
  del q,bad,coeffs;gc.collect()
 result['guard']=guard()
 (d/'audit.json').write_text(json.dumps(result,indent=1,sort_keys=True))
 print('VERIFIED',label,result,flush=True)
if __name__=='__main__':
 for lab in sys.argv[1:]:audit(lab)

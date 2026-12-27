if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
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
"""Compute certified integer resultants via bounded CRT on a Sylvester support.
Every residue has a cheap independent x-evaluation.  The final audit uses two
entire additional primes, integer evaluation, and a negative test.
"""
from fastres import *
from pathlib import Path
from math import isqrt
import hashlib,json,os,datetime,zoneinfo,itertools,concurrent.futures,multiprocessing
def guard():
 now=datetime.datetime.now(zoneinfo.ZoneInfo('Asia/Shanghai'))
 free=int(next(s.split()[1] for s in open('/proc/meminfo') if s.startswith('MemAvailable:')))
 assert free>=12582912,(now,free)
 assert len(os.sched_getaffinity(0))<=4 and os.nice(0)>=19
 assert all(os.getenv(a)=='1' for a in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'])
 return now.isoformat(timespec='seconds')
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def hbound(f,g):
 # Bound each coefficient via the unit circle and Hadamard on the Sylvester determinant.
 def sqnorm(z):
  v=[0]*(int(z.degrees()[-2])+1)
  for e,k in z.terms(): v[e[-2]]+=abs(int(k))
  return sum(x*x for x in v)
 a,b=sqnorm(f),sqnorm(g); m,n=[int(z.degrees()[-2])for z in (f,g)]
 B=isqrt(a**n*b**m)
 return (m,n,a,b,B)
def load7():
 from n7sym import get
 fs=[get(f'r7_{i}.txt') for i in range(3)]
 fs=[z//z.term_content() for z in fs]
 return [f.compose(*[f.context().gen(j) for j in (0,1,3,2)]) for f in fs]
def specialize(f,x):
 v=[0]*(int(f.degrees()[-2])+1)
 for e,k in f.terms():v[e[-2]]+=int(k)*x**e[-1]
 return fmpz_poly(v)
def verify_mod(f,g,evaluations,p,lo,v):
 h=nmod_poly(v.tolist(),p)
 for x,(a,b) in evaluations.items():
  a,b=[nmod_poly([int(t)%p for t in z.coeffs()],p) for z in (a,b)]
  if a.degree()==f.degrees()[-2] and b.degree()==g.degrees()[-2]:
   assert int(h(x))*pow(x,lo,p)%p==int(a.resultant(b)),(p,x)
   return
 raise ValueError(p)
def work(job):
 i,p=job
 now=guard()
 if os.getenv('SPRINT_DEADLINE')=='1' and now>='2026-12-27T07:30:00':raise RuntimeError('cutoff')
 path=dest/f'raw/{p}.bin'
 if path.exists():
  arr=np.fromfile(path,dtype='<u4')
  assert len(arr)==bd[1]-bd[0]+1
 else:
  arr=ntteval(f,g,p,bd,True)
  verify_mod(f,g,ev,p,bd[0],arr)
  arr.tofile(path.with_suffix('.tmp'))
  os.replace(path.with_suffix('.tmp'),path)
 return i,p,digest(path),int(np.count_nonzero(arr))
def run(label,z1,z2,threads):
 global f,g,ev,bd,dest
 print(guard(),label,threads,flush=True)
 dest=Path(label);(dest/'raw').mkdir(exist_ok=True,parents=True)
 f,g=z1,z2
 bd=bounds(f,g)
 ev={k:(specialize(f,k),specialize(g,k))for k in (2,-3,7,11)}
 m,n,a,b,B=hbound(f,g)
 ntt=nttsize(f,g,bd)
 P=1
 ps=[]
 for p in primes(ntt):
  ps.append(p);P*=p
  if P>2*B:break
 assert P>2*B
 print('m n',m,n,'bd',bd,'rowsq',a,b,'Bbits',B.bit_length(),'Pbits',P.bit_length(),'nprimes',len(ps),'last',ps[-1],flush=True)
 md=dict(label=label,m=m,n=n,bd=bd,ntt=ntt,A2=a,B2=b,height_bound_hex=hex(B),modulus_hex=hex(P),primes=ps)
 md['sha256_inputs']=[hashlib.sha256(str(z).encode()).hexdigest()for z in (f,g)]
 file=dest/'params.json'
 if file.exists():assert _load_strict_json(file.read_text())==md
 else:file.write_text(json.dumps(md,sort_keys=True,indent=1))
 t=time.monotonic()
 with concurrent.futures.ProcessPoolExecutor(max_workers=threads,mp_context=multiprocessing.get_context('fork')) as pool,open(dest/'hashes.txt','w')as h:
  for i,p,sha,nz in pool.map(work,enumerate(ps),chunksize=1,buffersize=threads*3):
   print(sha,p,file=h,flush=True)
   if i<4 or (i+1)%25==0 or i+1==len(ps):print(guard(),i+1,len(ps),p,nz,round(time.monotonic()-t,2),flush=True)
 print('COMPLETE residues',digest(file),digest(dest/'hashes.txt'),flush=True)
if __name__=='__main__':
 label=sys.argv[1]
 if label=='crt7':
  f,g,_=load7()
  run(label,f,g,int(sys.argv[2]))


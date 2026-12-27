if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
from c_eval import *
from crt_job import guard,digest
import hashlib,json,concurrent.futures,multiprocessing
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
from math import prod
def cfg(label,idx):
 F0,G0=cf(label,0),cf(label,idx)
 sha=[hashlib.sha256(str(f).encode()).hexdigest() for f in (F0,G0)]
 F,G=data(F0),data(G0)
 m,a,b,A=degs(label,F);n,c,d,B=degs(label,G)
 lo=-dual(b,d)//3;hi=dual(a,c)//3
 assert 0<=lo<=hi and hi-lo+4<32768
 # Unreduced determinant has u degree at most 2(m+n). Cauchy in u, then
 # sum over monomials in each residue class mod 3. See PROOF94.md.
 H=(2*(m+n)//3+1)*isqrt(A**n*B**m)
 ps=[];mprod=1
 for p in candidates():
  ps.append(p);mprod*=p
  if mprod>2*H:break
 assert mprod>2*H
 md=dict(label=label,idx=idx,m=m,n=n,lo=lo,hi=hi,sqa=int(A),sqb=int(B),sha=sha,modulus_hex=hex(mprod),height_hex=hex(H),primes=ps)
 return F,G,md
def quick(label,F,G,p,lo,a):
 # Direct substitution independent of the evaluation grid and the SIMD calculation.
 co=Ucoeff(label)
 for z in range(2,1024):
  t=sum(k*pow(z,i,p)for i,k in enumerate(co))%p
  if not t:continue
  h=pow(t,(2*p+1)//9 if p%9==4 else (p+2)//9,p)
  if h**3%p!=t:continue
  def spec(V):
   arr=[0]*(V[0]+1)
   pw=[pow(z,i,p)for i in range(V[1]+1)]
   hu=[1,h,h*h%p]
   for i,j,k,v in V[2]:arr[j]+=v*pw[k]*hu[i]
   return nmod_poly([t%p for t in arr],p)
  f,g=spec(F),spec(G)
  if f.degree()!=F[0] or g.degree()!=G[0]:continue
  r=sum(int(nmod_poly(q.tolist(),p)(z))*h**i for i,q in enumerate(a))*pow(z,lo,p)%p
  assert int(f.resultant(g))==r,(label,p,z)
  return z
 raise ValueError('no suitable check point')
def work(job):
 i,p=job
 now=guard()
 if os.getenv('SPRINT_DEADLINE')=='1' and now>='2026-12-27T07:30:00':raise RuntimeError('cutoff')
 path=dest/f'raw/{p}.bin'
 length=hi-lo+1
 if path.exists():
  a=np.fromfile(path,dtype='<u4').reshape(3,length)
 else:
  a=do(label,F,G,p,lo,hi,i<2)
  assert np.count_nonzero(a)>0
 z=quick(label,F,G,p,lo,a)
 if not path.exists():
  a.tofile(path.with_suffix('.tmp'));os.replace(path.with_suffix('.tmp'),path)
 return i,p,digest(path),z
def run(lab,idx,threads,start=0):
 global label,dest,F,G,lo,hi
 Cset=ct.CDLL('./libgrid.so')
 import c_eval
 Cset.cresult.argtypes=c_eval.C.cresult.argtypes
 c_eval.C=Cset
 print(guard(),lab,'G',idx,threads,flush=True)
 label=lab;dest=Path('crt'+lab);(dest/'raw').mkdir(parents=True,exist_ok=True)
 F,G,md=cfg(label,idx)
 lo,hi,ps=md['lo'],md['hi'],md['primes']
 print(label,'G',idx,lo,hi,'bound bits',int(md['height_hex'],16).bit_length(),'primes',len(ps),'last',ps[-1],flush=True)
 file=dest/'params.json'
 if file.exists():assert _load_strict_json(file.read_text())==md
 else:file.write_text(json.dumps(md,sort_keys=True,indent=1))
 t=time.monotonic()
 with concurrent.futures.ProcessPoolExecutor(max_workers=threads,mp_context=multiprocessing.get_context('fork')) as pool,open(dest/'hashes.txt','w')as h:
  for i,p,sha,z in pool.map(work,enumerate(ps),chunksize=1,buffersize=threads*3):
   print(sha,p,z,file=h,flush=True)
   if i<3 or (i+1)%10==0 or i+1==len(ps):print(guard(),label,i+1,len(ps),p,z,round(time.monotonic()-t,2),flush=True)
 print('COMPLETE residues',digest(file),digest(dest/'hashes.txt'),flush=True)
if __name__=='__main__':
 for lab in sys.argv[2:]:run(lab,3,int(sys.argv[1]))

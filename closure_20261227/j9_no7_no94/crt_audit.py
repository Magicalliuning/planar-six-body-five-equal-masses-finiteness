if not __debug__: raise RuntimeError('assertions are required; do not run with -O')
import json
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
"""Check bounded CRT, independently interpolate at two unused primes, test mutations."""
from crt_job import *
import math,struct
HELD=(1000000007,1000000009)
def combine(ps,residues,nbits):
 # FLINT fmpz multi-CRT and backwards multi-mod checks, opaque workspace for FLINT 3.x
 ps=np.array(ps,dtype=np.uint64)
 C=np.zeros(256,dtype=np.uint64); T=np.zeros(64,dtype=np.uint64)
 A=np.ascontiguousarray(residues.T,dtype=np.uint64)
 B=np.zeros_like(A)
 V=np.zeros((len(A),(nbits+65)//64),dtype='<u8')
 x=ct.c_long(0)
 def fun(n,*types):
  f=getattr(fl,n);f.argtypes=types;f.restype=None;return f
 init=fun('fmpz_comb_init',up,up,sz); ti=fun('fmpz_comb_temp_init',up,up)
 crt=fun('fmpz_multi_CRT_ui',up,up,up,up,ct.c_int); mod=fun('fmpz_multi_mod_ui',up,up,up,up)
 arr=fun('fmpz_get_signed_ui_array',up,sz,up)
 clear=fun('fmpz_clear',up);tc=fun('fmpz_comb_temp_clear',up);cc=fun('fmpz_comb_clear',up)
 init(C.ctypes.data,ps.ctypes.data,len(ps));ti(T.ctypes.data,C.ctypes.data)
 for j,row in enumerate(A):
  crt(ct.byref(x),row.ctypes.data,C.ctypes.data,T.ctypes.data,1)
  mod(B[j].ctypes.data,ct.byref(x),C.ctypes.data,T.ctypes.data)
  arr(V[j].ctypes.data,V.shape[1],ct.byref(x))
 clear(ct.byref(x));tc(T.ctypes.data);cc(C.ctypes.data)
 assert np.array_equal(A,B)
 return [int.from_bytes(row,'little',signed=True) for row in V]
def save_poly(path,poly):
 # Canonical little-endian, signed two's complement fixed-width rows.
 w=(poly.height_bits()+8)//8
 with open(path,'wb')as out:
  out.write(struct.pack('<QQ',w,poly.degree()+1))
  for v in poly.coeffs():out.write(int(v).to_bytes(w,'little',signed=True))
def load_poly(path):
 with open(path,'rb')as f:
  w,n=struct.unpack('<QQ',f.read(16));v=f.read()
 assert len(v)==w*n
 return fmpz_poly([int.from_bytes(v[i:i+w],'little',signed=True)for i in range(0,len(v),w)])
def modpoly(r,p):return nmod_poly([int(v)%p for v in r.coeffs()],p)
def verify_poly(r,lo,f,g,md,mode=True):
 pset=md['primes']; assert len(set(pset))==len(pset) and all(fmpz(p).is_prime() for p in pset)
 assert not set(pset).intersection(HELD)
 m,n,a,b,B=hbound(f,g)
 assert [md['m'],md['n'],md['A2'],md['B2']]==[m,n,a,b]
 assert B==int(md['height_bound_hex'],16)
 P=math.prod(pset)
 assert P==int(md['modulus_hex'],16) and P>2*B
 assert md['bd']==bounds(f,g) and lo==md['bd'][0] and r.degree()<=md['bd'][1]-lo
 assert all(abs(k)<=B for k in r.coeffs())
 checks={}
 for z in (2,-3,5):
  F,G=specialize(f,z),specialize(g,z)
  assert (F.degree(),G.degree())==(m,n)
  v=F.resultant(G)
  assert v and r(z)*fmpz(z)**lo==v,z
  checks[str(z)]=hashlib.sha256(hex(int(v)).encode()).hexdigest()
 bad=r+fmpz_poly([1])
 try:assert bad(2)*fmpz(2)**lo==specialize(f,2).resultant(specialize(g,2))
 except AssertionError:pass
 else:raise ValueError('Mutation was accepted')
 if mode:
  for p in HELD:
   assert p>md['bd'][1]+20 and fmpz(p).is_prime()
   rp=evaluate(f,g,p,md['bd'])
   assert rp==modpoly(r,p)
   assert rp!=modpoly(bad,p)
   print('held out',p,rp.degree(),md['bd'][1]-lo+4,'points; tamper rejected',flush=True)
 return checks
def audit(label,f,g):
 print(guard(),label,'audit',flush=True)
 dest=Path(label)
 md=_load_strict_json((dest/'params.json').read_text())
 assert md['sha256_inputs']==[hashlib.sha256(str(z).encode()).hexdigest()for z in (f,g)]
 hlist={int(row.split()[1]):row.split()[0]for row in (dest/'hashes.txt').read_text().splitlines()}
 assert set(hlist)==set(md['primes'])
 raw=[]
 for p in md['primes']:
  path=dest/f'raw/{p}.bin'
  assert digest(path)==hlist[p]
  v=np.fromfile(path,dtype='<u4')
  assert max(v)<p
  raw.append(v)
 coeff=combine(md['primes'],np.array(raw),int(md['modulus_hex'],16).bit_length())
 r=fmpz_poly(coeff);lo=md['bd'][0]
 print('combined',lo,r.degree(),r.height_bits(),flush=True)
 checks=verify_poly(r,lo,f,g,md)
 u=dest/'bounded.bin';save_poly(u,r)
 assert load_poly(u)==r
 result=dict(sha256_polynomial=digest(u),true_low=lo+next(i for i,j in enumerate(coeff) if j),true_degree=lo+r.degree(),height_bits=r.height_bits(),exact_eval_sha256_hex=checks,held_out=HELD,tamper='reject +1 on quotient',guard=guard())
 (dest/'audit.json').write_text(json.dumps(result,sort_keys=True,indent=1))
 print(result,flush=True)
 return r
if __name__=='__main__':
 if sys.argv[1]=='7':
  f,g,_=load7();audit('crt7',f,g)
 elif sys.argv[1]=='B':
  from b_sym import bread
  fs=bread()
  rs=[audit(f'crtB{i}',fs[0],fs[i]) for i in (1,2,3)]
  k=rs[0].gcd(rs[1]).gcd(rs[2]);k=k//k.content()
  print('gcd',k.degree(),k.height_bits())
  for h,v in k.factor_squarefree()[1]:
   print('sqf',h.degree(),v,h.height_bits(),str(h)if h.degree()<8 else '')
   save_poly('b_part'+str(v)+'.bin',h)


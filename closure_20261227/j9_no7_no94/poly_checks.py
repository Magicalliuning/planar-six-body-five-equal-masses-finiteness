"""Independent pass starting at the archived signed coefficients.
Read every bounded polynomial back, reduce with reversed prime order, and compare
every entry (including the zero padding) to the archived residue files.
"""
from crt_audit import *
from functools import reduce
TVALS=(2,-3,5)
def backwards(folder):
 print(guard(),folder,'begin binary audit',flush=True)
 d=Path(folder);md=json.loads((d/'params.json').read_text())
 Ccase=folder.startswith('crtC');cols=3 if Ccase else 1
 lo,hi=(md['lo'],md['hi'])if Ccase else md['bd']
 n=hi-lo+1
 ps=np.array(md['primes'][::-1],dtype='<u8')
 A=np.empty((len(ps),cols,n),dtype='<u4')
 for j,p in enumerate(ps):
  v=np.fromfile(d/f'raw/{int(p)}.bin',dtype='<u4')
  assert len(v)==cols*n and int(v.max())<int(p)
  A[j]=v.reshape(cols,n)
 def fun(name,*args):
  f=getattr(fl,name);f.argtypes=args;f.restype=None;return f
 init=fun('fmpz_comb_init',up,up,sz);ti=fun('fmpz_comb_temp_init',up,up)
 mod=fun('fmpz_multi_mod_ui',up,up,up,up)
 setz=fun('fmpz_set_signed_ui_array',up,up,sz)
 clear=fun('fmpz_clear',up);tc=fun('fmpz_comb_temp_clear',up);cc=fun('fmpz_comb_clear',up)
 C=np.zeros(256,dtype='<u8');T=np.zeros(64,dtype='<u8');x=ct.c_long()
 init(C.ctypes.data,ps.ctypes.data,len(ps));ti(T.ctypes.data,C.ctypes.data)
 for col in range(cols):
  f=d/('bounded_'+str(col)+'.bin' if Ccase else 'bounded.bin')
  with f.open('rb')as fp:
   w,N=struct.unpack('<QQ',fp.read(16))
   assert 0<N<=n and w
   assert not A[:,col,N:].any()
   for first in range(0,N,2500):
    guard()
    count=min(2500,N-first);raw=fp.read(w*count)
    assert len(raw)==w*count
    B=np.empty((count,len(ps)),dtype='<u8')
    for i in range(count):
     row=raw[i*w:i*w+w]
     pad=b'\xff'if row[-1]>=128 else b'\x00'
     row+=pad*((-w)%8)
     setz(ct.byref(x),ct.c_char_p(row),len(row)//8)
     mod(B[i].ctypes.data,ct.byref(x),C.ctypes.data,T.ctypes.data)
     if i in (0,count-1):
      z=int.from_bytes(row,'little',signed=True)
      for j in (0,len(ps)//2,len(ps)-1):assert z%int(ps[j])==B[i,j]
    assert np.array_equal(B.T,A[:,col,first:first+count])
    B[0,0]=(int(B[0,0])+1)%int(ps[0])
    assert not np.array_equal(B.T,A[:,col,first:first+count])
   assert not fp.read(1)
  print(guard(),'from binary',f,'prime count',len(ps),'support length',n,'verified',len(ps)*n,'residues, tamper rejected',flush=True)
 clear(ct.byref(x));tc(T.ctypes.data);cc(C.ctypes.data)
def extra7B(name):
 if name=='7':
  from n7_verify import factor_data
  pairs=[(load7()[0],load7()[1],'crt7')]
 else:
  from b_sym import bread
  z=bread()
  pairs=[(z[0],z[i],'crtB'+str(i))for i in range(1,4)]
 more=tuple(itertools.islice(primes(2,1700000001),2))
 for f,g,folder in pairs:
  z=load_poly(Path(folder)/'bounded.bin')
  md=json.loads((Path(folder)/'params.json').read_text())
  for p in more:
   assert p not in md['primes'] and p not in HELD
   a=evaluate(f,g,p,md['bd'])
   assert a==modpoly(z,p) and a!=modpoly(z+1,p)
   print(guard(),'additional held-out full reconstruction',folder,p,'points',md['bd'][1]-md['bd'][0]+4,flush=True)
 if name!='7':return
 Q=load_poly('crt7/quotient.bin')
 terms=[(h,k)for k,h in factor_data()]
 J=math.prod(h**k for h,k in terms)
 for p in HELD+more:
  h0=modpoly(J,p);q0=modpoly(Q,p);a=modpoly(z,p)
  assert a==q0*h0!=(q0+1)*h0
  for h,k in terms:
   b=modpoly(h,p)
   t,r=divmod(h0,b**k)
   assert not r and q0*t*(b+1)**k!=a
 for t in TVALS:
  assert z(t)==Q(t)*J(t)!=(Q(t)+1)*J(t)
  for h,k in terms:
   assert J(t)%h(t)**k==0 and (h(t)+1)**k!=h(t)**k
 print(guard(),'J, all 11 factors and Q, four extra primes including',more,'integer and tamper checks OK',flush=True)
def individual(lab):
 from c_project import gens,catalogue,MAIN,HELD,readG,norm,Ucoeff,nvalue
 V,D=gens(lab)
 Q=load_poly('crt'+lab+'/quotient.bin')
 fs=catalogue(lab)
 X=fmpz_poly([0,1]);U=fmpz_poly(Ucoeff(lab))
 lo=json.loads(Path('crt'+lab+'/params.json').read_text())['lo']
 for t in TVALS:
  vals=[int(x,16)for x in json.loads(Path('crt'+lab+f'/value_{t}.json').read_text())]
  val=nvalue(*vals,int(U(t)))
  prod=math.prod(int(h(t))**k for h,k,_ in fs)
  assert prod==int(V(t))**3*int(D(t))
  q=int(Q(t))*t**(3*lo)
  assert prod*q==val and val and prod*(q+t**(3*lo))!=val
  for h,k,_ in fs:
   v=int(h(t));assert v and (v+1)**k!=v**k
   assert (prod//v**k)*(v+1)**k*q!=val
 for p in HELD:
  A=norm(readG(lab,3,p),p,modpoly(U,p))
  B=modpoly(V,p)**3*modpoly(D,p);C=modpoly(Q,p)
  assert B*C==A and B*(C+1)!=A
  # In Fp[t], evaluation rejects the tamper even if a lucky point vanishes.
  for h,k,_ in fs:
   a=modpoly(h,p)
   assert a.degree()==h.degree()
   q,r=divmod(B,a**k)
   assert not r and q*(a+1)**k*C!=A
 print(guard(),lab,'all',len(fs),'parameter factors verified/tampered on',HELD,'and integer points',TVALS,flush=True)
if __name__=='__main__':
 for name in sys.argv[1:]:
  if name in ('7','B4'):
   for a in (['crt7']if name=='7' else ['crtB1','crtB2','crtB3']):backwards(a)
   extra7B(name)
  else:
   backwards('crt'+name)
   individual(name)

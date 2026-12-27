"""A second, division-free proof of each complete integral C norm identity.
No imports from the construction code. Run under replay.sh product <chart>.
Requires the slot's python-flint wheel, libflint.so.22 and libproduct_check.so.
"""
import ctypes as ct
import datetime, hashlib, json, math, os, struct, sys, zoneinfo
from pathlib import Path
import numpy as np
from flint import ctx, fmpz, nmod_poly
ctx.threads=1
N=2**17
FILES=['bounded_0','bounded_1','bounded_2','common','remaining','quotient']
DEGREES={'C2':81784,'C4a':90792,'C4b':67320}
def guard():
    now=datetime.datetime.now(zoneinfo.ZoneInfo('Asia/Shanghai')).isoformat(timespec='seconds')
    assert __debug__ and sys.platform=='linux'
    assert Path.cwd().resolve().is_relative_to('.')
    assert os.nice(0)==19 and len(os.sched_getaffinity(0))<=4
    assert all(os.environ[k]=='1' for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'))
    assert int(next(s.split()[1]for s in open('/proc/meminfo')if s.startswith('MemAvailable:')))>=12582912
    if now.startswith('2026-12-27T') and now[11:16]>='07:30':raise RuntimeError('sprint cutoff')
    return now
def read(d,s,sha):
    path=d/(s+'.bin')
    with path.open('rb')as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()==sha
        f.seek(0)
        w,n=struct.unpack('<QQ',f.read(16))
        assert w and n and w*n+16==path.stat().st_size and n<N
        v=[int.from_bytes(f.read(w),'little',signed=True)for k in range(n)]
        assert v[-1] and not f.read(1)
        return v
def primes(bound):
    # All primes congruent to 1 mod N, no overlap with the 32-bit resultant primes.
    # The last two are withheld from the proof product.
    p=2**61-N+1;P=1;ps=[]
    while P<=2*bound or len(ps)<2 or math.prod(ps[:-2])<=2*bound:
        if fmpz(p).is_prime():
            ps.append(p)
            P*=p
        p-=N
    assert min(ps)>2**60 and len(set(ps))==len(ps)
    assert math.prod(ps[:-3])<=2*bound<math.prod(ps[:-2])
    return ps
def root(p):
    a=2
    while pow(a,(p-1)//2,p)!=p-1:a+=1
    w=pow(a,(p-1)//N,p)
    assert pow(w,N//2,p)==p-1 and pow(w,N,p)==1
    return w
U=ct.c_ulong;ptr=ct.c_void_p;sl=ct.c_long
lib=ct.CDLL('libflint.so.22')
kern=ct.CDLL('./libproduct_check.so')
verify=kern.verify_product
verify.restype=U
verify.argtypes=[ptr,U,U,U,ptr]
def bind(name,*args):
    f=getattr(lib,name)
    f.argtypes=args
    f.restype=None
    return f
comb_init=bind('fmpz_comb_init',ptr,ptr,sl)
temp_init=bind('fmpz_comb_temp_init',ptr,ptr)
set_ui=bind('fmpz_set_ui_array',ptr,ptr,sl)
neg=bind('fmpz_neg',ptr,ptr)
modall=bind('fmpz_multi_mod_ui',ptr,ptr,ptr,ptr)
clear=bind('fmpz_clear',ptr)
temp_clear=bind('fmpz_comb_temp_clear',ptr)
comb_clear=bind('fmpz_comb_clear',ptr)
def reduce_many(vecs,ps):
    # Import magnitudes and apply the sign separately. Check both end primes
    # against ordinary Python remainders, independently of FLINT's product tree.
    pvec=np.array(ps,dtype='<u8')
    comb=np.zeros(256,dtype='<u8');tmp=np.zeros(64,dtype='<u8')
    x=sl(0);xp=ct.byref(x)
    comb_init(comb.ctypes.data,pvec.ctypes.data,len(ps))
    temp_init(tmp.ctypes.data,comb.ctypes.data)
    out=[]
    for s,v in zip(FILES,vecs):
        print(guard(),'reduce',s,len(v),flush=True)
        rows=np.empty((len(v),len(ps)),dtype='<u8')
        for i,a in enumerate(v):
            if i%4096==0:guard()
            n=max(1,(abs(a).bit_length()+63)//64)
            buf=abs(a).to_bytes(8*n,'little')
            set_ui(xp,ct.c_char_p(buf),n)
            if a<0:neg(xp,xp)
            modall(rows.ctypes.data+8*i*len(ps),xp,comb.ctypes.data,tmp.ctypes.data)
            assert int(rows[i,0])==a%ps[0] and int(rows[i,-1])==a%ps[-1]
        assert (rows.max(axis=0)<pvec).all()
        out.append(np.ascontiguousarray(rows.T))
    clear(xp);temp_clear(tmp.ctypes.data);comb_clear(comb.ctypes.data)
    return out
def check(d,lab):
    print(guard(),lab,'direct product',flush=True)
    target=d/('crt'+lab)
    a=json.loads((target/'audit.json').read_text())
    h=json.loads((target/'norm.json').read_text())
    shas=a['sha256']+[h['sha256'][s]for s in FILES[3:]]
    assert len(shas)==6
    vecs=[read(target,s,z)for s,z in zip(FILES,shas)]
    if lab=='C4b':u=[0,1,-1]
    else:u=[k*(1 if lab=='C4a'else -1)for k in (0,1,2,2,2,1)]
    deg=[len(v)-1 for v in vecs];du=len(u)-1
    s,t,v,l,m,k=deg
    dleft=max(3*s,3*t+du,3*v+2*du,s+t+v+du)
    dright=3*l+m+k
    assert dleft==dright==DEGREES[lab]<N
    norms=[sum(map(abs,x))for x in vecs+[u]]
    a,b,c,V,D,Q,g=norms
    bound=a**3+g*b**3+g*g*c**3+3*g*a*b*c+V**3*D*Q
    ps=primes(bound)
    print(guard(),lab,'difference bound bits',bound.bit_length(),'P bits',math.prod(ps[:-2]).bit_length(),
          'primes',len(ps)-2,'held',ps[-2:],'nodes',N,flush=True)
    # Integer checks also use the unstripped columns and the supplied quotient.
    def horner(v,x):
        r=0
        for b in reversed(v):r=r*x+b
        return r
    for x in (2,-3,5):
        a,b,c,V,D,Q,g=[horner(v,x)for v in vecs+[u]]
        lhs=a**3+g*b**3+g**2*c**3-3*g*a*b*c
        assert lhs==V**3*D*Q!=V**3*D*(Q+1)
    arr=reduce_many(vecs,ps)
    buf=np.zeros((7,N),dtype='<u8');scratch=np.empty(N,dtype='<u8')
    trace=[]
    for j,p in enumerate(ps):
        if j%25==0:print(guard(),lab,'moduli checked',j,len(ps),flush=True)
        w=root(p)
        buf.fill(0)
        for row,src in zip(buf,arr):row[:src.shape[1]]=src[j]
        buf[6,:len(u)]=[n%p for n in u]
        detects=verify(buf.ctypes.data,N,p,w,scratch.ctypes.data)
        # Q+1 can pass only at roots of V^3 D. There are at most 3*l+m.
        assert N-(3*l+m)<=detects<=N,(lab,p,detects)
        trace.append((p,w,detects))
        if j==0 or j>=len(ps)-2:
            guard()
            polys=[nmod_poly([n%p for n in vec],p)for vec in vecs+[u]]
            assert all(poly.degree()==len(vec)-1 for poly,vec in zip(polys,vecs+[u]))
            for idx in (0,1,2,37,9051,N-1):
                t0=pow(w,int(format(idx,'017b')[::-1],2),p)
                assert all(int(poly(t0))==int(row[idx])for poly,row in zip(polys,buf))
            a,b,c,V,D,Q,g=polys
            # FLINT multiplication of complete polynomials, no use of the C transform.
            lhs=a**3+g*b**3+g**2*c**3-3*g*a*b*c
            rhs=V**3*D
            assert lhs.degree()==dleft and lhs==rhs*Q!=rhs*(Q+1)
            print(guard(),lab,'FLINT coefficient identity + mutation and evaluation indices',p,flush=True)
    result={'label':lab,'N':N,'U':u,'degrees':deg,'left_bound_degree':dleft,'right_degree':dright,
            'source_sha256':dict(zip(FILES,shas)),'one_norms_hex':[hex(x)for x in norms],
            'difference_bound_hex':hex(bound),'product_hex':hex(math.prod(ps[:-2])),
            'construction':trace[:-2],'held':trace[-2:],'fields':['prime','primitive_root','mutations_detected'],
            'integer_points':[2,-3,5]}
    with Path('product_'+lab+'.json').open('x')as f:json.dump(result,f,indent=1,sort_keys=True)
    print(guard(),'PRODUCT VERIFIED',lab,'degree',dleft,'primes',len(ps)-2,'held',ps[-2:],flush=True)
if __name__=='__main__':
    for lab in sys.argv[2:]:check(Path(sys.argv[1]),lab)

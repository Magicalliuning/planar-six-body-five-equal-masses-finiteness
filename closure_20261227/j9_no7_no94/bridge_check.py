"""Link the archived C integer quotients to the precise finite algebras used in all_roots.
No project imports. Three small determinant expansions are evaluated directly in Fp[t].
Run from the flat calculation directory, or pass the release/cert directory.
"""
from pathlib import Path
import hashlib, os, sys, struct, json, math
import numpy as np
from flint import nmod_poly, fmpz, ctx
ctx.threads=1
PS=(4293230593,2147352577,2145976321)
CASES={
    'C2':(8182,81784,41348,6094,33944),
    'C4a':(9732,90792,51036,5760,36480),
    'C4b':(7572,67320,40664,5760,28656),
}
def guard():
    assert __debug__ and sys.platform=='linux' and os.nice(0)==19
    assert len(os.sched_getaffinity(0))<=4
    assert all(os.environ[z]=='1'for z in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'))
    assert int(next(z.split()[1]for z in open('/proc/meminfo')if z.startswith('MemAvailable:')))>=12582912

def digest(path):
    with path.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()

def reductions(path,sha):
    # Parse signed coefficients once, including explicit sign on the final byte.
    assert digest(path)==sha
    v=[[] for _ in PS]
    with path.open('rb')as f:
        w,n=struct.unpack('<QQ',f.read(16))
        assert w*n+16==path.stat().st_size and w>0 and n>0
        for i in range(n):
            a=f.read(w)
            assert len(a)==w
            z=int.from_bytes(a,byteorder='little',signed=True)
            for k,p in enumerate(PS):v[k].append(z%p)
        assert z and not f.read(1)
    return n-1,[nmod_poly(r,p)for r,p in zip(v,PS)]

def read_three(path,p,length):
    a=np.fromfile(path,dtype='<u4')
    assert a.size==3*length and int(a.max())<p
    return [nmod_poly(row.tolist(),p)for row in a.reshape(3,length)]

def determinant(pol,u):
    a,b,c=pol
    # Columns of multiplication by a+b*v+c*v^2 on 1,v,v^2 for v^3=u.
    x,y,z=a,u*c,u*b
    l,m,n=b,a,u*c
    r,s,t=c,b,a
    return x*(m*t-n*s)-y*(l*t-n*r)+z*(l*s-m*r)

def check(d,lab):
    guard()
    hdeg,rdeg,qdeg,lo2,hi2=CASES[lab]
    root=d/('crt'+lab)
    meta=json.loads((root/'params.json').read_text())
    a=json.loads((root/'audit.json').read_text())
    q=json.loads((root/'norm.json').read_text())
    assert meta['label']==lab and meta['idx']==3
    ps=meta['primes'];m,n=meta['m'],meta['n']
    assert len(ps)==len(set(ps)) and all(fmpz(p).is_prime()for p in ps)
    assert ps[0]==PS[0] and not set(PS[1:]).intersection(ps)
    assert tuple(q['held'])==PS[1:]==tuple(a['held']) and q['spec']==PS[0]
    b=(2*(m+n)//3+1)*math.isqrt(meta['sqa']**n*meta['sqb']**m)
    assert b==int(meta['height_hex'],16) and 2*b<math.prod(ps)==int(meta['modulus_hex'],16)
    assert int(q['identity_bound_hex'],16)<2**q['radix_bits']
    main=[reductions(root/f'bounded_{i}.bin',h) for i,h in enumerate(a['sha256'])]
    assert len(main)==3 and [z[0]+meta['lo'] for z in main]==a['degree']
    (dv,V),(dd,D),(dq,Q)=[reductions(root/(s+'.bin'),q['sha256'][s]) for s in ('common','remaining','quotient')]
    assert dq==qdeg and 3*dv+dd+dq==rdeg
    for k,p in enumerate(PS):
        guard()
        assert fmpz(p).is_prime()
        T=nmod_poly([0,1],p)
        u=T*(1-T) if lab=='C4b' else (1 if lab=='C4a'else -1)*T*(1+T*T)*(1+T)**2
        src=root/'raw'/f'{p}.bin' if k==0 else root/'extra'/f'G3_{p}.bin'
        A=read_three(src,p,meta['hi']-meta['lo']+1)
        assert all(a0==w[1][k] and a0!=w[1][k]+1 for a0,w in zip(A,main))
        R=determinant(A,u)
        B=read_three(root/'extra'/f'G2_{p}.bin',p,hi2-lo2+1)
        S=determinant(B,u)
        assert (V[k].degree(),D[k].degree(),Q[k].degree())==(dv,dd,dq)
        J=V[k]**3*D[k]
        assert R.degree()==rdeg and R==J*Q[k]!=J*(Q[k]+1)
        g=Q[k].gcd(S)
        hp=d/'cdiag'/f'{lab}_{p}_2_e1.npy'
        xp=d/'cdiag'/f'{lab}_{p}_x1.npy'
        H0=np.load(hp,allow_pickle=False)
        X0=np.load(xp,allow_pickle=False)
        assert H0.shape==(hdeg+1,) and int(H0.max())<p
        assert X0.ndim==1 and 0<X0.size<=hdeg and int(X0.max())<p
        H=nmod_poly(H0.tolist(),p)
        assert H.degree()==hdeg and H==g!=H+1 and H[0]
        assert all(H.gcd(z).degree()==0 for z in (u,H.derivative(),R.derivative(),J))
        print(lab,p,'R,Q,H',rdeg,qdeg,hdeg,'unit lc, simple, disjoint and tamper OK',
              'H SHA256',digest(hp),'x SHA256',digest(xp),flush=True)
    print('BRIDGE VERIFIED',lab,flush=True)

if __name__=='__main__':
    d=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    for label in sys.argv[2:] or CASES:check(d,label)

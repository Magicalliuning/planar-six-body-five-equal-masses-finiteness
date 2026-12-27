"""Check the parameter substitutions and both distinct parts V and D.
The raw parameter polynomials and the mass-screen list are the starting points.
The target data are the Sylvester input hashes and the signed binary coefficients.
No imports from the CRT, norm, grouping, or projection code.
"""
import os, sys, math, json, hashlib, struct, datetime, zoneinfo
from pathlib import Path
from flint import fmpz_poly, nmod_poly, fmpz, ctx
from c_system import read_sparse,ctx4,chart
ctx.threads=1
HELD=(1000000007,1000000009,2147352577,2145976321)

def guard():
    assert __debug__ and sys.platform=='linux' and os.nice(0)==19
    assert len(os.sched_getaffinity(0))<=4
    assert all(os.environ[k]=='1' for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'))
    assert int(next(s.split()[1]for s in open('/proc/meminfo')if s.startswith('MemAvailable:')))>=12582912
    return datetime.datetime.now(zoneinfo.ZoneInfo('Asia/Shanghai')).isoformat(timespec='seconds')

def converted(f,shift):
    if not shift:return f
    # Use the binomial theorem term by term, without calling the polynomial
    # composition or evaluation implementation used in c_eval.cf.
    n=int(f.degrees()[-1])
    power=[[math.comb(k,j)*shift**(k-j)for j in range(k+1)]for k in range(n+1)]
    blocks={}
    for (r,i,j,k),a in f.terms():
        key=(r,i,j)
        if key not in blocks:blocks[key]=[0]*(n+1)
        vec=blocks[key]
        a=int(a)
        for h,b in enumerate(power[k]):vec[h]+=a*b
    data={(*pos,h):k for pos,vec in blocks.items()for h,k in enumerate(vec)if k}
    return ctx4.from_dict(data)

def equation_inputs(d,lab,limits):
    sh=int(lab=='C4b')
    t=ctx4.gen(3)
    U=t*(1-t)if sh else (1 if lab=='C4a'else -1)*t*(1+t*t)*(1+t)**2
    assert converted(chart(lab)[-1],sh)==U
    a,b=limits['crt'+lab],limits[lab+'_G2']
    assert a['f']==b['f']
    tag='K' if lab=='C2' else 'N'
    for i,w in ((0,a['f']),(2,b['g']),(3,a['g'])):
        orig=read_sparse(d/'cgen'/f'{lab}_{tag}{i}.txt')
        f=converted(orig,sh)
        assert converted(f,-sh)==orig
        assert not f.degrees()[0] and f.degrees()[1]<=2 and int(f.degrees()[2])==w['m']
        def digest(z):return hashlib.sha256(str(z).encode()).hexdigest()
        assert digest(f)==w['sha256']!=digest(f+1)
        print(guard(),lab,i,'binomial inverse OK, shifted degree',w['m'],'SHA-256',w['sha256'],flush=True)

def readbin(f):
    with f.open('rb')as fp:
        w,n=struct.unpack('<QQ',fp.read(16))
        assert w>0 and n>0 and f.stat().st_size==16+w*n
        a=fmpz_poly([int.from_bytes(fp.read(w),'little',signed=True)for i in range(n)])
        assert a.degree()==n-1 and not fp.read(1)
        return a

def pieces(d,lab,items):
    md=json.loads((d/('crt'+lab)/'params.json').read_text())
    assert not set(md['primes']).intersection(HELD)
    powers=json.loads((d/'cdiag'/(lab+'_valuation.json')).read_text())
    assert len(powers)==len(items)
    parts=[(fmpz_poly(f['factor']),f['multiplicity'],j)for f,j in zip(items,powers)]
    assert all(h.leading_coefficient()==1 and 0<=3*j<=e for h,e,j in parts)
    assert all(h.gcd(H).degree()==0 for i,(h,_,_)in enumerate(parts)for H,_,_ in parts[:i])
    for s in ('common','remaining'):
        rows=[(f,j if s=='common' else e-3*j) for f,e,j in parts]
        A=readbin(d/('crt'+lab)/(s+'.bin'))
        assert math.prod(f**e for f,e in rows)==A
        def val(f,t):
            a=0
            for b in reversed(f.coeffs()):a=a*t+int(b)
            return a
        for t in (2,-3,5):
            left=math.prod(val(f,t)**e for f,e in rows)
            assert left==int(A(t))!=val(A+1,t)
        for p in HELD:
            assert fmpz(p).is_prime() and p>A.degree()+4
            def mod(h):return nmod_poly([int(v)%p for v in h.coeffs()],p)
            left=math.prod(mod(f)**e for f,e in rows)
            assert left==mod(A)!=mod(A+1) and left.degree()==A.degree()
        print(guard(),lab,s,A.degree(),'exact product, 3 integer points and 4 held-out primes, +1 rejected',flush=True)
if __name__=='__main__':
    d=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
    facts=json.loads((d/'mass_screen.json').read_text())
    limits={a['label']:a for a in json.loads((d/'limits.json').read_text())}
    print(guard(),'held',HELD,flush=True)
    for lab in ('C2','C4a','C4b'):
        equation_inputs(d,lab,limits)
        pieces(d,lab,facts[lab])
    print(guard(),'COEFFICIENT LINKS VERIFIED',flush=True)

"""Independent full-degree held-out tests, including all bound metadata."""
from flint import fmpz,fmpz_poly
import collinear as co
import make_kite as mk
from kite import geometry,kite_H,cases
import sys,math,json,subprocess
from pathlib import Path
from time import perf_counter
def primes(B,it):
    q=1;seen=set()
    while q<=2*B:
        p,w=next(it)
        assert fmpz(p).is_prime() and p not in seen
        seen.add(p);q*=p
    h=next(it)[0]
    assert h not in seen
    return q,h,seen
def headcheck(obj,B,q,h,P,key):
    assert q>2*B and obj[key]==B.bit_length() and obj['crt_bits']==q.bit_length()
    assert h==obj['held'] and len(P)==obj['count']
    assert all(p not in P and p!=h for p in (1000000087,1000000123))
def forms(mode):
    if mode=='coll':
        for i,s in enumerate(co.orbits()):
            C,*rest=co.eqs(s)[5:]
            V=rest[-1]
            L=[sum(abs(int(x)) for x in a.coeffs()) for a in V]
            B=sum(abs(int(x)) for x in C.coeffs())**128*((2*sum(x*x for x in L)+sum(L)**2)**2+64*math.prod(L))**9
            obj=json.loads(Path(f'data/coll{i}.json').read_text())
            q,h,P=primes(B,co.primes(4096))
            headcheck(obj,B,q,h,P,'bits')
            assert tuple(obj['orbit'])==s and len(obj['resultants'])==8
            for j,r in enumerate(obj['resultants']):
                F=co.H([w*v for w,v in zip(V,co.epsof(j))])
                assert F.degrees()[0]<=128
                yield i,j,C,F,128,2520,r,B
    else:
        assert mode=='kite'
        C=geometry()[0]
        for m,indices in [(1,range(4)),(2,range(4,6))]:
            F=[kite_H(*cases()[i]) for i in indices]
            B=mk.norm(C)**(124*m)*max(map(mk.norm,F))**22
            q,h,P=primes(B,mk.prime_list(8192*m))
            for i,A in zip(indices,F):
                obj=json.loads(Path(f'data/kite{i}.json').read_text())
                headcheck(obj,B,q,h,P,'bound_bits')
                assert list(cases()[i])==obj['case']
                yield i,0,C,A,124*m,4432*m,obj['resultant'],B
def check(mode):
    records=[];tic=perf_counter()
    held=[1000000087,1000000123]
    for p in held:assert fmpz(p).is_prime()
    for i,j,C,F,m,X,r,B in forms(mode):
        assert 0<len(r)<=X+1 and r[-1] and max(map(abs,r))<=B
        for p in held:
            inp=[f'{p} {X}']
            for A,u in [(C,C.degrees()[0]),(F,m)]:
                inp.append(f'{u} {A.degrees()[1]} {len(A)}')
                inp.extend(f'{a} {b} {int(t)%p}' for (a,b),t in A.terms())
            inp.append(str(len(r)))
            original=[c%p for c in r]
            def run(V):
                msg=('\n'.join([*inp,' '.join(map(str,V))])+'\n').encode()
                return subprocess.run(['./hold'],input=msg,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            result=run(original)
            assert result.returncode==0,(i,j,p,result.stderr)
            t=list(map(int,result.stdout.split()))
            assert t[0]==t[3]==X+1
            bad=original.copy();bad[-1]=(bad[-1]+1)%p
            chk=run(bad)
            assert chk.returncode==1 and chk.stderr.startswith(b'REJECT')
            print(mode,i,j,'held',p,'points/skipped/lower-degree/changed',t,'PASS elapsed',round(perf_counter()-tic,2))
            records.append([i,j,p,*t])
    assert len(records)==(96 if mode=='coll' else 12)
    Path(f'data/held_{mode}.json').write_text(json.dumps(records)+'\n')
    print('all',mode,'CRT bounds, two full-degree held-out primes, uppermost coefficient tamper PASS')
if __name__=='__main__':
    assert __debug__
    for a in sys.argv[1:]:check(a)

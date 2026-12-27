from kite import *
from flint import fmpz
from operator import mul
import subprocess
def prime_list(N):
    p=2**29+1
    while True:
        p-=N
        if not fmpz(p).is_prime() or pow(2,N,p)==1:continue
        a=2
        while pow(a,(p-1)//2,p)==1:a+=1
        w=pow(a,(p-1)//N,p)
        assert pow(w,N//2,p)==p-1
        yield p,w
def norm(f):return sum(abs(int(a)) for a in f.coeffs())
def spec(f,a):
    F=f.subs({'x':a})
    return fmpz_poly([int(F[i,0]) for i in range(f.degrees()[0]+1)])
def test_integer(C,H,R):
    for a in (-2,3):
        A=spec(C,a);B=spec(H,a)
        assert A.degree()==22
        assert R(a)==A.resultant(B)*A.leading_coefficient()**(H.degrees()[0]-B.degree()),'integer residual'
def parts():
    C,E,Y,G,D,n,m,N,M,R,disc,P,bad=geometry()
    v0,v3,b0=denoms()
    return [C,v0,v3,b0*(G*M-2*N*D),b0**2*P*D,b0**2*M**2*disc]
def make(mode):
    inds=range(4) if mode==1 else range(4,6)
    H=[kite_H(*cases()[i]) for i in inds]
    V=parts();C=V[0]
    assert C.degrees()==(22,18)
    deg=124*mode
    assert all(h.degrees()[0]==deg for h in H)
    X=22*max(h.degrees()[1] for h in H)+18*deg
    N=1<<X.bit_length()
    B=norm(C)**deg*max(map(norm,H))**22
    P=1;roots=prime_list(N);pairs=[]
    while P<=2*B:
        p,w=next(roots);P*=p;pairs.append((p,w))
    held=next(roots)
    lines=[f'{N} {len(pairs)+1} {mode} {X}']
    print('mode',mode,'bits',B.bit_length(),P.bit_length(),'count',len(pairs),'held',held,'degree',X,'N',N,flush=True)
    for f in V:
        lines.append(str(len(f)))
        for (i,j),a in f.terms():
            assert abs(a)<2**25
            lines.append(f'{i} {j} {a}')
    lines.extend(f'{p} {w}' for p,w in pairs+[held])
    inp=('\n'.join(lines)+'\n').encode()
    t=perf_counter()
    data=subprocess.run(['./kite_res'],input=inp,stdout=subprocess.PIPE,check=True).stdout.splitlines()
    assert len(data)==(len(pairs)+1)*len(inds)
    print('NTT',perf_counter()-t,flush=True)
    weights=[(P//p)*pow(P//p,-1,p) for p,w in pairs]
    for q,ix in enumerate(inds):
        Z=[list(map(int,line.split())) for line in data[q::len(inds)]]
        assert all(len(a)==X+1 for a in Z)
        arr=[]
        for col in zip(*Z[:-1]):
            z=sum(map(mul,weights,col))%P
            if z>P//2:z-=P
            assert abs(z)<=B
            arr.append(z)
        assert [z%held[0] for z in arr]==Z[-1]
        R=fmpz_poly(arr)
        test_integer(C,H[q],R)
        sq=R//R.gcd(R.derivative())
        print('case',ix,'degree',R.degree(),sq.degree(),'time',perf_counter()-t,flush=True)
        Path(f'data/kite{ix}.json').write_text(json.dumps(dict(case=cases()[ix],bound_bits=B.bit_length(),crt_bits=P.bit_length(),count=len(pairs),held=held[0],resultant=list(map(int,R))),separators=(',',':'))+'\n')
if __name__=='__main__':
    for m in sys.argv[1:]:make(int(m))

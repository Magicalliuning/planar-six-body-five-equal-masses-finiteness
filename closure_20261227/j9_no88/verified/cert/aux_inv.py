"""Recover compact auxiliary functions. Each is subsequently checked over Z, not via CRT bounds."""
from verify_inv import read,residual,P0,P1,HELD
from reconstruct import rr
from flint import fmpz_poly,fmpz,nmod_poly
import json,math,sys
from pathlib import Path
def run(limit=120):
    o=read()
    F=fmpz_poly(o['F'][0])
    p=800000000
    T=[[0]*69 for _ in range(4)]
    M=1;out={}
    for k in range(1,limit+1):
        p+=1
        while not fmpz(p).is_prime():p+=1
        assert p not in (*HELD,P0,P1,79)
        Y,B=residual(o,p)
        df=type(Y)([int(t)%p for t in F.derivative()])
        for i,a in enumerate([Y,*B]):
            b=(df*a).a
            for j in range(69):T[i][j]+=M*(((int(b[j])-T[i][j])*pow(M,-1,p))%p)
        M*=p
        if k%8:continue
        for key,row in zip(['Y','B0','B1','B2'],T):
            if key in out:continue
            q=[rr(a,M) for a in row]
            if None in q:
                print('partial',key,k,len(q)-q.count(None));continue
            D=math.lcm(*(int(t.q) for t in q))
            A=[int(t.p)*(D//int(t.q)) for t in q]
            bits=max(abs(t).bit_length() for t in A)
            print('estimate',key,k,bits,D.bit_length())
            if max(bits,D.bit_length())*2+4>=M.bit_length():continue
            out[key]=[A,D]
        if len(out)==4:
            Path('data/inv_aux.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
            print('auxiliary candidate ready, count',k);return
    raise ArithmeticError('insufficient primes')
if __name__=='__main__':run(*map(int,sys.argv[1:]))

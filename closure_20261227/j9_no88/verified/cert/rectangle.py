"""The non-real twisted rectangle in the equal-spoke case. Full sign cover at split primes."""
from square import series_core,EDGES,product
from flint import nmod_poly,nmod,fmpz
from algebra import unit
from pathlib import Path
import sys,json
def rect(lam):
    z=[0,1,lam,1+lam]
    w=[0,1,-lam,1-lam]
    z=[a-sum(z)/4 for a in z]
    w=[a-sum(w)/4 for a in w]
    return z,w
def allroots(p):
    return [a for a,k in nmod_poly([1,0,-1,0,1],p).roots()]
def primes():
    p=10**9-10**9%24+1
    while True:
        if fmpz(p).is_prime():
            r=allroots(p)
            if len(r)==4 and all(pow(int(x),(p-1)//2,p)==1 for l in r for x in rect(l)[1]):
                yield p
        p+=24
def check(p):
    roots=sorted(allroots(p),key=int)
    assert len(roots)==4
    out=[]
    for lam in roots:
        om=-lam**2
        assert om**2+om+1==0 and lam**6==-1
        X,Y=rect(lam)
        i=lam**3
        sq=[(1/a).sqrt() for a in Y]
        for x in (lam,-lam):
            d=2/(1+x**3)
            H=(4/d)**2
            D=[d*(x**3 if a+b==3 else 1)/4 for a,b in EDGES]
            for e in product((1,-1),repeat=8):
                C=[[s*e[j],s*i*e[j+4]] for j,s in enumerate(sq)]
                if sum(map(sum,C))!=0:continue
                vals=[]
                for beta in (0,1,37):
                    t,h=series_core(X,Y,H,D,C,nmod(beta,p),3)
                    assert h==H
                    vals.append(t)
                assert all(len(r)==len(vals[0]) for r in vals)
                a=vals[0][-1];b=vals[1][-1]-a
                assert vals[2][-1]==a+37*b
                n=a**3+b**3*H**2/16
                unit(n)
                out.append([int(lam),int(x),e,len(t),int(a),int(b),int(n)])
        print('lambda',lam,'count so far',len(out),'orders',sorted({q[3] for q in out}),flush=True)
    assert (a+1)**3+b**3*H**2/16!=n
    print('p',p,'all residuals, held-out beta and tamper PASS',len(out))
    return out
if __name__=='__main__':
    ps=primes();data={}
    for j in range(2):
        p=next(ps)
        print('split prime',p,flush=True)
        data[p]=check(p)
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data,separators=(',',':'))+'\n')

"""Standard-library companion to energy_independent.py. No FLINT or C++ required.

The interval checker uses only cuts, never the finite-precision leaf labels.
Here we separately check the input graph, cleared identities and the original
uncontracted subdivisions. Each held-out field is used on the whole input.
"""
from itertools import product
from fractions import Fraction
from pathlib import Path
from math import prod,isqrt
import json,sys
import chart,torque_exact,gap_identity,energy_residuals

PRIMES=(1000000087,1000000123)
class Poly:
    """Sparse Z-polynomials with sorted tuples of variable numbers as monomials."""
    mod=0
    def __init__(self,z):
        t=z if isinstance(z,dict) else {():z}
        if self.mod:t={k:v%self.mod for k,v in t.items()}
        self.d={k:v for k,v in t.items() if v}
    def __eq__(s,x):
        return s.d==(x.d if isinstance(x,Poly) else Poly(x).d)
    def __neg__(s):return Poly({k:-v for k,v in s.d.items()})
    def __add__(s,x):
        d=s.d.copy()
        if not isinstance(x,Poly):x=Poly(x)
        for k,v in x.d.items():d[k]=d.get(k,0)+v
        return Poly(d)
    __radd__=__add__
    def __sub__(s,x):return s+(-x)
    def __rsub__(s,x):return x+(-s)
    def __mul__(s,x):
        if not isinstance(x,Poly):return Poly({k:v*x for k,v in s.d.items()})
        d={}
        for k,v in s.d.items():
            for j,a in x.d.items():
                t=tuple(sorted(k+j));d[t]=d.get(t,0)+v*a
        return Poly(d)
    __rmul__=__mul__
    def __pow__(s,e):
        assert e>=0
        return prod([s]*e, start=Poly(1))
    def __iter__(s):
        # Used only for the univariate lower-bound polynomials in ENERGY.md.
        assert s.d and all(set(k)<={0} for k in s.d)
        return iter([s.d.get((0,)*j,0) for j in range(max(map(len,s.d))+1)])
    def at(s,z):return sum(a*prod(z[i] for i in k) for k,a in s.d.items())

def rejected(fn,reason):
    try:fn()
    except AssertionError as exc:assert str(exc)==reason,(exc,reason)
    else:raise AssertionError('accepted corrupt data: '+reason)
def residuals():
    for p in PRIMES:assert p>1 and all(p%j for j in range(2,isqrt(p)+1))
    g=json.loads(Path('cert/diagram88.json').read_text())
    assert chart.check_graph(g)==[30,48,4,2]
    g['Z'][4][5]=0
    rejected(lambda:chart.check_graph(g),'graph entry')
    chart.thresholds()
    variables=[Poly({(j,):1}) for j in range(38)]
    energy_residuals.coefficients(variables[0])
    Q=Fraction
    assert [c+4/(27*c*c) for c in (Q(1),Q(1,2),Q(1,3))]==[Q(31,27),Q(59,54),Q(5,3)]
    assert Q(59,54)<Q(31,27) and 2*Q(31,27)+Q(5,3)==Q(107,27)<Q(23,5)
    checks=[(chart.equations,38,'internal torque'),(torque_exact.checks,14,'second moment coefficient'),
            (energy_residuals.rows,12,None),(gap_identity.verify,12,'scalar bound')]
    out=[]
    for fn,n,err in checks:
        v=variables[:n]
        F=fn(v)
        if err:rejected(lambda:fn(v,1),err)
        terms=[len(e.d) for e in F]
        for p in PRIMES:
            Poly.mod=p
            H=fn(v)
            assert all(a==Poly(f.d) for a,f in zip(H,F,strict=True))
            Poly.mod=0
            for j in (2,13,57):
                X=[(i+5)**3-17*j+i*j for i in range(n)]
                exact=fn(X)
                assert [z.at(X) for z in F]==exact
                assert [z.at(X)%p for z in H]==[a%p for a in exact]
        out.append(terms)
    for j in (3,17,41):
        X=[Fraction((j+3*i)**3+i+1) for i in range(6)]
        a=energy_residuals.charts(X)
        for p in PRIMES:
            vals=[(v.numerator*pow(v.denominator,-1,p))%p for v in a]
            # Reconstruct the same twelve quantities directly with modular inverses.
            x,y,P,T,m,t=[int(z)%p for z in X]
            u=pow(1+m,-1,p)
            g=t*(m*u)**3*x%p;h=t*u**3*y%p
            assert vals==[r%p for r in [g,g*P,g*P*T,h,h*T,h*P*T,x,x*P,x*P*T,y,y*T,y*P*T]]
    print('38-variable graph and torque identities, sign norms, stress rows, gap cuts, held-out fields, tamper tests PASS',PRIMES)
    return out
def coverage(rows,equal):
    tokens=iter(rows)
    n=12 if equal else 24
    assert next(tokens)==('J988B 40' if equal else 'J988 40'),'header'
    N=1<<60
    base=[(0,N),(0,N),(0,3*N),(0,N),(N//2 if equal else 0,N//2),(3*N//4,5*N//4),(0,4*N)]
    def sub(box,level=0):
        assert level<100
        row=next(tokens,'').split()
        assert row and row[0] in ('M','L'),'missing node'
        if row[0]=='L':
            assert len(row)==2 and 1<=int(row[1])<=10
            dims=[(l,h) for j,(l,h) in enumerate(box) if j!=4 or not equal]
            exact=prod(h-l for l,h in dims)
            return (1,level,exact,*[prod((h%p-l%p)%p for l,h in dims)%p for p in PRIMES])
        k,m,e=map(int,row[1:])
        assert 0<=k<7 and (not equal or k!=4) and 2**39<=m<2**40 and -60<=e<=0
        t=m<<(60+e)
        a,b=box[k]
        assert a<t<b,'outside cut'
        left=box.copy();right=box.copy()
        left[k]=(a,t);right[k]=(t,b)
        l=sub(left,level+1);r=sub(right,level+1)
        return (l[0]+r[0],max(l[1],r[1]),l[2]+r[2],*[(l[3+j]+r[3+j])%p for j,p in enumerate(PRIMES)])
    out=[]
    for j in range(n):
        assert next(tokens)==f'C {j}','chart'
        count,depth,total,*res=sub(base)
        assert total==(6*N**6 if equal else 3*N**7)
        assert all(total%p==v for p,v in zip(PRIMES,res))
        out.append([count,depth,*res])
    assert next(tokens,None) is None
    return out
def run():
    out=dict(fields=PRIMES,terms=residuals())
    for name,equal in [('energy',False),('energyB',True)]:
        lines=Path('data/'+name+'.tree').read_text().splitlines()
        rows=coverage(lines,equal)
        j=next(i for i,t in enumerate(lines) if t.startswith('M '))
        bad=lines.copy();bad[j]=' '.join(lines[j].split()[:3]+['0'])
        rejected(lambda:coverage(bad,equal),'outside cut')
        bad=lines.copy();bad.pop(next(i for i,t in enumerate(lines) if t.startswith('L ')))
        rejected(lambda:coverage(bad,equal),'missing node')
        print(name,len(rows),'charts',sum(r[0] for r in rows),'leaves, depths up to',max(r[1] for r in rows),'exact and both fields, altered cut and deleted leaf rejected')
        out[name]=rows
    return out
if __name__=='__main__':
    assert __debug__
    t=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(t,separators=(',',':'))+'\n')

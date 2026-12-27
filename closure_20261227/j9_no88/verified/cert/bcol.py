"""Orbit B: all equal-core collinear fibers in characteristic zero, no root disks."""
from collinear import edges,eqs,uni
from common88 import EDGES,center,response,symmat,torqueB
from algebra import quotient,gcd,monic,specialize,eval1,unit,modmap
from flint import fmpz,fmpz_poly,fmpz_mat
from itertools import permutations,product
from collections import Counter
from pathlib import Path
import json,sys,math

def allsigns():
    assert edges==EDGES
    counts=Counter()
    for s in product((1,-1),repeat=6):
        e=dict(zip(edges,s))
        e.update({(j,i):-x for (i,j),x in list(e.items())})
        group=[]
        for b in permutations(range(4)):
            r=tuple(e[b[i],b[j]] for i,j in edges)
            group.append(tuple(x*r[0] for x in r))
        counts[max(group)]+=1
    assert len(counts)==3 and sum(counts.values())==64
    print('signed tournament multiplicities',dict(counts))
    return sorted(counts)
def spec(poly,t):
    f=poly.subs({'u':t})
    return fmpz_poly([int(f[i,0]) for i in range(poly.degrees()[0]+1)])
def verify_resultant(R,C,H):
    a,b=C.degrees();d,e=H.degrees()
    assert (a,b,d,e)==(6,7,7,6)
    L=a*e+b*d
    assert R.degree()<=L
    for t in range(2,L+3):
        c=spec(C,t);h=spec(H,t)
        syl=fmpz_mat(a+d,a+d)
        for j in range(d):
            for k in range(a+1):syl[j,j+k]=c[a-k]
        for j in range(a):
            for k in range(d+1):syl[j+d,j+k]=h[d-k]
        assert R(t)==syl.det(),'integer resultant mismatch'
def fiber(s,C,H,J,p=0):
    K=quotient(J,p);U=K([0,1])
    g=monic(specialize(C,K,p));h=monic(specialize(H,K,p))
    assert (len(g),len(h))==(7,8)
    comm=gcd(g,h)
    assert len(comm)==2 and comm[1]==1
    V=-comm[0]
    assert eval1(g,V)==eval1(h,V)==0
    w=center([K(0),K(1),U,V],[1]*4)
    assert sum(w)==0
    if J.degree()==2:
        assert U**2+U+1==0 and V==-1-U and w[0]==0
        return [V]
    for y in w:unit(y)
    cubes=[e/(w[j]-w[i])**3 for e,(i,j) in zip(s,EDGES)]
    M=symmat(cubes)
    for d,(i,j) in zip(cubes,EDGES):
        assert d**2*(w[i]-w[j])**6==1
    lam=sum(M[1][k]*(w[1]-w[k])-M[0][k]*(w[0]-w[k]) for k in range(4))
    unit(lam)
    L,det=response([1]*4,w,w,cubes,lam)
    unit(det)
    hh,arr=torqueB(w,L,unit)
    assert len(arr)==7
    return [V,lam,det,hh,*arr]
def cut(s):
    A,B,A2,B2,D,*_=eqs(s)
    C=A+B;H=A2+B2
    F=uni(C.resultant(H,0))
    X=fmpz_poly([0,1])
    verify_resultant(F,C,H)
    try:verify_resultant(F+1,C,H)
    except AssertionError as exc:assert str(exc)=='integer resultant mismatch'
    else:raise AssertionError('tamper accepted')
    P=X**20*(X-1)**20
    f=F//P
    assert F==P*f and f.degree()==35 and f.gcd(f.derivative()).degree()==0
    assert f(0)*f(1)!=0
    print('orbit',s,'exact resultant, 86 integer checks and +1 rejection PASS')
    c,fac=f.factor()
    assert math.prod(g**e for g,e in fac)*c==f
    degree=0
    for J,k in sorted(fac,key=lambda t:t[0].degree()):
        assert k==1
        rows=fiber(s,C,H,J)
        print('exact Q algebra',J.degree(),'guards/units',len(rows),'PASS')
        if len(rows)>1:degree+=J.degree()
        for p in (1000000007,1000000009):
            assert fmpz(p).is_prime()
            got=fiber(s,C,H,J,p)
            K=type(got[0])
            assert len(rows)==len(got)
            for r,t in zip(rows,got):
                assert modmap([r,1],K,p)[0]==t
            print('held out',p,'component',J.degree(),'matches every characteristic-zero residue PASS')
    return dict(sign=s,coefficients=list(map(int,f)),active=degree)
def main():
    res=[cut(s) for s in allsigns()]
    assert sum(a['active'] for a in res)==103
    print('three degree 35 projections: 103 active, two W_0=0, rank seven and seven sign norms PASS')
    return res
if __name__=='__main__':
    assert __debug__
    rs=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(rs)+'\n')

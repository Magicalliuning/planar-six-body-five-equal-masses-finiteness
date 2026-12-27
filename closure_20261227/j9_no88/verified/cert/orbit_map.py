"""Explicitly transport the legacy No.88 10x8 collinear inputs to the S3 orbits.
Input signs only, in the order of ORBS in scratch/probe_no88_A_coll_H.cpp.
"""
from collinear import orbits,epsof,edges
from common88 import rootnorm
from itertools import permutations,product
from fractions import Fraction as Q
from flint import nmod,fmpz
from pathlib import Path
import json,sys
old=[
(1,-1,-1,-1, 1,-1),(1,-1,-1,-1, 1, 1),(1, 1, 1,-1, 1, 1),(1, 1, 1,-1,-1, 1),
(1,-1,-1,-1,-1,-1),(1,-1,-1, 1, 1,-1),(1,-1,-1,-1,-1, 1),(1,-1,-1, 1, 1, 1),
(1, 1, 1, 1, 1, 1),(1, 1, 1,-1,-1,-1)]
EPS=[epsof(i) for i in range(8)]
def permute(s,pi):
    w=dict(zip(edges,s))
    def e(i,j):return w[i,j] if i<j else -w[j,i]
    b=[e(pi[i],pi[j]) for i,j in edges]
    return tuple(b[0]*r for r in b),b[0]
def tables():
    reps=orbits();P=[(0,)+x for x in permutations((1,2,3))]
    assert len(reps)==6
    rows=[]
    for i,s in enumerate(old):
        good=[]
        for pi in P:
            sig,r=permute(s,pi)
            if sig in reps:good.append((reps.index(sig),pi,r))
        assert good and len(set(t[0] for t in good))==1
        j,pi,r=min(good)
        eps=[EPS.index([e[k] for k in pi]) for e in EPS]
        assert sorted(eps)==list(range(8))
        print('legacy',i,'->',j,'perm',''.join(map(str,pi)),'sign',r,'eps',''.join(map(str,eps)))
        rows.append([i,j,pi,r,eps])
    print('represented by the ten inputs',sorted(set(t[1] for t in rows)))
    assert {row[1] for row in rows}=={0,1,2,3,5}
    assert reps[4]==(1,1,1,1,-1,1)
    rawmissing=[]
    for raw in product([-1,1],repeat=6):
        rep={permute(raw,pi)[0] for pi in P}&set(reps)
        assert len(rep)==1
        missed=rep=={reps[4]}
        assert missed==(raw[0]==raw[1]==raw[2] and raw[3]==-raw[4]==raw[5])
        if missed:rawmissing.append(raw)
    assert len(rawmissing)==4
    print('extra orbit omitted by legacy 10x8 table:',reps[4],'raw signs',len(rawmissing))
    return rows,reps
def run(rows,reps,X,mu):
    one=X[1];mass=[mu,one,one,one]
    def force(s,x):
        v=[0]*4
        for (i,j),sgn in zip(edges,s):
            c=sgn/(x[j]-x[i])**2
            v[i]+=mass[j]*c;v[j]-=mass[i]*c
        return v
    def U(e,x):
        m=sum(a*b for a,b in zip(x,mass))/sum(mass)
        return [a*t**2/(v-m) for a,t,v in zip(e,mass,x)]
    o=[]
    for i,j,pi,r,eps in rows:
        a=X[pi[1]]
        Y=[X[k]/a for k in pi]
        assert Y[:2]==[0,1]
        h=force(old[i],X)
        y=force(reps[j],Y)
        assert y==[r*a**2*h[k] for k in pi]
        for k,l in enumerate(eps):
            assert [EPS[k][v] for v in pi]==EPS[l],'epsilon map'
            t=U(EPS[k],X);s=U(EPS[l],Y)
            assert s==[a*t[v] for v in pi]
            out=rootnorm(s)
            assert out==a**4*rootnorm(t)
            o.append(out)
    assert len(o)==80
    return o
def verify():
    rows,reps=tables()
    X=[0,1,7,19]
    exact=run(rows,reps,list(map(Q,X)),Q(5))
    bad=[row[:] for row in rows];bad[0][4]=list(bad[0][4]);bad[0][4][0]=1
    try:run(bad,reps,list(map(Q,X)),Q(5))
    except AssertionError as exc:assert str(exc)=='epsilon map'
    else:raise AssertionError('corrupt assignment accepted')
    for p in [1000000007,1000000009]:
        assert fmpz(p).is_prime()
        a=run(rows,reps,[nmod(x,p) for x in X],nmod(5,p))
        assert [t.numerator*pow(t.denominator,-1,p)%p for t in exact]==list(map(int,a))
        print('held out',p,'all 80 force and sign transports, bad assignment rejected')
    return dict(input=old,reps=reps,table=rows,additional=4)
if __name__=='__main__':
    assert __debug__
    obj=verify()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(obj,separators=(',',':'))+'\n')

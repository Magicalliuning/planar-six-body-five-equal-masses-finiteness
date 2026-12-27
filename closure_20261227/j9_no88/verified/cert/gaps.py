"""Projection proof for every collinear signed core of type (m,1,1,1).
The verifier of the 8192 half-line contradictions uses only Python's standard library.
"""
from fractions import Fraction as Q
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from math import lcm
import json,sys
N=16
ED=list(combinations(range(4),2))
L=lcm(*range(1,3*N+1))**2
HELD=(1000000007,1000000009)
def integral(pos,gaps):
    # Rows are affine functions, represented by their two endpoint values.
    a,b,c=gaps;h=[0,a,a+b,a+b+c]
    A=[[0,0] if t else None for t in gaps]+[[13*N*N]*2]
    for i,j in ED:
        k=int(pos in (i,j));r=h[j]-h[i]
        A[3][k]-=3*(r+j-i)**2
        if r:
            v=(r**3-N**3)*(L//(r*r))
            for q in range(i,j):
                if A[q] is not None:A[q][k]+=v
    return A
def generate():
    out=[]
    for pos in (0,1):
        for g in product(range(N),repeat=3):
            A=integral(pos,g)
            for i,j in product(range(4),repeat=2):
                if A[i] is None or A[j] is None:continue
                a,b=A[i];c,d=A[j]
                if i==j and min(a,b)>0:break
                if a>0>=b and d>0>=c and a*d>b*c:break
            else:raise AssertionError((pos,g,A))
            out.append(format(4*i+j,'x'))
    return ''.join(out)
def rational(pos,g):
    # Independent assembly of all affine rows at the two limiting masses.
    lo=[Q(i,N) for i in g];hi=[x+Q(1,N) for x in lo]
    A=[]
    for k in range(4):
        if k<3 and lo[k]==0:
            A.append(None);continue
        row=[]
        for flag in (False,True):
            f=Q(0) if k<3 else Q(13,3)
            for i,j in ED:
                if (pos in (i,j))!=flag:continue
                if k==3:f-=sum(hi[i:j])**2
                elif i<=k<j:
                    t=sum(lo[i:j]);f+=t-1/(t*t)
            row.append(f)
        A.append(row)
    return A
def proof(A,ch):
    i,j=divmod(int(ch,16),4)
    if A[i] is None or A[j] is None:return False
    a,b=A[i];c,d=A[j]
    if i==j:return min(a,b)>0
    if not (a>0>=b and c<=0<d):return False
    return a/(a-b)>c/(c-d)
def verify(text):
    assert len(text)==2*N**3
    cells=Counter();mods=[0,0];negative=0
    for idx,ch in enumerate(text):
        pos,t=divmod(idx,N**3)
        g=[t//N**2,(t//N)%N,t%N]
        A=rational(pos,g)
        assert proof(A,ch)
        i,j=divmod(int(ch,16),4)
        cells[pos,'one' if i==j else 'two']+=1
        # Give an active cell an invalid single-row certificate.
        if i!=j:
            assert not proof(A,format(5*i,'x'))
            negative+=1
        B=integral(pos,g)
        for k in range(4):
            if A[k] is None:
                assert B[k] is None
                continue
            m=3*N**2 if k==3 else N*L
            for x,y in zip(A[k],B[k]):
                assert x*m==y
                for z,p in enumerate(HELD):
                    assert x.numerator*m%p==y*x.denominator%p
                    mods[z]=(mods[z]*101+y)%p
    assert negative>0 and not proof(rational(0,[0,0,0]),'0')
    print('8192 closed boxes, complementary mass rows',dict(cells))
    print('exact rational and integer rows agree; held out',HELD,mods,'false witnesses rejected',negative+1)
    return dict(count=len(text),single=[cells[p,'one'] for p in (0,1)],pair=[cells[p,'two'] for p in (0,1)],tamper=negative+1,mods=mods)
if __name__=='__main__':
    assert __debug__
    path=Path('data/gaps.hex')
    if sys.argv[1:] and sys.argv[1]=='generate':
        s=generate()
        path.write_text(s+'\n')
    else:s=path.read_text().strip()
    obj=verify(s)
    if sys.argv[1:] and sys.argv[1]=='generate':Path('data/gaps.json').write_text(json.dumps(obj)+'\n')
    else:assert obj==json.loads(Path('data/gaps.json').read_text())

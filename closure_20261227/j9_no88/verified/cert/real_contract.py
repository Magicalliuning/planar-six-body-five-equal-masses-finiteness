"""Independent local positive-real existence by interval contractions.
Uses projected boxes only to choose centres and signs. No flint import.
"""
import json,sys
from pathlib import Path
from itertools import product,permutations
import concave_check as ar
ar.K=192
ar.U=U=1<<ar.K
I=ar.I
one=I(U);zero=I(0)
HELD=(1000000087,1000000123)
def sgn(v):
    assert v.l>0 or v.h<0
    return 1 if v.l>0 else -1
class T:
    __slots__=('v','d')
    def __init__(self,v,d=None):
        self.v=v;self.d=d if d is not None else [zero]*3
    def __add__(a,b):
        b=tt(b);return T(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
    __radd__=__add__
    def __neg__(a):return T(-a.v,[-x for x in a.d])
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return tt(b)+(-a)
    def __mul__(a,b):
        b=tt(b)
        return T(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.d,b.d)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=tt(b)
        if b.v.h<0:return (-a)/(-b)
        assert b.v.l>0
        z=a.v/b.v
        return T(z,[(x-y*z)/b.v for x,y in zip(a.d,b.d)])
    def __rtruediv__(a,b):return tt(b)/a
    def __pow__(a,k):
        assert k>=2
        return T(a.v**k,[x*k*a.v**(k-1) for x in a.d])
    def sqrt(a):
        q=a.v.sqrt();assert q.l>0
        return T(q,[x/(q*2) for x in a.d])
    def abs(a):return sgn(a.v)*a
def tt(x):
    if type(x)==T:return x
    if type(x)==int:x=I(x*U)
    assert type(x)==I
    return T(x)
def eq(tag,box,ph):
    a,b,m=[T(x,[one if j==i else zero for j in range(3)]) for i,x in enumerate(box)]
    assert m.v.l>0
    if tag[0]=='c':
        x=[tt(0),tt(1),a,b];mm=[m,tt(1),tt(1),tt(1)]
        assert a.v.l>U and (b.v.h<0 if tag[1]==0 else b.v.l>a.v.h)
        c=(1+a+b)/(m+3)
        f=[sum(mm[j]*sgn((u-v).v)/(u-v)**2 for j,v in enumerate(x) if j!=i) for i,u in enumerate(x)]
        L=f[1]-f[0];assert L.v.l>0
        A=f[2]-f[0]-a*L
        B=f[3]-f[0]-b*L
        r=[t/(u-c).abs().sqrt() for t,u in zip(mm,x)]
    else:
        assert b.v.l>a.v.h
        e,u=tag[1:3]
        c=(m*a+b)/(m+3)
        X=1/(1+a**2).sqrt()**3
        Y=1/(1+b**2).sqrt()**3
        Z=1/(b-a)**3
        A=2*a*(X-tt(1)/8)+(a-b)*(Z-Y)
        B=2*b*(Y-tt(1)/8)+(b-a)*m*(Z-X)
        s=sgn((a-c).v)
        assert u*sgn((b-c).v)==s and abs(e)==1
        rr=1+c**2
        r=[m/(a-c).abs().sqrt(),1/(b-c).abs().sqrt(),(2/rr.sqrt()-2*s*e*c/rr).sqrt()]
    assert len(ph)==len(r)-1
    return [A,B,sum(a*t for a,t in zip((1,*ph),r))]
def adj(M):
    return [[M[(j+1)%3][(i+1)%3]*M[(j+2)%3][(i+2)%3]-
             M[(j+1)%3][(i+2)%3]*M[(j+2)%3][(i+1)%3] for j in range(3)] for i in range(3)]
def det(M):return sum(M[0][j]*adj(M)[j][0] for j in range(3))
def check_inverse(M,C):
    D=det(M)
    assert D and det(C)
    A=adj(M)
    for i in range(3):
        for j in range(3):
            assert sum(M[i][k]*A[k][j] for k in range(3))==int(i==j)*D
            assert abs(C[i][j]*D-A[i][j]*U**2)<abs(D)
    for p in HELD:
        # A different permutation formula, and the reverse multiplication.
        assert D%p and det(C)%p
        val=0
        for i,j,k in permutations(range(3)):
            val+=(1 if j==(i+1)%3 else -1)*(M[0][i]%p)*(M[1][j]%p)*(M[2][k]%p)
        assert D%p==val%p
        for i in range(3):
            for j in range(3):
                assert sum((A[i][k]%p)*(M[k][j]%p) for k in range(3))%p==(D if i==j else 0)%p
def contract(tag,seed,ph):
    mid=[I((x.l+x.h)//2) for x in seed]
    r=U>>58
    B=[I(t.l-r,t.h+r) for t in mid]
    assert all(t.l<z.l<=z.h<t.h for t,z in zip(B,seed))
    if seed[2].l>U or seed[2].h<U:assert (B[2]-1).excludes()
    if B[2].l<=U<=B[2].h:
        # Equal masses are exact. Use the reflection subspace and a single
        # force difference. G3 is +G2 at an end, -G2 in the interior.
        assert tag[0]=='c' and mid[2].l==U
        internal=tag[1]==0
        assert ((ph[0]==-1 and ph[1]==-ph[2]) if internal else
                (ph[2]==-1 and ph[0]==-ph[1]))
        edge=[]
        for k in (-1,1):
            u=I(mid[0].l+k*(r//2));v=1-u if internal else 1+u
            assert B[1].l<v.l<=v.h<B[1].h
            h=eq(tag,[u,v,one],ph)
            assert not h[-1].v.excludes()
            assert (h[0].v+h[1].v if internal else h[0].v-h[1].v).l<=0
            assert (h[0].v+h[1].v if internal else h[0].v-h[1].v).h>=0
            edge.append(sgn(h[0].v))
        assert edge[0]==-edge[1]
    F=eq(tag,mid,ph)
    M=[[(z.l+z.h)//2 for z in g.d] for g in F]
    D=det(M);assert D
    C=[[t*U**2//D for t in z] for z in adj(M)]
    check_inverse(M,C)
    J=eq(tag,B,ph)
    assert all(not v.v.excludes() for v in J)
    assert (J[0].v+1).excludes() and (J[-1].v+1).excludes()
    def verify(Q):
        out=[]
        for i,row in enumerate(Q):
            delta=sum(t*y.v for t,y in zip(row,F))/U
            diff=[int(i==j)-sum(t*y.d[j] for t,y in zip(row,J))/U for j in range(3)]
            q=sum(x.absmax() for x in diff)
            image=delta.absmax()+((q*r+U-1)//U)
            assert q*2<U and image<r,(tag,ph,i,q/U,image/r)
            out.append([delta.dump(),q,image])
        return out
    h=verify(C)
    try:verify([[0]*3 for _ in range(3)])
    except AssertionError:pass
    else:raise ValueError('zero contraction matrix accepted')
    return dict(tag=tag,phases=ph,centre=[t.l for t in mid],radius=r,C=C,rows=h)
def lift(pair,den):
    l,r=pair
    return I((l*U)//den,-((-r*U)//den))
def check_one(tag,x):
    n=3 if tag[0]=='c' else 2
    hits=[]
    for ph in product((1,-1),repeat=n):
        if not eq(tag,x,ph)[-1].v.excludes():hits.append(ph)
    assert hits
    assert len(hits)==(2 if tag[0]=='c' and x[2].l==x[2].h==U else 1)
    for ph in hits:
        assert all(not g.v.excludes() for g in eq(tag,x,ph))
    a=contract(tag,x,hits[0])
    print('local existence',tag,'signs',hits[0],'row sum upper',max(r[1] for r in a['rows'])/U,flush=True)
    return a
def real(c,k):
    out=[]
    for t in c['cases']:
        i,e=t['orbit'],t['eps']
        for j,r in enumerate(t['roots']):
            if not r['real']:continue
            q=[lift(a,c['den']) for a in [r['u'],r['v'],r['real']['m']]]
            out.append(check_one(('c',i,e,j),q))
    for i,t in enumerate(k['parts']):
        for j in t['physical']:
            row=t['roots'][j]
            p=row['positive']
            x,m,g=[lift(a,k['den']) for a in (row['x'],p[0],p[3])]
            w=(4*x**2-g**2).sqrt()
            a=-g/w;b=(2-g)/w
            out.append(check_one(('k',*t['case'],i,j),[a,b,m]))
    assert len(out)==19
    return dict(bits=ar.K,held=HELD,rows=out)
def check_data(t):
    assert t['bits']==ar.K and t['held']==list(HELD)
    assert len(t['rows'])==19
    seen=set();masses=[]
    for z in t['rows']:
        a=tuple(z['tag']);ph=tuple(z['phases'])
        assert a not in seen;seen.add(a)
        mid=[I(y) for y in z['centre']]
        masses.append(mid[-1].l)
        out=contract(a,mid,ph)
        assert json.loads(json.dumps(out))==z
    masses.sort()
    assert masses.count(U)==2 and all((a==b==U or b-a>(U>>57)) for a,b in zip(masses,masses[1:]))
def run():
    c,k=(json.loads(Path('data/'+f+'_real.json').read_text()) for f in ('coll','kite'))
    return real(c,k)
if __name__=='__main__':
    assert __debug__
    dst=Path('data/real_contract.json') if len(sys.argv)<2 else Path(sys.argv[1])
    if len(sys.argv)>1:dst.write_text(json.dumps(run(),separators=(',',':'),sort_keys=True)+'\n')
    t=json.loads(dst.read_text())
    check_data(t)
    t['rows'][0]['centre'][0]+=4*t['rows'][0]['radius']
    try:check_data(t)
    except AssertionError:pass
    else:raise AssertionError('shifted centre accepted')
    print('19 contractions, held-out cofactor products, altered centre and degenerate preconditioner rejected',HELD)

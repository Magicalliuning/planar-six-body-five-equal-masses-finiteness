"""Real positive mass witnesses. A second-order calculation via real
reflection, signed minors and polarization. Standard-library only.
"""
from real_contract import I,U,sgn,HELD,zero,one,check_data
from pathlib import Path
from itertools import product
import sys,json
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def times(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,v):return (a[0]*v,a[1]*v)
def bar(a):return (a[0],-a[1])
def sz(a):return a[0]**2+a[1]**2
def encloses(a):return not a[0].excludes() and not a[1].excludes()
def div(a,b):
    q=sz(b);r=times(a,bar(b));return (r[0]/q,r[1]/q)
def spiral(a,k):
    for _ in range(k):a=(-a[1],a[0])
    return a
def project(x,kite):
    if not kite:
        assert all(not t[1].excludes() for t in x)
        return [t[0] for t in x]
    assert not x[0][1].excludes() and not x[3][1].excludes()
    assert encloses(sub(x[1],bar(x[2])))
    return [x[0][0],x[3][0],x[1][0],x[1][1]]
def lift(x,kite):
    if not kite:return [(q,zero) for q in x]
    return [(x[0],zero),(x[2],x[3]),(x[2],-x[3]),(x[1],zero)]
def gauss(P,p):
    A=[[q%p for q in r] for r in P]
    n=len(A);d=1
    for j in range(n):
        k=next((i for i in range(j,n) if A[i][j]),None)
        if k is None:return 0
        if k!=j:A[k],A[j]=A[j],A[k];d=-d
        d=d*A[j][j]%p
        s=pow(A[j][j],-1,p)
        for i in range(j+1,n):
            t=A[i][j]*s%p
            A[i]=[(a-b*t)%p for a,b in zip(A[i],A[j])]
    return d
def minor(A):
    # Subset expansion by the newest row. No pivot divisions.
    n=len(A);assert n in (7,8) and all(len(row)==n for row in A)
    L=[one];Z=[1]
    for mask in range(1,1<<n):
        k=mask.bit_count()-1
        s=zero;t=0
        rest=mask
        while rest:
            j=rest.bit_length()-1
            bit=1<<j
            i=mask^bit;rest^=bit
            coef=A[k][j]
            s=coef*L[i]-s
            t=coef.l*Z[i]-t
        # Top-to-bottom alternating sum has been accumulated in reverse.
        L.append(-s if k%2 else s);Z.append(-t if k%2 else t)
    D=L[-1];v=Z[-1]
    assert D.l*U**(n-1)<=v<=D.h*U**(n-1)
    P=[[x.l for x in row] for row in A]
    for p in HELD:
        d=gauss(P,p)
        assert d==v%p and d!=(v+1)%p
    return D
def derivative(W,ma,L,kite):
    X=list(map(bar,W))
    def step(i,j,dz,dw):
        ratio=div(sub(X[i],X[j]),sub(W[i],W[j]))
        term=times(ratio,sub(dw[i],dw[j]))
        return scale(add(sub(dz[i],dz[j]),scale(term,3)),L[i][j]/2)
    def column(k):
        y=[one if i==k else zero for i in range(8)]
        z=lift(y[:4],kite);w=lift(y[4:],kite)
        Z=z[:];V=w[:]
        for i in range(4):
            for j in range(4):
                if i==j:continue
                Z[i]=add(Z[i],step(i,j,z,w))
                dy=step(i,j,list(map(bar,w)),list(map(bar,z)))
                V[i]=add(V[i],bar(dy))
        return project(Z,kite)+project(V,kite)
    A=[column(j)[1:] for j in range(8) if j!=4]
    return [list(row) for row in zip(*A)]
def sample(t):
    g=t['tag'];kite=g[0]=='k'
    w=t['radius']
    a,b,m=[I(c-w,c+w) for c in t['centre']]
    ma=[m,one,one,one]
    if kite:
        c=(m*a+b)/(m+3)
        W=[(a-c,zero),(-c,one),(-c,-one),(b-c,zero)]
        lam=one/4+m/(one+a**2).sqrt()**3+one/(one+b**2).sqrt()**3
        axis=b-a
    else:
        c=(1+a+b)/(m+3)
        W=[(x-c,zero) for x in (zero,one,a,b)]
        axis=one
        lam=None
    assert axis.l>0
    H=[[zero]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if j!=i:H[i][j]=ma[j]/sz(sub(W[i],W[j])).sqrt()**3
    def force(i):
        q=(zero,zero)
        for j in range(4):
            if j!=i:q=add(q,scale(sub(W[i],W[j]),H[i][j]))
        return q
    if lam is None:
        lam=force(1)[0]-force(0)[0]
    assert lam.l>0
    for i in range(4):assert encloses(sub(force(i),scale(W[i],lam)))
    L=[[q/lam for q in row] for row in H]
    A=derivative(W,ma,L,kite)
    det=minor(A)
    assert det.excludes()
    def border(Y):
        B=Y[1:]+[zero]*4
        C=[zero]*4+([Y[1],2*Y[2],-2*Y[3]] if kite else Y[1:])
        return minor([r+[q] for r,q in zip(A,B)]+[C+[zero]])
    S=sgn(W[0][0])
    if kite:
        z=div((S*one,zero),W[1]);u=sz(z).sqrt()
        r=((u+z[0])/2).sqrt();im=z[1]/(2*r)
        q3=one/(W[3][0]*sgn(W[3][0])).sqrt()
        R=[(m/(S*W[0][0]).sqrt(),zero),(r,im),(r,-im),
           (q3,zero) if S==sgn(W[3][0]) else (zero,q3)]
    else:
        R=[(q/(a[0]*sgn(a[0])).sqrt(),zero) for a,q in zip(W,ma)]
    rows=[]
    for p in product(range(4),repeat=3):
        r=[spiral(v,j) for v,j in zip(R,(0,*p))]
        if not encloses(add(add(r[0],r[1]),add(r[2],r[3]))):continue
        for a,z,v in zip(ma,W,r):
            y=times(z,times(v,v))
            assert encloses(sub(y,(a**2,zero))) or encloses(add(y,(a**2,zero)))
        F=[div(y,scale(z,h)) for y,z,h in zip(r,W,ma)]
        if kite:
            P=project(F,True)
            d=border(P);num=d**2
            assert S*sgn(W[3][0])==g[2] and (-1)**p[0]==g[1]
            assert [sgn(r[3][0]),sgn(r[1][0])]==list(t['phases'])
        else:
            P=[x[0] for x in F];Q=[x[1] for x in F]
            d=border(P);e=border(Q);f=border([a+b for a,b in zip(P,Q)])
            num=(d-e)**2+(f-d-e)**2
        assert num.l>0
        tau=num*axis**6/(4*det**2)
        assert tau.l>0
        assert tau.l*40>U if kite else tau.l*5>7*U
        rows.append(dict(phase=p,mag2=tau.dump()))
    assert len(rows)==(4 if t['centre'][2]==U else 1)
    if kite:assert (det**2).l*25000000>U
    else:assert (det**2).l>90*U
    return dict(tag=g,det2=(det**2).dump(),hits=rows)
def intersect(a,b):
    assert max(a[0],b[0])<=min(a[1],b[1])
def compare(t):
    # Optional link to the global projection proofs, using different scales.
    c,k=(json.loads(Path('data/'+s+'_real.json').read_text()) for s in ('coll','kite'))
    def link(old,a,D):intersect([z*U for z in old],[w*D for w in a])
    for r in t['records']:
        tag=r['tag']
        if tag[0]=='c':
            _,i,e,j=tag
            z=next(w for w in c['cases'] if w['orbit']==i and w['eps']==e)
            h=z['roots'][j]['real']['hits']
            assert len(h)==len(r['hits'])
            for a,b in zip(h,r['hits']):
                assert list(a['phase'])==list(b['phase'])
                link(a['tau2sq'],b['mag2'],c['den'])
                link(a['det2'],r['det2'],c['den'])
        else:
            _,e,o,i,j=tag
            z=k['parts'][i]['roots'][j]['order2']
            link(z['mag2'],r['hits'][0]['mag2'],k['den'])
            link(z['det2'],r['det2'],k['den'])
    print('all 25 signed values overlap the large-projection intervals, both determinant and torque')
def run():
    obj=json.loads(Path('data/real_contract.json').read_text())
    check_data(obj)
    out=[]
    for z in obj['rows']:
        r=sample(z);out.append(r)
        print(z['tag'],'phase count',len(r['hits']),'min tau2sq',min(a['mag2'][0]/U for a in r['hits']),flush=True)
    assert sum(len(t['hits']) for t in out)==25
    t=dict(bits=192,held=HELD,records=out)
    # Change a nonzero determinant into zero.
    try:intersect([0,0],out[0]['det2'])
    except AssertionError:pass
    else:raise AssertionError('zero determinant accepted')
    print('subset minors, two held-out modular eliminations, +1 integer and zero determinant rejected',HELD)
    return t
if __name__=='__main__':
    assert __debug__
    t=run()
    if '--link' in sys.argv:compare(t)
    if len(sys.argv)>1 and sys.argv[1]!='--link':
        Path(sys.argv[1]).write_text(json.dumps(t,separators=(',',':'),sort_keys=True)+'\n')

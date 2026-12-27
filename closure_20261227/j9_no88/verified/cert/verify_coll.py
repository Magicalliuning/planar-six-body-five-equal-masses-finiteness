"""No.88 Orbit A collinear. Check projected candidates in full residue algebras."""
from boundary_coll import *
from collections import Counter
def coverage():
    reps=orbits()
    assert len(reps)==6
    count=Counter()
    for ss in product((1,-1),repeat=6):
        w=dict(zip(EDGES,ss))
        def ent(i,j):return w[i,j] if i<j else -w[j,i]
        avail=[]
        for pi in permutations([1,2,3]):
            b=(0,)+pi
            a=tuple(ent(b[i],b[j])*ent(b[0],b[1]) for i,j in EDGES)
            if a in reps:avail.append(reps.index(a))
        assert len(set(avail))==1
        count[avail[0]]+=1
    assert sum(count.values())==64
    for e in product([-1,1],repeat=4):
        assert [i*e[0] for i in e] in [epsof(k) for k in range(8)]
    print('64 signed tournaments ->',dict(count),'8 epsilon choices each')
    for s in reps:
        A,B,A2,B2,D,c,n,d,X,V=eqs(s)
        assert A*n+B*d==0
        assert A==(D//u**2)*(1-u**3) and A2==(D//v**2)*(s[2]-v**3)
        assert A*d!=0 and not A%d
        R=A*B2-A2*B
        assert R!=0 and not R%c
        Q=R//c
        for l in [u,v,u-1,v-1,u-v,1+u+v]:
            while not Q%l:Q=Q//l
        assert Q.is_constant() and Q!=0
        Un=[(n if i==0 else d)**2*math.prod(X[j] for j in range(4) if i!=j) for i in range(4)]
        assert not Un[0]%V[0]
        g=Un[0]//V[0]
        assert all(g*V[i]==Un[i] for i in range(4))
def check(prime):
    coverage()
    rows=[]
    for ix,s in enumerate(orbits()):
        A,B,A2,B2,D,c,n,d,X,V=eqs(s)
        Rs=read(ix)
        assert len(Rs)==8
        test_exact(c,V,Rs)
        broken=Rs[:]
        broken[0]=broken[0]+1
        try:test_exact(c,V,broken)
        except AssertionError as ex:assert str(ex)=='integer residual'
        else:raise RuntimeError('tamper passed')
        print('orbit',ix,'held-out integer samples OK, +1 tamper rejected')
        for k,R in enumerate(Rs):
            assert R and R.degree()<=2520
            P,bad=decomp(ix,k,R)
            x=fmpz_poly([0,1])
            rad=R//R.gcd(R.derivative())
            assert not (x*(x**3-1)*P*bad)%rad
            assert P.degree()>0
            check_bad(ix,k,bad,prime)
            det,tau=generic(ix,k,P,prime)
            rows.append([ix,k,R.degree(),P.degree(),bad.degree(),int(det.a[0]),int(tau.a[0])])
            print('pass',rows[-1],flush=True)
    assert len(rows)==48
    print("ALL 48 ordinary and exceptional fibers PASS",prime,"ordinary projection degrees",sum(t[3] for t in rows))
    return rows
if __name__=='__main__':
    assert __debug__
    prime=int(sys.argv[1])
    rows=check(prime)
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(rows)+'\n')

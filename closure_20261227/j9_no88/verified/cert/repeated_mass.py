"""Independent projection of repeated-stress cores to the exceptional core mass."""
from repeated import (Eis,ints,as_eis,quotient,resultant,atpoint,PRIMES,grid,cuberoots,unit,eval1)
from flint import fmpz_poly,nmod_mpoly_ctx,nmod_poly,nmod_mat,fmpz
from real_inv import hom,variations,shift,refine
from fractions import Fraction
from pathlib import Path
import json,sys
def move(c):
    A,B=ints(c)
    C=A.context();y,v,w=C.gens()
    # Eliminate the old v, rename m to v. Restore bidegrees and check exact substitution.
    def shifted(F):
        G=(F.compose(-1-v-y,y,w)%(w*w+w+1))
        assert (G.compose(v,-1-v-y,w)-F)%(w*w+w+1)==0
        return G
    return list(map(shifted,(A,B)))
def pair(c):
    F=move(c)
    if c!=1:return F
    out=[]
    for A in F:
        K=A.context()
        y,v,w=K.gens()
        d=A.degrees()[0]
        S=0
        for (i,j,k),a in A.terms():S+=int(a)*(2**(d-i))*(y-1-v)**i*v**j*w**k
        assert all(i%2==0 for (i,j,k),a in S.terms())
        P=K.from_dict({(i//2,j,k):int(a) for (i,j,k),a in S.terms()})
        assert P.compose((2*y+1+v)**2,v,w)==A*2**d
        out.append(P)
    return out
def pp(f):
    return (f//f.content())*((-1) if f.leading_coefficient()<0 else 1)
def clean_proj(R,c):
    if c==2:
        print('real ratio',R.a.degree(),R.b.degree(),R.a.gcd(R.b).degree())
        assert not R.b and R.a.gcd(R.b).degree()==R.deg()
        N=R.a.gcd(R.b)
    else:N=R.norm()
    d=N.gcd(N.derivative())
    s=N//d
    B=s.gcd(d)
    A=pp(s//B)
    print('mass',c,'N',N.degree(),'simple',A.degree(),'bad',B.degree(),'real shape test',R.a.gcd(R.b).gcd(A).degree(),'height',max(abs(int(x)).bit_length() for x in A))
    assert s*d==N and A.degree()==[216,104,120][c] and A.content()==1
    assert pp(A*B)==pp(s) and A.gcd(B).degree()==0 and A.gcd(A.derivative()).degree()==0
    if c!=2:assert R.a.gcd(R.b).gcd(A).degree()==0
    return A,B
def modpoly(P,p):return nmod_poly([int(t)%p for t in P],p)
def images(c,data,A,B,p):
    P=modpoly(data['primary'],p);n=P.degree()
    assert n+1==len(data['primary']) and P.gcd(P.derivative()).degree()==0
    z=quotient(P,p)
    w,v,y,m,k=[z(a) for a in data['fields'][str(p)]]
    assert w*w+w+1==0 and v+3*w==z([0,1]) and m+1+v+y==0
    unit(m*(m+1)*(m+3)*(m-1))
    T=eval1(list(map(int,B)),m)
    unit(T)
    def test(J):assert eval1(list(map(int,J)),m)==0,'mass projection'
    test(A)
    try:test(A+1)
    except AssertionError as e:assert str(e)=='mass projection'
    else:raise AssertionError('modified mass polynomial accepted')
    # Rank of 1,m,...,m^{D-1} in the reduced algebra.
    d=A.degree()
    t=z(1);rows=[]
    for i in range(d):
        rows.append([int(t.a[j]) for j in range(n)])
        t*=m
    r=nmod_mat(rows,p).rank()
    assert r==d
    print('distinct',c,p,n,'->',r)
    return r

WIT=[
 ((1000050001,1000050017,1000050083,1000050119),(1000060001,1000060043,1000060051,1000060121)),
 ((1000050001,1000050017,1000050061,1000050071,1000050083),(1000060001,1000060121)),
 ((1000050001,),(1000060043,))]
def irr(A,primes):
    allowed=set(range(1,A.degree()//2+1));out={}
    for p in primes:
        assert fmpz(p).is_prime() and p not in PRIMES
        f=modpoly(A,p)
        assert f.degree()==A.degree()
        h,L=f.factor()
        check=nmod_poly([int(h)],p)
        sets={0};degs=[]
        for g,e in L:
            assert e==1
            check*=g
            x=nmod_poly([0,1],p)%g
            y=x
            d=g.degree()
            for j in range(1,d+1):
                y=y.pow_mod(p,g)
                if j<d and d%j==0:assert (y-x).gcd(g).degree()==0
            assert y==x
            degs.append(d)
            sets|={x+d for x in sets}
        assert f==check and f.gcd(f.derivative()).degree()==0
        allowed&=sets
        out[p]=sorted(degs)
    assert not allowed
    print('Frobenius subset intersection empty',A.degree(),primes)
    return out
def roots(f):
    n=len(f)-1
    roots=[];todo=[]
    for sign in (1,-1):
        todo.append((sign,0,1,1,0,[x*sign**i for i,x in enumerate(f)]))
    nodes=[]
    while todo:
        k,a,b,c,d,g=todo.pop()
        assert b*c-a*d==1 and g[0] and g[-1]
        assert g[0]==hom(f,k*a,b) and g[-1]==hom(f,k*c,d)
        for z in [3,5]:
            q=hom(f,k*(a+c*z),b+d*z)
            assert q==hom(g,z,1)
            for p in PRIMES:assert q%p==hom(g,z,1,p)==hom(f,k*(a+c*z),b+d*z,p)
        u=variations(g)
        nodes.append([k,a,b,c,d,u])
        if u==0:continue
        if u==1 and d:
            lo,hi=sorted((k*a*d,k*c*b))
            roots.append((lo,hi,b*d))
            continue
        assert len(nodes)<20000
        L=shift(g[::-1])[::-1];R=shift(g)
        assert L[-1]==R[0]==sum(g)!=0
        todo.extend([(k,a,b,a+c,b+d,L),(k,a+c,b+d,c,d,R)])
    print('root count',len(roots),'nodes',len(nodes),roots)
    roots.sort(key=lambda a:Fraction(a[0],a[2]))
    assert len(roots)==4
    vals=[refine(f,*r) for r in roots]
    for (l,u,d),(a,b) in zip(vals,[(-7,-6),(0,1),(1,2),(4,5)],strict=True):
        assert a*d<=l<u<=b*d and (u-l)*(1<<200)<d
        print('real mass',float(Fraction(l,d)))
    z=shift(f);z[0]+=1
    assert hom(z,3,1)!=hom(f,4,1)
    return dict(intervals=vals,nodes=nodes)
def run(c,data):
    assert data['case']==c
    orig=pair(c)
    F,G=map(as_eis,orig)
    trace=[]
    J=resultant(F,G,trace)
    assert J.deg()==[358,177,552][c]
    for i in (3,7):atpoint(F,G,J,i)
    try:atpoint(F,G,J+Eis(1),3)
    except AssertionError as e:assert str(e)=='integer residual'
    else:raise AssertionError('modified eliminant accepted')
    A,B=clean_proj(J,c)
    for p in PRIMES:
        for w in cuberoots(p)[1:]:
            C=nmod_mpoly_ctx.get(('y','m'),p)
            def mod(f):
                y,v,o=f.context().gens()
                T=f.compose(y,v,o*0+w)
                assert T.degrees()[2]==0
                return C.from_dict({(i,j):int(z)%p for (i,j,k),z in T.terms()})
            E=[mod(P) for P in orig]
            assert all(T.degrees()==P.degrees()[:2] for T,P in zip(E,orig))
            r,=grid(E,p,(0,None,1))
            assert J.reduce(p,w)==r
        images(c,data,A,B,p)
    assert not set(WIT[c][0]).intersection(WIT[c][1])
    ir=[irr(A,s) for s in WIT[c]]
    print('independent Sylvester points, both phase embeddings and mass tamper rejected, case',c)
    return dict(case=c,resultant=J.out(),degrees=trace,irreducibility=ir,
                polynomial=list(map(int,A)),excluded=list(map(int,B)),real=roots(list(map(int,A))) if c==2 else None)
if __name__=='__main__':
    assert __debug__
    data=json.loads(Path('data/repeated.json').read_text())
    out=[run(c,data[c]) for c in range(3)]
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')

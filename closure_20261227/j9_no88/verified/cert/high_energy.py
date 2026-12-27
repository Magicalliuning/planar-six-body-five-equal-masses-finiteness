"""A uniform bound for a complex K4 satisfying the first torque. No physical upper bound.

Only the interval machinery and chart parametrization of the main energy proof
are reused. Two runs start from the full 24 boxes, without opening an energy tree.
"""
if not __debug__:raise RuntimeError('assertions required')
from pathlib import Path
from math import prod
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations,permutations
import json,sys
import energy_independent as E
import energy_audit as A
import mini
from energy_independent import I,lowprod,highprod,point,frac,addh,pos,edges,ix,incident,root,const
from energy_audit import qlo,qhi
HELD=(1000000087,1000000123)
def setup(bits):
    global N,one,INF
    A.num=A.top=A.largest=0
    E.PREC=bits
    E.N=N=1<<bits
    E.INF=INF=A.pos
    E.I.__init__=A.init
    E.qlo=qlo;E.qhi=qhi
    E.one=one=point(N)
    E.check_labels()

def tcheck(R,A,S,m,small):
    # Pivot 0 tests a pair of nearly identical centred coordinates.
    # Pivot 1 tests domination of the torque by the exceptional mass.
    v=0 if small else 1
    if small and m.h*5>=3*N:return False
    if not small and m.l<3*N:return False
    indices=[i for i in range(4) if i!=v]
    band={}
    for i,j in permutations(indices,2):
        a,b,c=R[ix[i,v]],R[ix[j,v]],R[ix[i,j]]
        hi=min(N,qhi(a.h,pos(c.l-a.h-2*b.h)))
        lo=qlo(a.l,addh(c.h,a.h,2*b.h))
        band[i,j]=(lo,hi)
    for i,j,k in permutations(indices):
        a,b=band[i,j];c,d=band[j,k];f,g=band[i,k]
        ri=R[ix[i,v]].h;rj=R[ix[j,v]].h;rk=R[ix[k,v]].h
        dij=R[ix[i,j]];dik=R[ix[i,k]]
        d=min(d,qhi(addh(dij.h,ri,2*rj),pos(dik.l-ri-2*rk)))
        c=max(c,qlo(pos(dij.l-ri-2*rj),addh(dik.h,ri,2*rk)))
        if a>b or c>d or f>g or highprod(b,d)<f or lowprod(a,c)>g:continue
        if small:
            g=min(g,highprod(b,d))
            if g+d>=N:return False
            e=qhi(m.h+3*N,N-g-d)
            k1,k2=highprod(g,e),highprod(d,e)
            if max(k1,k2)>=N:return False
            err=qhi(N,root(N-k1,2))+qhi(N,root(N-k2,2))-2*N
            if err+m.h>=qlo(N,root(2*N+m.h+k1+k2,2,True)):return False
            if err+m.h+qhi(N,root(2*N+m.l-k1-k2,2))>=root(2*N,2):return False
        else:
            if j!=0:return False
            ai=A[ix[0,i]]**3;ak=A[ix[0,k]]**3;ik=A[ix[i,k]]**3
            z=ai.dist(ik)/S[ix[i,k]]
            loss=qhi(highprod(b,((ai+ak)/S[ix[0,k]]).h),m.l+3*N)
            lower=lowprod(z.l,qlo(m.l,m.l+3*N))-loss
            upper=addh(z.h,loss)
            if lower<=b or highprod(d,upper)>=N:return False
            if upper==INF:return False
            rhs=root(qhi(N+upper,lower),2,True)+root(qhi(N+upper,lower-b),2,True)
            rhs+=root(qhi(highprod(N+upper,d),N-highprod(d,upper)),2,True)
            if rhs>=m.l:return False
    return True

def check_cell(state,anchor,equal,safe=frozenset()):
    g,w,t,z,W,V,m,S,F=state
    S=S.copy()
    # K is the triangle coefficient |(R-d) b t|, with b the edge weight.
    cutoff=frac(27,50) if equal else frac(1,2)
    if anchor in safe:return 9
    A=[];R=[];D=[];B=[];D0=[];B0=[];K=[];potential=set()
    for i in range(6):
        f=one.dist(S[i])
        if i==anchor:
            f=f.cut(I(0,cutoff.h))
        if i in safe:f=f.cut(I(cutoff.l,INF))
        elif f.l<=cutoff.h:potential.add(i)
        a=f.rad(3);b=one/(a**2)
        l=t*w[i]
        d=(l*a).cut(((l**3).dist(g[i]**3)).rad(3))
        val=(l*b).cut((l**3)/(d**2))
        k=(l*S[i]*b).cut((g[i]**3)/(d**2)).cut(d.dist(val))
        dist=(g[i]/t).cut(z*w[anchor]*F(i,anchor,True))
        d0=(w[i]*a).cut(((w[i]**3).dist(dist**3)).rad(3))
        q0=(w[i]*b).cut((w[i]**3)/(d0**2))
        A.append(a);R.append(b);D.append(d);B.append(val);K.append(k)
        D0.append(d0);B0.append(q0)
    goal=16*N
    def too_small():
        for Y,Y1,Y0 in ((A,D,D0),(R,B,B0)):
            a=addh(*(f.h for f in Y[:3]));b=addh(*(f.h for f in Y[3:]))
            if max(highprod(c,a)+highprod(N-c,b) for c in (w[0].l,w[0].h))<goal:return True
            if sum(f.h for f in Y0)<goal:return True
            if sum(f.h for f in Y1)<lowprod(goal,t.l):return True
        return False
    if too_small():return 3
    if not equal and m.l>=100*N and t.h*32<=N and g[0].l==N and g[0].h==N and g[1].h*32<=N and g[3].h*32<=N and min(S[3].l,S[4].l)>=8*N:
        return 11
    # Interval propagation for the 8 triples and 3 complementary pairs.
    C=I()
    for iteration in range(3):
        for v in range(4):
            C0=W[v]
            for row in (incident[v],[5-i for i in incident[v]]):
                C=I(C.l,min(C.h,qhi(addh(*(K[j].h for j in row)),C0.l)))
                for a in row:
                    b,c=[i for i in row if i!=a]
                    s=K[b].dist(K[c])
                    C=I(max(C.l,qlo(pos(K[a].l-s.h),C0.h)),C.h)
                    K[a]=K[a].cut(s.dist(C*C0))
        for j,(i,k) in enumerate(edges):
            r=W[i].dist(W[k])
            c=K[j].dist(K[5-j])
            C=I(max(C.l,qlo(c.l,r.h)),min(C.h,qhi(c.h,r.l)))
            K[j]=K[j].cut(K[5-j].dist(C*r))
            K[5-j]=K[5-j].cut(K[j].dist(C*r))
        for j in range(6):
            B[j]=B[j].cut(D[j].dist(K[j])).cut(K[j]/S[j])
            D[j]=D[j].cut(B[j].dist(K[j])).cut(((g[j]**3)/K[j]).rad(2))
            R[j]=R[j].cut(B[j]/(t*w[j])).cut(K[j]/(t*w[j]*S[j]))
            A[j]=A[j].cut((one/R[j]).rad(2))
            S[j]=S[j].cut(one.dist(A[j]**3))
        for j in range(6):
            for k in range(6):
                if j!=k and j//3==k//3:S[j]=S[j].cut(S[k]*(F(j,k)**3))
        m=m.cut(W[0]*S[3]/S[1])
        for j in range(6):
            A[j]=A[j].cut((one.dist(S[j])).rad(3))
            R[j]=R[j].cut(one/(A[j]**2))
            D[j]=D[j].cut(t*w[j]*A[j])
            B[j]=B[j].cut(t*w[j]*R[j]).cut(K[j]/S[j])
            D0[j]=D0[j].cut(w[j]*A[j]).cut(D[j]/t)
            B0[j]=B0[j].cut(w[j]*R[j]).cut(B[j]/t)
        if too_small():return 6
        for v in range(4):
            total=sum((D0[j] if j in incident[v] else B0[j]).h for j in range(6))
            if total+highprod(C.h,V[v].h)<goal:return 8
    if not equal:
        if tcheck(R,A,S,m,False):return 7
        if tcheck(R,A,S,m,True):return 10
    split=None
    for v in range(4):
        for k in (1,2,3):
            for subset in combinations([i for i in range(4) if i!=v],k):
                edge_set=[ix[i,v] for i in subset]
                if not potential.issuperset(edge_set):continue
                if (83 if equal else 86)*sum(W[i].l for i in subset)>100*sum(W[i].h for i in range(4) if i not in subset):
                    split=edge_set;break
            if split:break
        if split:break
    if not split:
        for j,k in combinations(sorted(potential),2):
            h=F(j,k)**3
            ratio=frac(77,23) if equal else const(3)
            if h.l>ratio.h or h.h<(one/ratio).l:
                split=[j,k];break
    if split:
        for j in split:
            try:
                if not check_cell(state,anchor,equal,safe|{j}):return 0
            except E.Empty:pass
        return 9
    return 0

def reject(fn):
    try:fn()
    except AssertionError:return
    raise AssertionError('negative test accepted')
def high_bounds(changed=False):
    # Rational margins for the m>=100 corner of the proof. No floating-point roots.
    # t<=B, alpha>=a, beta<=b. We compare the relevant positive powers.
    B=Q(1,32);a=Q(100,101);b=1-a
    vals=[]
    def lt(x,y):
        x,y=Q(x),Q(y)
        assert x<y,(x,y)
        v=y.numerator*x.denominator-x.numerator*y.denominator
        assert v>0 and y-x==Q(v,x.denominator*y.denominator)
        for p in HELD:
            cv=lambda z:z.numerator*pow(z.denominator,-1,p)%p
            assert (cv(y)-cv(x))*x.denominator*y.denominator%p==v%p
        vals.append([v,x.denominator*y.denominator])
    lt(3+6*2,16)
    # Row 1 bounds c, the opposite edge, then rows 2 and 3.
    lo,hi=Q(99,100),Q(101,100)
    lt(lo,1-2*B**3);lt(1+2*B**3,hi)
    lt(lo**3,1/(1+B**3)**2);lt(1/(1-B**3)**2,hi**3)
    lt(B**3*Q(8,7)**2,Q(1,25)**3)
    lt(hi+Q(2,25),Q(11,10))
    lt(2*Q(11,10)*B**3,Q(1,100))
    lt(Q(11,10)*B**3+Q(1,25),Q(1,20))
    lt(Q(3,4),Q(93,100)-2*B);lt(Q(107,100)+2*B,Q(5,4))
    # |d|^3 on three edges, then estimates for m and the three short R's.
    lt((4*B/3)**3,Q(1,100)**2)
    lt(Q(1,2)**2,(4*a/5)**3);lt(Q(4,3)**3,2**2)
    lt((4*b/3)**3,Q(1,100)**2)
    lt(Q(9,10),lo**2/hi);lt(hi**2/lo,Q(11,10))
    lt(Q(1,2),lo/Q(11,10))
    lt(Q(9,10),lo/hi);lt(hi/lo/a**3,Q(6,5))
    lt(Q(1,2)**3,1/(Q(6,5)+B**3)**2)
    lt(1/(Q(9,10)-B**3)**2,2**3)
    lt(Q(5,4)/a,2)
    # The two ratios to L0 and the ratio on 23.
    lt(Q(1,5),Q(1,2)/(2+6*B**3))
    lt(2/(Q(3,4)-6*B**3),3)
    lt(2/(Q(3,8)-6*B**6),6)
    lt(6*B**6,Q(1,15))
    # Centring formula, W1 and its small perturbation.
    margin=Q(49,100)*Q(100,103)/hi-3*B**3*4/(103*lo)
    lt(1 if changed else Q(1,3),margin)
    lt(Q(201,100)/lo+3*B**3*4/(103*lo),3)
    lt(9*B**3,Q(1,12)**2)
    lt(3*B**3*4,1)
    lt((3*B**3)**2*B**3,1)
    # m > .5 t^-3, yet m < 9 t^(-3/4). Also Lambda(m)<20/3.
    lt(9**4*B**9,Q(1,2)**4)
    lt(Q(10,9)**3,Q(3,2))
    return vals
def identities(z,change=0):
    m,h,k,u0,ui,uk,w,aj,ak,di,dj,dk,r,s=z
    # h=L_i, k=L_k, L_0=1. Clear the affine and centre equations simultaneously.
    lhs=uk*((m+3)*w+m+h+k)-(m*u0+ui*h+uk*k)
    rhs=(m+3)*uk*w-m*(u0-uk)-(ui-uk)*h+change
    assert lhs==rhs
    # q_{ab}=u_a u_b, D_{ab}=1-q_{ab}, compare the two ratios in W1.
    assert (1-ui*uk)-(1-u0*ui)==ui*(u0-uk)
    assert (1-u0*uk)-(1-u0*ui)==u0*(ui-uk)
    assert (u0*ui)*(u0*uk)==u0**2*(ui*uk)
    # Identity for eliminating the common A_i in consecutive ratio bounds.
    assert (di*aj)*ak==(di*ak)*aj
    # With L_i=r, L_j=s and coordinate differences dj,dk,
    # R_ij=(r-s)(dj-dk), R_iv=r*dj, R_jv=s*dk.
    assert r*dj+s*dk-(r-s)*(dj-dk)==s*dj+r*dk
    return [lhs,(1-ui*uk)-(1-u0*ui),(1-u0*uk)-(1-u0*ui),u0**2*ui*uk,di*aj*ak,s*dj+r*dk]
def residuals():
    assert HELD==mini.PRIMES
    v=mini.residuals()
    P=mini.Poly
    xx=[P({(j,):1}) for j in range(14)]
    ff=identities(xx);reject(lambda:identities(xx,1))
    for p in HELD:
        P.mod=p
        gg=identities(xx)
        assert all(g==P(f.d) for f,g in zip(ff,gg,strict=True))
        P.mod=0
        for h in [7,31,117]:
            vec=[(h+i)**3+23*i for i in range(14)]
            zz=identities(vec)
            assert [f.at(vec) for f in ff]==zz
            assert [g.at(vec)%p for g in gg]==[a%p for a in zz]
    bounds=high_bounds()
    reject(lambda:high_bounds(True))
    return dict(held=HELD,base_terms=v,terms=[len(f.d) for f in ff],margins=bounds)
def generate(bits):
    setup(bits)
    records=[];stats=Counter();maxdepth=0
    def walk(box,h):
        nonlocal maxdepth
        maxdepth=max(h,maxdepth)
        try:
            state=E.enforce(box,side,second,anchor)
            tag=check_cell(state,anchor,False)
        except E.Empty:tag=1
        if tag:
            stats[tag]+=1
            return tag
        assert h<72
        j=max(range(7),key=lambda k:((box[k].h-box[k].l)*N)//(N//6+box[k].h))
        cut=(box[j].l+box[j].h)//2
        assert box[j].l<cut<box[j].h
        l=box.copy();r=box.copy()
        l[j]=I(box[j].l,cut);r[j]=I(cut,box[j].h)
        return [j,cut,walk(l,h+1),walk(r,h+1)]
    for chart in range(24):
        side=chart//12;second=(chart//6)%2;anchor=chart%6
        records.append(walk([I(0,z) for z in (N,N,3*N,N,N//2)]+[I(3*N//4,5*N//4),I(0,N//2)],0))
    n=sum(stats.values())
    print(bits,'bits, 24 charts',n,'leaves, depth',maxdepth,'counts',sorted(stats.items()),flush=True)
    return dict(bits=bits,trees=records,stats=dict(stats),depth=maxdepth,leaves=n)
def cover(rec):
    # Separate check on the raw unsqueezed boxes.
    n=1<<rec['bits']
    stats=Counter()
    def visit(box,tree):
        if type(tree)==int:
            assert tree in (1,2,3,5,6,7,8,9,10,11)
            stats[tree]+=1
            widths=[r-l for l,r in box]
            v=prod(widths)
            mods=[prod(w%p for w in widths)%p for p in HELD]
            assert all(v%p==y for p,y in zip(HELD,mods))
            return [v,*mods]
        j,c,x,y=tree
        assert 0<=j<7
        l,r=box[j];assert l<c<r
        a=box.copy();a[j]=(l,c)
        b=box.copy();b[j]=(c,r)
        u=visit(a,x);v=visit(b,y)
        return [m+k for m,k in zip(u,v,strict=True)]
    assert len(rec['trees'])==24
    for t in rec['trees']:
        v,*res=visit([(0,n),(0,n),(0,3*n),(0,n),(0,n//2),(3*n//4,5*n//4),(0,n//2)],t)
        assert 8*v==3*n**7
        assert all(r%p==v%p for p,r in zip(HELD,res))
    assert dict(stats)==rec['stats'] and sum(stats.values())==rec['leaves']
    return [n,3*n**7//8]
def run():
    obj=residuals()
    obj['runs']=[]
    for b in (128,160):
        data=generate(b)
        data['grid_volume']=cover(data)
        branch=next(x for x in data['trees'] if type(x)==list)
        old=branch[1];branch[1]=0
        reject(lambda:cover(data));branch[1]=old
        last=data['trees'].pop();reject(lambda:cover(data));data['trees'].append(last)
        assert data['grid_volume']==cover(data)
        obj['runs'].append(data)
    print('integer identities and strict rational margins, two held-out volumes and residues, changed W1, false margin, bad cut and lost chart rejected')
    return obj
if __name__=='__main__':
    ans=run()
    Path(sys.argv[1]).write_text(json.dumps(ans,sort_keys=True,separators=(',',':'))+'\n')

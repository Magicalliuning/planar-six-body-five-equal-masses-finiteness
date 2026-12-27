"""Real, positive-distance, untwisted kite kernels. See REAL_MASSES.md.
Exact Descartes transformations, endpoint signs, and dyadic real-fiber filters.
"""
from verify_kite import simple,kite_H,cases,geometry,read
from pathlib import Path
from flint import fmpz_poly
from math import comb,factorial
import subprocess,sys,json
import concave_check as ar
ar.K=1024
ar.U=U=1<<ar.K
I=ar.I
HELD=ar.HELD
unit=I(U)
def sgn(A):
    return (A.l>0)-(A.h<0)
def div(a,b):
    if b.l>0:return a/b
    if b.h<0:return (-a)/(-b)
    raise ValueError('division through zero')
def ch(ix,x,y,z):
    # y represents the numerator, z>=0 represents the denominator.
    e,u=cases()[ix]
    t=z**3
    E=x**3-1;Y=y**3-t
    G=(1+x*x)*y*y-x*x*z*z
    D=y*y;N=G*E
    M=(G-D*2)*Y+2*E*D*t
    R=M-N*t
    n=(G-D*2)*((G+D)*Y-E*D*t)
    m=G*E*D
    delta=G**2-4*D**2*x**2
    C=(-delta)**3*(G*t+D*(x**3*t-y**3))**2-G**2*x**6*D**6*t**2
    P=x**2*M**2*D-G*N*M*t+N**2*D*t**2
    v=-n**2*R*P
    b=N*m**2*t**3
    w=u*b*P
    b=b*R
    p=b**2*P*D*(1 if e else -1)
    if e:
        B=e*b*(G*M-2*N*D*t)
        H=((v-w)**2+B**2-4*p-2*(v+w)*B)**2-64*v*w*p
    else:
        j=v+w;q=b**2*M**2*delta
        r=(v-w)**2+q-4*p
        H=(r**2+4*j**2*q-64*v*w*p)**2-16*r**2*j**2*q
    return C,H
def physical(x,y):
    if y.h<0:return None
    if y.l<=0:raise ValueError('zero y')
    g=1+x*x*(1-1/y**2)
    mu=div((g-2)*((g+1)*(y**3-1)-(x**3-1)),g*(x**3-1))
    d=div(g+1,x**3+g)
    base=div(d*(g+x**3-y**3),g)
    delta=g*g-4*x*x
    signs=[sgn(r) for r in (mu,d,base,-delta)]
    if -1 in signs:return None
    assert all(signs)
    c=div(g+1,mu+3)
    assert all(sgn(t) for t in [c,1-c,x*x-g*c+c*c,g,g-2,g+1,x**3-1])
    return mu,d,base,g,c
def cnumerator(C,x):
    n=int(C.degrees()[0])
    px=[unit,x]
    for j in range(2,int(C.degrees()[1])+1):px.append(x**j)
    A=[I(0) for i in range(n+1)]
    for (i,j),v in C.terms():A[i]=A[i]+int(v)*px[j]
    return A
def controls(a):
    # i-th power monomial has Bernstein coefficients binom(j,i)/binom(n,i).
    n=len(a)-1
    f=factorial(n)
    return [(sum(c*(comb(j,i)*(f//comb(n,i))) for i,c in enumerate(a[:j+1]))).dump() for j in range(n+1)]
def cut(z):
    l=[];r=[]
    while z:
        l.append(z[0]);r.append(z[-1])
        z=[((a+c)//2,(b+d+1)//2) for (a,b),(c,d) in zip(z,z[1:])]
    return l,r[::-1]
def fibers(ix,x,depth=100):
    C=geometry()[0]
    A=cnumerator(C,x)
    poss=[]
    cnt=[0,0,0,0]
    def visit(s,inv,a,b,c,d):
        cnt[0]+=1
        if all(l>0 for l,h in c) or all(h<0 for l,h in c):
            cnt[1]+=1;return
        if d>=depth or (d>=6 and d%8==6):
            t=I(a,b)
            y,z=(s*unit,t) if inv else (s*t,unit)
            f,h=ch(ix,x,y,z)
            if f.excludes() or h.excludes():
                cnt[2]+=1;return
            if d>=depth:
                Y=y/z
                flag=physical(x,Y)
                if flag and flag[0].h-flag[0].l>U>>50:
                    assert d<140
                else:
                    poss.append([Y.dump(),None if not flag else [w.dump() for w in flag]])
                    cnt[3]+=1
                    return
        assert cnt[0]<200000
        l,r=cut(c);m=(a+b)//2
        visit(s,inv,a,m,l,d+1);visit(s,inv,m,b,r,d+1)
    for s in (1,-1):
        a=[v*(s**j) for j,v in enumerate(A)]
        for inv in (0,1):
            visit(s,inv,0,U,controls(a[::-1] if inv else a),0)
    assert poss,(ix,x.l/U,'no compatible y')
    assert len({t is None for _,t in poss})==1
    lo=min(t[0] for t,_ in poss);hi=max(t[1] for t,_ in poss)
    y=I(lo,hi)
    p=physical(x,y)
    assert bool(p)==bool(poss[0][1])
    a,b=ch(ix,x,y,unit)
    assert not a.excludes() and not b.excludes()
    if p: assert 0<p[0].h-p[0].l<U>>48
    return dict(y=y.dump(),count=cnt,positive=None if not p else [w.dump() for w in p])
def Xof(line):
    inv,d,k,v,r0,r1,s,l,m=line
    assert d+176==m and m<ar.K
    assert 0<=k<(1<<d) and k<<176<=l<(k+1)<<176
    q=I(l<<(ar.K-m),(l+1)<<(ar.K-m))
    return 1/q if inv else q
def analyze(ix,seq):
    out=[]
    for line in seq:
        if line[3]!=1:continue
        x=Xof(line)
        a=fibers(ix,x)
        a.update(x=x.dump())
        out.append(a)
        print(ix,'x',x.l/U,'y',a['y'][0]/U,'mass',None if not a['positive'] else a['positive'][0][0]/U,a['count'],flush=True)
    return out
from itertools import combinations,product
def cast(a):
    if isinstance(a,Z):return a
    if isinstance(a,int):a=I(a*U)
    assert isinstance(a,I)
    return Z(a,I(0))
class Z:
    def __init__(self,x,y):self.x=x;self.y=y
    def __add__(a,b):
        b=cast(b);return Z(a.x+b.x,a.y+b.y)
    __radd__=__add__
    def __neg__(a):return Z(-a.x,-a.y)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return cast(b)+(-a)
    def __mul__(a,b):
        b=cast(b)
        return Z(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x)
    __rmul__=__mul__
    def star(a):return Z(a.x,-a.y)
    def mag2(a):return a.x**2+a.y**2
    def __truediv__(a,b):
        b=cast(b);q=a*b.star();u=b.mag2()
        assert u.l>0
        return Z(q.x/u,q.y/u)
    def __rtruediv__(a,b):
        return cast(b)/a
    def zero(a):return not a.x.excludes() and not a.y.excludes()
    def root(a):
        if a.y.h==a.y.l==0:
            assert sgn(a.x)
            return cast(a.x.sqrt()) if a.x.l>0 else Z(I(0),(-a.x).sqrt())
        assert sgn(a.y)
        z=a.mag2().sqrt()
        return Z(((z+a.x)/2).sqrt(),sgn(a.y)*((z-a.x)/2).sqrt())
    def dump(a):return [a.x.dump(),a.y.dump()]
def solve(A,rhs):
    # Fix w0 and omit row z0. Every pivot must avoid zero.
    M=[row[:4]+row[5:]+[b] for row,b in zip(A[1:],rhs[1:])]
    det=cast(1)
    for j in range(7):
        k=max(range(j,7),key=lambda i:M[i][j].mag2().l)
        if k!=j:
            M[k],M[j]=M[j],M[k];det=-det
        t=M[j][j];det=det*t
        M[j]=[q/t for q in M[j]]
        for i in range(7):
            if i==j:continue
            M[i]=[a-M[i][j]*b for a,b in zip(M[i],M[j])]
    v=[row[-1] for row in M];v.insert(4,cast(0))
    assert all((sum(t*u for t,u in zip(row,v))-b).zero() for row,b in zip(A,rhs))
    return det,v
def residuals(ix,x,y):
    m,d,B,g,c=physical(x,y)
    assert (m-1).excludes()
    W=[cast(-c),Z(g/2-c,(4*x**2-g**2).sqrt()/2),Z(g/2-c,-(4*x**2-g**2).sqrt()/2),cast(1-c)]
    X=[w.star() for w in W]
    ma=[m,unit,unit,unit]
    ed=list(combinations(range(4),2))
    D=[d,d,d*x**3,B,d*y**3,d*y**3]
    assert sum(w*t for w,t in zip(W,ma)).zero()
    for (i,j),u in zip(ed,D):
        R=(W[i]-W[j]).mag2()
        assert not ((u**2)*R**3-(d*x**3)**2).excludes()
        assert (((u+1)**2)*R**3-(d*x**3)**2).excludes()
    M=[[cast(int(i==j)) for j in range(8)] for i in range(8)]
    for i in range(4):
        force=cast(0)
        for j in range(4):
            if i==j:continue
            u=D[ed.index(tuple(sorted((i,j))))]
            L=ma[j]*u/(m+3)
            force=force+(W[i]-W[j])*L
            k=((X[i]-X[j])/(W[i]-W[j]))*3
            for s,t,coef in [(i,i,cast(1)),(i,i+4,k),(i+4,i,k.star()),(i+4,i+4,cast(1))]:
                b=coef*(L/2)
                M[s][t]=M[s][t]+b;M[s][t-i+j]=M[s][t-i+j]-b
        assert (W[i]-force).zero()
    e,u=cases()[ix]
    assert e
    eps=[1,e,e,u]
    z0=[t/w.root()*(1 if a==1 else Z(I(0),unit)) for w,t,a in zip(W,ma,eps)]
    assert all((z*z*w-a*t**2).zero() for z,w,a,t in zip(z0,W,eps,ma))
    passed=[]
    for sig in product((-1,1),repeat=3):
        r=[z*v for z,v in zip(z0,(1,*sig))]
        if not sum(r).zero():continue
        F=[q/t/w for q,t,w in zip(r,ma,W)]
        det,sol=solve(M,F+[cast(0)]*4)
        tau=-sum(f*w*t for f,w,t in zip(F,sol[4:],ma))/2
        assert det.mag2().l*25000000>U and tau.mag2().l*40>U
        assert not (sum(r)+1).zero()
        passed.append(dict(sig=sig,det2=det.mag2().dump(),tau=tau.dump(),mag2=tau.mag2().dump()))
    assert len(passed)==1
    return passed[0]

def verify_tree(F,seq):
    n=F.degree()
    assert F(0)!=0 and F(1)!=0
    A=list(map(int,F))
    assert A[-1] and len(A)==n+1
    it=iter(seq)
    def walk(u,d,k):
        line=next(it)
        assert line[:3]==[u,d,k]
        coeff=A[::-1] if u else A
        for t,p,b in zip([2,3],HELD,line[4:6]):
            denom=(1<<d)*(1+t)%p
            v=(k+(k+1)*t)*pow(denom,-1,p)%p
            val=0
            for j in reversed(coeff):val=(val*v+j)%p
            assert val*pow(denom,n,p)%p==b
        if line[3]>=2:
            assert len(line)==6
            walk(u,d+1,2*k)
            walk(u,d+1,2*k+1)
        elif line[3]==1:
            assert len(line)==9 and abs(line[6])==1
            assert Xof(line).l>0
        else:
            assert not line[3] and len(line)==6
    walk(0,0,0);walk(1,0,0)
    assert next(it,None) is None
def source_check(ix):
    # C and H compared as polynomials; then check the homogeneous formulas
    # against direct evaluations, including on both reciprocal charts.
    from kite import x,y
    C,H=geometry()[0],kite_H(*cases()[ix])
    f,h=ch(ix,x,y,1)
    assert f==C and h==H and f+1!=C and h+1!=H
    assert C.degrees()[0]==22 and H.degrees()[0]==(124 if ix<4 else 248)
    for a,b,z in [(2,3,5),(-3,7,2),(11,-2,3),(1,-5,4)]:
        v,w=ch(ix,a,b,z)
        for poly,tgt in ((C,v),(H,w)):
            n=poly.degrees()[0]
            exact=sum(int(t)*b**i*a**j*z**(n-i) for (i,j),t in poly.terms())
            assert exact==tgt
            for p in HELD:
                s=b*pow(z,-1,p)%p
                v1=sum((int(t)%p)*pow(s,i,p)*pow(a,j,p) for (i,j),t in poly.terms())
                assert v1*pow(z,n,p)%p==tgt%p
                assert v1*pow(z,n,p)%p!=(tgt+1)%p
def certify(ix):
    F=simple(ix)
    # Resultants, leading units and linear gcd certified in the kite replay.
    for p in [1000000009,1000000033]:
        z=json.loads(Path(f'data/ku{ix}_{p}.json').read_text())
        assert z[:3]==[ix,p,F.degree()] and z[3] and z[4]
    code=str(len(F))+'  '+' '.join(map(str,F))+'\n'
    txt=subprocess.run(['./narrow'],text=True,input=code,stdout=subprocess.PIPE,check=True).stdout
    rows=[list(map(int,s.split())) for s in txt.splitlines()]
    verify_tree(F,rows)
    assert sum(s[3]==1 for s in rows)==[8,18,14,16,0,0][ix]
    for perturb in (0,1):
        bad=[r.copy() for r in rows]
        if perturb:bad[0][4]+=1
        else:bad.pop()
        try:verify_tree(F,bad)
        except (AssertionError,StopIteration):pass
        else:raise ValueError('bad tree accepted')
    print('verified sign tree',ix,'degree',F.degree(),'nodes',len(rows),flush=True)
    source_check(ix)
    out=analyze(ix,rows)
    yes=[]
    for j,r in enumerate(out):
        if r['positive'] is None:continue
        x,y=I(*r['x']),I(*r['y'])
        r['order2']=residuals(ix,x,y)
        rec=r['order2']
        print('physical',ix,j,'mass',r['positive'][0][0]/U,'sig',rec['sig'],
              'det2',rec['det2'][0]/U,'tau2sq',rec['mag2'][0]/U,flush=True)
        yes.append(j)
    return dict(case=cases()[ix],degree=F.degree(),tree=rows,roots=out,physical=yes)
def main():
    parts=[certify(ix) for ix in range(6)]
    good=[(r['positive'][0],i,j) for i,b in enumerate(parts) for j,r in enumerate(b['roots']) if r['positive'] is not None]
    good.sort()
    assert [len(t['physical']) for t in parts]==[0,4,2,3,0,0] and len(good)==9
    for (a,b),i,j in good:
        assert (b-a)<<48<U and (b<U or a>U)
    assert all(b<c for ((a,b),i,j),((c,d),k,l) in zip(good,good[1:]))
    print('ordinary positive x',sum(len(t['roots']) for t in parts),'real positive masses',len(good),flush=True)
    print('held-out homogeneous tests, deleted node, altered residue, changed distance and torque rejected',HELD,flush=True)
    return dict(den=U,held=HELD,parts=parts,sorted_positive=good)
if __name__=='__main__':
    assert __debug__
    ans=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(ans,separators=(',',':'),sort_keys=True)+'\n')

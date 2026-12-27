"""All first-order compatible collinear cores with positive real distances.
See REAL_MASSES.md. Reuses the exact Descartes and linear-response routines.
"""
import boundary_coll as col
from kite_real import (U,I,Z,Xof,verify_tree,cnumerator,controls,cut,div,sgn,cast,unit,solve,HELD)
from pathlib import Path
from itertools import product,combinations
from flint import fmpz_poly
import sys,subprocess,json
CASES=((0,2),(0,3),(5,4),(5,6),(5,7))
def evaluate(row,z):
    v=I(0)
    for a in reversed(row):v=a+v*z
    return v
def norm(v):
    return (2*sum(c**2 for c in v)-sum(v)**2)**2-64*v[0]*v[1]*v[2]*v[3]
def homog(P,x,y):
    n=P.degree()
    return sum(int(a)*pow(x,i)*pow(y,n-i) for i,a in enumerate(P))
def signsym(ix,k,F,X,V):
    # Exact equal-mass reflection. Work over Q[u] using v=1-u or v=1+u.
    u=fmpz_poly([0,1]);v=1+u if ix==5 else 1-u
    def sub(t):return sum(int(a)*v**i*u**j for (i,j),a in t.terms())
    A,B,A2,B2,D,c,n,d,Xv,W=col.system(ix)
    f=F
    for z in (A+B,A2+B2,n-d,c):
        f=f.gcd(sub(z))
    e=col.epsof(k)
    z=[sub(t)*a for t,a in zip(W,e)]
    h=(2*sum(a**2 for a in z)-sum(z)**2)**2-64*z[0]*z[1]*z[2]*z[3]
    f=f.gcd(h)
    assert f.degree()>0 and not F%f
    # Evaluate at dyadics enclosing the selected real root.
    assert homog(f,X.l,U)*homog(f,X.h,U)<0
    assert not (V-(unit+X if ix==5 else unit-X)).excludes()
    for z in (n-d,c,A+B,A2+B2):assert not sub(z)%f
    assert not h%f and (h+1)%f
    for p in HELD:
        for a in (3,7):
            for z in [sub(A+B),sub(A2+B2),sub(n-d),sub(c),h]:
                assert (int(z(a))-int(f(a))*int((z//f)(a)))%p==0
                assert (int(z(a))+1-int(f(a))*int((z//f)(a)))%p!=0
    return list(map(int,f))
def order(ix,k,x,v,m):
    if ix==0:
        assert sgn(v)
        if v.l>0:return False
    else:
        assert sgn(v-x)
        if v.h<x.l:return False
    assert sgn(m)
    if m.h<0:return False
    center=(1+x+v)/(m+3)
    W=[-center,1-center,x-center,v-center]
    assert all(sgn(a) for a in W)
    assert center.l>0
    return [-sgn(w) for w in W]==col.epsof(k)
def real_check(ix,k,F,x,v,m):
    eq1=(m-1)
    eqsym=None
    if not sgn(eq1):eqsym=signsym(ix,k,F,x,v);m=unit
    Ma=[m,unit,unit,unit]
    Y=[I(0),unit,x,v]
    W=[t-(1+x+v)/(m+3) for t in Y]
    E=list(combinations(range(4),2))
    s=col.orbits()[ix]
    assert all(sgn(Y[j]-Y[i])==q for q,(i,j) in zip(s,E))
    cubes=[unit/((Y[j]-Y[i])*q)**3 for q,(i,j) in zip(s,E)]
    assert all(t.l>0 for t in cubes)
    assert not sum(t*r for t,r in zip(W,Ma)).excludes()
    def force(i):
        return sum(Ma[j]*cubes[E.index(tuple(sorted((i,j))))]*(W[i]-W[j]) for j in range(4) if j!=i)
    lam=div(force(0),W[0])
    assert lam.l>0
    for i,w in enumerate(W):
        assert not (force(i)-lam*w).excludes()
        assert (force(i)-(lam+1)*w).excludes()
    # Normalize by lambda. The two coordinates coincide.
    M=[[cast(int(i==j)) for j in range(8)] for i in range(8)]
    for i in range(4):
        for j in range(4):
            if i==j:continue
            a=(Ma[j]*cubes[E.index(tuple(sorted((i,j))))]/lam)/2
            for s1,s2,w in [(0,0,1),(0,4,3),(4,0,3),(4,4,1)]:
                M[i+s1][i+s2]=M[i+s1][i+s2]+cast(w*a)
                M[i+s1][j+s2]=M[i+s1][j+s2]-cast(w*a)
    # Rephase all four roots. Every full complex sign assignment occurs.
    H=[a/(w*sgn(w)).sqrt() for a,w in zip(Ma,W)]
    assert not norm([t**2 for t in H]).excludes()
    ii=Z(I(0),unit)
    roots=[cast(1),ii,cast(-1),-ii]
    hits=[]
    for t in product(range(4),repeat=3):
        v0=[roots[b]*a for b,a in zip((0,*t),H)]
        if not sum(v0).zero():continue
        assert not (sum(v0)+1).zero()
        f=[r/(a*w) if w.l>0 else -r/(-a*w) for a,w,r in zip(Ma,W,v0)]
        det,y=solve(M,f+[cast(0)]*4)
        q=-sum(a*b*c for a,b,c in zip(f,y[4:],Ma))/2
        assert q.mag2().l*5>7*U and det.mag2().l>90*U
        hits.append(dict(phase=t,det2=det.mag2().dump(),tau2sq=q.mag2().dump()))
    assert hits and any(all(j%2==0 for j in r['phase']) for r in hits)
    assert len(hits)==(4 if eqsym else 1)
    return dict(m=m.dump(),lambda0=lam.dump(),equal=eqsym,hits=hits)
def isolate(ix,k,F,x):
    A,B,A2,B2,D,C,n,d,X,V=col.system(ix)
    eps=col.epsof(k)
    coeff=cnumerator(C,x)
    nv=cnumerator(n,x);dv=cnumerator(d,x)
    vec=[cnumerator(v,x) for v in V]
    assert len(coeff)==10 and all(len(t)==33 for t in vec)
    count=[0,0,0,0]
    points=[]
    def visit(s,inv,a,b,t,d):
        count[0]+=1
        assert count[0]<100000
        if all(y>0 for y,z in t) or all(z<0 for y,z in t):count[1]+=1;return
        if d in (22,60,100,124):
            z=I(a,b)*s
            p=[evaluate(f[::-1] if inv else f,z)*e for e,f in zip(eps,vec)]
            if norm(p).excludes():count[2]+=1;return
            if d==124:
                y=div(unit,z) if inv else z
                points.append(y)
                count[3]+=1;return
        left,right=cut(t);m=(a+b)//2
        visit(s,inv,a,m,left,d+1);visit(s,inv,m,b,right,d+1)
    for s in (1,-1):
        c=[t*(s**i) for i,t in enumerate(coeff)]
        for inv in (0,1):
            visit(s,inv,0,U,controls(c[::-1] if inv else c),0)
    assert points,(ix,k,x.l/U,'no real fiber')
    v=I(min(a.l for a in points),max(a.h for a in points))
    assert v.h-v.l<U>>65,(ix,k,x.l/U,len(points),[(t.l/U,t.h/U) for t in points][:6])
    assert not evaluate(coeff,v).excludes()
    mu=div(evaluate(nv,v),evaluate(dv,v))
    assert not norm([e*evaluate(f,v) for e,f in zip(eps,vec)]).excludes()
    assert not (evaluate(cnumerator(A,x),v)*mu+evaluate(cnumerator(B,x),v)).excludes()
    assert not (evaluate(cnumerator(A2,x),v)*mu+evaluate(cnumerator(B2,x),v)).excludes()
    assert mu.h-mu.l<U>>60
    real=real_check(ix,k,F,x,v,mu) if order(ix,k,x,v,mu) else None
    return dict(u=x.dump(),v=v.dump(),m=mu.dump(),counts=count,real=real)
def certify(ix,k):
    s=col.orbits()[ix]
    assert s==(1,1,-1,1,-1,-1) if ix==0 else s==(1,)*6
    F,bad=col.decomp(ix,k,col.read(ix)[k])
    for name in ('coll_checks','coll_checks7'):
        line=json.loads(Path('data/'+name+'.json').read_text())[8*ix+k]
        assert line[:2]==[ix,k] and line[3:5]==[F.degree(),bad.degree()]
    code=str(len(F))+'  '+' '.join(map(str,F))+'\n'
    txt=subprocess.run(['./narrow'],text=True,input=code,stdout=subprocess.PIPE,check=True).stdout
    tree=[list(map(int,s.split())) for s in txt.splitlines()]
    verify_tree(F,tree)
    broken=[r[:] for r in tree];broken[-1][5]+=1
    try:verify_tree(F,broken)
    except AssertionError:pass
    else:raise ValueError('bad homogeneous residue passed')
    print('projection',ix,k,F.degree(),'u>1',sum(r[0] and r[3]==1 for r in tree),flush=True)
    out=[]
    for j,r in enumerate(tree):
        if r[3]!=1 or r[0]==0:continue
        x=Xof(r);assert x.l>U
        row=isolate(ix,k,F,x)
        print('fiber',ix,k,len(out),x.l/U,row['v'][0]/U,'mass',row['m'][0]/U,
              'physical',len(row['real']['hits']) if row['real'] else 0,flush=True)
        out.append(row)
    return dict(orbit=ix,eps=k,tree=tree,roots=out,degree=F.degree())
def main():
    cases=[certify(ix,k) for ix,k in CASES]
    active=[(row['real']['m'],t['orbit'],t['eps'],j) for t in cases for j,row in enumerate(t['roots']) if row['real']]
    active.sort()
    assert len(active)==10 and sum(a==b==U for (a,b),*rest in active)==2
    assert all(b<c or b==c==U==a==d for ((a,b),*_),((c,d),*__) in zip(active,active[1:]))
    print('all hits',[(ix,k,j,a/U) for (a,b),ix,k,j in active])
    print('held-out transforms, changed last node, force and first torque rejected',HELD)
    return dict(den=U,held=HELD,cases=cases,active=active)
if __name__=='__main__':
    assert __debug__
    out=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')

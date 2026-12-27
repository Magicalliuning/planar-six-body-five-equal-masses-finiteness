from make_kite import *
from check_coll import obs
from algebra import *
from common88 import *
import json,sys
def read(ix):
    obj=json.loads(Path(f'data/kite{ix}.json').read_text())
    assert obj['case']==list(cases()[ix])
    return fmpz_poly(obj['resultant'])
def squarefree(f):
    return f//f.gcd(f.derivative())
@lru_cache(None)
def small():
    X=fmpz_poly([0,1])
    L=[X,X+1,X-1,X**2+X+1,2*X**2-1,16*X**4-4*X**2+1]
    C,*_,bad=geometry()
    for z,k in bad.factor()[1]:
        if z.degrees()[0]==0:continue
        F=C.resultant(z,0)
        f=fmpz_poly([int(F[0,i]) for i in range(F.degrees()[1]+1)])
        for g,e in f.factor()[1]:
            if g not in L:L.append(g)
    return L
def simple(ix):
    R=read(ix)
    Z=squarefree(R)
    X=fmpz_poly([0,1])
    rem0=Z
    for g in small():
        rem0=rem0//rem0.gcd(g)
    return rem0
def cleanfibers(P,p,H):
    C,*rest=geometry()
    K=quotient(P,p)
    F=monic(specialize(C,K,p))
    assert len(F)==23
    h=rem(specialize(H,K,p),F)
    print('C,H',len(F),len(h),flush=True)
    g=gcd(F,h)
    assert len(g)==2,('fiber degree',len(g)-1)
    x=K([0,1]);y=-g[0]
    assert eval1(F,y)==0 and eval1(h,y)==0
    return x,y
def phys(x,y,ix,shift=1):
    e,u=cases()[ix]
    for t in (x,y,x**3-1):unit(t)
    g=1+x*x*(1-1/y**2)
    E=x**3-1;Y=y**3-1
    mu=(g-2)*((g+1)*Y-E)/(g*E)
    h=1/(g-2);k=-g*h
    T=E*(g-2)/(x**3+g);d=(g+1)/(x**3+g)
    for t in (mu,mu+3,d,T,g+1,g):unit(t)
    c=(g+1)/(mu+3)
    Delta=g*g-4*x*x
    unit(Delta)
    one=x*0+1
    l=quad_factory(Delta,one)
    a=(l+g)/2;b=g-a
    assert a*b==x**2
    m=[mu,1,1,1]
    W=center([l*0,a,b,l*0+1],m)
    Z=[W[0],W[2],W[1],W[3]]
    for t in W:unit(t)
    assert W[0]==-c
    D=[d,d,d*x**3,1-mu*T*h**2,d*y**3,d*y**3]
    v=[one,h,h,k]
    assert sum(v)==0
    for (i,j),dd in zip(EDGES,D):
        r=(W[i]-W[j])*(Z[i]-Z[j])
        assert dd**2*r**3==d**2*x**6
        assert 1-dd==T*v[i]*v[j]*(mu if i else 1)
    eps=[1,e or 1,e or -1,u]
    root=rootnorm([a*t**2/b for a,t,b in zip(eps,m,W)])
    assert root.norm()==0
    if e:assert root==0
    det,tau=obs(m,W,D,mu+3,eps,Z,shift=shift,projected=True)
    return int(det.norm().a[0]),int(tau.norm().a[0])
def check_ordinary(ix,p):
    H=kite_H(*cases()[ix])
    C=geometry()[0];R=read(ix)
    test_integer(C,H,R)
    assert spec(C,-2).resultant(spec(H,-2))*spec(C,-2).leading_coefficient()**(H.degrees()[0]-spec(H,-2).degree())!=(R+1)(-2)
    P=simple(ix)
    print('ix',ix,'p',p,'degree',P.degree(),'integer samples and +1 tamper OK',flush=True)
    x,y=cleanfibers(P,p,H)
    print('linear',flush=True)
    vals=phys(x,y,ix)
    print('pass ordinary',ix,p,P.degree(),vals,flush=True)
    return [ix,p,P.degree(),*vals]
if __name__=='__main__':
    p=int(sys.argv[1])
    for a in sys.argv[2:]:
        ix=int(a)
        row=check_ordinary(ix,p)
        Path(f'data/ku{ix}_{p}.json').write_text(json.dumps(row)+'\n')

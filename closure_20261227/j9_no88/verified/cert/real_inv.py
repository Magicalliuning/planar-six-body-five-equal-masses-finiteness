"""Isolate all real s by Descartes and decide stress signs over exact intervals."""
from verify_inv import read,HELD
from fractions import Fraction
from pathlib import Path
import math,json,sys
def hom(f,a,b,p=None):
    # b^n f(a/b), integral even at b=0.
    v=f[-1];w=b
    for c in reversed(f[:-1]):
        v=v*a+c*w;w*=b
        if p:v%=p;w%=p
    return v
def variations(f):
    a=[x>0 for x in f if x!=0]
    return sum(x!=y for x,y in zip(a,a[1:]))
def shift(f):
    # Horner composition f(x+1) in integer arithmetic
    g=[]
    for c in reversed(f):
        g=[c+(g[0] if g else 0)]+[a+b for a,b in zip(g,g[1:])]+g[-1:]
    return g
def cover(f):
    n=len(f)-1
    stack=[(k,0,1,1,0,[x*k**i for i,x in enumerate(f)]) for k in (-1,1)]
    out=[];nodes=[]
    while stack:
        k,a,b,c,d,g=stack.pop()
        assert b*c-a*d==1 and g[0] and g[-1]
        assert g[0]==hom(f,k*a,b) and g[-1]==hom(f,k*c,d)
        for j in (2,5):
            lhs=hom(g,j,1);rhs=hom(f,k*(a+c*j),b+d*j)
            assert lhs==rhs
            for p in HELD:
                assert lhs%p==hom(g,j,1,p)==hom(f,k*(a+c*j),b+d*j,p)
        v=variations(g)
        nodes.append([k,a,b,c,d,v])
        if v==0:continue
        if v==1 and d:
            assert g[0]*g[-1]<0
            lo,hi=sorted((k*a*d,k*c*b))
            out.append((lo,hi,b*d));continue
        assert len(nodes)<1000
        L=shift(g[::-1])[::-1];R=shift(g)
        assert L[-1]==R[0]==sum(g)!=0
        stack.extend(((k,a,b,a+c,b+d,L),(k,a+c,b+d,c,d,R)))
    assert len(out)==3
    return sorted(out,key=lambda a:Fraction(a[0],a[2])),nodes
def refine(f,lo,hi,den):
    z=hom(f,lo,den)
    assert z*hom(f,hi,den)<0
    while (hi-lo)<<200>=den:
        m=lo+hi
        den*=2;lo*=2;hi*=2
        w=hom(f,m,den)
        assert w
        if z*w<0:hi=m
        else:lo=m
    for p in HELD:
        assert hom(f,lo,den)%p==hom(f,lo,den,p)
        assert hom(f,hi,den)%p==hom(f,hi,den,p)
    assert hom(f,lo,den)*hom(f,hi,den)<0
    return lo,hi,den
class I:
    def __init__(s,l,h=None):
        s.l=Fraction(l);s.h=Fraction(h) if h is not None else s.l
        assert s.l<=s.h
    def __add__(s,v):
        if not isinstance(v,I):v=I(v)
        return I(s.l+v.l,s.h+v.h)
    __radd__=__add__
    def __neg__(s):return I(-s.h,-s.l)
    def __sub__(s,v):return s+(-v)
    def __rsub__(s,v):return (-s)+v
    def __mul__(s,v):
        if not isinstance(v,I):v=I(v)
        p=[a*b for a in (s.l,s.h) for b in (v.l,v.h)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __pow__(s,k):
        r=I(1)
        for i in range(k):r=r*s
        return r
    def __truediv__(s,v):
        if not isinstance(v,I):v=I(v)
        assert v.l*v.h>0
        return s*I(1/v.h,1/v.l)
    def narrow(s,digits=11):
        A=10**digits
        lo=math.floor(s.l*A);hi=math.ceil(s.h*A)
        assert hi-lo<=2
        return [lo,hi,A]
def evpoly(f,x):
    a=I(0)
    for z in reversed(f):a=a*x+z
    # Re-enclose by one common rational grid before more high powers.
    scale=1<<250
    return I(Fraction(math.floor(a.l*scale),scale),Fraction(math.ceil(a.h*scale),scale))
def evaluate(o,t):
    lo,hi,d=t
    s=I(Fraction(lo,d),Fraction(hi,d))
    f,v=o['F']
    der=evpoly([i*f[i] for i in range(1,len(f))],s)
    h,r=[evpoly(o[k][0],s)*v/(der*o[k][1]) for k in 'HR']
    a=-s;b=-4*r;c=4*s*r-h
    disc=a*a*b*b-4*b**3-4*a**3*c-27*c**2+18*a*b*c
    assert disc.h<0 or (s.h<0 and h.h<0)
    reason='negative cubic discriminant' if disc.h<0 else 's<0 and h<0'
    print('s',float(s.l),'h',float(h.l),'r',float(r.l),'disc',float(disc.l),reason)
    return dict(box=t,enclosures=[u.narrow() for u in (s,h,r,disc)],why=reason)
def run():
    obj=read()
    f=obj['F'][0]
    roots,nodes=cover(f)
    print('Descartes cover',len(nodes),'nodes,',len(roots),'real roots')
    boxes=[refine(f,*t) for t in roots]
    for x,y in zip(boxes,boxes[1:]):assert x[1]*y[2]<y[0]*x[2]
    data=[evaluate(obj,t) for t in boxes]
    # Negative tests: change one coefficient of a transformed polynomial,
    # then give a false enclosure outside the bracketing signs.
    g=shift(f);g[0]+=1
    assert hom(g,2,1)!=hom(f,3,1)
    for p in HELD:assert hom(g,2,1,p)!=hom(f,3,1,p)
    try:refine(f,0,1,1<<60)
    except AssertionError:pass
    else:raise AssertionError('false interval accepted')
    print('held out',HELD,'substitution and endpoint residues PASS; +1 and false interval rejected')
    return dict(nodes=nodes,roots=data)
if __name__=='__main__':
    assert __debug__
    t=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(t,indent=1)+'\n')

"""Exact characteristic-zero verification of the 69-point S4 quotient.
No dependence on the algorithm used to obtain the three coefficient lists.
"""
from algebra import quotient,unit
from flint import fmpz_poly,fmpz,nmod_poly,fmpz_mod_ctx
from pathlib import Path
from time import perf_counter
from itertools import combinations
import math,json,sys
P0=1000000009
P1=1000000033
HELD=(1000000007,1000000087)
def read():
    a,b=(Path(f'data/inv{p}.json').read_bytes() for p in [P0,P1])
    assert a==b
    o=json.loads(a)
    assert all(len(o[x][0])==69+(x=='F') and o[x][1]>0 for x in ['F','R','H'])
    assert o['F'][0][-1]==o['F'][1]
    return o
def irred(F):
    n=F.degree()
    assert n==69 and F.content()==1
    possible=set(range(1,n//2+1))
    out={}
    for p in (P0,P1,*HELD):
        assert fmpz(p).is_prime()
        Q=nmod_poly([int(c)%p for c in F],p)
        assert Q.degree()==n
        c,fac=Q.factor()
        g=nmod_poly([int(c)],p)
        S={0}
        deg=[]
        for f,k in fac:
            assert k==1
            g*=f
            d=f.degree()
            # Frobenius irreducibility criterion.
            x=nmod_poly([0,1],p)%f
            y=x
            for i in range(1,d+1):
                y=y.pow_mod(p,f)
                if d%i==0 and i<d:assert (y-x).gcd(f).degree()==0
            assert y==x
            deg.append(d)
            S.update({s+d for s in S})
        assert g==Q
        possible.intersection_update(S)
        print('degrees',p,sorted(deg),'possible proper factors <=34',sorted(possible))
        out[p]=sorted(deg)
    assert not possible
    return out
def cross(a,b):
    return [a[(i+1)%3]*b[(i-1)%3]-a[(i-1)%3]*b[(i+1)%3] for i in range(3)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def linear(columns,v):
    a,b,c=columns
    d=dot(a,cross(b,c))
    iv=1/d
    assert d*iv==1
    x=[dot(v,cross(A,B))*iv for A,B in [(b,c),(c,a),(a,b)]]
    assert all(sum(y*z[i] for y,z in zip(x,columns))==v[i] for i in range(3))
    return x
def cubic(s,h,r):
    # z^3 = s z^2 + 4r z + h-4rs
    a=h-4*r*s;b=4*r;c=s
    zero=s*0
    class Z:
        __slots__=('v',)
        def __init__(t,u,v=zero,w=zero):t.v=(zero+u,v,w)
        def __add__(t,y):
            if isinstance(y,Z):return Z(*(i+j for i,j in zip(t.v,y.v)))
            return Z(t.v[0]+y,*t.v[1:])
        __radd__=__add__
        def __neg__(t):return Z(*(-x for x in t.v))
        def __sub__(t,y):return t+(-y)
        def __rsub__(t,y):return (-t)+y
        def __mul__(t,y):
            if not isinstance(y,Z):return Z(*(v*y for v in t.v))
            u,v,w=t.v;l,m,n=y.v
            A=u*l;B=v*m;C=w*n
            d=(u+v)*(l+m)-A-B
            e=(u+w)*(l+n)-A-C+B
            f=(v+w)*(m+n)-B-C+c*C
            return Z(A+f*a,d+f*b+C*a,e+f*c+C*b)
        __rmul__=__mul__
        def __pow__(t,n):
            if n==0:return Z(1)
            if n==1:return t
            if n==2:return t*t
            if n==3:return t*t*t
            h=t**(n//2)
            return h*h if n%2==0 else h*h*t
        def __eq__(t,y):
            return t.v==(y.v if isinstance(y,Z) else (y,zero,zero))
        def inv(t):
            V=[t,(t*z),(t*z*z)]
            x=Z(*linear([u.v for u in V],Z(1).v))
            assert x*t==1
            return x
    z=Z(zero,zero+1,zero)
    assert (z-s)*(z*z-4*r)-h==0
    return z
def vals(o,p):
    F=fmpz_poly(o['F'][0])
    K=quotient(F,p)
    s=K([0,1])
    D=K([int(c) for c in F.derivative()])/o['F'][1]
    iv=1/D
    assert iv*D==1
    h,r=(K(o[n][0])*iv/o[n][1] for n in 'HR')
    return s,h,r
def residual(o,p=0,tamper=False):
    tic=perf_counter()
    s,h,r=vals(o,p)
    print('checking',p,'coordinates',round(perf_counter()-tic,2))
    # Nonzero quartic discriminant, nonzero h and r.
    a=-s;b=-4*r;c=4*r*s-h
    disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    for t in [disc,h,r]:
        if p:unit(t)
        else:assert t!=0 # F irreducible
    z=cubic(s,h,r)
    delta=z**2-4*r
    L=1-z+r
    if p:L.inv()
    else:
        # L vanishes at a root only if G(1+r)=0
        assert (1+r-s)*((1+r)**2-4*r)-h!=0
    D=L**2
    A=-(delta**2)*(z**2-r-2*z*r+r**2)
    V=(delta**3)*(r**3)
    A2=A**2;D2=D**2
    J=[D2*D,-3*D2*A,3*D*A2+27*V*D2]
    y3,y2,Y=linear([j.v for j in J],(A2*A).v)
    assert y2==Y*Y and y3==Y*y2 and (D*Y-A)**3+27*V*D2*Y==0
    if p:unit(Y)
    else:assert Y!=0
    print('  resolvent and Y identities',round(perf_counter()-tic,2))
    add=z**3-3*z*r-2*(z*z-2*r)*r+z*(r*r)
    B=3*add*delta*(2*D*Y+A).inv()
    if tamper:B=B+1
    tr=dot(B.v,[3,s,s*s+8*r])
    assert tr==0,'trace of complementary sums'
    # In the algebra u^2=delta, check
    # Y (1+u B)^3 (2-z+u)^2 = 4 u^3 (z-u)^3.
    B2=B**2
    x0=1+3*delta*B2;x1=3*B+delta*B*B2
    l0=(2-z)**2+delta;l1=2*(2-z)
    r0=z**3+3*z*delta;r1=-(3*z*z+delta)
    assert (x0*l0+x1*l1*delta)*Y==4*delta**2*r1
    assert (x0*l1+x1*l0)*Y==4*delta*r0
    print('  three complementary pairs, six distance equations and trace PASS',p,round(perf_counter()-tic,2))
    return Y,B.v
def evalpoly(coeff,s):
    a=s*0
    for c in reversed(coeff):a=a*s+int(c)
    return a
def link(o,Y,B,n):
    K=fmpz_mod_ctx(79**n)
    if n==1:x=[5,24,64,36,67,11,10,20]
    else:x=json.loads(Path('data/lift79.json').read_text())['lift']
    a,b,t,*dist=map(K,x)
    v=[K(1),a,b,-1-a-b]
    ij=list(combinations(range(4),2))
    e3=sum(math.prod(v[i] for i in c) for c in combinations(range(4),3))
    q=[t*v[i]*v[j] for i,j in ij]
    s=sum(q);h=t**3*e3**2;r=t**2*math.prod(v)
    F=fmpz_poly(o['F'][0])
    assert int(s)%79==47 and evalpoly(o['F'][0],s)==0
    df=evalpoly(F.derivative(),s)
    assert int(df)%79==14
    for key,z in [('H',h),('R',r)]:
        V,d=o[key]
        assert int(d)%79 and int(o['F'][1])%79
        assert evalpoly(V,s)*o['F'][1]==df*z*d
    # Evaluate the rational functions for the normalized K-sums.
    def cv(t):
        u=s*0
        for z in reversed(list(t.a)):
            assert int(z.q)%79
            u=u*s+K(int(z.p))/int(z.q)
        return u
    val=cv(Y);B0=[cv(y) for y in B]
    edges=[K(1),*dist]
    terms=[a*b for a,b in zip(edges,q)]
    scale=(terms[0]-terms[5])*(q[5]-q[0])
    assert int(scale)%79 and scale**3==val*(1-q[0])**2
    assert sum(terms)==0
    for j in range(3):
        k=5-j
        assert int(q[k]-q[j])%79
        assert (terms[j]-terms[k])*(q[k]-q[j])==scale
        z=q[j]+q[k]
        assert (B0[0]+z*(B0[1]+z*B0[2]))*scale==terms[j]+terms[k]
    print('79^'+str(n),'s=47 mod 79, F derivative=14 mod 79, invariants, 6 pair ratios PASS')
def run():
    o=read()
    out=irred(fmpz_poly(o['F'][0]))
    for p in HELD:
        residual(o,p)
        try:residual(o,p,True)
        except AssertionError as ex:assert str(ex)=='trace of complementary sums'
        else:raise AssertionError('tamper not detected')
        print('held-out',p,'B+1 rejected')
    Y,B=residual(o)
    link(o,Y,B,1);link(o,Y,B,256)
    print('exact characteristic-zero S4 quotient and link PASS')
    return out
if __name__=='__main__':
    assert __debug__
    obj=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(obj)+'\n')

"""Small integer-only proof of the S4 representation and its 79-adic label.
The quotient operations are monic reductions and exact integer divisibilities.
"""
from verify_inv import irred,read,HELD,P0,P1,evalpoly
from flint import fmpz_poly,fmpz_mod_ctx
from algebra import times,scale,plus,rem
from pathlib import Path
from itertools import combinations
import math,json,sys
def inp():
    o=read()
    e=json.loads(Path('data/inv_aux.json').read_text())
    F=fmpz_poly(o['F'][0]);fd=F.derivative()
    assert all(len(e[k][0])==69 and e[k][1]>0 for k in ('Y','B0','B1','B2'))
    L=math.lcm(*(a[1] for a in [o['H'],o['R'],*e.values()]))
    d=L*fd
    h,r=[fmpz_poly(o[k][0])*(L//o[k][1])*o['F'][1] for k in ('H','R')]
    y,*b=[fmpz_poly(e[k][0])*(L//e[k][1]) for k in ('Y','B0','B1','B2')]
    return F,d,h,r,y,b
def small(F,d,h,r,y,b):
    # Homogeneous cubic of Z=d z. Quadratic variable W=d (q'-q).
    x=fmpz_poly([0,1]);one=x**0;zero=0*x
    C=[d**2*(4*x*r-h),-4*d*r,-x*d,one]
    Delta=[-4*d*r,zero,one]
    B=[b[0]*d**2,b[1]*d,b[2]]
    Z=[zero,one]
    two=[2*d,-one]
    def mul(*args):
        a=[one]
        for g in args:a=rem(times(a,g),C)
        return a
    D4=d**4;T=4*d**9
    x0=plus([d**12],scale(mul(Delta,B,B),3*D4))
    x1=plus(scale(B,3*d**8),mul(Delta,B,B,B))
    v0=plus(mul(two,two),Delta)
    v1=scale(two,2)
    w0=plus(mul(Z,Z,Z),scale(mul(Z,Delta),3))
    w1=plus(scale(mul(Z,Z),3),Delta)
    # Even and odd parts of y(d^4+W B)^3 (2d-Z+W)^2 - 4 d^9 W^3 (Z-W)^3.
    g0=plus(scale(plus(mul(x0,v0),mul(x1,v1,Delta)),y),scale(mul(Delta,Delta,w1),T))
    g1=plus(scale(plus(mul(x0,v1),mul(x1,v0)),y),scale(mul(Delta,w0),-T))
    tr=3*b[0]*d+b[1]*x*d+b[2]*(x*x*d+8*r)
    out=[]
    for i,z in enumerate([tr,*g0,*g1]):
        w=z//F
        assert F*w==z,'integer identity'
        for p in HELD:
            for a in (-3,11,71):
                assert int(z(a))%p==int(F(a))*int(w(a))%p
        out.append([i,z.degree(),max((abs(int(j)).bit_length() for j in z),default=0)])
    assert len(g0)==len(g1)==3
    return out
def link(F,d,h,r,y,b,n):
    K=fmpz_mod_ctx(79**n)
    data=json.loads(Path('data/lift79.json').read_text())
    a,b1,t,*rr=map(K,data['seed' if n==1 else 'lift'])
    v=[K(1),a,b1,-1-a-b1]
    e=list(combinations(range(4),2))
    q=[t*v[i]*v[j] for i,j in e]
    s=sum(q)
    cv=lambda z:evalpoly(z,s)
    assert int(s)%79==47 and int(cv(F.derivative()))%79==14 and cv(F)==0
    assert int(cv(d))%79
    H=cv(h)/cv(d);R=cv(r)/cv(d);Y=cv(y)/cv(d)
    co=[cv(w)/cv(d) for w in b]
    assert H==t**3*sum(math.prod(v[j] for j in k) for k in combinations(range(4),3))**2
    assert R==t**2*math.prod(v)
    assert all(int(z)%79 for z in [H,R,Y,*q,*(1-z for z in q)])
    assert all(int((v[i]+v[j])*(v[i]-v[j]))%79 for i,j in e)
    K0=[a*b for a,b in zip(q,[K(1),*rr])]
    scale=(K0[0]-K0[5])*(q[5]-q[0])
    assert int(scale)%79 and scale**3==Y*(1-q[0])**2
    for i in range(3):
        j=5-i
        z=q[i]+q[j];dl=q[j]-q[i]
        assert int(dl)%79 and q[i]*q[j]==R and (z-s)*(z**2-4*R)==H
        assert (K0[i]-K0[j])*dl==scale
        assert K0[i]+K0[j]==(co[0]+z*(co[1]+z*co[2]))*scale
    print('79^'+str(n),'link, all guards and six ratios PASS',int(s)%79)
def main():
    F,d,h,r,y,b=inp()
    fact=irred(F)
    rows=small(F,d,h,r,y,b)
    print('trace and six integer polynomial identities [index, degree, bits]',rows)
    for n in (1,256):link(F,d,h,r,y,b,n)
    try:small(F,d,h,r,y,[b[0]+d,*b[1:]])
    except AssertionError as ex:assert str(ex)=='integer identity'
    else:raise AssertionError('tamper not detected')
    # Extra modular function check in all four etale reductions.
    from verify_inv import residual
    for p in (P0,P1,*HELD):
        Y,B=residual(read(),p)
        E=type(Y)
        cv=lambda v:E([int(z)%p for z in v])
        assert cv(d)*Y==cv(y) and all(cv(d)*Q==cv(A) for Q,A in zip(B,b))
    print('B0+1 rejected, four full residue algebras including two held out PASS')
    return dict(factors=fact,identities=rows)
if __name__=='__main__':
    assert __debug__
    data=main()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data)+'\n')

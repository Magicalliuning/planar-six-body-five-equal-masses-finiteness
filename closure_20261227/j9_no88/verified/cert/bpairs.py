"""Two pairs of equal Gale coefficients: exact signs and the only fourth-order exceptions."""
from common88 import EDGES,quad_factory,response,rootnorm
from algebra import quotient,unit
from zero import cuberoots
from flint import fmpz,fmpz_poly,nmod
from itertools import product
from pathlib import Path
import sys,json

SIGNS=list(product((1,-1),repeat=3))
def quadratic(a,b,ii,z,w,f,l):
    one=f**0
    Z=[one,-one,one*z,-one*z]
    W=[one,-one,one*w,-one*w]
    d=2/(1+f)
    D=[2-d,d,d,d,d,2-d]
    assert w*z==a and (1+w)*(1+z)==b*(1-w)*(1-z)
    assert ii**2==-1 and a**3==b**3==1
    assert l**2*w==1 and f**2==((1-z)*(1-w)/4)**3
    for v in [*Z,*W,*D,z-w]:unit(v)
    for (i,j),c in zip(EDGES,D):
        assert c**2*((Z[i]-Z[j])*(W[i]-W[j]))**3==64*(2-d)**2
    m=[1,1,1,1]
    L,det=response(m,Z,W,D,4)
    unit(det)
    unit(rootnorm([1/v for v in W]))
    forms={}
    for e in SIGNS:
        V=[l**0,l**0*ii*e[0],l*e[1],l*ii*e[2]]
        assert all(y*y*x==1 for x,y in zip(W,V))
        A=sum(V);unit(A)
        forms[e]=(A,V)
    Q=[]
    for e,t in product(SIGNS,repeat=2):
        if e==t:continue
        A,s=forms[e];B,r=forms[t]
        F=[(B*s[i]-A*r[i])/W[i] for i in range(4)]
        assert sum(x*y for x,y in zip(F,W))==0
        q=sum(F[i]*(L[i][j]+L[j][i] if i!=j else L[i][i])*F[j] for i in range(1,4) for j in range(i,4))
        expected=a==1 and t==(-e[0],e[0]*e[2],-e[0]*e[1])
        if expected:
            assert B==-ii*e[0]*A and A*A+B*B==0 and q==0
        else:unit(q)
        Q.append(q)
    assert len(Q)==56 and sum(q==0 for q in Q)==(8 if a==1 else 0)
    return Q

def exact():
    R=quotient(fmpz_poly([1,0,-1,0,1]))
    s=R([0,1]);ii=s**3;om=s**4
    assert ii*ii==-1 and om**2+om+1==0
    data={}
    for i,j in product(range(3),repeat=2):
        a=om**i;b=om**j
        tr=(1+a)*(b-1)/(b+1)
        h=quad_factory(tr**2-4*a,R(1))
        z=(h+tr)/2;w=tr-z
        f=quad_factory(((1-z)*(1-w)/4)**3,h**0)
        l=quad_factory(f**0/w,f**0)
        Q=quadratic(a,b,ii,z,w,f,l)
        norms=[q.norm().norm().norm() for q in Q]
        for q,x in zip(Q,norms):
            if q==0:assert x==0
            else:unit(x)
        data[i,j]=norms
        print('exact Q(zeta12) product algebra',i,j,'zero/nonzero',sum(q==0 for q in Q),sum(q!=0 for q in Q),flush=True)
    return data
def cv(poly,root):
    v=root*0
    for c in reversed(list(poly.a)):v=v*root+int(c.p)/nmod(int(c.q),root.modulus())
    return v
def verify(p,ref):
    assert fmpz(p).is_prime()
    ii=nmod(-1,p).sqrt()
    om=nmod(cuberoots(p)[1],p)
    g=-ii*om
    assert g**3==ii and g**4==om
    result=[]
    for i,j in product(range(3),repeat=2):
        a=om**i;b=om**j
        tr=(1+a)*(b-1)/(b+1)
        h=(tr**2-4*a).sqrt()
        e=((2*(1+a)/(1+b)/4)**3).sqrt()
        vals=[nmod(1,p)]*56
        for r in (h,-h):
            z=(tr+r)/2;w=tr-z;L=(1/w).sqrt()
            for f,l in product((e,-e),(L,-L)):
                Q=quadratic(a,b,ii,z,w,f,l)
                vals=[x*y for x,y in zip(vals,Q)]
        assert len(vals)==56
        T=[cv(poly,g) for poly in ref[i,j]]
        assert vals==T
        bad=T[:];bad[0]+=1
        assert vals!=bad
        result.append([i,j,sum(x==0 for x in vals),list(map(int,vals))])
    print('held out',p,'9*8*56 ordered sign pairs, integer/rational residuals and all tower norms PASS, +1 rejected',flush=True)
    return result
if __name__=='__main__':
    assert __debug__
    out=exact()
    obj={p:verify(p,out) for p in (1000000297,1000000801,1000001137)}
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(obj,separators=(',',':'))+'\n')

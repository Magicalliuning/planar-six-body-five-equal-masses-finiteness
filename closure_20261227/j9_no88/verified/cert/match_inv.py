"""Identify every ASY residue with a unique lift from the invariant rational representation."""
from verify_inv import read,residual,P0,P1
from bcheck import recover
from bsolve import extension
from flint import nmod_poly
from common88 import EDGES,symmat,solve
from itertools import combinations
from pathlib import Path
import json,sys,math
def jac(v,T,r,D,one):
    # Differentiate the original 8 equations without star-sum denominators.
    zero=one*0
    assert r[0]==one and v[0]==one and sum(v)==0
    A=symmat(r)
    for i in range(4):
        assert sum((A[i][j]-A[0][j])*v[j] for j in range(4))==0
    assert all(d==1-T*v[i]*v[j] for d,(i,j) in zip(D,EDGES))
    assert all(d**2*x**3==D[0]**2 for d,x in zip(D,r))
    columns=[]
    for n in range(8):
        du=[zero,one*(n==0),one*(n==1),-one*(n<2)]
        a=[zero]+[one*(k==n) for k in range(3,8)]
        dR=symmat(a)
        dD=[-(n==2)*v[i]*v[j]-T*(du[i]*v[j]+v[i]*du[j]) for i,j in EDGES]
        y=[2*(r[k]**3*D[k]*dD[k]-D[0]*dD[0])+3*r[k]**2*D[k]**2*a[k] for k in range(1,6)]
        for i in range(1,4):
            y.append(sum((A[i][j]-A[0][j])*du[j]+(dR[i][j]-dR[0][j])*v[j] for j in range(4)))
        columns.append(y)
    _,det=solve(columns,[[one*(i==j) for i in range(8)] for j in range(8)])
    assert det*(1/det)==one
def check(p):
    o=read()
    Y,B=residual(o,p)
    rows=sum([json.loads(Path(f'data/bs_fiber{p}_{i}.json').read_text()) for i in range(3)],[])
    mult={}
    total=0
    for ix,row in enumerate(rows):
        name,f,b,c,l=row
        if name!='ASY':continue
        K,R=extension(p,nmod_poly(f,p))
        b,c,l=K(b),K(c),K(l)
        a=1-3*b+3*c;d=b**3-3*b*c+3*c*c
        S=3-l*a;E=3-2*l*a+l*l*d;Q=1-l*a+l*l*d-l**3*c**3
        s=S-E/S
        cv=lambda x:R([int(n)%p for n in x])(s)
        assert cv(o['F'][0])==0
        der=cv([j*t for j,t in enumerate(o['F'][0])][1:])
        assert der!=0
        h,r0=[cv(o[k][0])*o['F'][1]/(der*o[k][1]) for k in 'HR']
        y=cv(Y.a);co=[cv(z.a) for z in B]
        rr,D,one=recover(K,R,b,c,l)
        q=[one-u for u in D]
        T=-sum(q[:3])
        v=[one]+[z/T for z in q[:3]]
        jac(v,T,rr,D,one)
        assert sum(q)==one*s
        assert T**3*sum(math.prod(v[i] for i in a0) for a0 in combinations(range(4),3))**2==one*h
        assert T**2*math.prod(v)==one*r0
        assert all(v[i] and v[i]!=v[j] and v[i]+v[j]!=0 for i,j in EDGES)
        M=[x*z for x,z in zip(rr,q)]
        scale=(M[0]-M[5])*(q[5]-q[0])
        assert scale!=0 and scale**3==D[0]**2*(one*y)
        for i in range(3):
            j=5-i;z=q[i]+q[j]
            assert (M[i]-M[j])*(q[j]-q[i])==scale
            assert q[i]*q[j]==one*r0
            assert (z-one*s)*(z*z-4*(one*r0))==one*h
            assert (one*co[0]+z*(one*co[1]+z*co[2]))*scale==M[i]+M[j]
            assert (one*(co[0]+1)+z*(one*co[1]+z*co[2]))*scale!=M[i]+M[j]
        g=R([1]);z=s
        while True:
            g*=R([-z,K(1)])
            z=z**p
            if z==s:break
        assert all(all(v==0 for v in x.to_list()[1:]) for x in g)
        f0=tuple(int(x.to_list()[0]) for x in g)
        mult[f0]=mult.get(f0,0)+K.degree()
        total+=K.degree()
        print('ASY chart',ix,'degree',K.degree(),'invariant degree',g.degree(),'ties, 8x8, ratios, altered B rejection PASS')
    assert total==276 and all(t==4*(len(f)-1) for f,t in mult.items())
    prod=math.prod(nmod_poly(list(f),p) for f in mult)
    assert prod==nmod_poly([a%p for a in o['F'][0]],p)*pow(o['F'][1],-1,p)
    print('all',total,'residue solutions identified with the 69 conjugates at',p)
    return sorted([[len(f)-1,t] for f,t in mult.items()])
if __name__=='__main__':
    assert __debug__
    out={p:check(p) for p in (P0,P1)}
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out)+'\n')

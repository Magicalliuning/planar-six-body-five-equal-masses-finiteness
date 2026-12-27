"""Formal No.88 chart for the genuine square. Exact coefficients; no root of unity approximations."""
from algebra import *
from common88 import jac,solve,EDGES
from itertools import product
import math,sys
from pathlib import Path

def syspow(a,n,num=-3,den=2):
    # f=a^(num/den), a[0]=1.  a f' = num/den f a'.
    assert a[0]==1
    b=[a[0]]
    for k in range(1,n+1):
        b.append(sum(((num+den)*i-den*k)*a[i]*b[k-i] for i in range(1,k+1))/(den*k))
    return b

def conv(a,b,k):return sum(a[i]*b[k-i] for i in range(k+1))

def series(zeta,sgns,side,diag,beta0,limit,detail=False):
    sqrt2=zeta+1/zeta
    ii=zeta**2
    assert ii**2==-1 and sqrt2**2==2
    Y=[ii**i for i in range(4)];X=[1/y for y in Y]
    P=side*sqrt2/2+diag*zeta**0/4
    H=P**2
    # physical normalization z_C = s*h^2*x, w_C=y/s, s=h^2*t; h^3=P
    D=[(side*sqrt2/(4*P) if (a-b)%2 else diag/(8*P)) for a,b in EDGES]
    C=[[sgns[4*a+i]*(ii**a)/zeta**i for a in range(2)] for i in range(4)]
    return series_core(X,Y,H,D,C,beta0,limit,detail)

def series_core(X,Y,H,D,C,beta0,limit,detail=False):
    zeta=X[0]
    for (a,b),d in zip(EDGES,D):
        assert H*d**2*((X[a]-X[b])*(Y[a]-Y[b]))**3==1
    Z=zeta*0;O=Z+1
    m=[1]*4
    M=jac(m,X,Y,D,1)
    red=[row[:4]+row[5:] for row in M[1:]]
    Xs=[[x]+[Z]*limit for x in X];Ys=[[y]+[Z]*limit for y in Y]
    U=[-1,1]
    assert all(C[i][a]**2*(-U[a]*Y[i])==1 for i in range(4) for a in range(2))
    beta=[beta0]+[Z]*limit
    da=[Z]*(limit+1);db=[Z]*(limit+1);q=[O]+[Z]*limit
    G=[[Z]*(limit+1) for i in range(4)]
    J=[[Z]*(limit+1) for i in range(4)]
    torque=[];pair_w=[];pair_z=[]
    def internal(k):
        R=[Z]*8
        for (i,j),d in zip(EDGES,D):
            A=[Xs[i][t]-Xs[j][t] for t in range(k+1)]
            B=[Ys[i][t]-Ys[j][t] for t in range(k+1)]
            f=syspow([conv(A,B,t)/(A[0]*B[0]) for t in range(k+1)],k)
            for sh,arr in ((0,A),(4,B)):
                vec=d*conv(f,arr,k)
                R[sh+i]+=vec;R[sh+j]-=vec
        return R
    def rhs(k):
        R=internal(k)
        for i in range(4):
            if k>=1:R[i]+=G[i][k-1]-sum(g[k-1] for g in G)/4
            if k>=3:R[i+4]+=H*(J[i][k-3]-sum(g[k-3] for g in J)/4)
        return R
    for k in range(limit+1):
        if k:
            R=rhs(k)
            assert sum(a*b for a,b in zip(R,Y+[-x for x in X]))==torque[k-1]==0
            sol,det=solve(red,[[t] for t in R[1:]])
            unit(det)
            sol.insert(4,[Z])
            assert all(sum(M[i][j]*sol[j][0] for j in range(8))==R[i] for i in range(8))
            for i in range(4):
                Xs[i][k]=sol[i][0]
                Ys[i][k]=sol[i+4][0]
            assert Ys[0][k]==0
        assert sum(x[k] for x in Xs)==0 and sum(x[k] for x in Ys)==0
        assert rhs(k)==[x[k] for x in Xs+Ys],('core',k)
        gpair=Z;jpair=Z
        for i in range(4):
            for a in range(2):
                A=[da[j]+(H*Xs[i][j-2] if j>=2 else 0)-(U[a] if j==0 else 0) for j in range(k+1)]
                B=[db[j]+Ys[i][j]-(U[a]*beta[j-2] if j>=2 else 0) for j in range(k+1)]
                f=syspow([conv(A,B,t)*C[i][a]**2 for t in range(k+1)],k)
                g=C[i][a]**3*conv(f,A,k)
                jv=C[i][a]**3*conv(f,B,k)
                G[i][k]+=g;J[i][k]+=jv
                gpair+=U[a]*g;jpair+=U[a]*jv
        T=sum(conv(Ys[i],G[i],k)-(H*conv(Xs[i],J[i],k-2) if k>=2 else 0) for i in range(4))
        torque.append(T)
        pair_z.append(gpair);pair_w.append(jpair)
        if k+3<=limit:
            da[k+3]=3*H*sum(g[k] for g in G)/4
            db[k+3]=3*H*sum(g[k] for g in J)/4
            q[k+3]=H*gpair/2
            beta[k+3]=beta0*syspow(q[:k+4],k+3,-2,3)[-1]
        # From exact cross-pair action/reaction, T = t^2 beta sum U G_ia - sum U J_ia.
        # The centroid wedge vanishes since (da,db) is proportional to total cross force.
        assert T==-jpair+(conv(beta,pair_z,k-2) if k>=2 else 0),('pair',k,T,jpair)
        if detail:print('order',k+1,'torque',T,flush=True)
        if T!=0:break
    return torque,H

def cases(z):
    hits=[]
    for e in product((1,-1),repeat=8):
        if sum((e[i]+z**2*e[i+4])/z**i for i in range(4))==0:
            hits.append(e)
    assert len(hits)==16
    return hits
def pack(x):return [[int(q.p),int(q.q)] for q in x.a]
def unpack(x,p,K):return K([(a*pow(b,-1,p))%p for a,b in x])
def certify():
    import json
    Z8=fmpz_poly([1,0,0,0,1])
    K=quotient(Z8)
    z=K([0,1])
    hits=cases(z)
    print("exact T=0",len(hits),"/256")
    out=[]
    for s,d in [(1,1),(1,-1)]:
        for e in hits:
            t,H=series(z,e,s,d,K(0),3)
            r,_=series(z,e,s,d,K(1),3)
            assert len(t)==len(r)==4
            assert t[:3]==r[:3]==[0,0,0]
            a=t[-1];b=r[-1]-a
            h=a**3+b**3*H**2/16
            unit(h)
            print(s,d,''.join('+' if i==1 else '-' for i in e),'a',a,'b',b,flush=True)
            out.append([s,d,list(e),pack(a),pack(b),pack(h)])
    for p in (1000000007,1000000009):
        L=quotient(Z8,p);w=L([0,1])
        assert cases(w)==hits
        for s,d,e,aa,bb,hh in out:
            a,b,h=[unpack(X,p,L) for X in [aa,bb,hh]]
            beta=L(37)+w
            tt,H=series(w,e,s,d,beta,3)
            assert tt==[0,0,0,a+b*beta]
            assert a**3+b**3*H**2/16==h
            unit(h)
        print("held-out",p,"outside interpolation points, all residuals OK")
    # Alter a nonzero coefficient without changing its cubic norm record.
    a,b,h=[unpack(X,p,L) for X in out[-1][-3:]]
    assert (a+1)**3+b**3*H**2/16!=h
    print("tamper +1 rejected; fourth order obstructed",len(out),"/32")
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':certify()

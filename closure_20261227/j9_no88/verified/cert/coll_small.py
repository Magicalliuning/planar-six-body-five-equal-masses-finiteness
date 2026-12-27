"""Diagnose small-characteristic collinear coincidences by a local lift.
Coordinates are 0,1,u,v and the signed roots r_i are normalized by r_0=1.
The two selected p are 3 modulo 4, so each root is real or purely imaginary in F_p[i].
"""
import json,sys
from pathlib import Path
from itertools import combinations,product,permutations
from fractions import Fraction as Q
from math import prod,comb
E=list(combinations(range(4),2))
def reps():
    out=set()
    for s in product([1,-1],repeat=6):
        D=dict(zip(E,s));D.update({(j,i):-a for (i,j),a in zip(E,s)})
        block=[]
        for h in permutations([1,2,3]):
            pos=(0,)+h
            block.append(tuple(D[0,h[0]]*D[pos[i],pos[j]] for i,j in E))
        out.add(max(block))
    assert len(out)==6
    return sorted(out)
def cores(p,s):
    d=[0]+[pow(i,-2,p) for i in range(1,p)]
    for u in range(2,p):
        A=(s[1]*d[u]-s[0]*u)%p
        h=s[3]*d[u-1]
        for v in range(2,p):
            if u==v or (1+u+v)%p==0:continue
            k=s[4]*d[v-1];l=s[5]*d[v-u]
            f0=-s[0]-s[1]*d[u]-s[2]*d[v]
            f1=-h-k;f2=h-l;f3=k+l
            B=(f2-f0-u*(f1-f0))%p
            C=(s[2]*d[v]-s[0]*v)%p
            D=(f3-f0-v*(f1-f0))%p
            if (A*D-B*C)%p:continue
            if A:ms=[-B*pow(A,-1,p)%p]
            elif C:ms=[-D*pow(C,-1,p)%p]
            elif not (B or D):ms=range(1,p)
            else:continue
            for m in ms:
                if m==0 or m==p-3 or not (m*s[0]+f1-f0)%p:continue
                ctr=(1+u+v)*pow(m+3,-1,p)%p
                if ctr in (0,1,u,v):continue
                assert (m*A+B)%p==(m*C+D)%p==0
                yield u,v,m
def solve(M,rhs,p=None):
    A=[list(row)+[x] for row,x in zip(M,rhs)]
    n=len(A)
    det=1
    for j in range(n):
        for k in range(j,n):
            if A[k][j] and (not p or A[k][j]%p):break
        else:return 0,[]
        if j!=k:
            A[j],A[k]=A[k],A[j]
            det=-det
        t=A[j][j]
        det=det*t
        if p:det%=p
        if p:
            it=pow(t,-1,p)
            A[j]=[(v*it)%p for v in A[j]]
        else:A[j]=[Q(v,t) for v in A[j]]
        for k in range(n):
            if j==k:continue
            a=A[k][j]
            if not a:continue
            t=[b-a*c for b,c in zip(A[k],A[j])]
            A[k]=[v%p for v in t] if p else t
    return det,[r[-1] for r in A]
def response(s,b,p):
    u,v,m=b
    x=[0,1,u,v];mass=[m,1,1,1]
    cen=(1+u+v)*pow(m+3,-1,p)%p
    w=[(t-cen)%p for t in x]
    lam=sum(-sgn*pow(x[j],-2,p) for (i,j),sgn in zip(E,s) if i==0)*pow(w[0],-1,p)%p
    M=[[int(i==j) for j in range(8)] for i in range(8)]
    for (i,j),sgn in zip(E,s):
        d=sgn*pow(2*lam*(x[j]-x[i])**3,-1,p)%p
        for a,b in [(i,j),(j,i)]:
            for z in [0,4]:
                for h in [0,4]:
                    c=d*mass[b]*(1 if z==h else 3)
                    M[z+a][h+a]+=c
                    M[z+a][h+b]-=c
    L=[]
    for j in (1,2,3):
        M0=[row[:4]+row[5:] for row in M[1:]]
        det,t=solve(M0,[int(i==j)*pow(mass[j]*w[j],-1,p) for i in range(1,8)],p)
        if not det:return None
        L.append([a*pow(w[i],-1,p)%p for i,a in enumerate(t[4:],1)])
    return L
def search(p):
    assert p%4==3
    rows=[]; counts=[]
    for oi,s in enumerate(reps()):
        stats=[0]*4
        for u,v,m in cores(p,s):
            stats[0]+=1
            cen=(1+u+v)*pow(m+3,-1,p)%p
            w=[(x-cen)%p for x in [0,1,u,v]]
            vals=[w[0]*pow(m*m*t,-1,p)%p for t in w[1:]]
            for eps in product([1,-1],repeat=3):
                ys=[1]+[e*t%p for e,t in zip(eps,vals)]
                if ((2*sum(t*t for t in ys)-sum(ys)**2)**2-64*prod(ys))%p:continue
                stats[1]+=1
                z=[pow(y,(p+1)//4,p) for y in ys[1:]]
                img=[int(a*a%p!=b) for a,b in zip(z,ys[1:])]
                assert all((a*a*(-1)**i-b)%p==0 for a,i,b in zip(z,img,ys[1:]))
                L=response(s,[u,v,m],p)
                if L is None:
                    stats[2]+=1
                    rows.append((p,oi,[u,v,m],list(eps),None))
                    continue
                found=0
                for t in product([1,-1],repeat=3):
                    r=[a*b%p for a,b in zip(t,z)]
                    if (1+sum(a for a,b in zip(r,img) if not b))%p or sum(a*b for a,b in zip(r,img))%p:continue
                    found+=1
                    q=[0,0]
                    for i,j in product(range(3),repeat=2):
                        q[img[i]^img[j]]+=r[i]*r[j]*L[j][i]*(-1)**(img[i]*img[j])
                    if any(a%p for a in q):continue
                    stats[3]+=1
                    print('HIT',p,oi,s,u,v,m,eps,r,img,flush=True)
                    assert img==[0,0,0]
                    rows.append((p,oi,[u,v,m],list(eps),r))
                assert found
        print(' counts',p,oi,stats)
        counts.append(stats)
    return rows,counts
def polys(s,eps,b):
    u,v,m=b
    x=[0,1,u,v];M=m+3;t=1+u+v
    W=[M*a-t for a in x]
    y=[m*m*prod(W[1:])]+[e*prod(W[:i]+W[i+1:]) for i,e in enumerate(eps,1)]
    D=[(x[j]-x[i])**2 for i,j in E]
    f=[0]*4
    for k,((i,j),a) in enumerate(zip(E,s)):
        g=a*prod(D[:k]+D[k+1:])
        f[i]-=g
        f[j]+=(m if i==0 else 1)*g
    return [f[i]-f[0]-x[i]*(f[1]-f[0]) for i in (2,3)]+[(2*sum(a*a for a in y)-sum(y)**2)**2-64*prod(y)]
def mat(s,b):
    u,v,m=b
    x=[0,1,u,v];mass=[m,1,1,1]
    cen=Q(1+u+v,m+3);w=[t-cen for t in x]
    lam=sum(Q(-sgn,x[j]**2) for (i,j),sgn in zip(E,s) if i==0)/w[0]
    M=[[Q(int(i==j)) for j in range(8)] for i in range(8)]
    for (i,j),sgn in zip(E,s):
        d=Q(sgn,2*lam*(x[j]-x[i])**3)
        for a,k in [(i,j),(j,i)]:
            for z in [0,4]:
                for h in [0,4]:
                    c=d*mass[k]*(1 if z==h else 3)
                    M[z+a][h+a]+=c
                    M[z+a][h+k]-=c
    return [row[:4]+row[5:] for row in M[1:]],w
def mod(a,p):
    return a.numerator*pow(a.denominator,-1,p)%p
PRIMES=(1000000087,1000000123)
def det(A):
    # Division-free exterior products, useful even over Z/p^2 for nonunits.
    block={0:1}
    for row in A:
        nxt={}
        for mask,t in block.items():
            for j,x in enumerate(row):
                if mask>>j&1:continue
                n=mask+(1<<j)
                nxt[n]=nxt.get(n,0)+(-1)**((mask>>j).bit_count())*x*t
        block=nxt
    return block[(1<<len(A))-1]
def deriv(s,eps,b):
    # Differentiate the interpolant at zero. All three degrees are at most 20.
    n=24
    v=polys(s,eps,b)
    J=[]
    for k in range(3):
        col=[Q(0)]*3
        for j in range(1,n+1):
            y=polys(s,eps,[x+j*(h==k) for h,x in enumerate(b)])
            for i in range(3):col[i]+=Q((-1)**(j+1)*comb(n,j)*(y[i]-v[i]),j)
        assert all(t.denominator==1 for t in col)
        J.append([int(t) for t in col])
    return list(map(list,zip(*J)))
def fcheck(s,eps,b,l):
    u,v,m=b;x=[0,1,u,v];mass=[m,1,1,1];total=m+3
    w=[(a-(1+u+v)*pow(total,-1,l))%l for a in x]
    y=[e*t*t*pow(a,-1,l)%l for e,t,a in zip([1]+list(eps),mass,w)]
    c=prod((x[j]-x[i])**2 for i,j in E)
    h=(sum(y)**2-4*sum(y[i]*y[j] for i,j in E))**2-64*prod(y)
    f=[0]*4
    for (i,j),e in zip(E,s):
        a=pow(x[j]-x[i],-2,l)*e%l
        f[i]-=mass[j]*a;f[j]+=mass[i]*a
    out=[c*(f[i]-f[0]-x[i]*(f[1]-f[0]))%l for i in (2,3)]+[(total**3*prod(w))**4*h%l]
    assert out==[t%l for t in polys(s,eps,b)]
    return out
def checkjac(s,eps,b,J,p):
    v=fcheck(s,eps,b,p*p)
    for k in range(3):
        t=fcheck(s,eps,[a+p*(i==k) for i,a in enumerate(b)],p*p)
        assert all((t[i]-v[i]-p*J[i][k])%(p*p)==0 for i in range(3))
def adjvalue(M,w,v):
    Delta=det(M)
    A=[]
    for j in range(1,4):
        rhs=[Q(int(k==j),w[j]) for k in range(1,4)]+[0]*4
        d,col=solve(M,rhs)
        assert d==Delta!=0
        assert all(sum(a*x for a,x in zip(row,col))==r for row,r in zip(M,rhs))
        A.append([a*d/w[i] for i,a in enumerate(col[4:],1)])
    a=sum(A[i][i]*v[i] for i in range(3))
    b,c,d=[A[i][j]+A[j][i] for i,j in combinations(range(3),2)]
    N=(a*a+b*b*v[0]*v[1]-v[2]*(c*c*v[0]+d*d*v[1]))**2-4*v[0]*v[1]*(a*b-c*d*v[2])**2
    return Delta,A,N
def verify_adj(s,z,eps,M,w,v,Delta,A,N,l):
    m=z[2]
    wh=[mod(a,l) for a in w];Y=[mod(a,l) for a in v]
    assert all((m*m*wh[i]*Y[i-1]-e*wh[0])%l==0 for i,e in enumerate(eps,1))
    # Rebuild the linearization by the 4x4 central force operator, without pivots.
    g=[[0]*4 for i in range(4)]
    for (i,j),e in zip(E,s):
        a=e*pow(wh[j]-wh[i],-3,l)
        g[i][j]=-a%l;g[j][i]=-a*(m if i==0 else 1)%l
    for i in range(4):g[i][i]=-sum(g[i])%l
    lam=(sum(t*a for t,a in zip(g[0],wh))*pow(wh[0],-1,l))%l
    a=pow(2*lam,-1,l)
    H=[[(int(i==j)+a*g[i%4][j%4]*(1 if i//4==j//4 else 3))%l for j in range(8) if j!=4] for i in range(1,8)]
    assert H==[[mod(t,l) for t in row] for row in M]
    assert det(H)%l==mod(Delta,l)
    C=[]
    for j in range(3):
        row=[]
        for i in range(3):
            B=[r[:4+i]+r[5+i:] for k,r in enumerate(H) if k!=j]
            row.append((-1)**(j+i+4)*det(B)*pow(wh[i+1]*wh[j+1],-1,l)%l)
        C.append(row)
    assert C==[[mod(t,l) for t in row] for row in A]
    # Explicit multiplication over all four sign classes in the square-root algebra.
    def times(a,b):
        t=[0]*8
        for i,j in product(range(8),repeat=2):
            t[i^j]+=a[i]*b[j]*prod(Y[k] for k in range(3) if i&j&(1<<k))
        return [x%l for x in t]
    ac=[1]+[0]*7
    for h,k in product([1,-1],repeat=2):
        e=[1,h,k];value=[0]*8
        for i,j in product(range(3),repeat=2):
            value[(1<<i)^(1<<j)]+=C[i][j]*e[i]*e[j]*(Y[i] if i==j else 1)
        ac=times(ac,value)
    assert ac==[mod(N,l)]+[0]*7
    assert ac[0]!=mod(N+1,l)
def reduce_hit(p,oi,b,eps,r):
    s=reps()[oi];q=p*p
    f=polys(s,eps,b);assert all(x%p==0 for x in f)
    J=deriv(s,eps,b)
    jac,t=solve(J,[-x//p for x in f],p)
    assert jac==det(J)%p!=0
    z=[x+p*h for x,h in zip(b,t)]
    ff=polys(s,eps,z)
    assert all(a%q==0 for a in ff)
    assert any(a%q for a in polys(s,eps,[z[0],z[1],z[2]+p]))
    m=z[2]
    M,w=mat(s,z)
    v=[e*w[0]/(m*m*w[i]) for i,e in enumerate(eps,1)]
    D,A,N=adjvalue(M,w,v)
    for l in (p,*PRIMES):
        checkjac(s,eps,b,J,l)
        fcheck(s,eps,z,l*l)
        verify_adj(s,z,eps,M,w,v,D,A,N,l*l)
    assert mod(N,q) and mod(D,q)
    assert (not mod(D,p))==(r is None)
    assert (not mod(N,p))==(r is not None)
    line=dict(p=p,orbit=oi,signs=s,b=b,eps=eps,jacobian=J,jac=jac,step=t,
              lift=z,exactResidual=ff,det=mod(D,q),adjNorm=mod(N,q),
              detQ=[D.numerator,D.denominator],adjNormQ=[N.numerator,N.denominator])
    if r:
        root=[1]
        for y,a in zip(v,r):
            h=mod(y,q)
            assert (h-a*a)%p==0
            root.append((a+(h-a*a)*pow(2*a,-1,q))%q)
        assert sum(root)%q==0 and all((a*a-mod(y,q))%q==0 for a,y in zip(root[1:],v))
        g=[Q(a,mm*b0) for a,b0,mm in zip(root,w,[m,1,1,1])]
        _,resp=solve(M,g[1:]+[0]*4)
        # Omitted row is recovered by the left kernel at the lifted core.
        assert all(sum(a*x for a,x in zip(row,resp))==y for row,y in zip(M,g[1:]+[0]*4))
        u,y,m=z
        x=[0,1,u,y]
        lam=sum(Q(-sgn,x[j]**2) for (i,j),sgn in zip(E,s) if i==0)/w[0]
        omit=resp[0]+sum(Q(e,2*lam*x[j]**3)*(resp[0]-resp[j]-3*resp[3+j]) for (i,j),e in zip(E,s) if i==0)
        assert mod(omit-g[0],q)==0
        tau=sum(a*h for a,h in zip(g[1:],resp[4:]))
        assert mod(tau,q)==sum(mod(A[i][j]/D,q)*root[i+1]*root[j+1] for i,j in product(range(3),repeat=2))%q
        assert mod(tau,q)!=0 and mod(tau,p)==0
        line.update(roots=root,Q=mod(tau,q))
    print('local obstruction',p,oi,b,'jac',jac,'lift',z,'minor',mod(D,q),'adjNorm',mod(N,q),'Q',line.get('Q'))
    return line
def run():
    rows=[];stats={}
    for p in (223,251):
        hits,stats[p]=search(p)
        assert len(hits)==2
        rows.extend(reduce_hit(*hit) for hit in hits)
    assert sorted((r['p'],r['b'][2]) for r in rows if 'Q' in r)==[(223,62),(251,186)]
    print('two regular hits and two singular flags; none lifts to a characteristic-zero solution')
    print('integer polynomials, rational inverse and all original rows for regular lifts, held-out',PRIMES,'and changed lift + norm rejected')
    return dict(stats=stats,witnesses=rows)
if __name__=='__main__':
    assert __debug__
    result=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(result,separators=(',',':'))+'\n')

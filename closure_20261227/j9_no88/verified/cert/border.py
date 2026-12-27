"""A single bordered determinant necessary on singular as well as regular cores."""
from itertools import combinations,product
from math import prod
from pathlib import Path
import json,sys
from fractions import Fraction as Q
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx,fmpz_poly,nmod_mat
from common88 import jac,rootnorm,EDGES
from algebra import quotient,unit
from square import cases
from coll_small import mat,det,mod
PRIMES=(1000000087,1000000123)
def grad(y):
    u=sum(y);t=2*sum(a*a for a in y)-u*u
    return [2*t*(4*x-2*u)-64*prod(y[:i]+y[i+1:]) for i,x in enumerate(y)]
def grad_roots(y):
    return [a*b for a,b in zip(y,grad(y))]
def red(M):return [row[:4]+row[5:] for row in M[1:]]
def weight(A,m):
    return [[a*x for x in A[j]] for a,j in zip(m+m[1:],[3,4,5,6,0,1,2])]
def load(F,m):
    z=F[0]*0
    return F[1:]+[z]*4,[z]*4+[a*x for a,x in zip(m[1:],F[1:])]
def border(A,B,C):
    return [row+[b] for row,b in zip(A,B)]+[C+[C[0]*0]]
def sym(A):
    return all(A[i][j]==A[j][i] for i,j in combinations(range(len(A)),2))
def signs(K):
    # The coefficient of lambda^4 is H, the constant is the raw quadratic norm.
    a,b,c,d,L,x,y,z,w=K.gens()[:9]
    X,Y,Z=x*x,y*y,z*z
    def norm(A,B,C,D):
        return (A*A+B*B*X*Y-Z*(C*C*X+D*D*Y))**2-4*X*Y*(A*B-C*D*Z)**2
    def term(i,j):
        return a+b*i*x*y+c*j*x*z+d*i*j*y*z+L*((x+i*y+j*z)**2-w)
    check=prod(term(i,j) for i,j in product([1,-1],repeat=2))
    assert norm(a+L*(X+Y+Z-w),b+2*L,c+2*L,d+2*L)==check
    assert norm(X+Y+Z-w,2,2,2)==rootnorm([w,X,Y,Z])
    assert norm(a+L*(X+Y+Z-w),b+L,c+2*L,d+2*L)!=check
    # A deliberately mismatched common-root test: Q and P vanish on different signs.
    def bad(l):
        return prod(2+2*i+l*((1+2*i+4*j)**2-49) for i,j in product([1,-1],repeat=2))
    assert bad(0)==rootnorm([49,1,4,16])==0 and bad(1)!=0
    return len(check)
def formal(p=0):
    names=tuple('t'+str(i) for i in range(26))
    K=nmod_mpoly_ctx.get(names,p) if p else fmpz_mpoly_ctx.get(names)
    X=list(K.gens());one=X[0]**0
    m=X[:4];F=X[4:8]
    M=[[one*int(i==j) for j in range(8)] for i in range(8)]
    # Three unrelated coefficients on each edge. Symmetry survives arbitrary Z/W.
    for k,(i,j) in enumerate(EDGES):
        a,b,c=X[8+3*k:11+3*k]
        for u,v in [(i,j),(j,i)]:
            for r,t,e in [(0,0,a),(0,4,b),(4,0,c),(4,4,a)]:
                M[u+r][u+t]+=m[v]*e
                M[u+r][v+t]-=m[v]*e
    A=red(M);H=weight(A,m);B,C=load(F,m)
    LB=[a*b for a,b in zip(m+m[1:],B[3:]+B[:3])]
    assert LB==C and sym(H) and sym(border(H,LB,C))
    T=[sum(row[:4]) for row in A]
    assert T==[1]*3+[0]*4
    assert sum(C[:4])==0
    assert sum(row[4] for row in A)!=0  # guard against a zero test matrix
    bad=LB[:];bad[4]+=1
    assert not sym(border(H,bad,C))
    Y=X[0:4]
    g=grad(Y)
    assert all(rootnorm(Y).derivative(j)==g[j] for j in range(4))
    assert sum(grad_roots(Y))==4*rootnorm(Y)
    def factors(r):
        return [r[0]+sum(a*b for a,b in zip(t,r[1:])) for t in product([1,-1],repeat=3)]
    assert prod(factors(Y))==rootnorm([t*t for t in Y])
    r=[-sum(Y[1:])]+Y[1:]
    h=grad([a*a for a in r]);w=prod(factors(r)[1:])
    assert w and all(2*a*b==w for a,b in zip(r,h))
    assert all(2*a*a*b==a*w for a,b in zip(r,h))
    # Two independent signed cancellations on a fixed epsilon sheet.
    r=[Y[0],-Y[0],Y[1],-Y[1]]
    assert not any(grad([a*a for a in r]))
    assert all(not (a+1==0) for a in grad([a*a for a in r]))
    # The first derivative of the torque in a free core variation:
    # (C^2 a W - 1)' = C a (2 W k + C v) at s = 0, a'=0.
    W,c,a,k,v=Y+[X[4]]
    e=c*c*a*W-1;h=2*W*k+c*v
    assert 2*W*(v*c**3*a+3*W*c*c*k*a)+c*v==2*W*k*e+(1+2*W*c*c*a)*h
    return [len(w),len(rootnorm(Y)),sum(len(x) for r in H for x in r),signs(K)]
def rational(t):
    p=t['p'];n=p**2;s=t['signs'];x=t['lift'];m=[x[2],1,1,1]
    A,w=mat(s,x)
    y=[Q(1)]+[e*w[0]/(m[0]**2*w[i]) for i,e in enumerate(t['eps'],1)]
    assert mod(rootnorm(y),n)==0
    g=grad_roots(y)
    assert mod(g[0],p)
    r=[v/g[0] for v in g]
    F=[u/(mass*coord) for u,mass,coord in zip(r,m,w)]
    assert mod(sum(r),n)==0
    assert all(mod(a*a-b,n)==0 for a,b in zip(r,y))
    B,C=load(F,m)
    H=weight(A,m)
    assert sym(H)
    Delta=det(A);D=det(border(A,B,C))
    assert det(H)==prod(m)*prod(m[1:])*Delta
    assert det(border(H,C,C))==prod(m)*prod(m[1:])*D
    avg=sum(a*b for a,b in zip(m,F))/sum(m)
    Bp,_=load([a-avg for a in F],m)
    assert det(border(A,Bp,C))==D
    assert mod(Delta,n)==t['det']
    if 'Q' in t:
        assert [mod(a,n) for a in r]==t['roots']
        assert mod(Delta,p) and mod(-D/Delta,n)==t['Q']
        assert mod(D,n)!=0 and mod(D,p)==0
    else:
        assert not mod(Delta,p) and mod(D,p)
    for h in PRIMES:
        def d(M):
            return int(nmod_mat([[mod(b,h) for b in row] for row in M],h).det())
        assert d(A)==mod(Delta,h) and d(border(A,B,C))==mod(D,h)
        assert d(border(A,Bp,C))==mod(D,h)!=mod(D+1,h)
        assert d(border(H,C,C))==mod(m[0]*D,h)
    print(p,'m',x[2]%p,'lift mod p^2: minor',mod(Delta,n),'border',mod(D,n),'leading digit',mod(D,n)//p if not mod(D,p) else mod(D,p))
    return dict(p=p,m=x[2]%p,det=mod(Delta,n),border=mod(D,n),roots=[mod(a,n) for a in r])
def squares(p=0):
    K=quotient(fmpz_poly([1,0,0,0,1]),p) if p else quotient(fmpz_poly([1,0,0,0,1]))
    z=K([0,1]);one=z**0;ii=z**2;rt=z+1/z
    W=[ii**i for i in range(4)]
    Z=[1/a for a in W]
    s=cases(z)
    assert len(s)==16
    for d in [1,-1]:
        P=rt/2+d*one/4
        cubes=[rt/(4*P) if (j-i)%2 else d/(8*P) for i,j in EDGES]
        A=red(jac([1]*4,Z,W,cubes,one))
        unit(det(A))
        for e in s:
            r=[(e[i]+e[4+i]*ii)/z**i for i in range(4)]
            y=[a*a for a in r]
            assert sum(r)==0 and rootnorm(y)==0 and all(a==0 for a in grad(y))
            F=[a/b for a,b in zip(r,W)]
            B,C=load(F,[1]*4)
            assert det(border(A,B,C))==0
            # A fake independent last diagonal entry is detected.
            U=border(A,B,C);U[-1][-1]=one
            assert det(U)==det(A)!=0
    print('square: gradient zero but true signed border checked independently; changed diagonal rejected',p or 'char0')
    return 2*len(s)
def run():
    counts=formal()
    for p in PRIMES:assert formal(p)==counts
    print('symbolic gauge, weighted symmetry, gradient reconstruction, pair degeneracy PASS')
    rows=[rational(t) for t in json.loads(Path('data/coll_small.json').read_text())['witnesses']]
    for h in (0,*PRIMES):assert squares(h)==32
    return dict(held=PRIMES,terms=counts,rows=rows,squares=32)
if __name__=='__main__':
    assert __debug__
    out=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')

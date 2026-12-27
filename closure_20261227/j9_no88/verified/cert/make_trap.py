"""Eliminant of a necessary triple of cubed distances of parallel edges in A.
Every division in the construction of the four polynomials is exact over Z.
"""
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpz,fmpz_mat
from functools import lru_cache
from pathlib import Path
from time import perf_counter as now
import subprocess,sys,json
from operator import mul
def four(H,F,G,V):
    # determinant of multiplication by (u+G+V)^3-27GVu modulo (u-H-F)^3-27HFu
    def coef(s,p):return (3*s,3*s**2-27*p,s**3)
    A,B,C=coef(-H-F,H*F)
    a,b,c=coef(G+V,G*V)
    M=a-A;N=b-B;P=c-C
    Y=-M*C;Z=P-M*B;W=N-M*A
    D=-C*W;E=Y-B*W;J=Z-A*W
    return P*(Z*J-E*W)-Y*(N*J-E*M)+D*(N*W-Z*M)
def original(b,t):
    D=[t-1+b,t+1-b,t**2+t**3-b,t**2-t**3+b]
    numer=[b**2*t**2]*2+[b**2*t**4]*2
    rows=[[t+1,-1,-t,0,t*(t+1)],[1,t-1,0,-t,-t*(t-1)],[t,0,1-t,-1,t*(t-1)],[0,-t,-1,t+1,t*(t+1)]]
    return D,numer,rows
def components(b,t):
    D,numer,rows=original(b,t)
    for j,row in enumerate(rows):
        K=[k for k,l in enumerate(row[:4]) if l!=0]
        assert len(K)==3
        den=D[K[0]]**2*D[K[1]]**2*D[K[2]]**2
        V=[row[k]**3*numer[k]*(den//D[k]**2) for k in K]
        H=row[-1]**3*den
        yield [H]+V
@lru_cache(None)
def forms():
    U=fmpz_mpoly_ctx.get(('b','t'))
    b,t=U.gens()
    L=[]
    for j,row in enumerate(components(b,t)):
        h=t**(21 if j<2 else 27)*(t+(1 if j in [0,3] else -1))**9
        a=four(*row)
        T=a//h
        assert h*T==a and T.degrees()==(54,114 if j<2 else 144)
        L.append(T)
    # Check exact quotient resultants at integer values by a different 6x6 computation.
    for v,w in [(-2,4),(2,-7),(17,5)]:
        if v==0 or w==1 or w==-1:continue
        D,_,_=original(v,w)
        if 0 in D:continue
        for j,(h,f,g,a) in enumerate(components(v,w)):
            x=fmpz_poly([0,1])
            e=(x-h-f)**3-27*h*f*x
            h2=(x+g+a)**3-27*g*a*x
            assert e.resultant(h2)==four(h,f,g,a)
            assert L[j](v,w)*w**(21 if j<2 else 27)*(w+(1 if j in (0,3) else -1))**9==four(h,f,g,a)
    return L
def norm(f):return sum(abs(int(a)) for a in f.coeffs())
def prime_list(N):
    p=2**30+1
    while True:
        p-=N
        if not fmpz(p).is_prime() or pow(2,N,p)==1:continue
        a=2
        while pow(a,(p-1)//2,p)==1:a+=1
        w=pow(a,(p-1)//N,p)
        assert pow(w,N//2,p)==p-1
        yield p,w
def settings():
    f,g=forms()[:2]
    X=12312;N=16384
    B=(norm(f)*norm(g))**54
    Q=1;lst=[];it=prime_list(N)
    while Q<=2*B:
        p,w=next(it);lst.append((p,w));Q*=p
    assert len({p for p,w in lst})==len(lst)
    held=next(it)
    return f,g,X,N,B,Q,lst,held
def integer(R):
    f,g=forms()[:2]
    for t in [-2,3,7]:
        A,B=[fmpz_poly([int(a.subs({'t':t})[i,0]) for i in range(55)]) for a in (f,g)]
        assert A.degree()==B.degree()==54
        z=A.resultant(B)
        assert z!=0 and R(t)==z and (R+1)(t)!=z
        print('integer resultant at',t,'bits',abs(int(z)).bit_length(),'+1 rejected',flush=True)
def make():
    f,g,X,N,B,Q,lst,held=settings()
    print('bound',B.bit_length(),'bits; CRT',len(lst),Q.bit_length(),'bits, hold',held,flush=True)
    lines=[f'{N} {len(lst)+1} {X}']
    for a in [f,g]:
        lines.append(str(len(a)))
        for (i,j),c in a.terms():
            assert abs(c)<2**94
            lines.append(f'{i} {j} {c}')
    lines.extend(f'{p} {w}' for p,w in lst+[held])
    tic=now()
    out=subprocess.run(['./trap_res'],input=('\n'.join(lines)+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout
    moddata=[list(map(int,line.split())) for line in out.splitlines()]
    assert len(moddata)==len(lst)+1 and all(len(a)==X+1 for a in moddata)
    print('NTT',now()-tic,flush=True)
    weights=[(Q//p)*pow(Q//p,-1,p) for p,w in lst]
    arr=[]
    for col in zip(*moddata[:-1]):
        z=sum(map(mul,weights,col))%Q
        if z>Q//2:z-=Q
        assert abs(z)<=B
        arr.append(z)
    assert [z%held[0] for z in arr]==moddata[-1]
    R=fmpz_poly(arr)
    integer(R)
    assert R.degree()<=X and R!=0
    x=fmpz_poly([0,1])
    A=R;factors=[]
    for a in [0,1,-1]:
        h=x-a
        # Obtain an upper bound for the multiplicity modulo a small auxiliary prime.
        from flint import nmod_poly
        p=1000000009
        C=nmod_poly([int(r)%p for r in A],p)
        assert C
        h0=nmod_poly([-a%p,1],p);e=0
        while C(a%p)==0:C=C//h0;e+=1
        H=h**e
        B0=A//H
        assert B0*H==A and B0(a)!=0
        A=B0
        factors.append(e)
    print('degree',R.degree(),'multiplicities',factors,'remaining',A.degree(),'bits',max(abs(int(z)).bit_length() for z in A))
    obj=dict(bound_bits=B.bit_length(),crt_bits=Q.bit_length(),count=len(lst),held=held[0],factors=factors,remaining=list(map(int,A)))
    Path('data/trap.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
    print('full CRT and held-out reconstruction PASS',now()-tic)
if __name__=='__main__':
    assert __debug__
    make()

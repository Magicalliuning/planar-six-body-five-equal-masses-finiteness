from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_poly
from itertools import permutations,product,combinations
from time import perf_counter
ctx=fmpz_mpoly_ctx.get(('v','u'))
v,u=ctx.gens()
edges=list(combinations(range(4),2))
def orbits():
    out=set()
    for tail in product([1,-1],repeat=5):
        s=(1,)+tail
        e=dict(zip(edges,s))
        e.update({(j,i):-x for (i,j),x in list(e.items())})
        group=[]
        for p in permutations((1,2,3)):
            b=(0,)+p
            r=tuple(e[b[i],b[j]] for i,j in edges)
            group.append(tuple(x*r[0] for x in r))
        out.add(max(group))
    return sorted(out)
def eqs(s):
    x=[0,1,u,v]
    S=1+u+v
    D=u**2*v**2*(u-1)**2*(v-1)**2*(u-v)**2
    f=[0]*4
    for (i,j),sgn in zip(edges,s):
        gij=sgn*(D//((x[i]-x[j])**2))
        f[i]-=gij
        if i!=0:f[j]+=gij
    A=(D//u**2)*(s[1]-u**3)
    B=f[2]-f[0]-u*(f[1]-f[0])
    A2=(D//v**2)*(s[2]-v**3)
    B2=f[3]-f[0]-v*(f[1]-f[0])
    c=(A*B2-A2*B)
    G=A.gcd(B)
    d=A//G
    n=-B//G
    for linear in [v,u,u-1,v-1,u-v,S]:
        while not c%linear:
            c=c//linear
    M=n+3*d
    X=[M*z-S*d for z in x]
    V=[]
    for i in range(4):
        t=n**2 if i==0 else d**2
        for j in range(4):
            if i!=j:t*=X[j]
        V.append(t)
    g=V[0]
    for y in V[1:]:g=g.gcd(y)
    return (A,B,A2,B2,D,c,n,d,X,[z//g for z in V])
def H(U):
    return (2*sum(x**2 for x in U)-sum(U)**2)**2-64*U[0]*U[1]*U[2]*U[3]
def uni(poly):
    assert poly.degrees()[0]<=0
    return fmpz_poly([int(poly[0,i]) for i in range(poly.degrees()[1]+1)])
from flint import fmpz
import math,subprocess,sys,json
from pathlib import Path
from functools import reduce
from operator import mul
def primes(n):
    p=2**30+1
    while True:
        p-=4096
        if not fmpz(p).is_prime():continue
        a=2
        while pow(a,p//2,p)==1:a+=1
        w=pow(a,(p-1)//4096,p)
        assert pow(w,2048,p)==p-1
        yield int(p),int(w)
def norm(f):return int(sum(map(abs,f.coeffs())))
def epsof(k):return [1]+[(-1)**(k>>j&1) for j in range(3)]
def get_res(c,V):
    assert c.degrees()==(9,9) and all(a.degrees()==(32,38) for a in V)
    vec=[norm(a) for a in V]
    B=(2*sum(x*x for x in vec)+sum(vec)**2)**2+64*math.prod(vec)
    B=norm(c)**128*B**9
    T=1;lst=[];roots=primes(4096)
    while T<=2*B:
        p,w=next(roots)
        lst.append((p,w));T*=p
    print('bits',B.bit_length(),T.bit_length(),'primes',len(lst),flush=True)
    held=next(roots)
    inp=[]
    for a in [c]+V:
        inp.append(str(len(a)))
        for (i,j),f in a.terms():
            assert abs(int(f))<2**62
            inp.append(f"{i} {j} {f}")
    inp.append(str(len(lst)+1))
    for p,w in lst+[held]:inp.append(f"{p} {w}")
    out=subprocess.run(['./coll_res'],input=('\n'.join(inp)+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout
    data=[list(map(int,line.split())) for line in out.splitlines()]
    assert len(data)==(len(lst)+1)*8 and all(len(a)==2521 for a in data)
    crt=[(T//p)*pow(T//p,-1,p) for p,w in lst]
    val=[]
    for i in range(8):
        r=[]
        for col in zip(*(data[i:-8:8])):
            a=sum(map(mul,crt,col))%T
            if a>T//2:a-=T
            assert abs(a)<=B
            r.append(a)
        assert [x%held[0] for x in r]==data[-8+i]
        val.append(fmpz_poly(r))
    return val,held[0],B.bit_length(),T.bit_length(),len(lst)
def test_exact(c,V,r):
    # Independently evaluate actual Sylvester resultants over Z, off the NTT grids.
    for a in [-2,3]:
        def spec(G):
            return fmpz_poly([int(G.subs({'u':a})[i,0]) for i in range(G.degrees()[0]+1)])
        C=spec(c);W=[spec(w) for w in V]
        assert C.degree()==9
        for i,P in enumerate(r):
            h=H([e*w for e,w in zip(epsof(i),W)])
            assert C.resultant(h)*C.leading_coefficient()**(128-h.degree())==P(a),'integer residual'
def make(ix,info=False):
    s=orbits()[ix]
    A,B,A2,B2,D,c,n,d,X,V=eqs(s)
    T=perf_counter()
    rs,h,b,t,r=get_res(c,V)
    test_exact(c,V,rs)
    print('done',ix,'held',h,'elapsed',perf_counter()-T,flush=True)
    path=Path('data')/f'coll{ix}.json'
    path.write_text(json.dumps(dict(orbit=s,held=h,bits=b,crt_bits=t,count=r,resultants=[list(map(int,P)) for P in rs]),separators=(',',':'))+'\n')
    if info:
        for k,P in enumerate(rs):
            print(ix,k,P.degree(),[(a.degree() if a.degree()>3 else a,e) for a,e in P.factor_squarefree()[1]],flush=True)
    return rs
if __name__=='__main__':
    for ix in map(int,sys.argv[1:]):make(ix,True)

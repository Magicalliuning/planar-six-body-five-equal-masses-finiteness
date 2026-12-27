"""Complete algebraic-closure fibers on the three-spoke parameter chart."""
from bproject import *
from bside import sec_system
from itertools import product
from functools import lru_cache
from projection import code
from pathlib import Path
import json,sys

def coeffs(f):
    return [int(x) for x in f]
def extension(p,f):
    ff=fmpz_mod_poly_ctx(p)(coeffs(f))
    assert ff.is_irreducible()
    K=fq_default_ctx(p,modulus=ff,fq_type="FQ_NMOD",check_modulus=False)
    assert ff.degree()==K.degree()
    return K,fq_default_poly_ctx(K)
def factors(p,P):
    h,L=P.factor()
    V=nmod_poly([int(h)],p)
    for a,n in L:V*=a**n
    assert V==P
    return sorted(L,key=lambda fe:(fe[0].degree(),coeffs(fe[0])))
def fiber_y(terms,K,R):
    D=max(j for i,j,z in terms)
    M=max(i for i,j,z in terms)
    arr=[[0]*(M+1) for _ in range(D+1)]
    for i,j,z in terms:arr[j][i]=z
    return R([K(z) for z in arr])
def fiber_t(F,b,c,K,R,p):
    u=[K(1)];v=[K(1)]
    for _ in range(16):u.append(u[-1]*b);v.append(v[-1]*c)
    G=[]
    for a in F:
        d=a.degrees()[3];y=[K(0) for _ in range(d+1)]
        for (_,i,j,k,_),z in a.terms():y[k]+=int(z)*u[i]*v[j]
        G.append(R(y))
    return G
def split_all(pol):
    assert not pol.is_zero()
    if pol.degree()<=0:return []
    if pol.degree()==1:return [pol.monic()]
    z,fac=pol.factor()
    assert pol.context()([z])*__import__('math').prod(f**k for f,k in fac)==pol
    return [f for f,k in fac]
def rel_extend(K,R,p,P,vals):
    """For low-degree residue fields, adjoin a root using a separating linear form."""
    if P.degree()==1:return K,R,vals,-P[0]/P[1]
    if K.degree()==1:
        f=nmod_poly([int(z.to_list()[0]) for z in P],p)
        L,S=extension(p,f)
        return L,S,[L(int(a.to_list()[0])) for a in vals],L.gen()
    # flatten F_p[b,z] by taking resultants over b, with norm in z.
    C=nmod_mpoly_ctx.get(('b','z'),p)
    b,z=C.gens();U=K.modulus()
    M=sum((int(x)*b**i for i,x in enumerate(U)),C.constant(0))
    for shift in range(10):
        T=sum(sum(int(x)*b**i for i,x in enumerate(v.to_list()))*(z-shift*b)**j for j,v in enumerate(P))
        N=M.resultant(T,0)
        f=monic_n(nmod_poly([int(N[0,i]) for i in range(N.degrees()[1]+1)],p))
        if f.degree()!=P.degree()*K.degree() or f.gcd(f.derivative()).degree():continue
        L,S=extension(p,f)
        mat=[L(0)]*(T.degrees()[0]+1)
        for (i,j),x in T.terms():mat[i]+=int(x)*L.gen()**j
        cut=S(mat).gcd(S(coeffs(U)))
        assert cut.degree()==1
        r=-cut[0]/cut[1]
        cv=lambda x:S(coeffs(x.to_list()))(r)
        root=L.gen()-shift*r
        assert S([cv(v) for v in P])(root)==0
        return L,S,[cv(x) for x in vals],root
    raise AssertionError(('flat extension',P.degree(),K.degree()))
def unpack(a):
    return list(map(int,a.to_list()))
def root_data(K,b,c,t):
    return [coeffs(K.modulus()),unpack(b),unpack(c),unpack(t)]
def read_side(p,ix):
    obj=json.loads(Path(f"data/bside{p}.json").read_text())
    g,_=sec_system(ix)
    return [[(i,j,int(x)%p) for (_,i,j,_,_),x in g.terms()]],nmod_poly(obj[str(ix)],p)
def solve_proj(p,which):
    F,_,_=bsystem()
    if which:
        A,P=read_side(p,which)
    else:
        obj=json.loads(Path(f"data/bs{p}.json").read_text())
        A,P=obj['A'],nmod_poly(obj['P'],p)
    out=[]
    fac=factors(p,P)
    print('case',which,'degree',P.degree(),'factors',[a.degree() for a,e in fac],flush=True)
    for f,mult in fac:
        K,R=extension(p,f)
        b=K.gen()
        G=[fiber_y(Y,K,R) for Y in A]
        g=G[0]
        for y in G[1:]:g=g.gcd(y)
        assert not g.is_zero(),('vertical',f)
        roots=split_all(g)
        print('  b',f.degree(),'c',g.degree(),[z.degree() for z in roots],flush=True)
        for y in roots:
            L,S,(b1,),c=rel_extend(K,R,p,y,[b])
            if c==0:continue
            s=1-3*b1+3*c
            h=b1**3-3*b1*c+3*c**2
            G1=(b1**2-2*c)*s-3*c**2
            G2=-2*s**3+9*s*h-27*c**3
            if which==0 and G1*G2==0:continue
            if which!=0:assert [G1,G2][which-1]==0
            F0,F1,F2=fiber_t(F,b1,c,L,S,p)
            r=F0.gcd(F1).gcd(F2)
            if r.is_zero():raise AssertionError(('T free',f.degree(),y.degree(),str(b1),str(c)))
            for cut in split_all(r):
                U,W,(b2,c2),t=rel_extend(L,S,p,cut,[b1,c])
                ss=1-3*b2+3*c2
                hh=b2**3-3*b2*c2+3*c2**2
                total=3-t*ss
                q=1-t*ss+t**2*hh-t**3*c2**3
                if t*total*q==0:continue
                e=3-2*t*ss+t**2*hh
                dc=total**2*e**2-4*e**3-4*total**3*q-27*q*q+18*total*e*q
                iso=dc*(-2*total**3-e*total-q)==0
                par=(total*e-q)==0
                label=('SQ' if par else 'ISO') if iso else ('PAR' if par else 'ASY')
                print('   hit',label,U.degree(),flush=True)
                out.append([label,*root_data(U,b2,c2,t)])
    Path(f'data/bs_fiber{p}_{which}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('hit degrees',[(k,sum(len(f)-1 for a,f,*_ in out if a==k)) for k in ['ISO','SQ','PAR','ASY']])
if __name__=='__main__':
    for ix in sys.argv[2:]:solve_proj(int(sys.argv[1]),int(ix))

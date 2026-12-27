"""Additional equal-mass-core checks: vanishing spoke sum, symmetric reductions, and torque."""
from bcheck import (extension,recover,symmetric_lifts,labelof,quad_factory,star_eqs)
from common88 import coords,response,torqueB,symmat,EDGES
from algebra import unit
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx,fmpz_poly,nmod_poly,fmpz
from itertools import permutations,combinations
from pathlib import Path
from collections import Counter
import json,sys
def small_chart():
    C=fmpz_mpoly_ctx.get(('b','c'));b,c=C.gens()
    forms=[]
    for f in star_eqs(0,1):
        # Here x_i = d_0i, l=0, L=1. Raw unscaled spokes are used.
        a=f.subs({'t':1})
        assert not any(h or z or m for (h,i,j,z,m),x in a.terms())
        A=C.from_dict({(i,j):int(x) for (_,i,j,_,_),x in a.terms()})
        for t in [b,c]:
            while not A%t:A=A//t
        forms.append(A)
    def project(F,p=0):
        out=[]
        for A,B in combinations(F,2):
            y=A.resultant(B,0)
            assert y and y.degrees()[0]==0
            w=[int(y[0,j]) for j in range(y.degrees()[1]+1)]
            out.append(nmod_poly(w,p) if p else fmpz_poly(w))
        return out
    Z=project(forms)
    x=fmpz_poly([0,1]);target=x**9*(x-1)**57
    g=Z[0].gcd(Z[1]).gcd(Z[2])
    assert not g%target and (g//target).degree()==0
    assert [z.degree() for z in Z]==[213,183,171]
    print('spoke sum zero: exact Z[c] projection degrees 213,183,171; gcd up to content c^9(c-1)^57')
    info=[]
    for p in (1000000009,1000000033,1000000007,1000000087):
        assert fmpz(p).is_prime()
        D=nmod_mpoly_ctx.get(('b','c'),p)
        F=[D.from_dict({k:int(x)%p for k,x in a.terms()}) for a in forms]
        assert [a.degrees() for a in F]==[a.degrees() for a in forms]
        rows=project(F,p)
        V=[nmod_poly([int(t)%p for t in a],p) for a in Z]
        assert rows==V
        assert rows[0].gcd(rows[1]).gcd(rows[2])==nmod_poly([int(t)%p for t in target],p)
        V[0]+=1
        assert V!=rows
        info.append([p,*[v.degree() for v in rows]])
        print('spoke sum chart',p,'all coefficient residuals; determinant +1 rejected')
    return info

def classify(p):
    rows=sum([json.loads(Path(f'data/bs_fiber{p}_{j}.json').read_text()) for j in range(3)],[])
    counts=Counter()
    for row in rows:
        label,f,bb,cc,tt=row
        if label=='ASY':continue
        K,R=extension(p,nmod_poly(f,p))
        b,c,t=K(bb),K(cc),K(tt)
        r,ds,one=recover(K,R,b,c,t)
        assert labelof(K,b,c,t)==label
        symmetric_lifts(r,ds,one)
        S=sum(1-x for x in ds[:3])
        v=[one]+[(d-1)/S for d in ds[:3]]
        M=symmat(r);D=symmat(ds)
        def valid(pi):
            scale=M[pi[0]][pi[1]]
            return (all(v[pi[i]]==v[i] for i in range(4))
                and all(D[pi[i]][pi[j]]==D[i][j] and M[pi[i]][pi[j]]==scale*M[i][j] for i,j in EDGES))
        perms=[pi for pi in permutations(range(4)) if pi!=(0,1,2,3) and valid(pi)]
        pair=any(all(i!=pi[i] and pi[pi[i]]==i for i in range(4)) for pi in perms)
        triple=any(all(pi[pi[pi[i]]]==i for i in range(4)) for pi in perms)
        assert not (pair and triple)
        if pair:assert label=='SQ';key='two pairs'
        elif triple:assert label=='ISO';key='triple, W=0'
        else:
            assert label in ('PAR','ISO')
            Z,W=coords([1]*4,r,lambda d:quad_factory(d,one))
            for s in Z+W:unit(s)
            L,det=response([1]*4,Z,W,ds,4)
            unit(det)
            H,norms=torqueB(W,L,unit)
            assert len(norms)==7
            key=label+' nonzero'
        # A single changed, normalized cubed inverse distance violates the rank-one relation.
        assert all(1-w==-S*v[i]*v[j] for w,(i,j) in zip(ds,EDGES))
        assert 1-(ds[0]+1)!=-S*v[0]*v[1]
        counts[key]+=len(f)-1
    assert counts=={'two pairs':6,'triple, W=0':2,'ISO nonzero':37,'PAR nonzero':18}
    print('symmetric residue checks',p,dict(counts),'PASS: Jacobians, torque, altered cubed distance rejected')
    return counts
if __name__=='__main__':
    assert __debug__
    out={'zero_sum':small_chart(),'symmetric':{p:classify(p) for p in (1000000009,1000000033)}}
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(out,sort_keys=True)+'\n')

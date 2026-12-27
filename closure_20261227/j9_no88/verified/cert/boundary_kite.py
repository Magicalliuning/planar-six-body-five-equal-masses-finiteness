"""Exceptional projected fibers. Work over Q[x]/f first, then over its complete reductions."""
from verify_kite import *
from functools import lru_cache
@lru_cache(None)
def boundaries():
    return tuple(z for z,k in geometry()[-1].factor()[1] if z.degrees()[0]>0)
@lru_cache(None)
def sat(ff):
    J=fmpz_poly(list(ff));C=geometry()[0];K=quotient(J)
    c=monic(specialize(C,K))
    assert c
    old=len(c)-1
    X=fmpz_poly([0,1])
    for z in boundaries():
        # Filter with exact integer projection. The actual strip is over the characteristic-zero field.
        F=C.resultant(z,0)
        f=fmpz_poly([int(F[0,i]) for i in range(F.degrees()[1]+1)])
        if not f%J:c=strip(c,specialize(z,K))
    if J==2*X**2-1:
        # Precisely y=1 at x^2=1/2 is the square class handled at order four.
        assert eval1(c,K(1))==0
        c=strip(c,[-K(1),K(1)])
    print('sat',J.degree(),str(J)[:26],old,len(c)-1,flush=True)
    return monic(c)
def check(ix,p):
    H=kite_H(*cases()[ix])
    R=read(ix)
    X=fmpz_poly([0,1]);special=[]
    f=squarefree(R)
    for part in small():
        if not f%part:
            f=f//part
            special.append(part)
    assert f==simple(ix)
    out=[]
    for J in special:
        if not (X*(X**3-1))%J:continue
        if J.degree()>8:
            # A common root of C and a forbidden z exists in characteristic zero.
            # If that root is unique in the residue field and simple for C,
            # it is the only possible lift of this residue to C.
            C=geometry()[0]
            K=quotient(J,p);x=K([0,1])
            c=monic(specialize(C,K,p));assert len(c)==23
            h=rem(specialize(H,K,p),c);g=gcd(c,h)
            if len(g)>1:
                assert len(g)==2
                y=-g[0]
                unit(eval1([i*a for i,a in enumerate(c)][1:],y))
                found=False
                for z in boundaries():
                    if eval1(specialize(z,K,p),y)!=0:continue
                    F=C.resultant(z,0)
                    f=fmpz_poly([int(F[0,i]) for i in range(F.degrees()[1]+1)])
                    if f%J:continue
                    assert gcd(c,specialize(z,K,p))==g
                    found=True;break
                assert found,('unexplained',ix,J.degree())
                print('simple forbidden lift',ix,J.degree(),p,flush=True)
            out.append([J.degree(),22,len(g)-1])
            continue
        G=sat(tuple(map(int,J)))
        K=quotient(J,p);x=K([0,1])
        c=modmap(G,K,p)
        assert len(c)==len(G)
        if len(c)<=1:continue
        h=rem(specialize(H,K,p),c)
        g=gcd(c,h)
        if len(g)>1:
            print('remaining',ix,J.degree(),str(J)[:55],len(g)-1,flush=True)
            assert len(g)==2
            y=-g[0]
            assert eval1(c,y)==0 and eval1(h,y)==0
            phys(x,y,ix)
        out.append([J.degree(),len(c)-1,len(g)-1])
    print('boundary pass',ix,p,out,flush=True)
    return out
if __name__=='__main__':
    for ix in map(int,sys.argv[1:]):
        D={p:check(ix,p) for p in (1000000009,1000000033)}
        Path(f'data/kb{ix}.json').write_text(json.dumps(D)+'\n')

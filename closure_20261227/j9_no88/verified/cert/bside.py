from bproject import *
def sec_system(which):
    F,G,big=bsystem()
    w,b,c,L,m=F[0].context().gens()
    s=1-3*b+3*c;B=b**3-3*b*c+3*c**2
    g=(b*b-2*c)*s-3*c*c if which==1 else -2*s**3+9*s*B-27*c**3
    # L=(3-t)/s. On g=0 the lowest l terms in t vanish.
    ell=2
    import math
    new=[]
    for f in F:
        t=L
        coeff=[f.context().from_dict({(0,i,j,0,0):a for (_,i,j,k,_),a in f.terms() if k==q}) for q in range(11)]
        gr=sum(a*s**(10-j)*(3-t)**j for j,a in enumerate(coeff))
        lo=f.context().from_dict({k:r for k,r in gr.terms() if k[3]<ell})
        assert not lo%g
        z=(gr-lo)//(t**ell)
        new.append(z)
    return g,new
def normc(A,g,p):
    # compute resultant up to unit wrt the quadratic g(c) with constant leading coefficient
    def pols(F):
        x,y=F.degrees()
        z=[[0]*(x+1) for i in range(y+1)]
        for (i,j),v in F.terms():z[j][i]=int(v)%p
        return [nmod_poly(a,p) for a in z]
    C,B,k=pols(g);assert k.degree()==0
    C*=pow(int(k[0]),-1,p);B*=pow(int(k[0]),-1,p)
    a=b=nmod_poly([],p)
    for z in pols(A)[::-1]:a,b=z-C*b,a-B*b
    return a*a-a*b*B+b*b*C
def secondary(p):
    out={}
    for ix in (1,2):
        g,F=sec_system(ix)
        print('secondary',ix,[a.degrees() for a in F])
        R=grid(F,p,(3,2,1))
        B=R[0].context()
        G=B.from_dict({(i,j):int(a)%p for (_,i,j,_,_),a in g.terms()})
        u,v,w=[normc(H,G,p) for H in R]
        Q=u.gcd(v).gcd(w)
        print('common',Q.degree(),[a.degree() for a in [u,v,w]])
        assert Q
        if Q.degree()>0: print('fac',[(f.degree(),e,str(f)[:75]) for f,e in Q.factor()[1]])
        out[ix]=list(map(int,sqf(Q)))
    Path(f'data/bside{p}.json').write_text(json.dumps(out)+'\n')
    return out
if __name__=='__main__':
    for p in sys.argv[1:]:secondary(int(p))

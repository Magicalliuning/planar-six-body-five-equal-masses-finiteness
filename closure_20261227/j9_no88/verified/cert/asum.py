"""A distinct spoke cubes with d01+d02+d03=0. No real-point or rank assumptions."""
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_mpoly_ctx,nmod_poly,fmpz,fmpz_mat
from itertools import combinations,product
from bcheck import extension,factors,cubic_root
from common88 import coords,quad_factory,EDGES,symmat,rootnorm
from algebra import unit,quotient,monic,gcd,specialize,eval1
from pathlib import Path
import sys,json,math
def forms():
    C=fmpz_mpoly_ctx.get(('w','z','c'))
    w,z,c=C.gens()
    h=1-c
    Q=z+h**3
    S=3*h
    F=w**3+z*w-z*c
    q=w+h
    P=w**2-h*w+z+h*h
    assert q*P%F==Q
    N=-(z*q+S*w*(w+c*h))
    J=N**3%F
    T=(z*c**6*Q**2*P-J*q**2)%F
    def vec(X):
        return [C.from_dict({(0,j,k):v for (i,j,k),v in X.terms() if i==l}) for l in range(3)]
    X,Y,Z=[vec(J*w**i%F) for i in range(3)]
    T=vec(T)
    def det(X,Y,Z):return sum(X[i]*(Y[(i+1)%3]*Z[(i+2)%3]-Y[(i+2)%3]*Z[(i+1)%3]) for i in range(3))
    D=det(X,Y,Z)
    a=det(T,Y,Z);b=det(X,T,Z);g=det(X,Y,T)
    e=4*D*(a-h*b)-b*b
    bad=z*c*Q*S*D*b*(S*b+6*D*Q)*(4*z+27*c**2)
    assert all((D*T[i]-X[i]*a-Y[i]*b-Z[i]*g)==0 for i in range(3))
    assert not g%z**3 and not e%(z**6*c**6*Q**2)
    M=fmpz_mpoly_ctx.get(('z','c'))
    def drop(F):
        assert F.degrees()[0]==0
        return M.from_dict({(i,j):int(v) for (_,i,j),v in F.terms()})
    return list(map(drop,[g//z**3,e//(z**6*c**6*Q**2),bad,b*S,2*D*Q]))
def special(f,n,d):
    a,b=f.degrees()
    return fmpz_poly([sum(int(f[i,j])*n**j*d**(b-j) for j in range(b+1)) for i in range(a+1)])
def detcheck(F,A,B):
    for t in (-2,3,7,12,23):
        a=special(A,t,1);b=special(B,t,1)
        M=fmpz_mat(26,26)
        for i in range(17):
            for j in range(10):M[i,i+j]=a[9-j]
        for i in range(9):
            for j in range(18):M[i+17,i+j]=b[17-j]
        assert M.det()==F(t),'integer determinant'
def project(A,B,bad):
    assert A.degrees()==(9,32) and B.degrees()==(17,54)
    r=A.resultant(B,0)
    assert r.degrees()==(0,552)
    F=fmpz_poly([int(r[0,i]) for i in range(553)])
    detcheck(F,A,B)
    try:detcheck(F+1,A,B)
    except AssertionError as exc:assert str(exc)=='integer determinant'
    else:raise AssertionError('tamper')
    x=fmpz_poly([0,1])
    H=(x-4)**24*(4*x-1)**24*(2*x+1)**60*x**138*(x-1)**222
    J=F//H
    assert J*H==F
    J=J//J.content()
    if J.leading_coefficient()<0:J=-J
    assert J.degree()==84 and J.leading_coefficient()==2**52 and J.gcd(J.derivative()).degree()==0
    for n,d in [(4,1),(1,4),(-1,2)]:
        a,b,h=[special(Y,n,d) for Y in [A,B,bad]]
        V=a.gcd(b)
        assert V and V.degree()>0 and not h%V
        print('excluded c',n,d,'common divisor in forbidden locus',str(V))
    print('integer 26x26 determinants and altered constant rejected, primitive projection degree 84')
    return J,F
def setup(p,J,F,polys):
    assert fmpz(p).is_prime()
    A,B,bad,m,n=polys
    M=nmod_mpoly_ctx.get(('z','c'),p)
    def modpoly(F):return M.from_dict({k:int(v)%p for k,v in F.terms()})
    a,b=modpoly(A),modpoly(B)
    assert a.degrees()==A.degrees() and b.degrees()==B.degrees()
    R=a.resultant(b,0)
    assert R.degrees()==(0,552)
    assert [int(R[0,j]) for j in range(553)]==[int(c)%p for c in F]
    K=quotient(J,p)
    h=monic(specialize(A,K,p));s=monic(specialize(B,K,p))
    assert len(h)==10 and len(s)==18
    g=gcd(h,s);assert len(g)==2
    z=-g[0]
    assert eval1(h,z)==eval1(s,z)==0
    val=lambda H:eval1(specialize(H,K,p),z)
    unit(val(bad))
    mass=val(m)/val(n)
    print('p',p,'coefficient replay and linear fiber PASS')
    return z.a,mass.a
def split(K,R,z,c):
    P=R([-z*c,z,K(0),K(1)])
    roots=P.roots()
    if roots:
        w=roots[0][0]
        d=-4*z-3*w*w
        if d.is_square():h=d.sqrt()
        else:
            h=quad_factory(d,K(1))
            w=h*0+w
    else:
        assert P.is_irreducible()
        w=cubic_root(K,R,P)
        h=(-z*z*(4*z+27*c*c)).sqrt()/(3*w*w+z)
    return [w,(-w+h)/2,(-w-h)/2]
def checkone(p,f,Z,U):
    K,R=extension(p,f)
    c=K.gen();z=K(list(map(int,Z)));mu=K(list(map(int,U)))
    w=split(K,R,z,c)
    one=w[0]*0+1
    assert sum(w)==0 and math.prod(w)==z*c and sum(a*b for a,b in combinations(w,2))==z
    assert all(t**3+z*t-z*c==0 for t in w)
    h=1-c;S=3*h;q=[t+h for t in w]
    assert sum(q)==S and math.prod(q)==z+h**3
    for t in [mu,mu+3,S,z,c,*w,*q]:unit(t)
    ratios=[(w[0]/t)**2 for t in w]
    cubes=[c-t for t in w]
    for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:
        P=q[i]*q[j]
        N=-(z*q[k]+S*w[k]*(w[k]+c*h))
        ratios.append(w[0]**2*N/(P*z*c**2))
        cubes.append(1+mu*P/S)
    for r,d in zip(ratios,cubes):
        assert r**3*d**2==cubes[0]**2
        unit(r);unit(d)
    m=[one*mu,1,1,1]
    zz,ww=coords(m,ratios,lambda d:quad_factory(d,one))
    for v in (zz,ww):
        for a in v:unit(a)
        assert sum(x*y for x,y in zip(m,v))==0
        assert S*v[0]==sum(x*y for x,y in zip(q,v[1:]))
        for i,row in enumerate(symmat(cubes)):
            assert sum(m[j]*row[j]*(v[i]-v[j]) for j in range(4))==(mu+3)*v[i]
    for e in product((1,-1),repeat=3):
        unit(rootnorm([s*a*a/x for s,a,x in zip((1,)+e,m,ww)]))
    assert (ratios[1]+1)!=ratios[1] and any((x+1)**3*d*d!=cubes[0]**2 for x,d in zip(ratios,cubes))
    return f.degree()
def run():
    polys=forms()
    J,F=project(*polys[:3])
    out={}
    for p in (1000000007,1000000009):
        Z,U=setup(p,J,F,polys)
        j=nmod_poly([int(t)%p for t in J],p)
        assert j.degree()==84 and j.gcd(j.derivative()).degree()==0
        V=[]
        for f,mult in factors(p,j):
            assert mult==1
            V.append(checkone(p,f,Z,U))
            print('  checked',p,f.degree(),'coordinates, distance and force, eight H units')
        assert sum(V)==84
        out[p]=V
        print('PASS',p,'both orientations and tamper')
    return dict(J=list(map(int,J)),degrees=out)
if __name__=='__main__':
    assert __debug__
    v=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(v)+'\n')

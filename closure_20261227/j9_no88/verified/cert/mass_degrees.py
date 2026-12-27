"""Frobenius witnesses for the two Galois orbits of the ASY first torque."""
from compact_inv import inp
from common88 import EDGES,quad_factory,coords,symmat,rootnorm
from flint import fmpz,nmod,nmod_poly
from itertools import permutations,product
from pathlib import Path
import sys,math,json
# Two disjoint sets of witnesses. Each entry (prime, simple residual s).
TESTS=[
 [(1000020283,861229003),(1000020523,774229548),(1000020991,427134160),(1000027183,142303590),(1000033591,484256254)],
 [(1000040017,112188337),(1000040059,437865691),(1000040071,342963017),(1000042321,414951739),(1000041547,449380653)],
]
LABELS=['4','31','flip','odd','cubes']
def check_non_cube(k,p):
    assert p%3==1 and pow(k,(p-1)//3,p) not in (0,1),'not a noncube'
def witness(table,label,p,s):
    assert fmpz(p).is_prime() and 0<=s<p
    F,d,H,R,Y,B=table
    def ev(f):
        value=0
        for a in reversed(list(f)):value=value*s+int(a)
        assert value%p==int(nmod_poly([int(a)%p for a in f],p)(s))
        return nmod(value,p)
    assert ev(F)==0 and ev(F.derivative())!=0
    m=ev(d);assert m!=0
    h=ev(H)/m;r=ev(R)/m;y=ev(Y)/m
    b=[ev(g)/m for g in B]
    assert h*r*y!=0
    X=nmod_poly([0,1],p)
    V=(X*X+s*X+r)**2-h*X
    assert V.degree()==4 and V.gcd(V.derivative()).degree()==0
    t=X;ds=[]
    for _ in range(4):
        t=t.pow_mod(p,V);ds.append((t-X).gcd(V).degree())
    data=dict(p=p,s=s,gcd=ds)
    if label in ['4','31']:
        assert ds==([0,0,0,4] if label=='4' else [1,1,4,1])
        return data
    assert ds==[4,4,4,4]
    v=[nmod(z,p) for z in sorted(int(t) for t,_ in V.roots())]
    assert len(v)==4 and math.prod(X-t for t in v)==V
    u=[t*t+s*t+r for t in v]
    assert all(t*t==h*a for t,a in zip(u,v)) and sum(u)==0
    q=[u[i]*u[j]/h for i,j in EDGES]
    assert sum(q)==s and all(a*(a-1)!=0 for a in q)
    R0=[]
    for j,a in enumerate(q):
        c=q[5-j];z=a+c
        assert c*a==r and (z-s)*(c-a)**2==h
        rr=(b[0]+b[1]*z+b[2]*z*z+1/(c-a))/(2*a)
        assert y*rr**3*(1-a)**2==1
        R0.append(rr)
    R1=[t/R0[0] for t in R0]
    disc=(1+R1[1]-R1[3])**2-4*R1[1]
    assert disc!=0
    leg=lambda a:pow(int(a),(p-1)//2,p)
    data['disc']=int(disc)
    flip=leg(disc)==p-1
    assert flip==(label=='flip')
    def rt(t):
        if flip:return quad_factory(t,nmod(1,p))
        w=t.sqrt()
        assert w*w==t
        return w
    Z,W=coords([nmod(1,p)]*4,R1,rt)
    M=symmat([1-a for a in q])
    for T in (Z,W):
        assert sum(T)==sum(x*z for x,z in zip(T,u))==0
        for i in range(4):
            assert T[i]!=0 and sum(M[i][j]*(T[i]-T[j]) for j in range(4))==4*T[i]
        assert rootnorm([1/x for x in T])!=0
    if flip:
        assert all(z**p==w and w**p==z for z,w in zip(Z,W))
        return data
    data['odd_counts']=sorted(sum(leg(T[0]/t)==p-1 for t in T) for T in (Z,W))
    if label=='odd':
        assert any(l%2 for l in data['odd_counts'])
        return data
    assert label=='cubes'
    witnesses={1:set(),2:set()}
    for T in (Z,W):
        if any(leg(T[0]/t)!=1 for t in T):continue
        L=[(T[0]/t).sqrt() for t in T]
        assert all(a*a*t==T[0] for a,t in zip(L,T))
        signs=[(1,*a) for a in product((1,-1),repeat=3)]
        sums=[sum(w*t for w,t in zip(L,sig)) for sig in signs]
        assert math.prod(sums)==rootnorm([T[0]/t for t in T])!=0
        for i,j in permutations(range(8),2):
            k=-(sums[i]/sums[j])**2
            assert k*sums[j]**2+sums[i]**2==0
            count=sum(a!=b for a,b in zip(signs[i],signs[j]))
            typ=min(count,4-count)
            if pow(int(k),(p-1)//3,p)!=1:witnesses[typ].add(int(k))
    assert all(witnesses.values())
    data['k']=[min(witnesses[typ]) for typ in (1,2)]
    for k in data['k']:
        check_non_cube(k,p)
        try:check_non_cube(pow(k,3,p),p)
        except AssertionError as exc:assert str(exc)=='not a noncube'
        else:raise AssertionError('cubed witness accepted')
    return data
def signs():
    # The diagonal translations form F2^4 modulo its all-ones vector.
    # Verify the two transitive sets directly before multiplying by the 69 shape indices.
    sigs=list(product((1,-1),repeat=4))
    def act(s,pi,z):
        t=tuple(s[i]*a for i,a in zip(pi,z))
        return tuple(y*t[0] for y in t)
    Set={}
    for e in [(1,1,1,-1),(1,1,-1,-1)]:
        S={(act((1,1,1,1),pi,z),act(e,pi,z),ori) for z in sigs for pi in permutations(range(4)) for ori in (0,1)}
        Set[len(S)]=S
    assert sorted(Set)==[48,64] and not Set[48]&Set[64]
    assert Set[48]|Set[64]=={(a,b,d) for a,b in permutations([w for w in sigs if w[0]==1],2) for d in [0,1]}
    return [(j,69*j,3*69*j) for j in (64,48)]
def verify():
    table=inp()
    assert len(set(p for t in TESTS for p,_ in t))==10
    ev=[]
    for group in TESTS:
        checks={}
        for label,(p,s) in zip(LABELS,group):
            row=witness(table,label,p,s)
            print(label,row)
            checks[label]=row
        ev.append(checks)
    d=signs()
    print('cycle, flip, odd signs and two noncube witnesses in each set; cubed values rejected')
    print('per parameter, global k orbit, global mass orbit',d)
    return dict(group_evidence=ev,degrees=d)
if __name__=='__main__':
    assert __debug__
    obj=verify()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(obj,separators=(',',':'))+'\n')

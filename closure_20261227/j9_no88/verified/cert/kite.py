"""Equal-spoke Orbit A. Normal elementary symmetric coordinates of the untwisted kite."""
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_poly
from algebra import *
from common88 import *
from pathlib import Path
from time import perf_counter
from itertools import product
import sys,json,math
from functools import lru_cache
ctx=fmpz_mpoly_ctx.get(('y','x'))
y,x=ctx.gens()
@lru_cache(None)
def geometry():
    E=x**3-1;Y=y**3-1
    G=(1+x*x)*y*y-x*x
    D=y*y
    # g=G/D, ab=x^2. mu=n/m, c0=N/M, 1-c0=R/M.
    n=(G-2*D)*((G+D)*Y-E*D)
    m=G*E*D
    N=G*E
    M=(G-2*D)*Y+2*E*D
    R=M-N
    assert n+3*m==(G+D)*M
    assert R==(G-2*D)*(Y-E)
    disc=G**2-4*D**2*x**2
    C=(-disc)**3*(G+D*(E-Y))**2-G**2*x**6*D**6
    P=x*x*M**2*D-G*N*M+N*N*D # D M^2(a-c0)(b-c0)
    # drop known bad factors of C
    bad=x*y*G*(G-D*2)*(G+D)*(x**3*D+G)*n*m*M*R*disc*P
    while True:
        A=bad.gcd(C)
        if A.is_constant():break
        C=C//A
    return C,E,Y,G,D,n,m,N,M,R,disc,P,bad
@lru_cache(None)
def denoms():
    C,E,Y,G,D,n,m,N,M,R,disc,P,bad=geometry()
    z=N*m**2
    # multiply U_i by common M^{-1} (z R P).
    v0=-n*n*R*P
    v3=z*P
    b0=z*R
    g=v0.gcd(v3).gcd(b0)
    v0=v0//g;v3=v3//g;b0=b0//g
    return v0,v3,b0
def kite_H(e,u):
    C,E,Y,G,D,n,m,N,M,R,disc,P,bad=geometry()
    v0,v3,b0=denoms()
    v3*=u
    # p=epsilon1 epsilon2/(M^2 D12) multiplied by the common square.
    p=b0**2*P*D*(1 if e else -1)
    j=v0+v3
    if e:
        B=e*b0*(G*M-2*N*D)
        H=((v0-v3)**2+B**2-4*p-2*j*B)**2-64*v0*v3*p
    else:
        b2=b0**2*M**2*disc
        A=(v0-v3)**2+b2-4*p
        H=(A**2+4*j**2*b2-64*v0*v3*p)**2-16*A**2*j**2*b2
    return H
def cases():
    return list(product((1,-1,0),(1,-1)))
if __name__=='__main__':
    C,*_,bad=geometry()
    print('C',C.degrees(),C.total_degree(),len(C),'bad',bad.degrees(),flush=True)
    print('C factor',[(a.degrees(),k,str(a)[:150]) for a,k in C.factor()[1]],flush=True)
    for e,u in cases():
        t=perf_counter()
        H=kite_H(e,u)
        print('H',e,u,H.degrees(),H.total_degree(),len(H),'maxbits',max(abs(int(a)).bit_length() for a in H.coeffs()),'time',perf_counter()-t,flush=True)

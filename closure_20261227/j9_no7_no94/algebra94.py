"""Universal polynomial identities used when passing to the second torque.
No point sampling. Each identity is in a polynomial ring over Z and implemented
separately from the finite-field response code and the CRT equations.
"""
from flint import fmpz_mpoly_ctx
from crt_job import guard

def gens(names):
    return fmpz_mpoly_ctx.get(names.split()).gens()

def lower():
    # k*D=-alpha and D=M*beta-Q*alpha in the rank-one correction.
    M,Q,a,b,x,y,z=gens('M Q a b x y z')
    D=M*b-Q*a
    for X,Y,Z in ((x,y,z),(y,x,z)):
        assert (Z-Y)*(D-a*(M*X-Q))==M*(Y-Z)*(a*X-b)
    # Identities BEFORE cancellation of D, N or L. Check all eliminated ties.
    D,p,q,r=gens('D p q r')
    N=D*(p-q);L=D*(p-r)
    assert N*L*(N-L)+D**2*((L-N)*p**2-L*q**2+N*r**2)==0
    for i,j,n in ((p,q,N),(p,r,L),(q,r,L-N)):
        assert (n**2-D**2*(i**2+j**2))**2-4*D**4*i**2*j**2==0
        assert 2*i*n*D==D**2*(i**2-j**2)+n**2
    print('rank-one differences and four tie equations, including D=0, OK')

def crossed():
    s,U,W,Y,X,C,A,B,u,w,p,di,dj=gens('s U W Y X C A B u w p di dj')
    # Torque with shared vertex translated. Relative coordinates on either side.
    z=s*s*(A+U);v=W+s*s*B
    assert z*W-s*s*v*U==s*s*(A*W-s*s*B*U)
    # A self-adjoint pair cancels when weighted by the two endpoint masses.
    assert W*(U-u)-U*(W-w)+w*(u-U)-u*(w-W)==0
    zz=s*s*A+X;vv=s*s*(B+Y)
    T=C**3*((z-zz)*W-s*s*(v-vv)*U)
    assert T==C**3*(-X*W+s**4*Y*U)
    tie=C*C*(z-zz)*(v-vv)-1
    assert T-C-C*tie==s*s*C**3*(2*s*s*Y*U-U*W-X*Y)
    # One cross-edge source and the first derivative of its signed inverse length.
    e=-C*C*X*W-1
    assert -C**3*X*W-C==C*e
    de=-2*C*di*X*W-C*C*X*dj
    assert W*C*de-(2*W*di+C*dj)==e*(2*W*di+C*dj)
    # d(p)/p = -3/2*(dU/U+dW/W) for p=d_ij^3.
    dp2=-3*p*(di*W+dj*U)   # 2UW*dp
    assert -(dp2*U+2*U*W*p*di)==p*U*(W*di+3*U*dj)
    assert -(dp2*W+2*U*W*p*dj)==p*W*(U*dj+3*W*di)
    print('translated cross torque, pair cancellation, source and derivative OK')

def upper():
    l,k,R,S,P,z,G,a,b,F=gens('l k R S P z G a b F')
    # Y5=1, Y6=-k/l after multiplying by e^2. Use l to clear the denominators.
    p=1-(1+l)*R
    Y5=l;Y6=-k
    W5=(p-1)*Y5+R*(Y5-Y6)
    W6=(p-1)*Y6+l*R*(Y6-Y5)
    assert W5==W6==R*(k-l*l)
    assert z*(l*Y5+Y6)+W5*G==(l*l-k)*(z-R*G)
    # The two sources give W' = i*l*d^2*V. Cube the resulting scalar.
    assert (l**2*a**4*b**2*F)**3==l**6*(a**3)**4*(b**3)**2*F**3
    # l=1. Homogeneous upper tie and the primitive phase.
    prim=k*k+k+1
    assert ((1-k)**6+27)%prim==0 and ((1+k)**3+1)%prim==0
    assert (p.subs({'l':1})**2+8*R**2)==12*R**2-4*R+1
    assert (64*R**2-(1-2*R)**2)+((1-2*R)+16*(1+2*R))*(1-2*R)==16
    # Conjugation in R with 12R^2 - 4R + 1 = 0.
    assert 4*(a+b*R)*(3*a+b-3*b*R)-(12*a*a+4*a*b+b*b)==-b*b*(12*R**2-4*R+1)
    # Norm over F where F^2=-4 (the common signed source squared).
    T=S**4*P**2*a**3
    E=(1-k)**3*(z-R*G)**3
    assert ((F**3*T+E)*(-F**3*T+E)-(64*T*T-27*(z-R*G)**6))%(F*F+4)%prim==0
    print('upper translation, unit phase, primitive phase and both scalar norms OK')

def charts():
    t,Z,m,u,b,c=gens('t Z m u b c')
    # Z=mu^3. For C2, C4a the two unit wings have W=(t^2,1).
    A=1+t*t
    for s in (1,-1):
        left=(Z*t*t+s*A*A)**2-4*t*t*A*A
        right=(Z*t*t+s*A*(1+t)**2)*(Z*t*t+s*A*(1-t)**2)
        assert left==right
    # C4b selects a mass and a unit wing, with W=(t^2,-1).
    A=t*t-1
    assert (Z*t*t+A*A)**2+4*Z*A*t*t==(Z*t*t+A*(1+t)**2)*(Z*t*t+A*(1-t)**2)
    # C2 extra root x=-u/(t*(1+t)) makes W_1*x^2=W_0.
    xn,xd=-u,t*(1+t)
    w0n,w0d=-(1+t*t)*t,u
    assert t*t*xn*xn*w0d-w0n*xd*xd==t*t*(u**3+t*(1+t*t)*(1+t)**2)
    # Force first relative phases by f0=1 and m+f1+f2=0.
    assert (c-m*m-b)**2-4*m*m*b==(m*m-b-c)**2-4*b*c
    assert (-2*m*m-(c-m*m-b))**2-4*m*m*c==(m*m-b-c)**2-4*b*c
    print('all first-torque charts, collision guard and square tests OK')

if __name__=='__main__':
    print(guard())
    lower()
    crossed()
    upper()
    charts()
    print(guard(),'ALGEBRA VERIFIED')

"""Direct small-array tests of both signs, transform order and Q+1 rejection."""
from product_check import guard,primes,root,verify,reduce_many,N
import numpy as np
from flint import nmod_poly

def small():
    print(guard(),'61-bit identity verifier smoke',flush=True)
    ps=primes(2**2850)
    vecs=[[0,1,-1,-2**k+1,2**k+1,-2**k,2**k,(1<<(k+4589))-53]
          for k in (1,63,64,65,257,3321)]
    reduced=reduce_many(vecs,ps)
    for row,vec in zip(reduced,vecs):
        for j,p in enumerate(ps):
            assert row[j].tolist()==[a%p for a in vec]
    count=0
    for p in (ps[0],ps[1],ps[-1]):
        T=nmod_poly([0,1],p)
        V=(T-1)*(T+2)
        a=T**2+2*T-7;b=3*T-5;c=-T+13
        for U in (T*(1-T),T*(1+T*T)*(T+1)**2,-T*(1+T*T)*(T+1)**2):
            Q=a**3+U*b**3+U**2*c**3-3*U*a*b*c
            polys=[a*V,b*V,c*V,V,T**0,Q,U]
            for n in (32,128,512):
                w=pow(root(p),N//n,p)
                assert pow(w,n//2,p)==p-1
                x=np.zeros((7,n),dtype='<u8')
                scratch=np.empty(n,dtype='<u8')
                for row,F in zip(x,polys):
                    row[:len(F)]=[int(t) for t in F.coeffs()]
                y=x.copy()
                hits=verify(y.ctypes.data,n,p,w,scratch.ctypes.data)
                assert n-V.degree()<=hits<n
                for i in range(n):
                    j=int(format(i,'0'+str(n.bit_length()-1)+'b')[::-1],2)
                    t=pow(w,j,p)
                    assert all(int(row[i])==int(f(t)) for row,f in zip(y,polys))
                for k in range(7):
                    y=x.copy()
                    y[k,0]=(int(y[k,0])+1)%p
                    assert verify(y.ctypes.data,n,p,w,scratch.ctypes.data)==0
                count+=1
    print(guard(),'signed import and complete evaluation order verified, examples',count,
          'rejected single-column changes',count*7,flush=True)
if __name__=='__main__':small()

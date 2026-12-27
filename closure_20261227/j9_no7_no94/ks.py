"""One-point Kronecker divisibility certificates over Z[t].

Decode the integer quotient in base B=2^(8*w), and *prove* the result:
  ||F-DQ||_infty <= bound_F + ||D||_1 ||Q||_infty < B,
  F(B)-D(B)Q(B)=0.
Comparing the lowest coefficient modulo B, then dividing by B, proves F=DQ.
GMP/ctypes uses the userland x86_64 libgmp.so.10 limb ABI.
"""
import ctypes as ct, hashlib, time, sys
from flint import fmpz_poly
from crt_job import guard
lib=ct.CDLL('libgmp.so.10')
class Z(ct.Structure):
 _fields_=[('alloc',ct.c_int),('size',ct.c_int),('d',ct.POINTER(ct.c_ulong))]
 def __init__(self):
  super().__init__();init(self)
 def __del__(self):clear(self)
 def __mul__(self,t):
  r=Z()
  if isinstance(t,int):mulsi(r,self,t)
  else:mul(r,self,t)
  return r
 def __add__(self,t):
  r=Z();add(r,self,t);return r
 def __sub__(self,t):
  r=Z();sub(r,self,t);return r
 def shl(self,t):
  r=Z();shift(r,self,t);return r
 def mods(self,p):return modui(self,p)
 def divexact(self,t):
  assert t.size
  q,r=Z(),Z()
  qr(q,r,self,t)
  if r.size:raise ValueError('nonzero integer remainder')
  return q
Zp=ct.POINTER(Z)
sz=ct.c_size_t
def func(n,*types,res=None):
 f=getattr(lib,'__gmpz_'+n);f.argtypes=types;f.restype=res;return f
init=func('init',Zp);clear=func('clear',Zp)
loadz=func('import',Zp,sz,ct.c_int,sz,ct.c_int,sz,ct.c_void_p)
mul=func('mul',Zp,Zp,Zp);mulsi=func('mul_si',Zp,Zp,ct.c_long)
add=func('add',Zp,Zp,Zp);sub=func('sub',Zp,Zp,Zp)
shift=func('mul_2exp',Zp,Zp,ct.c_ulong)
qr=func('tdiv_qr',Zp,Zp,Zp,Zp)
modui=func('fdiv_ui',Zp,ct.c_ulong,res=ct.c_ulong)
cmpz=func('cmp',Zp,Zp,res=ct.c_int)
def pack(a,w):
 n=len(a)
 assert w%8==0 and n and a[-1]
 buf=bytearray(n*w)
 sign=1 if a[-1]>0 else -1;carry=0
 for j,v in enumerate(a):
  x=sign*v-carry
  buf[j*w:(j+1)*w]=x.to_bytes(w,'little',signed=True)
  carry=int(x<0)
 assert carry==0
 z=Z();loadz(z,len(buf)//8,-1,8,-1,0,(ct.c_ubyte*len(buf)).from_buffer(buf))
 assert z.size
 z.size*=sign
 return z
def unpack(z,w,n):
 s=abs(z.size)*8
 assert w*(n-1)<=s<=n*w and s>0, (s,w,n)
 sign=1 if z.size>0 else -1
 buf=memoryview((ct.c_ubyte*s).from_address(ct.addressof(z.d.contents))).cast('B')
 out=[];carry=0
 for i in range(n):
  v=buf[i*w:(i+1)*w]
  if len(v)<w:v=bytes(v)+bytes(w-len(v))
  q=int.from_bytes(v,'little',signed=True)
  out.append(sign*(q+carry));carry=int(q<0)
 assert not carry and out[-1]
 return out
def vec(f):
 return [int(z) for z in f.coeffs()] if isinstance(f,fmpz_poly)else f
def ht(a):return max(map(abs,a))
def l1(a):return sum(map(abs,a))
def width(B):return 8*((B.bit_length()+65)//64)
def certify(A,D,w,deg,Fbound,d,verbose=False):
 if verbose:print(guard(),'KS divide MB',abs(A.size)*8//1000000,abs(D.size)*8//1000000,flush=True)
 q=A.divexact(D)
 a=unpack(q,w,deg+1)
 qmax=ht(a)
 assert Fbound+l1(d)*qmax<1<<(w*8)
 # Verify signed digit roundtrip independently of the word carry in unpack.
 z=pack(a,w);assert cmpz(q,z)==0
 if verbose:print(guard(),'KS exact',deg,'Qbits',qmax.bit_length(),'bound bits',(Fbound+l1(d)*qmax).bit_length(),'radix bits',w*8,flush=True)
 return a
def divide(f,d,verbose=False):
 a=vec(f);b=vec(d)
 H=ht(a)
 w=width(H*l1(b)*4)
 q=certify(pack(a,w),pack(b,w),w,len(a)-len(b),H,b,verbose)
 return fmpz_poly(q)
def norm3(A,U,d,verbose=False):
 aa,bb,cc=map(vec,A);d=vec(d)
 hu=l1(U);L=max(len(r)for r in (aa,bb,cc))
 H=max(ht(r) for r in (aa,bb,cc))
 B=(1+4*hu+hu*hu)*L*L*H**3
 # All mixed terms are included in the L^1/L^infty convolution estimate.
 w=width(B*l1(d)*4)
 du=len(U)-1
 assert du%3
 degree=max(3*(len(t)-1)+i*du for i,t in enumerate((aa,bb,cc)))
 def byU(z):
  # Horner in the bit radix.
  y=Z()
  for k in reversed(U):
   y=y.shl(8*w)
   if k:y=y+z*k
  return y
 if verbose:print(guard(),'KS norm deg',degree,'bound bits',B.bit_length(),'radix',w*8,flush=True)
 a,b,c=map(lambda t:pack(t,w),(aa,bb,cc))
 r=c*c*c
 if verbose:print(guard(),'cube c',flush=True)
 r=byU(r)+b*b*b
 if verbose:print(guard(),'cube b',flush=True)
 r=r-(a*b*c)*3
 if verbose:print(guard(),'abc',flush=True)
 r=byU(r)+a*a*a
 if verbose:print(guard(),'cube a',flush=True)
 del a,b,c
 q=certify(r,pack(d,w),w,degree-len(d)+1,B,d,verbose)
 return q,dict(den_degree=len(d)-1,degree=degree,norm_bound_hex=hex(B),quot_height=ht(q).bit_length(),radix_bits=w*8,identity_bound_hex=hex(B+l1(d)*ht(q)))
def test():
 import random
 rng=random.Random(42)
 for n in (1,2,3,7,11,23,271):
  for m in (1,33,61,64,110):
   def rnd():return rng.choice((-1,1))*rng.randint(1,1<<m)
   a=[rnd()for i in range(n)];b=[rnd()for i in range(n)]
   w=width(ht(a)*ht(b)*n)
   A=pack(a,w);B=pack(b,w)
   assert unpack(A,w,n)==a and unpack(B,w,n)==b
   F=fmpz_poly(a);G=fmpz_poly(b)
   assert fmpz_poly(unpack(A*B,w,2*n-1))==F*G
   assert divide(F*G,F)==G
   if n>=2:
    try:divide(F*G+1,F)
    except (AssertionError,ValueError):pass
    else:raise ValueError('tamper not rejected')
   U=[0,1,-1];V=fmpz_poly(U)
   q,_=norm3([F*G,F**2,F*G**2],U,F**3)
   assert fmpz_poly(q)==G**3+V*F**3+V**2*G**6-3*V*G*F*G**2
 print('small exact KS tests passed',guard(),flush=True)
if __name__=='__main__':test()

"""Small-prime consistency checks against the original signed lower rows.
No use for saturation, the characteristic-zero upper bound or the CRT."""
from c_system import *
from torque import lower_shapes,second,signs,pairs,product
from crt_job import guard
def candidates(lab,p):
 assert p%3==2
 cube=lambda a:a**3%p
 root=lambda a:pow(a,(2*p-1)//3,p)
 inv=lambda a:pow(a,-1,p)
 for t in range(1,p):
  B=t*t%p;C=-1 if lab=='C4b' else 1;A=(B+C)%p
  if not A or not (B-C)%p:continue
  n=((1+t)**3*(1-t) if lab=='C4b'else (1 if lab=='C4a'else -1)*A*(t+1)**2)
  m=root(n*inv(B))
  if m in [0,1]:continue
  W=[-A*inv(m)%p,B,C%p]
  if len(set(W))!=3:continue
  w=[q*inv(W[0])%p for q in W]
  M=[m,1,1]
  for X in range(1,p):
   x3=cube(X)
   Y=root((A-B*x3)*C)
   if not Y or x3==1:continue
   q=[1,x3,cube(Y)]
   r=[1,X,Y]
   U=[inv(a*b*b)for a,b in zip(w,r)]
   if len(set(U))!=3:continue
   h=sum(a*b for a,b in zip(M,U))%p;g=sum(a*b*c for a,b,c in zip(M,U,q))%p
   D=((m+2)*g-(m+sum(q[1:]))*h)%p
   N=(q[1]-q[2])*(h-g)%p;L=(1-q[2])*(x3*h-g)%p
   if D==0:
    if N or L:continue
   else:
    J=[cube(inv((U[i]-U[j])*(w[i]-w[j])))for i,j in pairs]
    a=N*inv(D)%p;b=L*inv(D)%p
    if a or b:
     s,k=(a,1)if a else (b,2)
     T=(J[0]-J[k]+s*s)*inv(2*s)%p
     if [z*z%p for z in (T,T-a,T-b)]!=J:continue
    elif len(set(J))>1:continue
   yield m,t,X,Y,w
def signed(lab,p):
 K=fq_default_ctx(p,2,'i');P=fq_default_poly_ctx(K)
 I=K(-1).sqrt()
 ks=[z for z,e in (P.gen()**3-1).roots()]
 points=[]
 for m,t,X,Y,w in candidates(lab,p):
  M=list(map(K,[m,1,1]));W=list(map(K,w))
  for shape in lower_shapes(M,W,list(map(K,[1,X,Y]))):
   U,z,S,edges=shape
   if S**p!=S or any(d**p!=d for d in edges.values()):continue
   # Test the unshifted chart and signed T=0 condition.
   v=t+1 if lab=='C4b'else t
   u=m*t*pow(t+1,-1,p)%p if lab=='C4b'else m*t%p
   C=chart(lab)
   assert (u**3-C[-1](0,0,0,v))%p==0
   assert (Y**3-C[-2](0,u,X,v))%p==0
   h=[s.sqrt().inverse()for s in W]
   a=0;b=0
   for s,g in product(signs,product((1,-1),repeat=3)):
    f=[d*(i-I*j) for d,i,j in zip(h,s,g)]
    if sum(x*y for x,y in zip(M,f))!=0:continue
    a+=1
    for k in ks:
     try:b+=not second(M,W,shape,f,K(1),k,P)
     except (ArithmeticError,AssertionError):b+=1
   assert a
   points.append((m,t,X,Y,int(S),a,b))
 return sorted(points)
def main():
 print(guard())
 for lab,ps in [('C2',[101,107,113,131,137]),('C4a',[101,107,113,131,137,149,167,173,179,191,197]),('C4b',[101,107,113,131,137,149,167,173,179,191,197])]:
  n=0
  for p in ps:
   hits=signed(lab,p);n+=len(hits)
   print(lab,p,len(hits),hits,flush=True)
  print('total',lab,n,flush=True)
if __name__=='__main__':main()

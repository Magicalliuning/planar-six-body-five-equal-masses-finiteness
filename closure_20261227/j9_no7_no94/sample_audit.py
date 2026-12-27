"""Independent decoding of the stated B4 example, and exact diagnosis of
each small-prime C row, including the cases that do not separate at p=107.
These reductions are regression checks only.
"""
from torque import *
from ast import literal_eval
def b_point():
 p=113;K=fq_default_ctx(p,6,'s')
 m=[K(1)]*3
 r=list(map(K,[1,4,10]));q=[a**3 for a in r]
 w=[q[(j+2)%3]-q[(j+1)%3]for j in range(3)]
 w=[a/w[0]for a in w]
 shape,=lower_shapes(m,w,r)
 assert shape[2]==K(103)
 n,failed=b_torque(K,m,w,shape)
 assert n==108 and not failed
 assert [r[i]/r[1]for i in (1,2,0)]==list(map(K,[1,59,85]))
 assert shape[2]*r[1]**3==K(38)
 a=sum(r)
 assert sum(r[i]*r[j]for i,j in pairs)/a**2==K(59)
 assert r[0]*r[1]*r[2]/a**3==K(35)
 print('B4 113: (1,4,10;103) -> (1,59,85;38), b=59 c=35, 108/108 excluded')
def c_points():
 summary={}
 for row in open('cregress.log'):
  if not row.startswith(('C2 ','C4a ','C4b ')):continue
  lab,p,n,hits=row.split(' ',3)
  p=int(p);hits=literal_eval(hits)
  if not hits:continue
  K=fq_default_ctx(p,2,'i')
  P=fq_default_poly_ctx(K);R=P.gen()
  I=K(-1).sqrt();ks=[a for a,b in (R**3-1).roots()]
  assert len(ks)==3
  for mu,t,x,y,S,nf,nfail in hits:
   m=list(map(K,[mu,1,1]));r=list(map(K,[1,x,y]))
   B=K(t)**2;C=K(-1 if lab=='C4b'else 1)
   w=[-(B+C)/m[0],B,C];w=[z/w[0]for z in w]
   shape,=lower_shapes(m,w,r);U,z,T,pij=shape
   assert T==K(S)
   inv=response(m,w,U,pij)
   a=0;b=0
   for s,e in product(signs,product((1,-1),repeat=3)):
    h=[(I*r0+r1)/u.sqrt()for r0,r1,u in zip(s,e,w)]
    if sum(g*v for g,v in zip(m,h))!=0:continue
    a+=1
    q=inv([r0/r1 for r0,r1 in zip(h,w)]+[K(0)]*4)
    dt=-sum(g*v*vw/u for g,v,vw,u in zip(m,h,[K(0)]+q[4:],w))/2
    G=sum(g*t0 for g,t0 in zip(m,U))+(sum(m)+3)*z
    for k in ks:
     A=R**2*(8*(1+k)**3)-(1-2*R)**2
     F=(1-2*R)**2*(T**4*dt**3)+(P([z])-R*G)**3*(1-k)**3
     H=A.gcd(F)
     assert A.degree()==2
     if H.degree()>0:
      b+=1;print('small-prime nonseparation',lab,p,mu,t,x,y,S,'phase',k,'gcd',H,flush=True)
   assert (a,b)==(nf,nfail)
   summary.setdefault(lab,[0,0,0])
   q=summary[lab];q[0]+=1;q[1]+=3*a;q[2]+=b
 print('small-prime signed rows (including balanced), phase checks and nonseparations',summary)
if __name__=='__main__':b_point();c_points()

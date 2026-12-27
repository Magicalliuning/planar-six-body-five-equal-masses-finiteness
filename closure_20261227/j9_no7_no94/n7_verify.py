"""Independent exact exceptional-fibre and projection verification for No.7.
No assumption on the success or the uniqueness of rational reconstruction.
"""
from n7_probe import *
from functools import reduce
from fractions import Fraction
def factor_data():
 out=[]
 for e,z in json.loads(Path('n7_factors.json').read_text()).items():
  H=fmpz_poly(z);a,fac=H.factor()
  assert abs(a)==1 and H==a*math.prod(T**k for T,k in fac)
  for T,k in fac:
   assert T.factor()==(1,[(T,1)])
   out.append((int(e)*k,T))
 assert len(out)==11
 return out
def modq(f,z,p):
 return sum(int(a.numerator)*pow(int(a.denominator),-1,p)*pow(z,i,p) for i,a in enumerate(f.coeffs()))%p
def linear_divide(v,r,H):
 # v represents a polynomial in c (or h) with coefficients in Q[b]/H
 assert len(v)>1
 t=v[-1];q=[t]
 for a in v[-2:0:-1]:
  t=(a+r*t)%H;q.append(t)
 assert not (v[0]+r*t)%H
 return q[::-1]
def check_reduced(fs,H):
 hits=[]
 for p in primes(2,1100000000):
  if not H.leading_coefficient()%p:continue
  for z,e in modpoly(H,p).roots():
   if e!=1:continue
   z=int(z)
   try:qs=[nmod_poly([modq(a,z,p) for a in f],p)for f in fs if f and any(f)]
   except ValueError:continue
   if not any(q.degree()==len(f)-1 for q,f in zip(qs,[r for r in fs if r and any(r)])):continue
   g=reduce(lambda x,y:x.gcd(y),qs)
   if g.degree()==0:
    hits.append((p,z));break
  if len(hits)==2:break
  assert p>1099980000,('residual',H)
 assert len(hits)==2
 return hits
def rowpoly(r,H):
 rows=[[] for i in range(int(r.degrees()[-2])+1)]
 for (_,_,i,j),a in r.terms():
  if len(rows[i])<=j:rows[i].extend([0]*(j+1-len(rows[i])))
  rows[i][j]=a
 return [fmpq_poly(z)%H for z in rows]
def at_c(f,C,H):
 v=[fmpq_poly()for i in range(int(f.degrees()[1])+1)]
 powers=[fmpq_poly([1])]
 for i in range(int(f.degrees()[3])):powers.append(powers[-1]*C%H)
 for (_,i,j,k),a in f.terms():
  v[i]+=a*powers[k].left_shift(j)
 return [z%H for z in v]
def at_h(v,d,H):
 r=fmpq_poly()
 for a in reversed(v):r=(d*r+a)%H
 return r
def check_zero():
 J,g=system(0);J=[f.subs({'c':1}) for f in J]
 R=[as_univ(f.resultant(J[3],1),2)for f in J[:3]]
 for z in (2,-3,5):
  P=[as_univ(f.subs({'b':z}),1) for f in J]
  assert all(F.degree()==t.degrees()[1]for F,t in zip(P,J))
  for j,Rj in enumerate(R):
   assert Rj(z)==P[j].resultant(P[3]) and (Rj+1)(z)!=P[j].resultant(P[3])
 for p in HELD:
  K=nmod_mpoly_ctx.get(['h','b'],p)
  pol=[K.from_dict({(i,j):int(a)%p for (_,i,j,_),a in t.terms()})for t in J]
  for i,T in enumerate(R):
   a=pol[i].resultant(pol[3],0)
   r=K.from_dict({(0,j):int(t)%p for j,t in enumerate(T.coeffs())})
   assert r==a and r+1!=a
 D=reduce(lambda a,b:a.gcd(b),R)
 assert D==D.content()*fmpz_poly([0,1])**48
 print('a=0, c=1 exact gcd:',D,'degrees',[f.degree()for f in R],'held',HELD,'eval 2,-3,5 and tamper OK',flush=True)
def check_fibres():
 print(guard());check_zero()
 rs=load7()
 for i in range(3):
  Z=get_input(i)
  assert all(not a and not k and not j for (a,k,j,l),_ in Z.term_content().terms())
 J,G=system()
 coords=json.loads(Path('n7_coordinates.json').read_text())
 for e,t in factor_data():
  H=fmpq_poly(t)
  X=fmpq_poly([0,1]);O=fmpq_poly()
  if e in (3,4,6,8):
   cr,dr=coords[str(t)]
   def cast(v):return fmpq_poly([fmpq(str(w))for w in v])
   roots=[(cast(cr),1 if e==3 else 2,cast(dr))]
  elif e==15:roots=[(O,2,None)]
  elif e==24:roots=[(O,52,None)]
  elif e==284:roots=[(O,4,None),(fmpq_poly([fmpq(1,27)]),12,None)]
  elif e==948:roots=[(X/3,24,None)]
  else:raise ValueError(e)
  T=[rowpoly(r,H)for r in rs]
  for C,ord0,d in roots:
   for _ in range(ord0):T=[linear_divide(f,C,H)for f in T]
   a=1-3*X+3*C
   b0=X**3-3*X*C+3*C**2
   disc=(a*a*b0*b0-4*b0**3-4*a**3*C**3-27*C**6+18*a*b0*C**3)%H
   if not (C*disc)%H:
    print('exception',e,'deg',t.degree(),'C',C,'order',ord0,'c*disc=0',flush=True)
    continue
   assert d is not None
   guards=[at_h(at_c(f,C,H),d,H)for f in G]
   assert not guards[1] or not guards[2]
   Z=[linear_divide(at_c(f,C,H),d,H)for f in J]
   print('exception',e,'deg',t.degree(),'order',ord0,'h-order 1','Q,S vanish?',not guards[1],not guards[2],'h coprime',check_reduced(Z,t),flush=True)
  print(' c coprime',check_reduced(T,t),flush=True)
 print('ALL FIBRES VERIFIED')
def get_input(i):
 from n7sym import get
 return get(f'r7_{i}.txt')
def audit_inputs():
 print(guard())
 J,G=system()
 RR=[get_input(i)for i in range(3)]
 for i,f in enumerate(RR):print('input',i,'deg',f.degrees(),'content',f.term_content(),flush=True)
 for a,d in [(2,3),(-3,5),(5,7)]:
  P=[as_univ(f.subs({'b':a,'c':d}),1)for f in J]
  assert all(T.degree()==t.degrees()[1]for T,t in zip(P,J))
  for j,r in enumerate(RR):
   assert r(0,0,a,d)==P[j].resultant(P[3]) and (r+1)(0,0,a,d)!=P[j].resultant(P[3])
 for p in HELD:
  K=nmod_mpoly_ctx.get(['h','b','c'],p)
  def cv(f):return K.from_dict({(i,j,l):int(k)%p for (_,i,j,l),k in f.terms()})
  fs=[cv(f)for f in J]
  for j,r in enumerate(RR):
   t=fs[j].resultant(fs[3],0)
   assert t==cv(r) and t!=cv(r)+1
   print('input',j,'held',p,'OK',flush=True)
def verify_projection():
 print(guard())
 f,g,h=load7()
 d=Path('crt7')
 md=json.loads((d/'params.json').read_text())
 audit=json.loads((d/'audit.json').read_text())
 assert digest(d/'bounded.bin')==audit['sha256_polynomial']
 R=load_poly(d/'bounded.bin')
 P=math.prod(H**k for k,H in factor_data())
 print('factor',P.degree(),P.height_bits(),'R',R.degree(),R.height_bits(),flush=True)
 from ks import divide
 Q=divide(R,P,True)
 prod=P*Q
 assert prod==R and prod!=R+1
 save_poly(d/'quotient.bin',Q)
 assert load_poly(d/'quotient.bin')==Q
 print('quotient sha256',digest(d/'quotient.bin'),flush=True)
 print('quotient',Q.degree(),Q.height_bits(),'exact',guard(),flush=True)
 for z in (2,-3,5):assert Q(z)*P(z)==R(z)
 bd=bounds(f,h)
 for p in HELD:
  assert p not in md['primes']
  a,b0=modpoly(Q,p),modpoly(P,p)
  assert a*b0==modpoly(R,p) and a*b0!=modpoly(R+1,p)
  assert a.degree()==Q.degree()
  z=evaluate(f,h,p,bd)
  assert p>bd[1]+5
  assert a.gcd(z).degree()==0 and a[0]!=0
  for j in (2,-3,5):
   sp=[modpoly(specialize(A,j),p)for A in (f,h)]
   assert all(t.degree()==A.degrees()[-2]for t,A in zip(sp,(f,h)))
   assert int(z(j))*pow(j,bd[0],p)%p==int(sp[0].resultant(sp[1]))
  print('Gauss coprime at',p,bd,z.degree(),a.degree(),flush=True)
 print('VERIFIED PROJECTION',guard(),flush=True)
if __name__=='__main__':
 for arg in sys.argv[1:]:
  dict(fibres=check_fibres,projection=verify_projection,inputs=audit_inputs)[arg]()

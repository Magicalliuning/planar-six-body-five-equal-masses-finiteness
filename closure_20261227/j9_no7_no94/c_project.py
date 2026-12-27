"""Exact removal of small parameter factors and controlled specialization.
The proposed exponents are guesses until both Kronecker identities have passed.
"""
from c_audit import *
from c_catalogue import catalogue
from c_content import to_mod
from c_ring import geth
from ks import divide,norm3
import struct
MAIN=4293230593
def gens(lab):
 rows=catalogue(lab)
 val=json.loads(Path('cdiag',lab+'_valuation.json').read_text())
 assert len(rows)==len(val)
 assert all(0<=3*j<=e and q.leading_coefficient()==1 for (q,e,c),j in zip(rows,val))
 V=math.prod(q**j for (q,e,n),j in zip(rows,val))
 D=math.prod(q**(e-3*j) for (q,e,n),j in zip(rows,val))
 return V,D
def storeQ(name,L):
 w=(max(map(abs,L)).bit_length()+8)//8
 with open(name,'wb')as fp:
  fp.write(struct.pack('<QQ',w,len(L)))
  for v in L:fp.write(v.to_bytes(w,'little',signed=True))
def evalL(L,t):
 a=0
 for v in reversed(L):a=a*t+v
 return a
def nvalue(a,b,c,u):return a**3+u*b**3+u*u*c**3-3*u*a*b*c
def readG(lab,j,p):
 if j==3 and p==MAIN:
  f=Path('crt'+lab)/f'raw/{p}.bin'
 else:f=extra(lab,j,p)
 v=np.fromfile(f,dtype='<u4').reshape(3,-1)
 assert int(v.max())<p
 return modarray(v,p)
def mod_identity(lab,Q,V,D,p):
 A=readG(lab,3,p)
 R=norm(A,p,nmod_poly(Ucoeff(lab),p))
 B=to_mod(V,p)**3*to_mod(D,p)
 assert R==Q*B and R!=(Q+1)*B
 print('verified norm quotient',lab,p,'Rdeg',R.degree(),'Ddeg',B.degree(),'Qdeg',Q.degree(),flush=True)
 return R
def polycert(lab):
 dest=Path('crt'+lab)
 print(guard(),lab,'remove proposed factors',flush=True)
 V,D=gens(lab)
 print('common and residual',V.degree(),V.height_bits(),D.degree(),D.height_bits(),flush=True)
 A=readA(lab)
 G=[divide(a,V,True)for a in A]
 co=Ucoeff(lab)
 Q,info=norm3(G,co,D,True)
 info['spec']=MAIN;info['held']=list(HELD)
 info['t_values']={}
 # Division did not change integrality. Check each equality by exact integer
 # substitution as well as the single-point injectivity test in ks.py.
 for t in (2,-3,5):
  U=sum(a*t**i for i,a in enumerate(co))
  x=[int(a(t)) for a in A]
  assert x==[int(V(t)*g(t))for g in G]
  r=nvalue(*x,U)
  d=int(V(t))**3*int(D(t));q=evalL(Q,t)
  assert d and r and q*d==r and (q+1)*d!=r
  info['t_values'][str(t)]=hashlib.sha256(hex(r).encode()).hexdigest()
 md=0
 for p in (MAIN,)+HELD:
  W=to_mod(V,p)
  for a,g in zip(A,G):
   assert modpoly(a,p)==modpoly(g,p)*W and modpoly(a,p)!=(modpoly(g,p)+1)*W
  v=nmod_poly([a%p for a in Q],p)
  assert v.degree()==len(Q)-1
  r=mod_identity(lab,v,V,D,p)
  assert r.degree()==3*V.degree()+D.degree()+len(Q)-1
  md=r.degree()
 save_poly(dest/'common.bin',V);save_poly(dest/'remaining.bin',D)
 storeQ(dest/'quotient.bin',Q)
 info.update(common_degree=V.degree(),full_degree=md,quotient_degree=len(Q)-1,sha256={n:digest(dest/(n+'.bin'))for n in ('common','remaining','quotient')})
 print('PROVED',lab,md,info['quotient_degree'],info['sha256'],guard(),flush=True)
 (dest/'norm.json').write_text(json.dumps(info,indent=1,sort_keys=True))
def preliminary(lab,p=MAIN,discovery=False):
 # Independent finite-field statement. No use of this as a char-0 proof until polycert.
 V,D=gens(lab)
 if discovery:
  from c_modscan import fetch
  A,B=[fetch(lab,k,p)for k in (3,2)]
 else:A,B=[readG(lab,k,p)for k in (3,2)]
 U=nmod_poly(Ucoeff(lab),p)
 R=norm(A,p,U)
 Q,rem=divmod(R,to_mod(V,p)**3*to_mod(D,p))
 assert not rem
 H=Q.gcd(norm(B,p,U))
 print(guard(),lab,p,'mod norm',R.degree(),'quotient',Q.degree(),'gcd',H.degree(),flush=True)
 assert H.degree()==dict(C4a=9732,C2=8182,C4b=7572)[lab]
 assert H.gcd(R.derivative()).degree()==0 and H[0]!=0 and H.gcd(U).degree()==0
 if p==MAIN:assert H==geth(lab,p,2,1)
 return H
def finish(lab):
 d=Path('crt'+lab)
 a=json.loads((d/'norm.json').read_text())
 Q=load_poly(d/'quotient.bin')
 assert a['sha256']['quotient']==digest(d/'quotient.bin')
 assert Q.degree()==a['quotient_degree']
 for p in (MAIN,)+HELD:
  r=modpoly(Q,p);assert r.degree()==Q.degree()
  R=mod_identity(lab,r,*gens(lab),p)
  assert R.degree()==a['full_degree']
  if extra(lab,2,p).exists():preliminary(lab,p)
 assert extra(lab,2,MAIN).exists()
 print('TRANSFER VERIFIED',lab,guard(),flush=True)
if __name__=='__main__':
 for lab in sys.argv[2:]:
  if sys.argv[1]=='discover':preliminary(lab,discovery=True)
  elif sys.argv[1]=='certify':polycert(lab)
  elif sys.argv[1]=='finish':finish(lab)
  else:raise ValueError(sys.argv[1])

from flint import *
import itertools,time,sys
ctx.threads=1
R=fmpz_mpoly_ctx.get(['y','x'])
y,x=R.gens()
pairs=[(0,1),(0,2),(1,2)]
def info(f):return (tuple(map(int,f.degrees())),int(f.total_degree()),len(f),max(map(lambda a:abs(int(a)).bit_length(),f.coeffs()),default=0))
def prim(f):return f//f.content()
def strip(f,h):
 gs=[]
 while True:
  d=f.gcd(h)
  if d.is_constant():break
  f=f//d
  gs.append(d)
 return prim(f),gs
def build(verb=True):
 w=[y**3-x**3,1-y**3,x**3-1]
 q=[1,x**3,y**3]
 V=[w[0],x*x*w[1],y*y*w[2]]
 U=[V[1]*V[2],V[0]*V[2],V[0]*V[1]]
 A=sum(U); B=sum(a*b for a,b in zip(q,U))
 D=3*B-sum(q)*A
 N=(q[1]-q[2])*(A-B)
 L=(1-q[2])*(q[1]*A-B)
 common=D.gcd(N).gcd(L)
 D,N,L=[z//common for z in (D,N,L)]
 H=[((V[j]-V[i])*(w[i]-w[j]))**3 for i,j in pairs]
 K=[(V[i]*V[j])**3 for i,j in pairs]
 guard=(V[0]*V[1]*V[2])
 for i,j in pairs:guard*=(V[j]-V[i])*(w[i]-w[j])
 assert strip(common,guard)[0].is_constant()
 if verb: print('DNL',common.factor(),D.factor(),N.factor(),L.factor())
 def res(i,j,n):
  return (n**2*H[i]*H[j]-D**2*(K[i]*H[j]+K[j]*H[i]))**2-4*D**4*K[i]*K[j]*H[i]*H[j]
 F=N*L*(N-L)*H[0]*H[1]*H[2]+D**2*((L-N)*K[0]*H[1]*H[2]-L*K[1]*H[0]*H[2]+N*K[2]*H[0]*H[1])
 fs=[]
 for f in (F,res(0,1,N),res(0,2,L),res(1,2,L-N)):
  h,g=strip(f,guard)
  if verb: print('poly',info(f),'strip',info(h), 'nstrip',len(g))
  fs.append(h)
 if verb: print('gcds',[(i,j,info(fs[i].gcd(fs[j]))) for i,j in itertools.combinations(range(4),2)])
 return fs,guard,D,N,L
def mresultant(f,g,p=1000000007):
 C=nmod_mpoly_ctx.get(['y','x'],p)
 ff,gg=[C.from_dict({e:int(c)%p for e,c in a.terms()}) for a in (f,g)]
 res=ff.resultant(gg,0)
 return nmod_poly([int(res[(0,i)]) for i in range(res.degrees()[1]+1)],p)
if __name__=='__main__':
 fs,guard,D,N,L=build()
 t=time.perf_counter()
 for k in range(1,4):
  r=mresultant(fs[0],fs[k])
  print('res',k,r.degree(),time.perf_counter()-t)
  if k==1:g=r
  else:g=g.gcd(r)
  print('sqfree',[(h.degree(),v) for h,v in r.factor_squarefree()[1]])
  print('gcd',g.degree(),[(h.degree(),v) for h,v in g.factor_squarefree()[1]])
 print('factors',[(str(h) if h.degree()<=5 else h.degree(),v) for h,v in g.factor()[1]])


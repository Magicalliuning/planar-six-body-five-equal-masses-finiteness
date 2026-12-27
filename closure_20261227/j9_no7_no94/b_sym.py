from probe_b import *
def syminfo(f):
 d=f.total_degree()
 g=R.from_dict({(j,i):a for (i,j),a in f.terms()})
 h=R.from_dict({(i,d-i-j):a for (i,j),a in f.terms()})
 k=R.from_dict({(d-i-j,j):a for (i,j),a in f.terms()})
 print('xy',g==f,g==-f,'x1',h==f,h==-f,'y1',k==f,k==-f,'content',f.term_content())
 return g,h,k
if __name__=='__main__':
 fs,guard,D,N,L=build(False)
 for f in fs:syminfo(f)
 print('G1 G2')
 g,h,k=syminfo(fs[1]);print([(i,z==h,z==-h,z==k,z==-k)for i,z in enumerate(fs)])
 for f in fs[:2]:
  print('at x=1',f.subs({'x':1}).is_zero(),'y=x',f.compose(x,x).is_zero(),'diag',f(1,1))
  print('at a+b+c=0',str(f.compose(-1-x,x).factor())[:550])


# Elementary symmetric transform in two unit wings. First component t is a root
# of t^3-t^2+b*t-c. On the chart e1=1, the other two have sum 1-t and product b-t+t^2.
from math import comb
Sctx=fmpz_mpoly_ctx.get(['t','c','b'])
t,c,b=Sctx.gens()
P=t**3-t**2+b*t-c
def toelem(f):
 d=int(f.total_degree())
 tab={k:int(a)for k,a in f.terms()}
 assert all(tab[(j,i)]==v for (i,j),v in tab.items())
 L={}
 for k in range(d+1):
  for j in range(k//2+1):
   i=k-j
   a=tab.get((i,j),0)
   if not a:continue
   for l in range(i-j+1):
    ix=(i-l,j+l)
    tab[ix]=tab.get(ix,0)-a*comb(i-j,l)
    r=(d-i-j+l,0,0)
    row=L.setdefault(j,{})
    row[r]=row.get(r,0)+a*comb(i-j,l)*(-1)**l
 assert not any(tab.values())
 h=0*t
 for j in range(max(L),-1,-1):
  h=(h*(b-t+t**2)+Sctx.from_dict(L.get(j,{})))%P
 return [Sctx.from_dict({(0,i,j):v for (r,i,j),v in h.terms()if r==k})for k in range(3)]
def sympolys():
 fs,guard,D,N,L=build(False)
 a=toelem(fs[0]);assert a[1].is_zero() and a[2].is_zero()
 p=toelem(fs[1]);return [a[0]]+p
def bsave():
 pol=sympolys()
 for k,f in enumerate(pol):
  print(k,info(f),f.term_content())
  open('b_e'+str(k)+'.txt','w').write(str(f))
 print('gcds',[(i,j,info(pol[i].gcd(pol[j]))) for i,j in itertools.combinations(range(4),2)])
def bread():
 return [fmpz_mpoly(open('b_e'+str(k)+'.txt').read(),Sctx) for k in range(4)]


"""Tiny direct check of sample signed shapes, independent of projection and FLINT."""
import itertools,sys
def check(p,m,t,x,y,S,label):
 m0=m
 B=t*t%p;C=-1 if label=='C4b'else 1;A=(B+C)%p
 inv=lambda a:pow(a,-1,p)
 M=(m,1,1)
 orig=[-A*inv(m)%p,B,C%p]
 W=[w*inv(orig[0])%p for w in orig]
 r=[1,x,y];q=[k**3%p for k in r]
 U=[inv(a*b*b)for a,b in zip(W,r)]
 dot=lambda a,b:sum(m*v*w for m,v,w in zip(M,a,b))%p
 assert dot(W,q)==dot(W,[1]*3)==0
 assert len(set(q))==len(set(W))==len(set(U))==3 and all(q) and all(W) and all(U)
 a=[-d*d*inv(w)%p for d,w in zip(M,W)]
 h3=(sum(a)**2-4*sum(a[i]*a[j]for i,j in itertools.combinations(range(3),2)))%p
 assert h3==0 if label=='C2' else (sum(a)**2-4*a[1]*a[2 if label=='C4a'else 0])%p==0
 pairs=list(itertools.combinations(range(3),2))
 alpha=dot(U,[1]*3);beta=dot(U,q);D=(sum(M)*beta-sum(d*v for d,v in zip(M,q))*alpha)%p
 vals=[]
 for i,j in pairs:
  sq=S*S*inv(((W[i]-W[j])*(U[i]-U[j]))**3)%p
  h=[k for k in range(p) if k*k%p==sq]
  assert len(h)==2
  vals.append(h)
 records=[]
 for s in itertools.product(*vals):
  d=dict(zip(pairs,s));d.update({(j,i):d[i,j]for i,j in pairs})
  def row(v,i):
   return ((S*q[i]-1)*v[i]+sum(M[j]*d[i,j]*(v[i]-v[j])for j in range(3)if i!=j))%p
  if any(row(W,i)for i in range(3)):continue
  z=[row(U,i)for i in range(3)]
  if len(set(z))!=1:continue
  G=(alpha+(sum(M)+1)*z[0])%p
  records.append((s,z[0],G))
 assert records
 print(label,p,m,t,x,y,S,'W',W,'U',U,'q',q,'H3',h3,'D',D,'edges,z,G',records,flush=True)
 return D,records
if __name__=='__main__':
 from ast import literal_eval
 counts={}
 for s in open('cregress.log'):
  if not s.startswith(('C2 ','C4a ','C4b ')):continue
  lab,p,k,v=s.split(' ',3);p=int(p)
  hits=literal_eval(v);assert len(hits)==int(k)
  n=0
  for m,t,x,y,S,a,b in hits:
   D,records=check(p,m,t,x,y,S,lab)
   assert len(records)==1
   G=records[0][-1]
   if not G:assert not D
   else:n+=1
  if n:counts.setdefault(lab,{})[p]=n
 print('nonbalanced',counts)
 assert counts=={'C2':{101:4,131:2},'C4a':{107:2,179:2},'C4b':{107:2,137:1,167:1,179:3,191:1}}

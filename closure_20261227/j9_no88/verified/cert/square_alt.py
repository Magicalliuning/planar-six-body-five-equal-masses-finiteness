"""Independent square calculation with 11 relative variables and polynomial ties.
No power-series root routine, no response matrix from common88, no beta interpolation.
"""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,fmpq_mat,nmod_mat,fmpq
import sys,json
ED=list(combinations(range(4),2))
class Direct:
    def __init__(self,p=0):
        self.p=p
        names=('z','b','t')
        self.ctx=E=nmod_mpoly_ctx.get(names,p) if p else fmpq_mpoly_ctx.get(names)
        self.z,self.b,self.t=z,b,t=E.gens()
        self.phi=z**4+1
        self.zero=E.constant(0)
        self.rat=(lambda a,d:a*pow(d,-1,p)%p) if p else (lambda a,d:fmpq(a,d))
        self.X=[self.reduce(z**((-2*i)%8)) for i in range(4)]
        self.Y=[self.reduce(z**(2*i)) for i in range(4)]
        self.matrix=(lambda L:nmod_mat([[int(x) for x in row] for row in L],p)) if p else fmpq_mat
    def reduce(self,f,n=4):return (f%(self.t**n))%self.phi
    def coeff(self,f,k):
        return self.ctx.from_dict({(i,j,0):a for (i,j,l),a in f.terms() if l==k})
    def setup(self,diag):
        z=self.z;red=self.reduce;rat=self.rat
        rt=z-z**3
        g=red((2*rt+diag)*rat(1,4))
        u=red((8*rt-4*diag)*rat(1,7))
        assert red(g*u)==1 and red(rt**2)==2
        self.H=red(g*g)
        d=[red(rt*u*rat(1,4)) if (i-j)%2 else red(diag*u*rat(1,8)) for i,j in ED]
        self.init=[u-u0 for a in (self.X,self.Y) for u0 in a[:1] for u in a[1:]]+d
        assert all(v==0 for v in self.eqs(self.init))
        # Unknown variables are x_1..x_3, y_2,y_3 and the 6 internal inverse cubes.
        self.unknown=[i for i in range(12) if i!=3]
        # Use every relative equation except x_1, and all six ties.
        cols=[]
        for i in self.unknown:
            v=self.init.copy()
            v[i]=v[i]+self.t
            r=self.eqs(v)
            u=[self.coeff(x,1) for x in r]
            assert self.reduce(sum(self.Y[j]*u[j-1]-self.X[j]*u[j+2] for j in (1,2,3)))==0
            for a in range(4):
                cols.append([q[k,0,0] for g0 in u[1:] for q in [self.reduce(g0*z**a)] for k in range(4)])
        A=self.matrix(list(map(list,zip(*cols))))
        self.J=A.inv()
        test=A*self.J
        assert all(test[i,j]==int(i==j) for i in range(44) for j in range(44))
    def xy(self,V):
        return [self.zero,*V[:3]],[self.zero,*V[3:6]]
    def center(self,a):
        t=sum(a)*self.rat(1,4)
        return [v-t for v in a]
    def eqs(self,V,G=None,J=None):
        red=self.reduce;t=self.t
        x,y=self.xy(V)
        out=[]
        for a,r,z in [(x,G,t),(y,J,t**3*self.H)]:
            f=[self.zero]*4
            for (i,j),d in zip(ED,V[6:]):
                b=d*(a[i]-a[j]);f[i]=f[i]+b;f[j]=f[j]-b
            for i in range(1,4):
                g=z*(r[i]-r[0]) if r is not None else self.zero
                out.append(red(a[i]-f[i]+f[0]-g,5))
        for (i,j),d in zip(ED,V[6:]):
            r=red((x[i]-x[j])*(y[i]-y[j]))
            out.append(red(self.H*red(d*d)*red(red(r*r)*r)-1))
        return out
    def signs(self,e):
        return [[self.reduce(e[j*4+i]*self.z**((2*j-i)%8)) for j in range(2)] for i in range(4)]
    def cross(self,V,C,da,db,k):
        t=self.t;b=self.b;red=self.reduce
        x,y=map(self.center,self.xy(V))
        G=[];J=[];pg=self.zero;pj=self.zero
        for i in range(4):
            gg=self.zero;jj=self.zero
            for j,u in enumerate([-1,1]):
                A=red(t**2*self.H*x[i]-u+da)
                B=red(y[i]-u*t**2*b+db)
                c=C[i][j]
                if k:
                    flaw=self.coeff(red(c*c*A*B-1),k)
                    c=red(c-t**k*flaw*self.coeff(c,0)*self.rat(1,2))
                    C[i][j]=c
                assert red(c*c*A*B-1,k+1)==0
                d=red(c**3)
                g=red(d*A,k+1);v=red(d*B,k+1)
                gg+=g;jj+=v;pg+=u*g;pj+=u*v
            G.append(gg);J.append(jj)
        return G,J,pg,pj
    def run(self,e,record):
        z,b,t=self.z,self.b,self.t
        red=self.reduce;rat=self.rat
        V=self.init.copy()
        C=self.signs(e)
        G,J,pg,pj=self.cross(V,C,self.zero,self.zero,0)
        da=red(3*t**3*self.H*sum(G)*rat(1,4))
        db=red(3*t**3*self.H*sum(J)*rat(1,4))
        for k in (1,2,3):
            R=self.eqs(V,G,J)
            assert all(self.coeff(r,k).degrees()[1]<=1 for r in R[1:] if self.coeff(r,k)!=0)
            F=self.matrix([[-r[a,j,k] for j in (0,1)] for r in R[1:] for a in range(4)])
            sol=self.J*F
            for u,i in enumerate(self.unknown):
                delta=self.ctx.from_dict({(a,j,k):sol[4*u+a,j] for j in (0,1) for a in range(4)})
                V[i]=V[i]+delta
            assert V[3]==self.init[3]
            assert all(red(f,k+1)==0 for f in self.eqs(V,G,J))
            G,J,pg,pj=self.cross(V,C,da,db,k)
        # The external pair's normalized cube and tie, independently before taking the moment.
        lam=red(1+t**3*self.H*pg*rat(1,2))
        beta=red(1-t**3*self.H*pg*rat(1,3))
        assert red(lam**2*beta**3-1)==0
        assert red(2*(lam-1)-t**3*self.H*pg)==0
        assert red(2*t**2*b*beta*(lam-1)-t**3*self.H*pj)==0
        assert red(da*4-3*t**3*self.H*sum(G))==0
        assert red(db*4-3*t**3*self.H*sum(J))==0
        R=self.eqs(V,G,J)
        assert all(red(r)==0 for r in R)
        a=red(sum(-self.Y[i]*self.coeff(R[i-1],4)+self.X[i]*self.coeff(R[i+2],4) for i in range(1,4)))
        # Check the fourth obstruction twice, including the independent pair rows.
        assert red(t*t*b*pg-pj)==a*t**3
        x,y=map(self.center,self.xy(V))
        assert red(sum(y[i]*G[i]-t*t*self.H*x[i]*J[i] for i in range(4)))==a*t**3
        saved=sum(z**i*rat(n,d) for i,(n,d) in enumerate(record[3]))
        assert a==saved and a!=0 and a.degrees()[1]==0
        assert all(n==0 for n,d in record[4])
        return a
def run(p):
    obj=json.loads(Path('data/square.json').read_text())
    S=Direct(p)
    hits=[]
    for e in product([1,-1],repeat=8):
        if sum(map(sum,S.signs(e)))==0:hits.append(e)
    assert len(hits)==16
    vals=Counter()
    for diag in (1,-1):
        S.setup(diag)
        data=[a for a in obj if a[:2]==[1,diag]]
        assert [tuple(r[2]) for r in data]==hits
        for i,(e,row) in enumerate(zip(hits,data)):
            a=S.run(e,row)
            # Only the coefficient signs and the two possible numerator pairs vary.
            z=S.z;rat=S.rat
            good=[(sg,j) for sg in (-1,1) for j,(u,v) in enumerate(((13470497,6641141),(9215921,4953797)))
                  if a==sg*((z**3+z)*rat(u,1847042)+diag*z**2*rat(v,923521))]
            assert len(good)==1;vals[(diag,*good[0])]+=1
        assert all(vals[diag,sg,k]==4 for sg in (1,-1) for k in (0,1))
        assert a+1!=sum(S.z**i*S.rat(n,d) for i,(n,d) in enumerate(data[-1][3]))
        print('relative gauge',p,'diag',diag,'16 cases, 44x44 exact inverse, 15 ties, pair and fourth obstruction PASS')
    print('tamper +1 rejected',p)
    return [list(k)+[v] for k,v in sorted(vals.items())]
if __name__=='__main__':
    assert __debug__
    data={p:run(p) for p in (0,1000000007,1000000009)}
    assert data[0]==data[1000000007]==data[1000000009]
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data)+'\n')

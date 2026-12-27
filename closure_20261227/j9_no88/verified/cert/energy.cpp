// Orbit A energy and first-order obstruction. All comparisons use dyad.hpp.
// Edges in order 01,02,03,12,13,23. Opposite edge of j is 5-j.
#include "dyad.hpp"
using L=long long;
#ifdef EQUAL_CORE
// Independent physical-energy check for Orbit B, after normalizing the four equal masses.
constexpr bool equalCore=true;
#else
constexpr bool equalCore=false;
#endif
constexpr int chambers=equalCore?12:24;
static inline B threshold(){return equalCore?B(27)/50:B(1)/2;}
static constexpr int I[6]={0,0,0,1,1,2},J[6]={1,2,3,2,3,3};
static constexpr int ed[4][4]={{-1,0,1,2},{0,-1,3,4},{1,3,-1,5},{2,4,5,-1}};
constexpr int nvar=7;
struct Box{
    B z[nvar];int side,small,e;
    void show()const{
        printf("case %d %d %d ",side,small,e);
        for(B a:z)a.show();printf("\n");
    }
};
static L counts[30]={},visits=0,deep=0;
static int md=0;
static constexpr int Epow[6][3]={{1,-1,0},{1,0,0},{1,0,1},{0,0,0},{0,0,1},{0,1,1}};
struct Engine{
 B W[4],mu,U[6],K[6],R[6],A[6],S[6];
 B x,y,p,q,r,alpha,beta,t,u,Z0;
 B g[6],D0[6],R0[6],D1[6],R1[6],W1[4];
 D C,cl,goal;
 int anchor;
 // A_i=W_i-W_v for a pivot v. For |A_i|<=|A_j|, bound |A_i/A_j|.
 void bands(int v,D hi[4][4],D lo[4][4]){
    for(int i=0;i<4;i++)if(i!=v)for(int j=0;j<4;j++)if(i!=j&&j!=v){
        B a=R[ed[i][v]],b=R[ed[j][v]],c=R[ed[i][j]];
        D z=au(a.h,mup(2,b.h));
        hi[i][j]=min(D(1),qu(a.h,sd(c.l,z)));
        lo[i][j]=qd(a.l,au(c.h,z));
        // hi and lo for an impossible ordering may be inconsistent.
    }
 }
 static bool impossible(int i,int j,int k,D hi[4][4],D lo[4][4]){
    return hi[i][j]<lo[i][j]||hi[i][k]<lo[i][k]||hi[j][k]<lo[j][k]||
           mup(hi[i][j],hi[j][k])<lo[i][k]||mdn(lo[i][j],lo[j][k])>hi[i][k];
 }
 bool smallT(){
    if(mu.h>=qd(3,5))return false;
    D hi[4][4],lo[4][4];bands(0,hi,lo);
    int ord[3]={1,2,3};
    do{
        int i=ord[0],j=ord[1],k=ord[2];
        if(impossible(i,j,k,hi,lo))continue;
        D a=min(hi[i][k],mup(hi[i][j],hi[j][k])),b=hi[j][k];
        if(au(a,b)>=1)return false;
        D c=qu(au(mu.h,3),sd(1,au(a,b)));
        a=mup(a,c);b=mup(b,c);
        if(a>=1||b>=1)return false;
        D err=su(au(qu(1,sqd(sd(1,a))),qu(1,sqd(sd(1,b)))),2);
        if(au(err,mu.h)>=qd(1,squ(au(au(2,mu.h),au(a,b)))))return false;
        if(au(au(err,mu.h),qu(1,sqd(sd(ad(2,mu.l),au(a,b)))))>=sqd(2))return false;
    }while(next_permutation(ord,ord+3));
    return true;
 }
 bool largeT(){
    if(mu.l<3)return false;
    D hi[4][4],lo[4][4];bands(1,hi,lo);
    int ord[3]={0,2,3};
    do{
        int i=ord[0],j=ord[1],k=ord[2];
        if(impossible(i,j,k,hi,lo))continue;
        if(j!=0)return false;
        D h=hi[i][0],v=hi[0][k];
        B a=cube(A[ed[0][i]]),b=cube(A[ed[0][k]]),c=cube(A[ed[i][k]]);
        B first=mag(a,c)/S[5];
        D diff=qu(au(a.h,b.h),S[ed[0][k]].l);
        D loss=qu(mup(h,diff),ad(mu.l,3));
        D low=sd(mdn(first.l,qd(mu.l,au(mu.l,3))),loss);
        D high=au(first.h,loss);
        if(low<=h||mup(v,high)>=1)return false;
        D m1=au(1,high);
        D s=au(squ(qu(m1,low)),squ(qu(m1,sd(low,h))));
        if(mu.l<=au(s,squ(qu(mup(m1,v),sd(1,mup(v,high))))))return false;
    }while(next_permutation(ord,ord+3));
    return true;
 }
 B wratio(int i,int e){
    return ratio(u,Epow[i][0]-Epow[e][0])*ratio(p,Epow[i][1]-Epow[e][1])*ratio(q,Epow[i][2]-Epow[e][2]);
 }
 B gratio(int i,int e){
    B a=1;
    if((i<3)!=(e<3))a=i<3?x/y:y/x;
    const int s[6]={0,1,1,0,0,1};
    return a*ratio(p,s[i]-s[e])*ratio(q,Epow[i][2]-Epow[e][2]);
 }
 bool setup(Box &b){
    p=b.z[0];q=b.z[1];r=b.z[2];t=b.z[6];Z0=b.z[5];anchor=b.e;
    x=b.side?b.z[3]:B(1);y=b.side?B(1):b.z[3];
    B a=b.z[4];
    D s=mup(cou(p.h),au(1,cou(q.h)));
    if(!r.meet({sd(1,s),au(1,s)}))return false;
    B m=sroot(cube(x*p/y)/r);
    if(!a.meet(mix(b.small?B(1)/m:m)))return false;
    alpha=b.small?complement(a):a;beta=b.small?a:complement(a);
    mu=alpha/beta;if(!mu.meet(m))return false;
    if(!r.meet(cube(x*p/y)/sq(mu)))return false;
    u=root(r/mu);
    if(!u.meet(x*p/(y*mu))||!u.meet(sroot(r*y/(x*p))))return false;
    B v=root(r*sq(mu))/p;
    if(!x.meet(y*v)||!y.meet(x/v))return false;
    if(!p.meet(y*root(r*sq(mu))/x))return false;
    W[0]=r;W[1]=1;W[2]=cube(p);W[3]=W[2]*cube(q);
    g[0]=x;g[1]=x*p;g[2]=x*p*q;g[3]=y;g[4]=y*q;g[5]=y*p*q;
    for(int j=0;j<6;j++)U[j]=j<3?alpha:beta;
    if(!t.meet(g[anchor]/(Z0*U[anchor])))return false;
    if(!Z0.meet(g[anchor]/(t*U[anchor])))return false;
    B X=x/alpha,Y=y/beta;
    if(!X.meet(u*Y/p)||!Y.meet(X*p/u))return false;
    if(!X.meet(root(cube(y/p)*r/(sq(beta)*alpha)))||!Y.meet(root(cube(x*p)/(sq(alpha)*beta*r))))return false;
    B raw[6]={X,X*p,X*p*q,Y,Y*q,Y*p*q};
    for(int j=0;j<6;j++){
        B h=Z0*wratio(j,anchor);
        if(!h.meet(raw[j]/t)||!h.meet(g[j]/(t*U[j])))return false;
        if(j==anchor&&!h.meet(Z0))return false;
        S[j]=cube(h);
        if(!g[j].meet(t*U[j]*h))return false;
    }
    if(!p.meet(root(S[1]/S[0]))||!q.meet(root(S[2]/S[1])))return false;
    if(!p.meet(root(S[5]/S[4]))||!q.meet(root(S[4]/S[3])))return false;
    if(!r.meet(mu*S[1]/S[3]))return false;
    b.z[0]=p;b.z[1]=q;b.z[2]=r;b.z[3]=b.side?x:y;b.z[4]=a;b.z[5]=Z0;b.z[6]=t;
    W[0]=r;W[2]=cube(p);W[3]=W[2]*cube(q);
    for(int j=0;j<4;j++)W1[j]=W[j]/t;
    if(!W1[3].meet(S[2]*sq(t)*cube(alpha)/cube(x)))return false;
    if(!W1[3].meet(S[5]*sq(t)*cube(beta)/cube(y)))return false;
    if(!W1[0].meet(S[1]*sq(t)*alpha*sq(beta)/cube(y)))return false;
    goal=qd(49,10);
    if(equalCore)goal=qd(46,10);
    else if(mu.h<8){
        B m0=mu.h;
        B cor=subpos(5,10*(m0+2)/(3*(m0+3))+root((m0+3)/2));
        goal=max(goal,(5+cor/(m0+1)).l);
    }
    return true;
 }
 bool too_small(bool after){
    D ds[2]={},rs[2]={},ad0=0,ar0=0,ad1=0,ar1=0;
    for(int j=0;j<6;j++){
       if(after){
          if(!R[j].meet(K[j]/(t*U[j]*S[j]))||!R1[j].meet(K[j]/S[j])||!R1[j].meet(t*U[j]*R[j]))return true;
          if(!A[j].meet(sroot(B(1)/R[j]))||!D1[j].meet(sroot(cube(g[j])/K[j]))||!D1[j].meet(t*U[j]*A[j]))return true;
          if(!D0[j].meet(U[j]*A[j])||!R0[j].meet(U[j]*R[j])||!D0[j].meet(D1[j]/t)||!R0[j].meet(R1[j]/t))return true;
       }
       ds[j>=3]=au(ds[j>=3],A[j].h);rs[j>=3]=au(rs[j>=3],R[j].h);
       ad0=au(ad0,D0[j].h);ar0=au(ar0,R0[j].h);
       ad1=au(ad1,D1[j].h);ar1=au(ar1,R1[j].h);
    }
    // Convex combination at the endpoints of the alpha interval.
    auto bound=[&](D *a,D c){return au(mup(c,a[0]),mup(su(1,c),a[1]));};
    D f=max(bound(ds,alpha.l),bound(ds,alpha.h));
    D h=max(bound(rs,alpha.l),bound(rs,alpha.h));
    return min({f,h,ad0,ar0})<goal||min(ad1,ar1)<mdn(goal,t.l);
 }
 int evalc(int safe){
    if((safe>>anchor)&1)return 9;
    int possible=0;
    for(int j=0;j<6;j++){
       B L0=t*U[j],a0=mag(B(1),S[j]);
       if(j==anchor&&!a0.meet({0,threshold().h}))return 2;
       if(safe>>j&1)a0.l=max(a0.l,threshold().l);
       if(a0.l>a0.h)return 2;
       A[j]=root(a0);R[j]=B(1)/sq(A[j]);
       if(a0.l<=threshold().h&&!(safe>>j&1))possible|=1<<j;
       D0[j]=U[j]*A[j];R0[j]=U[j]*R[j];
       D1[j]=L0*A[j];R1[j]=L0*R[j];
       if(!D1[j].meet(root(mag(cube(L0),cube(g[j])))))return 2;
       B l0=gratio(j,anchor)*Z0*U[anchor];
       if(!l0.meet(g[j]/t)||!D0[j].meet(root(mag(cube(U[j]),cube(l0)))))return 2;
       if(!R0[j].meet(cube(U[j])/sq(D0[j]))||!R1[j].meet(cube(L0)/sq(D1[j])))return 2;
       K[j]=L0*S[j]*R[j];
       if(!K[j].meet(cube(g[j])/sq(D1[j]))||!K[j].meet(mag(R1[j],D1[j])))return 2;
    }
    if(too_small(false))return 3;
    for(int j=0;j<6;j++){
        B d=equalCore?B():252*t,rr=d;
        for(int i=0;i<6;i++)if(i!=j){d=d+D1[i];rr=rr+R1[i];}
        if(D1[j].l>d.h||R1[j].l>rr.h)return 4;
        D1[j].h=min(D1[j].h,d.h);R1[j].h=min(R1[j].h,rr.h);
        K[j].h=min(K[j].h,au(R1[j].h,D1[j].h));
    }
    C=inf;cl=0;
    for(int pass=0;pass<3;pass++){
        for(int i=0;i<4;i++){
            D tot=0;
            for(int j=0;j<4;j++)if(j!=i)tot=au(tot,K[ed[i][j]].h);
            C=min(C,qu(tot,W[i].l));
        }
        for(int j=0;j<6;j++){
            int i=I[j],l=J[j];
            D bot=max(sd(W[i].l,W[l].h),sd(W[l].l,W[i].h));
            if(bot>0)C=min(C,qu(au(K[j].h,K[5-j].h),bot));
            cl=max(cl,qd(sd(K[j].l,K[5-j].h),au(W[i].h,W[l].h)));
            cl=max(cl,qd(sd(K[5-j].l,K[j].h),au(W[i].h,W[l].h)));
        }
        if(C<cl)return 5;
        bool changed=false;
        for(int j0=0;j0<6;j0++){
            int i=I[j0],j=J[j0],k=I[5-j0],l=J[5-j0];
            D a=K[j0].l,h=K[j0].h,w=mup(C,min(au(W[i].h,W[j].h),au(W[l].h,W[k].h)));
            a=max(a,sd(K[5-j0].l,w));h=min(h,au(K[5-j0].h,w));
            auto comb=[&](int a0,int b0,int c0){
                D z=mup(C,W[c0].h);
                h=min(h,au(au(K[a0].h,K[b0].h),z));
                a=max(a,sd(max(sd(K[a0].l,K[b0].h),sd(K[b0].l,K[a0].h)),z));
                a=max(a,sd(mdn(cl,W[c0].l),au(K[a0].h,K[b0].h)));
                cl=max(cl,qd(sd(a,au(K[a0].h,K[b0].h)),W[c0].h));
            };
            comb(ed[i][k],ed[i][l],i);comb(ed[j][k],ed[j][l],j);
            comb(ed[i][k],ed[j][k],l);comb(ed[i][l],ed[j][l],k);
            if(a>h||cl>C)return 5;
            if(a>K[j0].l||h<K[j0].h)changed=true;
            K[j0]={a,h};
        }
        if(!changed)break;
    }
    for(int rep=0;rep<2;rep++){
        for(int j=0;j<6;j++){
            if(!R1[j].meet(mag(D1[j],K[j]))||!D1[j].meet(mag(K[j],R1[j])))return 6;
            if(!R[j].meet(R1[j]/(t*U[j]))||!R0[j].meet(R1[j]/t))return 6;
            if(!A[j].meet(sroot(B(1)/R[j]))||!S[j].meet(mag(B(1),cube(A[j]))))return 6;
        }
        for(int j=0;j<6;j++)for(int k=0;k<6;k++)if(j!=k&&j/3==k/3){
            if(!S[j].meet(S[k]*cube(wratio(j,k))))return 6;
        }
        if(!mu.meet(r*S[3]/S[1]))return 6;
        for(int j=0;j<6;j++)if(!A[j].meet(root(mag(B(1),S[j])))||!R[j].meet(B(1)/sq(A[j])))return 6;
        if(too_small(true))return 6;
    }
    if(!equalCore&&largeT())return 7;
    if(!equalCore&&smallT())return 10;
    for(int v=0;v<4;v++){
        D sum=mup(C,W1[v].h);
        for(int e=0;e<6;e++)sum=au(sum,(I[e]==v||J[e]==v)?D0[e].h:R0[e].h);
        if(sum<goal)return 8;
    }
    // A graph obstruction: split on the safe edge of an impossible set of simultaneous small denominators.
    int split=0;
    for(int v=0;v<4&&!split;v++)for(int sub=1;sub<16;sub++)if(!(sub>>v&1)){
        int mask=0;D si=0,so=0;
        for(int i=0;i<4;i++)if(sub>>i&1){si=ad(si,W[i].l);mask|=1<<ed[i][v];}else so=au(so,W[i].h);
        if(mdn(si,qd(equalCore?83:86,100))>so&&(mask&possible)==mask){split=mask;break;}
    }
    for(int a=0;a<6&&!split;a++)if(possible>>a&1)for(int j=0;j<a;j++)if(possible>>j&1){
        B h=cube(wratio(a,j));
        if(h.l>qu(equalCore?77:3,equalCore?23:1)||h.h<qd(equalCore?23:1,equalCore?77:3)){split=(1<<a)|(1<<j);break;}
    }
    if(split){
        for(int j=0;j<6;j++)if(split>>j&1){
            Engine f=*this;
            if(!f.evalc(safe|(1<<j)))return 0;
        }
        return 9;
    }
    return 0;
 }
};
static int run(Box& b){
    Engine e{};if(!e.setup(b))return 1;
    return e.evalc(0);
}
static const double scales[nvar]={.2,.15,.3,.2,.06,.45,.2};
static ofstream dump;
static ifstream src;
static bool checking=false;
static int strategy=0;
static void dfs(Box b,int depth){
    ++visits;md=max(md,depth);
    if(depth>140){b.show();throw runtime_error("unresolved box");}
    int v=run(b);
    if(v){
        ++counts[v];
        if(checking){char ch;int n;require(bool(src>>ch>>n));require(ch=='L'&&n==v);}
        else dump<<"L "<<v<<'\n';
        return;
    }
    int axis=-1;
    D cut;
    if(checking){
        char ch;U m;int e;
        require(bool(src>>ch>>axis>>m>>e));
        require(ch=='M'&&axis>=0&&axis<nvar&&e>-2000&&e<100);
        cut=D::make(m,e);
    }else{
        // Only proposes a split; no numerical value from the heuristic is used as an endpoint.
        double gap=-1;
        for(int k=0;k<nvar;k++){
            int j=strategy?nvar-1-k:k;
            if(b.z[j].l==b.z[j].h)continue;
            double g=(b.z[j].h.view()-b.z[j].l.view())/(scales[j]*(strategy?1.25:1)+b.z[j].h.view());
            if(g>gap){axis=j;gap=g;}
        }
        require(axis>=0);
        cut=qd(ad(b.z[axis].l,b.z[axis].h),2);
        dump<<"M "<<axis<<' '<<cut.m<<' '<<cut.e<<'\n';
    }
    require(b.z[axis].l<cut&&cut<b.z[axis].h);
    Box right=b;
    b.z[axis].h=cut;right.z[axis].l=cut;
    dfs(b,depth+1);dfs(right,depth+1);
}
static void certify(const string& file){
    if(checking){
        src.open(file);int n;string name;
        require(bool(src>>name>>n)&&name==(equalCore?"J988B":"J988")&&n==bits);
    }else{
        dump.open(file);require(bool(dump));dump<<(equalCore?"J988B ":"J988 ")<<bits<<'\n';
    }
    L total=0,leaves=0;int maxdepth=0;
    for(int h=0;h<chambers;h++){
        if(checking){
            int j;char ch;
            require(bool(src>>ch>>j)&&ch=='C'&&j==h);
        }else dump<<"C "<<h<<'\n';
        visits=md=0;
        Box b={{{0,1},{0,1},{0,3},{0,1},{0,qd(1,2)},{qd(3,4),qu(5,4)},{0,4}},h/12,h/6%2,h%6};
        if(equalCore){b.side=h/6;b.small=0;b.z[4]=B(qd(1,2));}
        dfs(b,0);
        total+=visits;maxdepth=max(md,maxdepth);
        cout<<"chart "<<h<<" visits "<<visits<<" depth "<<md<<endl;
    }
    if(checking){string tail;require(!(src>>tail)&&src.eof());}
    else {dump.close();require(bool(dump));}
    for(int i=1;i<=10;i++){cout<<"leaf "<<i<<": "<<counts[i]<<'\n';leaves+=counts[i];}
    require(leaves*2==total+chambers);
    cout<<(checking?"REPLAY":"GENERATE")<<" PASS bits "<<bits<<" nodes "<<total<<" leaves "<<leaves<<" maxdepth "<<maxdepth<<endl;
}
int main(int argc,char**argv){
    try{
        require(argc==3||argc==4);
        string op=argv[1];checking=op=="check";
        require(checking||op=="generate");
        if(argc==4)strategy=atoi(argv[3]);
        certify(argv[2]);
    }catch(const exception &e){
        cerr<<"REJECT "<<e.what()<<endl;return 1;
    }
}

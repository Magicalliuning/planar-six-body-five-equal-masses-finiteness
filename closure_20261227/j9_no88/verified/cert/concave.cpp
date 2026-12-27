// No.88, real concave case. All endpoints are signed integers times 2^-32.
#ifdef NDEBUG
#error Compile without NDEBUG
#endif
#include <algorithm>
#include <cmath>
#include <iostream>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
#include <fstream>
using namespace std;
using L=int64_t;using W=__int128;
const int bits=32;
const L O=L(1)<<bits,lim=L(1)<<60;
struct Wide{};
L safe(W n){if(n>=lim||n<=-lim)throw Wide{};return (L)n;}
L fl(W x,L y=O){assert(y>0);return safe(x/y-(x%y<0));}
L ce(W x,L y=O){return -fl(-x,y);}
struct I {
    L l,h;
    I():l(0),h(0){}
    I(int x):l(O*x),h(O*x){}
    I(L a,L b):l(a),h(b){assert(l<=h && l>-lim && h<lim);}
    L mid()const{return (l+h)/2;}
    L width()const{return h-l;}
    bool nz()const{return l>0||h<0;}
    bool meet(I y){l=max(l,y.l);h=min(h,y.h);return l<=h;}
    void show()const{cerr<<"["<<l/double(O)<<","<<h/double(O)<<"] ";}
};
I P(L a){return I(a,a);}
I operator+(I x,I y){return {safe(x.l+y.l),safe(x.h+y.h)};}
I operator-(I x,I y){return {safe(x.l-y.h),safe(x.h-y.l)};}
I operator-(I x){return {-x.h,-x.l};}
I operator*(I x,I y){
    W a=W(x.l)*y.l,b=W(x.l)*y.h,c=W(x.h)*y.l,d=W(x.h)*y.h;
    return {fl(min(min(a,b),min(c,d))),ce(max(max(a,b),max(c,d)))};
}
I operator/(I x,I y){
    if(y.l<=0)throw Wide{};
    return {fl(W(x.l)*O,x.l<0?y.l:y.h),ce(W(x.h)*O,x.h<0?y.h:y.l)};
}
I sq(I x){I y=x*x;if(x.l<=0 && x.h>=0)y.l=0;return y;}
I cube(I x){assert(x.l>=0);return x*x*x;}
I root(I x,int k=3){
    assert(x.l>=0 && (k==2||k==3));
    auto end=[&](L n,bool up)->L{
        if(n==0)return 0;
        L g=(k==2?sqrt(n/double(O)):cbrt(n/double(O)))*O;
        assert(g>0&&g<(k==3?(L(1)<<42):lim));
        W z=W(n)*O*(k==2?1:O);
        auto pow0=[&](L a)->W{return W(a)*a*(k==2?1:a);};
        while(pow0(g)>z)--g;
        while(pow0(g+1)<=z)++g;
        assert(pow0(g)<=z&&pow0(g+1)>z);
        return g+(up&&pow0(g)<z);
    };
    return {end(x.l,false),end(x.h,true)};
}
using Box=array<I,4>; // e,a,A,Y
void show(Box b){for(auto v:b)v.show();cerr<<"\n";}
I invcub(I t){return root(1/t);}
template<class U> array<U,4> func(U e,U a,U A,U Y,U B,U D,U L,U M,U N){
    U b=a*e,g=1-a-b;
    U c=(1-cube(A))*cube(B)*(A+B)/(sq(A)+A*B+sq(B));
    U h=Y*cube(M)*cube(N)*(M+N)/(sq(M)+M*N+sq(N));
    return {a*sq(L)-c-g*h,
            (1+a)*sq(A)-b*(sq(L)-sq(B))-g*(sq(M)-sq(D)),
            (1+g)*sq(D)-a*(sq(M)-sq(A))-b*(sq(N)-sq(B)),
            (1+b)*sq(B)-a*(sq(L)-sq(A))-g*(sq(N)-sq(D))};
}
struct Z{I x,y;};
Z operator+(Z a,Z b){return {a.x+b.x,a.y+b.y};}
Z operator-(Z a,Z b){return {a.x-b.x,a.y-b.y};}
Z operator*(I a,Z b){return {a*b.x,a*b.y};}
Z operator/(Z b,I a){return {b.x/a,b.y/a};}
I mag(Z a){return root(sq(a.x)+sq(a.y),2);}
I nzroot(I a){return root({max(L(0),a.l),max(L(0),a.h)},2);}
Z irot(Z x,int k){
    switch(k){case 1:return {-x.y,x.x};case 2:return {-x.x,-x.y};case 3:return {x.y,-x.x};}
    return x;
}
bool torque(I a,I e,I m,I A,I B,I D,I L0,I M,I N,bool debug){
    I b=a*e,g=1-a-b;
    I X=(sq(A)+sq(B)-sq(L0))/(2*A);
    I U=(sq(A)+sq(D)-sq(M))/(2*A);
    I yy=sq(B)-sq(X),vv=sq(D)-sq(U);
    if(yy.h<=0||vv.h<=0)return true;
    Z x={A,0},y={X,nzroot(yy)},z={U,-nzroot(vv)};
    Z r=a*x+b*y+g*z;
    if(r.x.nz()||r.y.nz()||(mag(y-z)-N).nz())return true;
    Z ctr=(x+y+m*z)/(m+3);
    Z t[4]={x-ctr,y-ctr,Z{0,0}-ctr,z-ctr};
    I radius[4],mass[4]={1,1,1,m};
    for(int i=0;i<4;i++){
        radius[i]=mag(t[i]);
        if(!radius[i].h)return true;
    }
    for(int i=0;i<4;i++){
        I q=mass[i]/root(P(radius[i].h),2); bool ok=true;
        for(int j=0;j<4;j++)if(i!=j){
            if(!radius[j].l){ok=false;break;}
            q=q-mass[j]/root(P(radius[j].l),2);
        }
        if(ok && q.l>0)return true;
    }
    Z roots[4];
    for(int i=0;i<4;i++){
        I u=radius[i];
        if(u.l<=0)return false;
        I den=2*sq(u);
        I rr=nzroot((u+t[i].x)/den),ii=nzroot((u-t[i].x)/den);
        if(t[i].x.l>0)ii=-t[i].y/(2*rr*sq(u));
        else if(t[i].x.h<0)rr=-t[i].y/(2*ii*sq(u));
        else if(t[i].y.l>=0)ii=-ii;
        else if(t[i].y.h>0)ii={-ii.h,ii.h};
        roots[i]=mass[i]*Z{rr,ii};
    }
    int hits=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){
        Z h=roots[0]+irot(roots[1],i)+irot(roots[2],j)+irot(roots[3],k);
        if(!h.x.nz()&&!h.y.nz()){
            if(debug)cerr<<"hit "<<i<<' '<<j<<' '<<k<<" m "<<m.l/double(O)<<".."<<m.h/double(O)<<"\n";
            hits++;
            if(!debug)return false;
        }
    }
    return hits==0;
}
int direct(Box &x,bool debug=false){
    auto [e,a,A,Y]=x;
    I b=a*e,g=1-a-b;
    if(!g.meet(I(0,O)))return 1;
    if(!a.meet((1-g)/(1+e)))return 1;
    I S=1/cube(A)-1,Q=e*S;
    if(!Q.meet(I(0,7*O)))return 1;
    I u=a*Q;
    if(!u.meet(I(0,7*O/8)))return 1;
    I B=invcub(1+Q),D=invcub(1+Y/a),L0=invcub(1-u),M=invcub(1-Y),N=invcub(1-Y*e);
    if(L0.l>A.h+B.h||M.l>A.h+D.h||N.l>B.h+D.h)return 1;
    if(D.l>(a*M+b*N).h)return 1;
    I mt=g*S;
    if(mt.l>8*Y.h)return 1;
    auto f=func(e,a,A,Y,B,D,L0,M,N);
    for(int j=0;j<4;++j)if(f[j].nz())return 2;
    if(Y.l){
        I m=mt/Y;
        if(!m.meet(I(0,8*O)))return 1;
        if(torque(a,e,m,A,B,D,L0,M,N,debug))return 3;
    }
    return 0;
}
// Leave wide intervals undecided and split them. No numerical zero tolerance.
long long visits=0,wide=0,counts[4]={};
int depth0=0;
ofstream out;
void visit(Box x,int depth){
    ++visits;
    depth0=max(depth,depth0);
    assert(depth<=80 && visits<3000000);
    int d=0;
    try{d=direct(x);}catch(Wide&){wide++;}
    if(d){counts[d]++;out.put('0'+d);return;}
    int j=0;
    for(int i=1;i<4;i++)if(x[i].width()>x[j].width())j=i;
    assert(x[j].width()>=2);
    Box b=x;
    b[j].h=x[j].l=x[j].mid();
    assert(b[j].l<b[j].h&&x[j].l<x[j].h);
    out.put('a'+j);
    visit(b,depth+1);visit(x,depth+1);
}
int main(int argc,char**argv){
    assert(argc==2);
    out.open(argv[1]);assert(out);
    for(int i=0;i<8;i++){
        Box x={I(O*i/8,O*(i+1)/8),I(O/8,O),I(O/4,O),I(0,7*O/8)};
        visit(x,0);out.put('\n');
        cout<<"chart "<<i<<" total "<<visits<<" depth "<<depth0<<" wide "<<wide;
        for(int j=1;j<=3;j++)cout<<" "<<counts[j];cout<<endl;
    }
    out.close();assert(out && 2*(counts[1]+counts[2]+counts[3])==visits+8);
}

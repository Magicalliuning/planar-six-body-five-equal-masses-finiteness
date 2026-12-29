// Untrusted discovery only. Cross multiplication and the entire covering
// proof are checked in Lean. This program emits *candidates*, never verdicts.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;

using F = long double;
using V = array<F,4>;
using Six = array<F,6>;
struct Box { V l,h; };
constexpr F grid=1000000, inf=1e9L;
constexpr F inc=0.000000000001L;
constexpr int powers[6][3]={{1,0,0},{1,1,0},{1,1,1},{0,1,0},{0,1,1},{0,2,1}};
const string link[6]={"ab","ac","ad","bc","bd","cd"};
const string via[4]={"rowA","rowB","ac","ad"};
const string axis[4]={"R","P","Q","H"};
int J, splits, phases, leaves, depth, attempts;
F cube(F a){return a*a*a;}
F up(F a){return a>=inf?inf:(ceill(a*grid)+2)/grid;}
F divi(F a,F b){return b<=0?inf:min(inf,a/b);}
string number(F a){return a>=inf?"0":to_string(llroundl(a*grid));}
string vals(const Six& a) {
 string s="(vals";
 for(F x:a)s+=" "+number(x);
 return s+")";
}
F sum(const Six& a){F s=0;for(F y:a)s+=y;return s;}
string leaf(const string& e){return "(.leaf ("+e+"))";}
struct Result {
  bool solved=false;
  string term;
  int n=0;
  Result()=default;
  Result(string t,int k=1):solved(true),term(move(t)),n(k){}
};
Result close(Box box,int mark,bool write){
 auto [l,h]=box;
 if(mark>>J&1)return Result("(.leaf .safeAnchor)");
 h[0]=min(h[0],1+h[1]+h[1]*h[2]);
 if(l[0]>h[0]+inc)return Result("(.leaf .empty)");
 Six G={h[0],h[0]*h[1],h[0]*h[1]*h[2],h[1],h[1]*h[2],h[1]*h[1]*h[2]};
 F t=up(cbrtl(G[J]/l[3]));
 Six A,Y,K;
 for(int i=0;i<6;i++){
   F lo=l[3],hi=h[3];
   for(int v=0;v<3;v++){
     int d=powers[i][v]-powers[J][v];
     if(d>0)for(int j=0;j<d;j++){lo*=l[v];hi*=h[v];}
     if(d<0)for(int j=0;j<(-d);j++){lo/=h[v];hi=l[v]>0?hi/l[v]:inf*inf;}
   }
   F gap=max({0.L,lo-1,1-hi});
   if(mark>>i&1)gap=max(gap,0.53L);
   A[i]=i==J ? up(cbrtl(0.53L)) : (hi>=inf?inf:up(cbrtl(1+hi)));
   Y[i]=gap<=inc?inf:up(1/cbrtl(gap*gap));
   K[i]=Y[i]>=inf?inf:up(cbrtl(cube(t)+G[i])+t*Y[i]);
 }
 if(sum(A)<9.2L-inc)return Result(write?leaf(".energy "+vals(A)):"");
 if(sum(Y)<9.2L-inc)return Result(write?leaf(".dualEnergy "+vals(Y)):"");
 F bound[4]={divi(K[0]+K[1]+K[2],l[0]),K[0]+K[3]+K[4],
   divi(K[1]+K[4],l[0]-h[1]),divi(K[2]+K[3],l[0]-h[1]*h[2])};
 int j=int(min_element(bound,bound+4)-bound);
 F C=up(bound[j]);
 if(C<inf){
   auto w=[&](){return "(witness ."+via[j]+" "+number(t)+" "+number(C)+" "+vals(Y)+" "+vals(K)+")";};
   F d=up(cbrtl(h[1]*h[2]*h[2]*h[3]));
   if(C*d+A[2]+A[4]+A[5]+Y[0]+Y[1]+Y[3]<9.2L-inc)
     return Result(write?leaf(".mix "+w()+" (tick "+number(A[2])+") (tick "+number(A[4])+") (tick "+number(A[5])+") (tick "+number(d)+")"):"");
   F low=cube(l[0])/((h[0]+cube(t))*(h[0]+cube(t)));
   if(cube(K[5]+C*(h[1]+h[1]*h[2]))+inc<low)return Result(write?leaf(".comp "+w()):"");
   if(cube(K[1]+K[3]+C*h[1]*h[2])+inc<low)return Result(write?leaf(".tri "+w()):"");
 }
 if(0.847L*(l[0]+1)>h[1]+h[1]*h[2]+inc) {
   for(int v=0;v<2;v++){
     int m=1<<(1+v),n=1<<(3+v);
     if(mark&(m|n))continue;
     auto L=close(box,mark|m,write);
     if(!L.solved)continue;
     auto R=close(box,mark|n,write);
     if(!R.solved)continue;
     return Result(write?"(."+string(v==0?"phaseC":"phaseD")+" "+L.term+" "+R.term+")":"",L.n+R.n);
   }
 }
 return Result();
}
F mid(F a,F b){
 F m=cube((cbrtl(a)+cbrtl(b))/2);
 return roundl(m*grid)/grid;
}
string tree(Box box,int n){
 if(++attempts>200000||n>48)throw runtime_error("unclosed cell");
 depth=max(depth,n);
 auto t=close(box,0,true);
 if(t.solved){leaves+=t.n;phases+=t.n-1;return t.term;}
 int k=-1;F best=-1e8L,cut=0;
 for(int j=0;j<4;j++){
   F l=box.l[j],h=box.h[j],x=mid(l,h);if(x<=l+inc||x>=h-inc)continue;
   Box low=box,high=box;low.h[j]=x;high.l[j]=x;
   auto L=close(low,0,false),R=close(high,0,false);
   F score=(L.solved?1:0)+(R.solved?1:0)+0.1L*(cbrtl(h)-cbrtl(l))*(j==3?2:1)-0.04L*(L.n+R.n);
   if(score>best)k=j,best=score,cut=x;
 }
 if(k<0)throw runtime_error("raise precision");
 Box low=box,high=box;
 low.h[k]=cut;high.l[k]=cut;
 splits++;
 string a=tree(low,n+1),b=tree(high,n+1);
 return "(.split"+axis[k]+" (tick "+number(cut)+")\n "+a+"\n "+b+")";
}
int main(){
 for(J=0;J<6;J++){
   splits=phases=leaves=depth=attempts=0;
   Box box{{1,0,0,0.47L},{3,1,1,1.53L}};
   string term=tree(box,0);
   cout<<"anchor "<<link[J]<<" splits="<<splits<<" phases="<<phases<<" leaves="<<leaves<<" depth="<<depth<<" size="<<term.size()<<endl;
   ofstream fp("Hint"+link[J]+".lean");
   fp<<"import BoxTree\n\nnamespace Six.EqualCore\nopen Link\n\n";
   fp<<"set_option maxRecDepth 4096 in\nset_option maxHeartbeats 16000000 in\n";
   fp<<"def hint_"<<link[J]<<" : Tree :=\n "<<term<<"\n\n";
   fp<<"set_option maxRecDepth 4096 in\nset_option maxHeartbeats 16000000 in\n";
   fp<<"theorem checked_"<<link[J]<<" : Tree.check ."<<link[J]<<" hint_"<<link[J]<<" start = true := by\n  decide +kernel\n\n";
   fp<<"end Six.EqualCore\n#print axioms Six.EqualCore.checked_"<<link[J]<<"\n";
   if(!fp)throw runtime_error("write");
 }
}

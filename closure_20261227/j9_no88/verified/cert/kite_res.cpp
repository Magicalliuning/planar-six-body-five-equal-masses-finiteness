// Fixed-degree resultants for the six kite sign classes over F_p.
// NTT at 2*w^i avoids x=+-1. Leading y coefficient of C is (x^2-1)^6.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <flint/nmod.h>
#include <flint/nmod_poly.h>
using namespace std;
using u32=uint32_t;
using u64=unsigned long;
constexpr int M=22;
static u32 p,root;
static nmod_t mod;
static int N;
static inline u32 add(u32 a,u32 b){u32 r=a+b;return r<p?r:r-p;}
static inline u32 sub(u32 a,u32 b){return a>=b?a-b:a+p-b;}
static inline u32 mul(u32 a,u32 b){return u64(a)*b%p;}
static inline u32 pw(u32 a,int n){u32 r=1;for(;n;n>>=1,a=mul(a,a))if(n&1)r=mul(r,a);return r;}
static inline u32 inv(u32 a){assert(a);return pw(a,p-2);}
static void transform(vector<u32>& a,bool back){
    for(int i=1,j=0;i<N;i++){
        int b=N>>1;
        for(;j&b;b>>=1)j^=b;
        j^=b;
        if(i<j)swap(a[i],a[j]);
    }
    for(int len=2;len<=N;len*=2){
        u32 w=pw(back?inv(root):root,N/len);
        for(int i=0;i<N;i+=len){
            u32 b=1;
            for(int j=0;j<len/2;j++){
                u32 x=a[i+j],y=mul(a[i+j+len/2],b);
                a[i+j]=add(x,y);a[i+j+len/2]=sub(x,y);
                b=mul(b,w);
            }
        }
    }
    if(back){u32 n=inv(N),h=inv(2);for(auto &x:a){x=mul(x,n);n=mul(n,h);}}
}
struct V{u64 c[M];};
static u64 C[M+1],negc[M];
static V operator+(const V& a,const V& b){V o;for(int i=0;i<M;i++)o.c[i]=add(a.c[i],b.c[i]);return o;}
static V operator-(const V& a,const V& b){V o;for(int i=0;i<M;i++)o.c[i]=sub(a.c[i],b.c[i]);return o;}
static V operator*(int a,const V& b){V o;for(int i=0;i<M;i++)o.c[i]=mul(a>=0?a:p+a,b.c[i]);return o;}
static V reduce(u64 *q,int d){
    // At most 44 terms <2^58 in a single accumulator, including all reductions.
    for(int i=d;i>=M;--i){
        u64 f=q[i]%p;
        for(int j=0;j<M;j++)q[i-M+j]+=negc[j]*f;
    }
    V out;for(int i=0;i<M;i++)out.c[i]=q[i]%p;
    return out;
}
static V operator*(const V& a,const V& b){
    u64 q[2*M]={};
    for(int i=0;i<M;i++)for(int j=0;j<M;j++)q[i+j]+=a.c[i]*b.c[j];
    return reduce(q,2*M-2);
}
static V sq(const V& a){return a*a;}
static u32 eval(const V& a,int n){
    int m=M-1;while(m>=0&&a.c[m]==0)--m;
    if(m<0)return 0;
    auto r=m?_nmod_poly_resultant(C,M+1,a.c,m+1,mod):pw(a.c[0],M);
    return mul(r,pw(C[M],n-m));
}
struct Term{int i,j,c;};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int np,mode,X;
    cin>>N>>np>>mode>>X;
    assert(N>X&&np>0&&(mode==1||mode==2));
    vector<Term> input[6];
    int deg[6]={};
    for(int i=0;i<6;i++){
        int n;cin>>n;
        for(int k=0;k<n;k++){
            Term a;cin>>a.i>>a.j>>a.c;
            assert(a.i>=0&&a.i<=44&&a.j>=0&&a.j<N&&cin.good());
            input[i].push_back(a);deg[i]=max(deg[i],a.i);
        }
    }
    for(int ip=0;ip<np;ip++){
        cin>>p>>root;
        assert(p<(1u<<29)&&p>(1u<<26)&&pw(root,N/2)==p-1&&pw(2,N)!=1);
        nmod_init(&mod,p);
        vector<vector<u32>> tab[6];
        for(int j=0;j<6;j++){
            tab[j].assign(deg[j]+1,vector<u32>(N));
            for(auto a:input[j])tab[j][a.i][a.j]=mul((a.c+(int)p)%p,pw(2,a.j));
            for(auto &r:tab[j])transform(r,false);
        }
        vector<vector<u32>> R(mode==1?4:2,vector<u32>(N));
        for(int x=0;x<N;x++){
            for(int j=0;j<=M;j++)C[j]=tab[0][j][x];
            u32 iv=inv(C[M]);
            for(int j=0;j<M;j++)negc[j]=sub(0,mul(C[j],iv));
            V a[6];
            for(int j=1;j<6;j++){
                u64 q[45]={};for(int i=0;i<=deg[j];i++)q[i]=tab[j][i][x];
                a[j]=reduce(q,deg[j]);
            }
            V U=a[1],W=a[2],B=a[3],P=a[4],D=a[5];
            V mixed=64*(U*W*P);
            for(int i=0;i<2;i++){
                int s=1-2*i;
                V r=U-s*W,j=U+s*W;
                if(mode==1){
                    V z=sq(r)+sq(B)-4*P,b=2*(j*B);
                    R[i][x]=eval(sq(z-b)-s*mixed,124);
                    R[i+2][x]=eval(sq(z+b)-s*mixed,124);
                }else{
                    V v=sq(sq(r)+D+4*P),u=4*(sq(j)*D);
                    R[i][x]=eval(sq(v+u+s*mixed)-4*(v*u),248);
                }
            }
        }
        for(auto &a:R){
            transform(a,true);
            for(int i=X+1;i<N;i++)assert(!a[i]);
            for(int i=0;i<=X;i++)cout<<a[i]<<' ';
            cout<<'\n';
        }
        if(ip%10==0)cerr<<"mode "<<mode<<" prime "<<ip+1<<"/"<<np<<endl;
    }
}

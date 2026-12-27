// Integer resultant kernel. All arithmetic here is modular, with exact CRT bound in collinear.py.
// C and V[0..3] in Z[v,u], deg_v C=9, deg_v V_i <=32. H = (2 sum V_i^2 - (sum e_i V_i)^2)^2 - 64 prod e_i V_i.
// Per prime: NTT evaluates coefficients at every 4096th root of unity. Reduction modulo monic C saves work.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <string>
using namespace std;
using u32=uint32_t;
using u64=uint64_t;
constexpr int N=4096, M=9, V=32;
static u32 p,root;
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
    if(back){u32 n=inv(N);for(auto &x:a)x=mul(x,n);}
}
using Poly=array<u32,M+1>;
static int degree(const Poly& a){for(int i=M;i>=0;i--)if(a[i])return i;return -1;}
static Poly C;
static int d;
static Poly product(const Poly& a,const Poly& b){
    u32 h[2*M]={};
    for(int i=0;i<d;i++) for(int j=0;j<d;j++)h[i+j]=add(h[i+j],mul(a[i],b[j]));
    for(int i=2*d-2;i>=d;i--)if(h[i]) for(int j=0;j<d;j++)h[i-d+j]=sub(h[i-d+j],mul(h[i],C[j]));
    Poly r={};
    for(int j=0;j<d;j++)r[j]=h[j];
    return r;
}
static u32 resultant(Poly a,Poly b){
    int m=degree(a),n=degree(b);u32 r=1;
    if(n<0)return 0;
    while(n>0){
        // Res(a,b)=(-1)^(mn) lc(b)^(m-deg(rem)) Res(b, rem).
        if(m*n&1)r=sub(0,r);
        u32 iv=inv(b[n]);
        for(int i=m;i>=n;i--)if(a[i]){
            u32 f=mul(a[i],iv);
            for(int j=0;j<=n;j++)a[i-n+j]=sub(a[i-n+j],mul(f,b[j]));
        }
        int k=degree(a); if(k<0)return 0;
        r=mul(r,pw(b[n],m-k));
        swap(a,b);m=n;n=k;
    }
    return mul(r,pw(b[0],m));
}
struct term{int i,j;int64_t c;};
static vector<term> polys[5];
static vector<vector<u32>> tab[5];
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int k=0;k<=4;k++){
        int count;cin>>count; assert(cin.good());
        for(int t=0;t<count;t++){
            term a;cin>>a.i>>a.j>>a.c;assert(a.i>=0&&a.i<=(k?V:M)&&a.j>=0&&a.j<N);
            polys[k].push_back(a);
        }
    }
    int np;cin>>np;
    for(int ip=0;ip<np;ip++){
        cin>>p>>root;
        assert(p<(1u<<30)&&p>2&&pw(root,N)==1&&pw(root,N/2)==p-1);
        for(int k=0;k<=4;k++){
            tab[k].assign((k?V:M)+1,vector<u32>(N));
            for(auto a:polys[k])tab[k][a.i][a.j]=(a.c%p+p)%p;
            for(auto& row:tab[k])transform(row,false);
        }
        vector<vector<u32>> r(8,vector<u32>(N));
        for(int x=0;x<N;x++){
            for(int i=0;i<=M;i++)C[i]=tab[0][i][x];
            d=degree(C);
            if(d<0)continue;
            u32 lc=C[d],iv=inv(lc);
            for(int i=0;i<=d;i++)C[i]=mul(C[i],iv);
            Poly W[4]={},sq={},pr={};pr[0]=1;
            u32 lcsq=0,lcpr=1;
            for(int k=0;k<4;k++){
                u32 v[V+1];
                for(int j=0;j<=V;j++)v[j]=tab[k+1][j][x];
                lcsq=add(lcsq,mul(v[V],v[V]));lcpr=mul(lcpr,v[V]);
                for(int i=V;i>=d;i--)if(v[i]) for(int j=0;j<d;j++) v[i-d+j]=sub(v[i-d+j],mul(v[i],C[j]));
                for(int j=0;j<d;j++)W[k][j]=v[j];
                auto a=product(W[k],W[k]);
                for(int j=0;j<d;j++)sq[j]=add(sq[j],a[j]);
                pr=product(pr,W[k]);
            }
            u32 fac=pw(lc,4*V);
            for(int b=0;b<8;b++){
                Poly s=W[0];u32 l=tab[1][V][x],sign=1;
                for(int k=1;k<4;k++){
                    bool neg=(b>>(k-1))&1;
                    if(neg)sign=sub(0,sign);
                    l=neg?sub(l,tab[k+1][V][x]):add(l,tab[k+1][V][x]);
                    for(int j=0;j<d;j++)s[j]=neg?sub(s[j],W[k][j]):add(s[j],W[k][j]);
                }
                auto a=product(s,s);
                for(int j=0;j<d;j++)a[j]=sub(add(sq[j],sq[j]),a[j]);
                auto h=product(a,a);
                u32 coef=mul(64,sign);
                for(int j=0;j<d;j++)h[j]=sub(h[j],mul(coef,pr[j]));
                u32 z=mul(fac,d?resultant(C,h):1);
                if(d<M){
                    u32 f=sub(add(lcsq,lcsq),mul(l,l));
                    u32 top=sub(mul(f,f),mul(coef,lcpr));
                    z=mul(z,pw(top,M-d)); // fixed degree 128 even
                }
                r[b][x]=z;
            }
        }
        for(auto& a:r){
            transform(a,true);
            for(int i=2521;i<N;i++)assert(!a[i]);
            for(int i=0;i<=2520;i++)cout<<a[i]<<' ';
            cout<<'\n';
        }
    }
}

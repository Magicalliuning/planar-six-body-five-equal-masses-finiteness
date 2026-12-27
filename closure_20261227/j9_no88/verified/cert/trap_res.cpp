// A noncollinear with an opposite-spoke pair. Fixed (54,54) resultant.
// NTT on twice the Nth roots. Each transform uses exact modular arithmetic.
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
constexpr int M=54;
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
struct Term{int i,j;__int128 c;};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int np,X;
    cin>>N>>np>>X;
    assert(N==16384 && X==12312 && np>0);
    vector<Term> input[2];
    for(int i=0;i<2;i++){
        int n;cin>>n;assert(n>0);
        for(int k=0;k<n;k++){
            Term a;string val;cin>>a.i>>a.j>>val;
            assert(a.i>=0&&a.i<=M&&a.j>=0&&a.j<=114&&cin.good());
            a.c=0;
            assert(!val.empty()&&val.size()<=30);
            for(size_t h=(val[0]=='-');h<val.size();h++){
                assert(val[h]>='0'&&val[h]<='9');
                a.c=10*a.c+int(val[h]-'0');
            }
            if(val[0]=='-')a.c=-a.c;
            input[i].push_back(a);
        }
    }
    for(int ip=0;ip<np;ip++){
        cin>>p>>root;
        assert(p<(1u<<30)&&p>(1u<<26)&&pw(root,N/2)==p-1&&pw(2,N)!=1);
        nmod_init(&mod,p);
        vector<vector<u32>> tab[2];
        for(int j=0;j<2;j++){
            tab[j].assign(M+1,vector<u32>(N));
            for(auto a:input[j])tab[j][a.i][a.j]=mul((a.c%p+p)%p,pw(2,a.j));
            for(auto &r:tab[j])transform(r,false);
        }
        vector<u32> R(N);
        for(int x=0;x<N;x++){
            u64 a[M+1],b[M+1];
            for(int j=0;j<=M;j++){
                a[j]=tab[0][j][x];b[j]=tab[1][j][x];
            }
            if(!a[M]&&!b[M]){R[x]=0;continue;}
            // Degree M is even, so interchanging the two forms leaves the determinant unchanged.
            if(!a[M])for(int j=0;j<=M;++j)swap(a[j],b[j]);
            int m=M;
            while(m>=0&&!b[m])--m;
            if(m<0){R[x]=0;continue;}
            u32 val=m?_nmod_poly_resultant(a,M+1,b,m+1,mod):pw(b[0],M);
            R[x]=mul(val,pw(a[M],M-m));
        }
        transform(R,true);
        for(int i=X+1;i<N;i++)assert(!R[i]);
        for(int i=0;i<=X;i++)cout<<R[i]<<' ';
        cout<<'\n';
        if(ip%10==0)cerr<<"trapezoid prime "<<ip+1<<"/"<<np<<endl;
    }
}

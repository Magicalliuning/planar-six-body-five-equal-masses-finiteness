// Fixed-size Sylvester resultants in F_p. Grid cardinality strictly exceeds the bidegree bound.
// Input polynomials have variable order (t,y,x); project t. y can be absent.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <flint/nmod.h>
#include <flint/nmod_poly.h>
using namespace std;
using U=unsigned long;
static U prime;
static nmod_t mod;
static U pw(U a,long n){U b=1;for(;n;n>>=1,a=nmod_mul(a,a,mod)) if(n&1)b=nmod_mul(b,a,mod);return b;}
struct Poly{
    vector<vector<vector<U>>> a;
    long T,Y,X;
    void read(){
        long n;
        cin>>n>>T>>Y>>X;
        assert(n>0&&T>0&&Y>=0&&X>=0&&cin.good());
        a.assign(T+1,vector<vector<U>>(Y+1,vector<U>(X+1,0)));
        for(long k=0;k<n;k++){
            int i,j,h;U c;cin>>i>>j>>h>>c;
            assert(c<prime&&i>=0&&i<=T&&j>=0&&j<=Y&&h>=0&&h<=X);
            a[i][j][h]=c;
        }
    }
};
static U res(U* a,int m,U *b,int n){
    int d=m,e=n;
    while(d>=0&&!a[d])--d;
    while(e>=0&&!b[e])--e;
    if(d<0||e<0||(d<m&&e<n))return 0;
    U r;
    if(d==0)r=pw(a[0],e);
    else if(e==0)r=pw(b[0],d);
    else if(d>=e)r=_nmod_poly_resultant(a,d+1,b,e+1,mod);
    else {
        r=_nmod_poly_resultant(b,e+1,a,d+1,mod);
        if((d*e)&1)r=nmod_neg(r,mod);
    }
    if(d<m){
        r=nmod_mul(r,pw(b[n],m-d),mod);
        if(((m-d)*n)&1)r=nmod_neg(r,mod);
    }
    if(e<n)r=nmod_mul(r,pw(a[m],n-e),mod);
    return r;
}
static void interp(vector<U>&v, const vector<U>&x){
    if(x.size()==1)return;
    nmod_poly_t P;nmod_poly_init(P,prime);
    nmod_poly_interpolate_nmod_vec_fast(P,x.data(),v.data(),x.size());
    for(size_t i=0;i<x.size();i++)v[i]=nmod_poly_get_coeff_ui(P,i);
    nmod_poly_clear(P);
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n;cin>>prime>>n;
    assert(2<=n && n<=8 && prime<(1UL<<31));
    nmod_init(&mod,prime);
    vector<Poly> P(n);
    for(auto& f:P)f.read();
    long X=0,Y=0;
    vector<pair<int,int>> pairs;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        X=max(X,P[i].X*P[j].T+P[i].T*P[j].X);
        Y=max(Y,P[i].Y*P[j].T+P[i].T*P[j].Y);
        pairs.emplace_back(i,j);
    }
    vector<U> xs(X+1),ys(Y+1);
    for(long i=0;i<=X;i++)xs[i]=i+41;
    for(long j=0;j<=Y;j++)ys[j]=j+73;
    assert(max(X,Y)+100<prime);
    cerr<<"grid "<<X+1<<" x "<<Y+1<<endl;
    vector<vector<U>> grid(n);
    for(int k=0;k<n;k++){
        auto& f=P[k];
        long N=f.T+1;
        grid[k].resize((X+1)*(Y+1)*N);
        vector<U> tmp(X+1);
        for(long i=0;i<N;i++){
            for(long j=f.Y;j>=0;--j){
                auto& a=f.a[i][j];
                if(a.size()>2000){
                    _nmod_poly_evaluate_nmod_vec_fast(tmp.data(),a.data(),a.size(),xs.data(),xs.size(),mod);
                }else{
                    for(long h=0;h<=X;h++){
                        U t=0;
                        for(auto s=a.rbegin();s!=a.rend();++s)t=(t*xs[h]+*s)%prime;
                        tmp[h]=t;
                    }
                }
                for(long r=0;r<=Y;r++)for(long h=0;h<=X;h++){
                    U &v=grid[k][(r*(X+1)+h)*N+i];
                    v=(v*ys[r]+tmp[h])%prime;
                }
            }
        }
    }
    cout<<X<<' '<<Y<<'\n';
    for(auto [i,j]:pairs){
        vector<vector<U>> tab(Y+1,vector<U>(X+1));
        for(long r=0;r<=Y;r++){
            for(long h=0;h<=X;h++){
                long a=r*(X+1)+h;
                tab[r][h]=res(&grid[i][a*(P[i].T+1)],P[i].T,&grid[j][a*(P[j].T+1)],P[j].T);
            }
            interp(tab[r],xs);
        }
        if(Y){
            vector<U> tmp(Y+1);
            for(long h=0;h<=X;h++){
                for(long r=0;r<=Y;r++)tmp[r]=tab[r][h];
                interp(tmp,ys);
                for(long r=0;r<=Y;r++)tab[r][h]=tmp[r];
            }
        }
        for(auto& line:tab){for(auto v:line)cout<<v<<' ';cout<<'\n';}
        cerr<<"pair "<<i<<','<<j<<" done"<<endl;
    }
}

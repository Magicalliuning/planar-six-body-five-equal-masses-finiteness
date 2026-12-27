// Independent evaluation of integer resultants after reduction. No NTT,
// no quotient-polynomial H reduction, no CRT and no interpolation.
// Evaluate every coefficient polynomial by Horner at consecutive nonzero
// arguments; use the public univariate resultant on the fully expanded forms.
#include <flint/nmod_poly.h>
#include <flint/ulong_extras.h>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <array>
using namespace std;
using U=unsigned long;
static void must(bool b){ if(!b)throw runtime_error("bad data or residue"); }
static U p;
static U power(U a,long k){
    U r=1;while(k>0){if(k&1)r=r*a%p;k>>=1;a=a*a%p;}return r;
}
struct Poly{
    long d,x;
    vector<vector<U>> f;
    void read(){
        long n;cin>>d>>x>>n;
        must(bool(cin)&&d>0&&d<=300&&x>0&&x<=300&&n>0);
        f.assign(d+1,vector<U>(x+1,0));
        while(n--){
            long i,j;U v;cin>>i>>j>>v;
            must(bool(cin)&&i>=0&&i<=d&&j>=0&&j<=x&&v<p);
            f[i][j]=v;
        }
        for(auto &a:f)while(!a.empty()&&!a.back())a.pop_back();
    }
    void eval(nmod_poly_t z,U u)const{
        nmod_poly_zero(z);
        for(long i=0;i<=d;i++){
            auto &a=f[i];
            U v=0;
            for(auto j=a.rbegin();j!=a.rend();++j)v=(v*u+*j)%p;
            if(v)nmod_poly_set_coeff_ui(z,i,v);
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    try{
        long bound,n;cin>>p>>bound;
        must(p>1000000&&p<2147483647UL&&n_is_prime(p)&&bound>0&&bound<100000);
        Poly C,H;C.read();H.read();
        must(C.d*H.x+H.d*C.x<=bound);
        cin>>n;must(n>=1&&n<=bound+1);
        vector<U> r(n);
        for(auto &x:r){cin>>x;must(bool(cin)&&x<p);}
        nmod_poly_t f,g;nmod_poly_init(f,p);nmod_poly_init(g,p);
        long tested=0,skip=0,drop=0,neg=0;
        for(U a=2;tested<bound+1;++a){
            must(a<p&&skip<=C.x);
            C.eval(f,a);
            if(nmod_poly_degree(f)!=C.d){++skip;continue;}
            H.eval(g,a);
            U pred=0;
            for(auto i=r.rbegin();i!=r.rend();++i)pred=(pred*a+*i)%p;
            U known=0;
            if(!nmod_poly_is_zero(g)){
                long d=H.d-nmod_poly_degree(g);
                U lead=nmod_poly_get_coeff_ui(f,C.d);
                known=nmod_poly_resultant(f,g);
                if(d){++drop;known=known*power(lead,d)%p;}
            }
            must(known==pred);
            // Changing the highest coefficient by one changes every value on this grid.
            if((pred+power(a,n-1))%p!=known)++neg;
            ++tested;
        }
        must(neg==tested);
        nmod_poly_clear(f);nmod_poly_clear(g);
        cout<<tested<<' '<<skip<<' '<<drop<<' '<<neg<<'\n';
    }catch(const exception& e){cerr<<"REJECT "<<e.what()<<endl;return 1;}
}

// Exact enumeration for the two small-prime ranges described in SMALL_PRIMES.md.
// Each row P is a prime, sorted tails, scale trials, eligible cubic classes, solutions.
// Each S gives (p,a,b,T,R02,R03,R12,R13,R23). R01=1.
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
static bool prime(int p){
    for(int j=2;j*j<=p;++j) if(p%j==0)return false;
    return p>=2;
}
static void one(int p){
    assert(prime(p) && p>=5 && p<=800);
    auto mod=[p](int x){x%=p;return x<0?x+p:x;};
    std::vector<int> inv(p),sqr(p);
    inv[1]=1;
    for(int a=2;a<p;a++) inv[a]=p-int((long long)(p/a)*inv[p%a]%p);
    std::vector<std::vector<int>> CB(p);
    for(int a=1;a<p;a++){
        assert(inv[a]*a%p==1);
        sqr[a]=a*a%p; CB[sqr[a]*a%p].push_back(a);
    }
    std::vector<std::vector<int>> CS(p);
    for(int a=1;a<p;a++)CS[a]=CB[sqr[a]];
    long long tails=0,tested=0,eligible=0,solutions=0;
    for(int a=2;a<p-1;a++)for(int b=a+1;b<p-1;b++){
        int c=mod(-1-a-b);
        if(c<=b || c==p-1)continue;
        ++tails;
        int v[6]={a,b,c,a*b%p,a*c%p,b*c%p};
        for(int t=1;t<p;++t){
            ++tested;
            int d0=mod(1-t*a);
            if(!d0)continue;
            int j=1,ids[6]={};
            for(;j<6;++j){
                int x=mod(1-t*v[j]);
                if(!x)break;
                ids[j]=d0*inv[x]%p;
                if(CS[ids[j]].empty())break;
            }
            if(j!=6)continue;
            ++eligible;
            for(int r:CS[ids[1]])for(int s:CS[ids[2]])for(int h:CS[ids[3]]){
                int q=(a+b*r+c*s)%p;
                int l=mod(mod(q-1-b*h)*inv[c]);
                if(sqr[l]*l%p!=sqr[ids[4]])continue;
                int k=mod(mod(q-r-a*h)*inv[c]);
                if(sqr[k]*k%p!=sqr[ids[5]] || mod(s+a*l+b*k-q))continue;
                std::cout<<"S "<<p<<' '<<a<<' '<<b<<' '<<t<<' '<<r<<' '<<s<<' '<<h<<' '<<l<<' '<<k<<'\n';
                ++solutions;
            }
        }
    }
    assert(6*tails==(p-5)*(p-7) && tested==tails*(p-1));
    std::cout<<"P "<<p<<' '<<tails<<' '<<tested<<' '<<eligible<<' '<<solutions<<std::endl;
}
int main(){
    for(int p=5;p<=353;++p)if(prime(p))one(p);
    for(int p:{359,367,691,733})one(p);
}

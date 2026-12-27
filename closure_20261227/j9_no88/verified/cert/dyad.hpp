// Positive dyadic endpoints. Only integer operations decide a comparison.
// Root approximations are suggestions, checked by exact powers before use.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>
#include <fstream>
#include <iostream>
using namespace std;
using U=uint64_t;
using Z=unsigned __int128;
#ifndef BITS
#define BITS 40
#endif
constexpr int bits=BITS;
static_assert(bits>=30 && bits<=42);
static constexpr int High=10000000,Low=-High;
static constexpr U Hbit=U(1)<<(bits-1);
static inline void require(bool t){if(!t)throw runtime_error("invalid certificate or arithmetic assertion");}
static inline int bitlen(Z m){
    U a=m>>64;return a?128-__builtin_clzll(a):64-__builtin_clzll(U(m));
}
struct D{
    U m;
    int e;
    D():m(0),e(Low){}
    D(int z):m(0),e(Low){
        if(z){require(z>0&&U(z)<Hbit);e=bitlen(z)-bits;m=U(z)<<(-e);}
    }
    static D make(U n,int t){
        if(n==0)return D();
        require(n>=Hbit&&n<2*Hbit&&t>Low&&t<=High);
        D a;a.m=n;a.e=t;return a;
    }
    static D round(Z m,int e,bool up){
        if(!m)return D();
        int n=bitlen(m)-bits;
        if(n<0)return make(U(m)<<(-n),e+n);
        Z a=m>>n;
        if(up&&(a<<n)!=m)++a;
        if(a==2*Hbit){a>>=1;++n;}
        return make(U(a),e+n);
    }
    double view()const{return ldexp(double(m),e);}
    friend bool operator<(D a,D b){return a.e==b.e?a.m<b.m:a.e<b.e;}
    friend bool operator==(D a,D b){return a.m==b.m&&a.e==b.e;}
    friend bool operator!=(D a,D b){return !(a==b);}
    friend bool operator>(D a,D b){return b<a;}
    friend bool operator<=(D a,D b){return !(b<a);}
    friend bool operator>=(D a,D b){return !(a<b);}
};
static const D inf=D::make(Hbit,High);
static inline D plus_d(D a,D b,bool up){
    if(a<b)swap(a,b);
    if(!b.m||a==inf)return a;
    int s=a.e-b.e;
    if(s>80)return up?D::round(a.m+1,a.e,true):a;
    return D::round((Z(a.m)<<s)+b.m,b.e,up);
}
static inline D minus_d(D a,D b,bool up){ // max(0,a-b)
    if(a==inf)return b==inf&&!up?D():inf;
    if(a<=b)return D();
    if(!b.m)return a;
    int s=a.e-b.e;
    if(s>80)return up?a:D::round(a.m-1,a.e,false);
    return D::round((Z(a.m)<<s)-b.m,b.e,up);
}
static inline D times_d(D a,D b,bool up){
    if(!a.m||!b.m)return D();
    if(a==inf||b==inf)return inf;
    return D::round(Z(a.m)*b.m,a.e+b.e,up);
}
static inline D quot_d(D a,D b,bool up){
    if(!b.m)return up?inf:(a.m?inf:D());
    if(b==inf)return a==inf&&up?inf:D();
    if(!a.m||a==inf)return a;
    Z w=Z(a.m)<<bits;
    U q=U(w/b.m);
    if(up&&Z(q)*b.m!=w)++q;
    return D::round(q,a.e-b.e-bits,up);
}
static inline D radical(D a,int k,bool up){
    if(!a.m||a==inf)return a;
    require(k==2||k==3);
    int s=(bits-1)*(k-1);
    s+=((a.e-s)%k+k)%k;
    Z n=Z(a.m)<<s;
    // n has <=126 bits, its root has <=42 bits.
    double guess=(k==2?sqrt(double(n)):cbrt(double(n)));
    require(guess>=.5*Hbit&&guess<=3.*Hbit);
    U z=U(guess);
    auto powk=[k](U a)->Z{return k==2?Z(a)*a:Z(a)*a*a;};
    while(powk(z)>n)--z;
    while(powk(z+1)<=n)++z;
    require(z>=Hbit&&z<2*Hbit&&powk(z)<=n&&powk(z+1)>n);
    return D::round(z+int(up&&powk(z)!=n),(a.e-s)/k,up);
}
static inline D ad(D a,D b){return plus_d(a,b,false);}
static inline D au(D a,D b){return plus_d(a,b,true);}
static inline D sd(D a,D b){return minus_d(a,b,false);}
static inline D su(D a,D b){return minus_d(a,b,true);}
static inline D mdn(D a,D b){return times_d(a,b,false);}
static inline D mup(D a,D b){return times_d(a,b,true);}
static inline D qd(D a,D b){return quot_d(a,b,false);}
static inline D qu(D a,D b){return quot_d(a,b,true);}
static inline D sqd(D a){return radical(a,2,false);}
static inline D squ(D a){return radical(a,2,true);}
static inline D cbd(D a){return radical(a,3,false);}
static inline D cbu(D a){return radical(a,3,true);}
static inline D cod(D a){return mdn(a,mdn(a,a));}
static inline D cou(D a){return mup(a,mup(a,a));}
struct B{
    D l,h;
    B():l(),h(inf){}
    B(int a):l(a),h(a){}
    B(D a):l(a),h(a){}
    B(D a,D b):l(a),h(b){}
    bool meet(B b){
        l=max(l,b.l);h=min(h,b.h);
        return l<=h&&l!=inf&&h>0;
    }
    void show()const{printf("[%.10g %.10g] ",l.view(),h.view());}
};
static inline B operator*(B a,B b){return {mdn(a.l,b.l),mup(a.h,b.h)};}
static inline B operator/(B a,B b){return {qd(a.l,b.h),qu(a.h,b.l)};}
static inline B operator+(B a,B b){return {ad(a.l,b.l),au(a.h,b.h)};}
static inline B subpos(B a,B b){return {sd(a.l,b.h),su(a.h,b.l)};}
static inline B sq(B a){return a*a;}
static inline B cube(B a){return {cod(a.l),cou(a.h)};}
static inline B root(B a){return {cbd(a.l),cbu(a.h)};}
static inline B sroot(B a){return {sqd(a.l),squ(a.h)};}
static inline B mag(B a,B b){return {max(sd(a.l,b.h),sd(b.l,a.h)),au(a.h,b.h)};}
static inline B mix(B a){return {a.l==inf?D(1):qd(a.l,au(1,a.l)),a.h==inf?D(1):min(D(1),qu(a.h,ad(1,a.h)))};}
static inline B complement(B a){return subpos(1,a);}
static inline B ratio(B a,int e){
    switch(e){case 0:return 1;case 1:return a;case -1:return B(1)/a;case 2:return sq(a);case -2:return B(1)/sq(a);}
    throw runtime_error("bad exponent");
}

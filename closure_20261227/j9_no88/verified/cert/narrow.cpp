// Descartes isolation on (0,1) and its reciprocal. Exact integer
// transformations and exact final endpoint signs. Arb proposes brackets only.
#include <flint/fmpz_poly.h>
#include <flint/fmpq.h>
#include <flint/arb_poly.h>
#include <cstdio>
#include <cassert>
#include <stdexcept>
#ifdef NDEBUG
#error assertions required
#endif
using U=unsigned long;
static fmpz_t one;
static slong n;
static void shift2(fmpz_poly_t h,const fmpz_poly_t f){
    fmpz_poly_taylor_shift(h,f,one);
    assert(h->length==n+1);
    for(slong i=1;i<=n;i++) fmpz_mul_2exp(h->coeffs+i,h->coeffs+i,i);
}
static int signat(const fmpz_poly_t f,const fmpz_t a,const fmpz_t b){
    fmpq_t x,y;fmpq_init(x);fmpq_init(y);
    fmpq_set_fmpz_frac(x,a,b);fmpz_poly_evaluate_fmpq(y,f,x);
    int s=fmpq_sgn(y);fmpq_clear(x);fmpq_clear(y);
    assert(s!=0);return s;
}
static void narrow(const fmpz_poly_t f,const fmpz_poly_t q,slong lev,U left) {
    const slong prec=320, steps=176;
    fmpz_t a,b,u,v,l,m;
    fmpz_init(a);fmpz_init(b);fmpz_init(u);fmpz_init(v);fmpz_init(l);fmpz_init(m);
    arb_poly_t aq;arb_poly_init(aq);arb_poly_set_fmpz_poly(aq,q,prec);
    arb_t x,y;arb_init(x);arb_init(y);
    int s=fmpz_sgn(q->coeffs);assert(s!=0&&fmpz_sgn(q->coeffs+n)==-s);
    fmpz_zero(a);fmpz_one(b);
    for(slong i=0;i<steps;i++){
        fmpz_mul_2exp(a,a,1);fmpz_mul_2exp(b,b,1);
        fmpz_add_ui(u,a,1);fmpz_sub(v,b,u);
        arb_set_fmpz(x,u);arb_div_fmpz(x,x,v,prec);
        arb_poly_evaluate(y,aq,x,prec);
        int t=arb_is_positive(y)?1:arb_is_negative(y)?-1:signat(q,u,v);
        if(s==t)fmpz_set(a,u);
    }
    fmpz_mul_ui(l,b,left);fmpz_add(l,l,a);
    fmpz_mul_2exp(m,b,lev);
    assert(signat(f,l,m)==s);
    fmpz_add_ui(u,l,1);
    assert(signat(f,u,m)==-s);
    printf(" %d ",s);fmpz_print(l);printf(" %ld",steps+lev);
    fmpz_clear(a);fmpz_clear(b);fmpz_clear(u);fmpz_clear(v);fmpz_clear(l);fmpz_clear(m);
    arb_clear(x);arb_clear(y);arb_poly_clear(aq);
}
static void visit(const fmpz_poly_t f,const fmpz_poly_t q,slong lev,U left,int inv){
    assert(lev<50&&q->length==n+1&&fmpz_sgn(q->coeffs)!=0);
    int changes=0,last=0;
    for(slong i=0;i<=n;i++){
        int ss=fmpz_sgn(q->coeffs+i);if(!ss)continue;
        if(last&&ss!=last)changes++;
        last=ss;
    }
    printf("%d %ld %lu %d",inv,lev,left,changes);
    printf(" %lu %lu",fmpz_poly_evaluate_mod(q,2,1000000087UL),
                      fmpz_poly_evaluate_mod(q,3,1000000123UL));
    if(changes==1)narrow(f,q,lev,left);
    printf("\n");fflush(stdout);
    if(changes<2)return;
    fmpz_poly_t tmp,r;fmpz_poly_init(tmp);fmpz_poly_init(r);
    fmpz_poly_reverse(tmp,q,n+1);
    shift2(r,tmp);fmpz_poly_reverse(tmp,r,n+1);
    visit(f,tmp,lev+1,2*left,inv);
    shift2(r,q);visit(f,r,lev+1,2*left+1,inv);
    fmpz_poly_clear(tmp);fmpz_poly_clear(r);
}
int main(){
    flint_set_num_threads(1);
    fmpz_poly_t p,f,q;fmpz_poly_init(p);fmpz_poly_init(f);fmpz_poly_init(q);
    fmpz_init(one);fmpz_one(one);
    assert(fmpz_poly_fread(stdin,p)==1);
    n=fmpz_poly_degree(p);assert(n>=1&&n<5000);
    for(int inv=0;inv<2;inv++){
        if(inv)fmpz_poly_reverse(f,p,n+1);else fmpz_poly_set(f,p);
        fmpz_poly_reverse(q,f,n+1);
        fmpz_poly_taylor_shift(q,q,one);
        fmpz_poly_reverse(q,q,n+1);
        visit(f,q,0,0,inv);
    }
    fmpz_poly_clear(p);fmpz_poly_clear(f);fmpz_poly_clear(q);fmpz_clear(one);
    flint_cleanup();
}

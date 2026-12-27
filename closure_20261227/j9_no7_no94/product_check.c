/* Independent norm identity verification over primes below 2^61.
   Decimation in frequency, with evaluation points in bit-reversed order.
   No dependency on the resultant, interpolation or integer-division kernels. */
typedef unsigned long word;
typedef unsigned __int128 wide;
typedef struct { word w, lead; } pair;
static inline word add(word x, word y, word p){
    word r=x+y; return r>=p ? r-p : r;
}
static inline word sub(word x, word y, word p){
    return x>=y ? x-y : x+p-y;
}
static inline word mul(word x, word y, word p){
    return (word)(((wide)x*y)%p);
}
static inline pair prepare(word y, word p){
    pair v={y,(word)(((wide)y<<64)/p)}; return v;
}
static inline word constant_product(word x, pair b, word p){
    word q=(word)(((wide)x*b.lead)>>64);
    word r=x*b.w-q*p; /* true remainder is in [0,2p) even if products wrap */
    return r>=p ? r-p : r;
}
static void transform(word *restrict row, word n, word p, const pair *restrict ws){
    for(word h=n/2,step=1;h;h/=2,step*=2){
        for(word start=0;start<n;start+=2*h){
            for(word j=0;j<h;j++){
                word x=row[start+j], y=row[start+h+j];
                row[start+j]=add(x,y,p);
                row[start+h+j]=constant_product(sub(x,y,p),ws[j*step],p);
            }
        }
    }
}
/* rows a,b,c,V,D,Q,U. Every node must satisfy det=V^3 D Q.
   Return zero on any failure. Positive result counts detected Q+1 changes. */
word verify_product(word *rows, word n, word p, word w, pair *ws){
    if(n<2 || (n&(n-1)) || p>=(1UL<<61) || !w || w>=p)return 0;
    pair step=prepare(w,p);word root=1;
    for(word i=0;i<n/2;i++){
        ws[i]=prepare(root,p);
        root=constant_product(root,step,p);
    }
    if(root!=p-1)return 0;
    for(word i=0;i<7;i++)transform(rows+i*n,n,p,ws);
    word detected=0;
    for(word i=0;i<n;i++){
        word a=rows[i],b=rows[i+n],c=rows[i+2*n];
        word v=rows[i+3*n],d=rows[i+4*n],q=rows[i+5*n],u=rows[i+6*n];
        word y=mul(c,u,p),z=mul(b,u,p);
        word f=mul(a,sub(mul(a,a,p),mul(y,b,p),p),p);
        word g=mul(y,sub(mul(a,b,p),mul(y,c,p),p),p);
        word h=mul(z,sub(mul(b,b,p),mul(a,c,p),p),p);
        word lhs=add(sub(f,g,p),h,p);
        word rhs=mul(mul(v,v,p),mul(v,d,p),p);
        if(lhs!=mul(rhs,q,p))return 0;
        detected+=(lhs!=mul(rhs,add(q,1,p),p));
    }
    return detected;
}

// Public FLINT nmod_poly ABI, x86_64, 64-bit limbs
typedef unsigned long ul;
typedef long sl;
typedef struct { ul *c; sl alloc, n; ul reserved[12]; } P;
extern void nmod_poly_init2(P*,ul,sl);
extern void nmod_poly_clear(P*);
extern ul nmod_poly_resultant(P*,P*);
extern void nmod_poly_interpolate_nmod_vec_fast(P*,ul*,ul*,sl);
extern void nmod_poly_evaluate_nmod_vec(ul*,P*,ul*,sl);
extern void *malloc(ul);
extern void free(void*);
static ul power(ul a,sl n,ul p){ul r=1;while(n){if(n&1)r=r*a%p; a=a*a%p;n>>=1;}return r;}
// F[i*nx+j] is coefficient y^i x^j. Evaluate over first n x-values.
static void evalrows(ul p,sl n,ul *xs,ul *f,sl ny,sl nx,ul *out){
 P t; nmod_poly_init2(&t,p,nx);
 sl i,j;for(i=0;i<ny;i++){
 for(j=0;j<nx;j++) t.c[j]=f[i*nx+j];
 t.n=nx;while(t.n && !t.c[t.n-1])t.n--;
 nmod_poly_evaluate_nmod_vec(out+i*n,&t,xs,n);
 }
 nmod_poly_clear(&t);
}
static ul fixed(P *a,P *b,sl m,sl n,ul p){
 if(!a->n || !b->n)return 0;
 if(a->n<=m && b->n<=n)return 0;
 ul r=nmod_poly_resultant(a,b);
 if(a->n<=m){sl h=m+1-a->n;r=r*power(b->c[n],h,p)%p;if((h&n&1)&&r)r=p-r;}
 if(b->n<=n){sl h=n+1-b->n;r=r*power(a->c[m],h,p)%p;}
 return r;
}
int bivar(ul p,sl n,ul *xs,ul *f,sl m,sl dx,ul *g,sl k,sl ex,ul *out,ul *raw,sl drop){
 if(p>=4294967296UL || n<2 || m<1|| k<1)return 1;
 ul *F=malloc(sizeof(ul)*n*(m+1)),*G=malloc(sizeof(ul)*n*(k+1));
 if(!F||!G)return 2;
 evalrows(p,n,xs,f,m+1,dx+1,F);
 evalrows(p,n,xs,g,k+1,ex+1,G);
 P a,b,h; nmod_poly_init2(&a,p,m+1); nmod_poly_init2(&b,p,k+1); nmod_poly_init2(&h,p,n);
 sl i,j;
 for(i=0;i<n;i++){
  for(j=0;j<=m;j++)a.c[j]=F[j*n+i];
  for(j=0;j<=k;j++)b.c[j]=G[j*n+i];
  a.n=m+1;b.n=k+1;
  while(a.n && !a.c[a.n-1])a.n--;
  while(b.n && !b.c[b.n-1])b.n--;
  raw[i]=fixed(&a,&b,m,k,p);
  if(drop)raw[i]=raw[i]*power(xs[i],p-1-(drop%(p-1)),p)%p;
 }
 nmod_poly_interpolate_nmod_vec_fast(&h,xs,raw,n);
 for(i=0;i<n;i++)out[i]=i<h.n?h.c[i]:0;
 nmod_poly_clear(&h);nmod_poly_clear(&b);nmod_poly_clear(&a);
 free(F);free(G);
 return 0;
}


// Radix-2 transform using an explicit primitive n-th root. Inputs are dense and padded.
// Euclidean resultant. Interim modular products use a precomputed 32-bit quotient.
static inline ul recip(ul a,ul p){
 sl x=0,y=1;
 ul b=p;
 while(a>1){ul q=b/a; ul t=b-q*a; b=a;a=t;sl z=x-(sl)q*y; x=y;y=z;}
 return y<0?y+p:y;
}
static inline ul fastfixed(P *A,P *B,sl m,sl n,ul p){
 if(!A->n || !B->n)return 0;
 if(A->n<=m||B->n<=n)return fixed(A,B,m,n,p);
 ul *a=A->c,*b=B->c,rs=1;int sign=0;
 while(n>0){
  sign^=(m&n&1);
  sl k=m;
  if(m>=n){
   ul inv=recip(b[n],p);
   for(sl i=m;i>=n;i--){
    ul mu=a[i]*inv%p;
    if(!mu)continue;
    ul high=(mu<<32)/p;
    ul *restrict dest=a+i-n;
    for(sl j=0;j<n;j++){
     ul z=b[j]*mu-((b[j]*high)>>32)*p;
     ul t=dest[j]+2*p-z;
     t=t>=2*p?t-2*p:t;
     dest[j]=t>=p?t-p:t;
    }
   }
   k=n-1; while(k>=0&&!a[k])k--;
   if(k<0)return 0;
   if(m-k==2)rs=(rs*b[n]%p)*b[n]%p;
   else if(m-k==1)rs=rs*b[n]%p;
   else rs=rs*power(b[n],m-k,p)%p;
  }
  ul *tmp=a;a=b;b=tmp;m=n;n=k;
 }
 rs=rs*power(b[0],m,p)%p;
 return sign&&rs?p-rs:rs;
}

static void ntt(ul *a,sl n,ul *pw,ul p){
 sl i,j,k,h,s;ul x,y;
 for(i=1,j=0;i<n;i++){k=n>>1;while(j&k){j^=k;k>>=1;}j^=k;if(i<j){x=a[i];a[i]=a[j];a[j]=x;}}
 for(h=1;h<n;h<<=1){
  s=n/(h+h);
  for(i=0;i<n;i+=h+h) for(j=0,k=0;j<h;j++,k+=s){
   x=a[i+j];y=a[i+j+h];
   if(y){
    y=y*pw[k]%p;
    a[i+j]=x+y>=p?x+y-p:x+y;
    a[i+j+h]=x<y?x+p-y:x-y;
   }else a[i+j+h]=x;
  }
 }
}
static void roots(ul *pw,sl n,ul r,ul p){sl i;pw[0]=1;for(i=1;i<n;i++)pw[i]=pw[i-1]*r%p;}
static void make(ul *dst,ul *src,sl ny,sl nx,sl n,ul *pw,ul p){
 sl i,j;
 for(i=0;i<ny;i++){
  ul *a=dst+i*n;
  for(j=0;j<nx;j++)a[j]=src[i*nx+j];
  for(j=nx;j<n;j++)a[j]=0;
  ntt(a,n,pw,p);
 }
}
int bntt(ul p,sl n,ul w,ul *f,sl m,sl dx,ul *g,sl k,sl ex,ul *out,sl drop){
 if(p>=4294967296UL || n<2 || m<1|| k<1||n<=dx||n<=ex||power(w,n/2,p)!=p-1)return 1;
 ul *F=malloc(sizeof(ul)*n*(m+1)),*G=malloc(sizeof(ul)*n*(k+1)),*pw=malloc(sizeof(ul)*n);
 if(!F||!G||!pw)return 2;
 roots(pw,n,w,p);
 make(F,f,m+1,dx+1,n,pw,p);
 make(G,g,k+1,ex+1,n,pw,p);
 P a,b; nmod_poly_init2(&a,p,m+1); nmod_poly_init2(&b,p,k+1);
 sl i,j;ul s=power(n,p-2,p);
 for(i=0;i<n;i++){
  for(j=0;j<=m;j++)a.c[j]=F[j*n+i];
  for(j=0;j<=k;j++)b.c[j]=G[j*n+i];
  a.n=m+1;b.n=k+1;
  while(a.n && !a.c[a.n-1])a.n--;
  while(b.n && !b.c[b.n-1])b.n--;
  out[i]=fastfixed(&a,&b,m,k,p)*s%p*pw[((n-(drop&(n-1)))*i)&(n-1)]%p;
 }
 roots(pw,n,power(w,p-2,p),p); ntt(out,n,pw,p);
 nmod_poly_clear(&b);nmod_poly_clear(&a);
 free(F);free(G);free(pw);
 return 0;
}

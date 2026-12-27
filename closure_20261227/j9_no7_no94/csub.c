// Monic cubic extension evaluated on split fibres. No floating-point arithmetic.
#include "fastres.c"
typedef unsigned int ui;
typedef unsigned __int128 wide;
extern long clock(void);
static inline ul modmul(ul a,ul b,ul p,ul bar){
 ul r=a*b;
 ul q=(ul)(((wide)r*bar)>>64);
 r-=q*p;
 return r>=p?r-p:r;
}
static inline ul sh(ul a,ul b,ul hi,ul p){
 ul t=a*b-((a*hi)>>32)*p;
 return t>=p?t-p:t;
}
static inline ul plus(ul a,ul b,ul p){return a+b>=p?a+b-p:a+b;}
static inline ul minus(ul a,ul b,ul p){return a<b?a+p-b:a-b;}
#define M 256
#define L 128
#define GRID (M*L)
#define BLOCK 32
typedef struct {ul *xp,*cp,*ct,*m0,*m1,*W,*T;sl n; } Plan;
static void prepare(Plan *G,ul p,ul w,ul shift,ul *u,sl du,sl lim,ul *xs,ul *z1){
 ul eta=power(w,L,p),r=shift,bar=~0UL/p;
 G->xp=malloc(GRID*8); G->cp=malloc(GRID*8);G->ct=malloc(GRID*8);
 G->m0=malloc(GRID*8);G->m1=malloc(GRID*8);
 G->W=malloc(M*8);G->T=malloc(M*8); G->n=0;
 for(sl i=0;i<L;i++){
  ul a=1;
  for(sl j=0;j<M;j++){
   G->m0[j*L+i]=a;
   G->m1[j*L+i]=(a<<32)/p;
   a=modmul(a,r,p,bar);
  }
  r=modmul(r,w,p,bar);
 }
 roots(G->W,M,eta,p);
 for(sl j=0;j<M;j++)G->T[j]=(G->W[j]<<32)/p;
 ul d=p%9==4?(2*p+1)/9:(p+2)/9;
 for(sl j=0;j<M&&G->n<lim;j++)for(sl i=0;i<L&&G->n<lim;i++){
  ul v=modmul(G->m0[L+i],G->W[j],p,bar);
  ul a=0;
  for(sl k=du;k>=0;k--)a=plus(modmul(a,v,p,bar),u[k],p);
  if(!a)continue;
  ul z=power(a,d,p);
  if(modmul(modmul(z,z,p,bar),z,p,bar)!=a)continue;
  sl h=G->n++;G->xp[h]=j*L+i;xs[h]=v;z1[h]=z;
  G->cp[h]=z;
  G->ct[h]=modmul(z,z,p,bar);
 }
}
static void release(Plan *G){
 free(G->xp);free(G->cp);free(G->ct);free(G->m0);free(G->m1);free(G->W);free(G->T);
}
// Each row is a length <=256 polynomial evaluated on a grid of 128 FFTs.
static void expand(ul *restrict out,const ul *restrict coef,sl d,Plan *G,ul p){
 ul *restrict a=G->m0,*restrict b=G->m1;
 for(sl j=0,r=0;j<M;j++){
  ul h=j<=d?coef[j]:0;
  if(h)for(sl i=0;i<L;i++)out[r*L+i]=sh(h,a[j*L+i],b[j*L+i],p);
  else for(sl i=0;i<L;i++)out[r*L+i]=0;
  sl k=M>>1;while((r&k)&&k){r^=k;k>>=1;}r^=k;
 }
 for(sl h=1;h<M;h*=2){
  sl step=M/(h+h);
  for(sl j=0;j<M;j+=h+h)for(sl k=0;k<h;k++){
   ul *restrict F=out+(j+k)*L;
   ul w=G->W[k*step],t=G->T[k*step];
   for(sl i=0;i<L;i++){
    ul x=F[i],y=sh(F[i+h*L],w,t,p);
    F[i]=plus(x,y,p);F[i+h*L]=minus(x,y,p);
   }
  }
 }
}
static void prepared(Plan *G,ul *f,sl m,sl deg,ul p,ul omega,ul *dest,sl off,sl total){
 ul *buf=malloc(3*GRID*8),bar=~0UL/p;
 ul ww=omega*omega%p;
 for(sl j=0;j<=m;j++){
  for(sl k=0;k<3;k++)expand(buf+k*GRID,f+(3*j+k)*(deg+1),deg,G,p);
  ul *to=dest+j*total*3+off*3;
  for(sl i=0;i<G->n;i++){
   sl a=G->xp[i];
   ul A=buf[a],B=modmul(buf[a+GRID],G->cp[i],p,bar),C=modmul(buf[a+2*GRID],G->ct[i],p,bar);
   to[3*i]=plus(A,plus(B,C,p),p);
   to[3*i+1]=plus(A,plus(modmul(B,omega,p,bar),modmul(C,ww,p,bar),p),p);
   to[3*i+2]=plus(A,plus(modmul(B,ww,p,bar),modmul(C,omega,p,bar),p),p);
  }
 }
 free(buf);
}
static sl resbulk(ul *aa,ul *bb,sl ma,sl nb,sl len,ul *out,ul p){
 sl stride=BLOCK;
 ul *mem=malloc(2*((ma>nb?ma:nb)+1)*BLOCK*8);
 P fa,fb;nmod_poly_init2(&fa,p,ma+1);nmod_poly_init2(&fb,p,nb+1);
 ul bar=~0UL/p;
 sl fall=0;
 for(sl start=0;start<len;start+=BLOCK){
  sl tail=len-start<BLOCK?len-start:BLOCK;
  ul *a=mem,*b=mem+((ma>nb?ma:nb)+1)*stride;
  sl m=ma,n=nb;
  for(sl j=0;j<=m;j++)for(sl i=0;i<tail;i++)a[j*stride+i]=aa[j*len+start+i];
  for(sl j=0;j<=n;j++)for(sl i=0;i<tail;i++)b[j*stride+i]=bb[j*len+start+i];
  if(tail<BLOCK){
   for(sl j=0;j<=m;j++)for(sl i=tail;i<BLOCK;i++)a[j*stride+i]=a[j*stride];
   for(sl j=0;j<=n;j++)for(sl i=tail;i<BLOCK;i++)b[j*stride+i]=b[j*stride];
  }
  ul r[BLOCK],failed[BLOCK],inv[BLOCK],u[BLOCK],q[BLOCK],pre[BLOCK];
  for(sl i=0;i<BLOCK;i++){r[i]=1;failed[i]=!a[m*stride+i]||!b[n*stride+i];}
  int sign=0;
  if(m<n){sign=(m&n&1);ul *tmp=a;a=b;b=tmp;sl z=m;m=n;n=z;}
  while(n>1){
   sign^=(m&n&1);
   ul *lc=b+n*stride;
   ul prod=1;
   for(sl i=0;i<BLOCK;i++){
    pre[i]=prod;
    if(!lc[i]){failed[i]=1;lc[i]=1;}
    prod=modmul(prod,lc[i],p,bar);
    r[i]=modmul(r[i],m-n==1?modmul(lc[i],lc[i],p,bar):power(lc[i],m-n+1,p),p,bar);
   }
   prod=recip(prod,p);
   for(sl i=BLOCK-1;i>=0;i--){
    inv[i]=modmul(prod,pre[i],p,bar);
    prod=modmul(prod,lc[i],p,bar);
   }
   for(sl k=m;k>=n;k--){
    for(sl i=0;i<BLOCK;i++){
     u[i]=modmul(a[k*stride+i],inv[i],p,bar);
     q[i]=(u[i]<<32)/p;
    }
    ul *restrict dst=a+(k-n)*stride;
    for(sl j=0;j<n;j++)for(sl i=0;i<BLOCK;i++){
     ul y=b[j*stride+i];
     ul z=y*u[i]-((y*q[i])>>32)*p;
     ul t=dst[j*stride+i]+2*p-z;
     t=t>=2*p?t-2*p:t;
     dst[j*stride+i]=t>=p?t-p:t;
    }
   }
   ul *tmp=a;a=b;b=tmp;m=n;n--;
  }
  for(sl i=0;i<tail;i++){
   if(failed[i]){
    for(sl j=0;j<=ma;j++)fa.c[j]=aa[j*len+start+i];
    for(sl j=0;j<=nb;j++)fb.c[j]=bb[j*len+start+i];
    fa.n=ma+1;fb.n=nb+1;
    while(fa.n&&!fa.c[fa.n-1])fa.n--;
    while(fb.n&&!fb.c[fb.n-1])fb.n--;
    out[start+i]=fastfixed(&fa,&fb,ma,nb,p);fall++;
   }else{
    ul h=modmul(r[i],b[i],p,bar);
    out[len+start+i]=modmul(r[i],b[stride+i],p,bar);
    out[start+i]=h;
   }
  }
 }
 free(mem);nmod_poly_clear(&fa);nmod_poly_clear(&fb);return fall;
}
#include "cinterp.inc"
int cresult(ul p,ul w,ul omega,ul *shifts,sl count,ul *U,sl du,
            ul *f,sl m,sl df,ul *g,sl n,sl dg,sl len,sl low,ul *out,ul *times){
 long t0=clock();
 if((p%9!=4 && p%9!=7)||p>=4294967296UL||df>=M||dg>=M||power(w,GRID/2,p)!=p-1||power(omega,3,p)!=1||omega==1)return -1;
 ul *xs=malloc(len*8),*us=malloc(len*8),*A=malloc(len*3*(m+1)*8),*B=malloc(len*3*(n+1)*8),*R=malloc(len*6*8);
 sl off=0;sl *index=malloc(8*len),finish[16];
 for(sl k=0;k<count&&off<len;k++){
  Plan G;
  prepare(&G,p,w,shifts[k],U,du,len-off,xs+off,us+off);
  prepared(&G,f,m,df,p,omega,A,off,len);
  prepared(&G,g,n,dg,p,omega,B,off,len);
  for(sl i=0;i<G.n;i++)index[off+i]=(G.xp[i]/L)*L+(G.xp[i]%L);
  off+=G.n; finish[k]=off;
  release(&G);
 }
 if(off<len){free(xs);free(us);free(A);free(B);free(R);return -2;}
 times[0]=clock()-t0;
 sl fall=resbulk(A,B,m,n,3*len,R,p);
 times[1]=clock()-t0-times[0];
 free(A);free(B);
 ul ww=omega*omega%p,bar=~0UL/p;
 if(fall)return -9;
 ul *y=malloc(3*len*8);
 for(sl component=0;component<2;component++){
 for(sl i=0;i<len;i++){
  ul a=R[i*3],b=R[i*3+1],c=R[i*3+2];
  ul k=recip((3*power(xs[i],low,p))%p,p),ui=recip(us[i],p);
  y[i]=modmul(k,plus(a,plus(b,c,p),p),p,bar);
  k=modmul(k,ui,p,bar);
  y[i+len]=modmul(k,plus(a,plus(modmul(b,ww,p,bar),modmul(c,omega,p,bar),p),p),p,bar);
  k=modmul(k,ui,p,bar);
  y[i+2*len]=modmul(k,plus(a,plus(modmul(b,omega,p,bar),modmul(c,ww,p,bar),p),p),p,bar);
 }
 int ok=gridinterpolate(out+component*3*len,xs,y,len,p,w,shifts,finish,count,index);
 if(ok)return ok;
 if(component==0)R+=len*3;
 }
 R-=len*3;
 free(index);free(xs);free(us);free(y);free(R);
 times[2]=clock()-t0-times[0]-times[1];
 return fall;
}


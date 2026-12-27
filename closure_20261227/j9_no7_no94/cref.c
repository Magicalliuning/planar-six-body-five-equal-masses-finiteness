/* Alternate verification: no roots-of-unity v grids, no custom resultant,
 * no erasure interpolation. Fixed-degree Sylvester determinants use FLINT. */
#include "fastres.c"
extern long clock(void);
#define BLOCKSIZE 192
static void hrow(ul *restrict aa,const ul *restrict f, sl dx,sl dv,ul *vs,ul *us,sl len,ul p){
 ul t[3][BLOCKSIZE],hi[BLOCKSIZE];
 for(sl off=0;off<len;off+=BLOCKSIZE){
  sl n=len-off<BLOCKSIZE?len-off:BLOCKSIZE;
  ul *restrict x=vs+off;
  for(sl j=0;j<n;j++)hi[j]=(x[j]<<32)/p;
  for(sl l=0;l<=dx;l++){
   for(sl r=0;r<3;r++){
    const ul *restrict F=f+(3*l+r)*(dv+1);
    sl end=dv;while(end>0&&!F[end])end--;
    ul *restrict a=t[r];
    for(sl j=0;j<n;j++)a[j]=F[end];
    for(sl k=end-1;k>=0;k--){
     ul z=F[k];
     for(sl j=0;j<n;j++){
      ul u=a[j];
      ul y=u*x[j]-((u*hi[j])>>32)*p+z;
      a[j]=y>=2*p?y-2*p:(y>=p?y-p:y);
     }
    }
   }
   for(sl j=0;j<n;j++)for(sl r=0;r<3;r++){
    sl k=3*(off+j)+r;
    ul u=us[k];
    aa[l*(3*len)+k]=((t[2][j]*u%p+t[1][j])%p*u%p+t[0][j])%p;
   }
  }
 }
}
int ccheck(ul p,ul omega,ul *U,sl du,ul *f,sl m,sl df,ul *g,sl n,sl dg,sl len,sl low,ul *out,ul *report){
 sl t0=clock();
 if((p%9!=4&&p%9!=7)||p>=4294967296UL||power(omega,3,p)!=1||omega==1)return -1;
 ul *xs=malloc(8*len),*us=malloc(8*len*3),*A=malloc(8*len*3*(m+1)),*B=malloc(8*len*3*(n+1));
 sl done=0;
 for(ul x=2;x<p&&done<len;x++){
  ul t=0;
  for(sl j=du;j>=0;j--)t=(t*x%p+U[j])%p;
  if(!t)continue;
  ul u=power(t,p%9==4?(2*p+1)/9:(p+2)/9,p);
  if(u*u%p*u%p!=t)continue;
  xs[done]=x;
  for(sl j=0;j<3;j++){us[3*done+j]=u;u=u*omega%p;}
  done++;
 }
 if(done!=len)return -2;
 report[0]=xs[len-1];
 hrow(A,f,m,df,xs,us,len,p);
 hrow(B,g,n,dg,xs,us,len,p);
 report[1]=clock()-t0;
 P fa,fb,t;
 nmod_poly_init2(&fa,p,m+1);nmod_poly_init2(&fb,p,n+1);nmod_poly_init2(&t,p,len);
 ul *ys=malloc(8*len*3);
 for(sl i=0;i<len;i++){
  ul R[3];
  for(sl k=0;k<3;k++){
   sl e=3*i+k;
   for(sl j=0;j<=m;j++)fa.c[j]=A[3*j*len+e];
   for(sl j=0;j<=n;j++)fb.c[j]=B[3*j*len+e];
   fa.n=m+1;fb.n=n+1;
   while(fa.n&&!fa.c[fa.n-1])fa.n--;
   while(fb.n&&!fb.c[fb.n-1])fb.n--;
   R[k]=fixed(&fa,&fb,m,n,p);
  }
  ul factor=power(3*power(xs[i],low,p)%p,p-2,p);
  for(sl j=0;j<3;j++){
   ul sum=0;
   for(sl k=0;k<3;k++){
    ul w=j?power(us[3*i+k],p-1-j,p):1;
    sum=(sum+R[k]*w%p)%p;
   }
   ys[j*len+i]=sum*factor%p;
  }
 }
 report[2]=clock()-t0-report[1];
 for(sl j=0;j<3;j++){
  nmod_poly_interpolate_nmod_vec_fast(&t,xs,ys+j*len,len);
  for(sl k=0;k<len;k++)out[j*len+k]=k<t.n?t.c[k]:0;
 }
 report[3]=clock()-t0-report[1]-report[2];
 nmod_poly_clear(&t);nmod_poly_clear(&fa);nmod_poly_clear(&fb);
 free(xs);free(us);free(A);free(B);free(ys);return 0;
}

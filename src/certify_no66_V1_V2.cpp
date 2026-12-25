// Sealed C++ -O3 verifier for No. 66 V != 0 resultant eliminations!
// Two good primes: P = 100057 (1 mod 12, 4 mod 9) and P = 100069 (1 mod 12, 7 mod 9),
// plus P = 100129 (1 mod 12, 4 mod 9) for No. 66B (V2) S = 0, and P = 1069 for mu0 rem2 split check.
// Every algebraic system is self-tested with assert() against independent equations / real mod-p solutions!
//
// Sections:
//   1. No. 66A REM_LC: Res_c(L12, C12) at P = 100057, 100069 -> exact deg-12 f4*f8
//      + verify unique non-trivial common root c(a) at each F_P root of f4, f8!
//   2. No. 66A special mu0 (4 cubics for alpha >= 10/13) at P = 100057, 100069 -> 0 nondeg hits.
//   3. No. 66B (V1): 11 identity asserts on (u,v)=(3,5), Res_s at P = 100057, 100069 ->
//      sqf=36 == gcd(sqf, Res_DN), REMAINING sqf deg = 0 + Den=NR=0 3-tie check = 0 hits.
//   4. No. 66B (V2): mod-37 self-test on 2 real sols (18,28,23,13) and (2,28,22,19),
//      sc=0,1,2 at P = 100057, 100069 -> exact deg-8 S=0 target poly;
//      S=0 check at P = 100129 (non-S hits = 0);
//      L1=C1=0 asserted 3-tie check at P = 100057, 100069 (tie_hits = 0);
//      k = w, w^2 check at P = 100057, 100069 (only v^3 = 1).
//   5. No. 66B special mu0 (mu=5, 65*mu^2+82*mu-595=0 for alpha >= 10/13):
//      mod-37 self-test (h12=sh=Tabs=0), P=100057 & 100069 -> rem2 == (s^3-2)(s^4-mu^2)((mu+1)s^3-mu),
//      split prime P=1069 -> gcd = p^6 (p=0 only, i.e., u*v=0).
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>

static int64_t P = 100057;
static inline int64_t addp(int64_t a, int64_t b) { a += b; return a >= P ? a - P : a; }
static inline int64_t subp(int64_t a, int64_t b) { a -= b; return a < 0 ? a + P : a; }
static inline int64_t mulp(int64_t a, int64_t b) { return (a * b) % P; }
static int64_t powp(int64_t a, int64_t e) { int64_t r=1; a%=P; if(a<0)a+=P; while(e>0){if(e&1)r=mulp(r,a);a=mulp(a,a);e>>=1;} return r; }
static inline int64_t invp(int64_t a) { return powp(a, P - 2); }
static int64_t find_sqrt(int64_t n) {
    n %= P; if (n < 0) n += P; if (n == 0) return 0;
    if (powp(n, (P - 1) / 2) != 1) return -1;
    int64_t q = P - 1, s = 0; while ((q & 1) == 0) { q >>= 1; s++; }
    if (s == 1) return powp(n, (P + 1) / 4);
    int64_t z = 2; while (powp(z, (P - 1) / 2) != P - 1) z++;
    int64_t m = s, c = powp(z, q), t = powp(n, q), r = powp(n, (q + 1) / 2);
    while (t != 1) { int64_t i = 1, tt = mulp(t, t); while (tt != 1) { tt = mulp(tt, tt); i++; }
        int64_t b = c; for (int64_t k = 0; k < m - i - 1; ++k) b = mulp(b, b);
        m = i; c = mulp(b, b); t = mulp(t, c); r = mulp(r, b); }
    return r;
}
static int64_t cbrt_exp() {
    int64_t q3 = (P - 1) / 3;
    int64_t ce = (q3 % 3 == 1) ? (2 * q3 + 1) / 3 : (q3 + 1) / 3;
    assert((3 * ce) % q3 == 1);
    return ce;
}
static int64_t find_w() {
    int64_t q3 = (P - 1) / 3;
    for (int64_t g = 2; g < 100; ++g) { int64_t t = powp(g, q3); if (t != 1) return t; }
    assert(false); return 0;
}

using Poly = std::vector<int64_t>;
static void ptrim(Poly &a) { while (a.size() > 1 && a.back() == 0) a.pop_back(); }
static Poly padd(const Poly &a, const Poly &b) { size_t n=std::max(a.size(),b.size()); Poly r(n,0); for(size_t i=0;i<n;++i) r[i]=addp(i<a.size()?a[i]:0,i<b.size()?b[i]:0); ptrim(r); return r; }
static Poly psub(const Poly &a, const Poly &b) { size_t n=std::max(a.size(),b.size()); Poly r(n,0); for(size_t i=0;i<n;++i) r[i]=subp(i<a.size()?a[i]:0,i<b.size()?b[i]:0); ptrim(r); return r; }
static Poly pscale(const Poly &a, int64_t c) { Poly r(a.size()); for(size_t i=0;i<a.size();++i) r[i]=mulp(a[i],c); ptrim(r); return r; }
static Poly pmul(const Poly &a, const Poly &b) { Poly r(a.size()+b.size()-1,0); for(size_t i=0;i<a.size();++i) if(a[i]) for(size_t j=0;j<b.size();++j) r[i+j]=(r[i+j]+a[i]*b[j])%P; ptrim(r); return r; }
static Poly pshift(const Poly &a, int s) { if(s<=0) return a; Poly r(a.size()+s,0); for(size_t i=0;i<a.size();++i) r[i+s]=a[i]; ptrim(r); return r; }
static Poly ppw(const Poly &a, int e) { Poly r={1}; for(int i=0;i<e;++i) r=pmul(r,a); return r; }
static Poly pdiv_exact(Poly a, const Poly &b) {
    ptrim(a); int db=(int)b.size()-1; int64_t ilc=invp(b.back()); Poly q(std::max(1,(int)a.size()-db),0);
    while((int)a.size()-1>=db && !(a.size()==1&&a[0]==0)) { int sh=(int)a.size()-1-db; int64_t f=mulp(a.back(),ilc); q[sh]=f; for(int i=0;i<=db;++i) a[sh+i]=subp(a[sh+i],mulp(f,b[i])); ptrim(a); }
    assert(a.size()==1&&a[0]==0); ptrim(q); return q;
}
static bool pdiv_if(Poly a, const Poly &b, Poly &qo) {
    ptrim(a); int db=(int)b.size()-1; if(db==0||(int)a.size()-1<db) return false; int64_t ilc=invp(b.back()); Poly q((int)a.size()-db,0);
    while((int)a.size()-1>=db && !(a.size()==1&&a[0]==0)) { int sh=(int)a.size()-1-db; int64_t f=mulp(a.back(),ilc); q[sh]=f; for(int i=0;i<=db;++i) a[sh+i]=subp(a[sh+i],mulp(f,b[i])); ptrim(a); }
    if(a.size()==1&&a[0]==0){ptrim(q);qo=std::move(q);return true;} return false;
}
static int strip_poly(Poly &a, const Poly &f) { int c=0; Poly q; while(pdiv_if(a,f,q)){a=std::move(q);c++;} return c; }
static Poly pgcd(Poly a, Poly b) {
    ptrim(a); ptrim(b);
    while(!(b.size()==1&&b[0]==0)) {
        if(a.size()<b.size()){std::swap(a,b);continue;}
        int db=(int)b.size()-1; int64_t ilc=invp(b.back());
        while((int)a.size()-1>=db && !(a.size()==1&&a[0]==0)){int sh=(int)a.size()-1-db; int64_t f=mulp(a.back(),ilc); for(int i=0;i<=db;++i) a[sh+i]=subp(a[sh+i],mulp(f,b[i])); ptrim(a);}
        std::swap(a,b);
    }
    if(a.back()){int64_t ilc=invp(a.back()); for(auto&v:a)v=mulp(v,ilc);} return a;
}
static Poly pderiv(const Poly &a) { if(a.size()<=1) return {0}; Poly d(a.size()-1); for(size_t i=1;i<a.size();++i) d[i-1]=mulp(a[i],(int64_t)i); ptrim(d); return d; }
static Poly psqf(const Poly &a) { return pdiv_exact(a, pgcd(a, pderiv(a))); }
static int64_t evp(const Poly &p, int64_t x) { int64_t r=0; for(int i=(int)p.size()-1;i>=0;--i) r=addp(mulp(r,x),p[i]); return r; }
static int64_t syl_res(const Poly &A, const Poly &B, int fda, int fdb) {
    int da=(int)A.size()-1, db=(int)B.size()-1; assert(da==fda && db==fdb);
    int n=da+db; std::vector<int64_t> M(n*n,0);
    for(int r=0;r<db;++r) for(int j=0;j<=da;++j) M[r*n+r+j]=A[da-j];
    for(int r=0;r<da;++r) for(int j=0;j<=db;++j) M[(db+r)*n+r+j]=B[db-j];
    int64_t det=1;
    for(int col=0;col<n;++col) {
        int piv=-1; for(int r=col;r<n;++r) if(M[r*n+col]){piv=r;break;} if(piv==-1) return 0;
        if(piv!=col){for(int j=col;j<n;++j) std::swap(M[col*n+j],M[piv*n+j]); det=det?P-det:0;}
        int64_t pv=M[col*n+col]; det=mulp(det,pv); int64_t iv=invp(pv);
        for(int r=col+1;r<n;++r) { int64_t f=M[r*n+col]; if(!f) continue; f=mulp(f,iv); int64_t *rr=&M[r*n]; const int64_t *rc=&M[col*n]; for(int j=col+1;j<n;++j){int64_t v=rr[j]-f*rc[j]; v%=P; if(v<0)v+=P; rr[j]=v;} }
    }
    return det;
}
static Poly newton_interp(const std::vector<int64_t> &xs, const std::vector<int64_t> &ys) {
    int n=(int)xs.size(); std::vector<int64_t> dd=ys;
    for(int j=1;j<n;++j) for(int i=n-1;i>=j;--i) dd[i]=mulp(subp(dd[i],dd[i-1]),invp(subp(xs[i],xs[i-j])));
    Poly res={dd[n-1]};
    for(int i=n-2;i>=0;--i) { Poly nxt(res.size()+1,0); int64_t nx=subp(0,xs[i]); for(size_t k=0;k<res.size();++k){nxt[k]=(nxt[k]+res[k]*nx)%P;nxt[k+1]=(nxt[k+1]+res[k])%P;} nxt[0]=addp(nxt[0],dd[i]); res=std::move(nxt); }
    ptrim(res); return res;
}

// =========================================================================
// Section 1 & 2: No. 66A REM_LC + special mu0 (alpha >= 10/13)
// =========================================================================
static void build_66A_poly_c(int64_t av, Poly &g12, Poly &g13, Poly &Kn, Poly &Kd, Poly &L12p, Poly &C12p) {
    int64_t Av=powp(av,3), a2v=mulp(av,av), a6v=mulp(Av,Av);
    Poly A={Av}, a2={a2v}, ONE={1}, C={0,0,0,1}, c2={0,0,1}, OmA={subp(1,Av)};
    Poly D=psub(A,C), Cm1=psub(C,ONE);
    Poly w12=padd(psub(A,pscale(C,2)),ONE), w13=psub(psub(pscale(A,2),C),ONE), w23=psub(padd(A,C),{2});
    Poly U12=psub(pmul(a2,Cm1),D), U13=psub(pmul(c2,OmA),D), U23=psub(pmul(c2,OmA),pmul(a2,Cm1));
    Poly M=pmul(pmul(a2,c2),pmul(Cm1,OmA));
    Poly X1=M, X2=pmul(D,pmul(c2,OmA)), X3=pmul(D,pmul(a2,Cm1));
    L12p=pmul(D,psub(psub(pmul(pscale(psub(X2,X1),2),pmul(w13,w23)),pmul(psub(X3,X1),pmul(w12,w23))),pmul(psub(X3,X2),pmul(w12,w13))));
    C12p=pmul(w12,padd(padd(pmul(D,pmul(psub(X1,X3),w23)),pmul(pmul(A,Cm1),pmul(psub(X3,X2),w13))),pmul(pmul(w13,w23),psub(pmul(pmul(A,c2),pmul(D,OmA)),M))));
    Poly tn=pscale(C12p,P-1), td=L12p, tp1=padd(tn,td), tm=psub(pmul(tn,D),pmul(td,pmul(Cm1,A)));
    Poly A1=pmul(pmul(tn,tn),pmul(ppw(U12,3),w12)), A2=pmul(pmul(tp1,tp1),pmul(ppw(U13,3),w13)), A3=pmul(pmul(tm,tm),pmul(ppw(U23,3),w23));
    Poly b1=pmul({a6v},pmul(ppw(Cm1,3),D)), b2=pmul(ppw(c2,3),pmul(ppw(OmA,3),D)), b3=ppw(M,3);
    g12 = psub(pmul(A1,b2),pmul(A2,b1));
    g13 = psub(pmul(A1,b3),pmul(A3,b1));
    Kn = A1; Kd = pmul(pmul(td,td), b1);
}
static void run_66A_LC_and_sp() {
    printf("=== [1] No. 66A REM_LC (Res_c(L12,C12)) & [2] special mu0 ===\n");
    std::vector<int64_t> f4_z = {1,2,1,2,1};
    std::vector<int64_t> f8_z = {1,-4,4,4,-11,4,4,-4,1};
    for (int64_t Pv : {100057, 100069}) {
        P = Pv;
        Poly f4, f8;
        for (auto v : f4_z) f4.push_back((v % P + P) % P);
        for (auto v : f8_z) f8.push_back((v % P + P) % P);
        Poly tgt = pmul(f4, f8);
        // [1] Res_c(L12, C12)
        Poly g12, g13, Kn, Kd, L, C;
        build_66A_poly_c(3, g12, g13, Kn, Kd, L, C);
        strip_poly(L, {0,1}); strip_poly(C, {0,1});
        int dL = (int)L.size()-1, dC = (int)C.size()-1;
        std::vector<int64_t> xs, ys;
        for (int64_t a = 2; (int)xs.size() < 500; ++a) {
            int64_t A = powp(a,3); if (!A || A==1) continue;
            build_66A_poly_c(a, g12, g13, Kn, Kd, L, C);
            strip_poly(L,{0,1}); strip_poly(C,{0,1});
            if ((int)L.size()-1!=dL || (int)C.size()-1!=dC) continue;
            xs.push_back(a); ys.push_back(syl_res(L, C, dL, dC));
        }
        auto r1 = newton_interp(std::vector<int64_t>(xs.begin(),xs.begin()+400), std::vector<int64_t>(ys.begin(),ys.begin()+400));
        auto r2 = newton_interp(xs, ys);
        assert(r1 == r2 && (int)r2.size()-1 == 329);
        int c0=strip_poly(r2,{0,1}), c1=strip_poly(r2,{P-1,1}), cm1=strip_poly(r2,{1,1}),
            cw=strip_poly(r2,{1,1,1}), cmw=strip_poly(r2,{1,P-1,1});
        assert(c0==43 && c1==89 && cm1==5 && cw==88 && cmw==2);
        r2 = pscale(r2, invp(r2.back()));
        assert(r2 == tgt);
        printf("  P=%lld: REM_LC EXACT MATCH deg=12 (stripped a^43,(a-1)^89,(a+1)^5,(a^2+a+1)^88,(a^2-a+1)^2)!\n", (long long)P);
        // Check unique common nonzero c root at every F_P root of f4, f8!
        for (auto &pr : {std::pair<const char*,Poly>{"f4",f4},{"f8",f8}}) {
            int checked = 0;
            for (int64_t av = 2; av < P; ++av) if (evp(pr.second, av) == 0) {
                build_66A_poly_c(av, g12, g13, Kn, Kd, L, C);
                strip_poly(L,{0,1}); strip_poly(C,{0,1});
                Poly gg = pgcd(L, C);
                assert((int)gg.size()-1 == 1);
                int64_t cv = subp(0, gg[0]);
                // Must equal a/(a+1) (f4), a/(a-1) (f8A), or a/(1-a) (f8B)!
                bool ok = (cv == mulp(av, invp(addp(av,1)))) || (cv == mulp(av, invp(subp(av,1)))) || (cv == mulp(av, invp(subp(1,av))));
                assert(ok);
                checked++;
            }
            printf("    %s: %d F_P roots checked -> UNIQUE common c matching exact Mobius map!\n", pr.first, checked);
        }
        // [2] special mu0 (4 cubics for alpha >= 10/13)
        for (auto &mp : std::vector<std::pair<const char*, Poly>>{
            {"sgn=+1 cz (mu=3/7)", {18, 276, subp(0,670), subp(0,168)}},
            {"sgn=+1 det", {900, 13080, subp(0,17420), subp(0,5520)}},
            {"sgn=-1 cz", {18, subp(0,252), subp(0,990), subp(0,216)}},
            {"sgn=-1 det", {900, subp(0,11880), subp(0,32940), subp(0,7920)}},
        }) {
            int mcnt = 0, hits = 0;
            for (int64_t mv = 1; mv < P; ++mv) if (evp(mp.second, mv) == 0) {
                mcnt++;
                int64_t Kv = invp(mulp(mv, mv));
                for (int64_t av = 2; av < P; ++av) {
                    int64_t Av = powp(av,3); if (Av==1 || Av==P-1) continue;
                    build_66A_poly_c(av, g12, g13, Kn, Kd, L, C);
                    Poly g = pgcd(pgcd(g12, g13), psub(Kn, pscale(Kd, Kv)));
                    strip_poly(g, {0,1});
                    { Poly gq=pgcd(g, {P-1,0,0,1}); while(gq.size()>1){g=pdiv_exact(g,gq);gq=pgcd(g,{P-1,0,0,1});} }
                    { Poly gq=pgcd(g, {subp(0,Av),0,0,1}); while(gq.size()>1){g=pdiv_exact(g,gq);gq=pgcd(g,{subp(0,Av),0,0,1});} }
                    for (int64_t cv = 1; cv < P; ++cv) if (evp(g, cv) == 0) {
                        if (evp(Kd, cv) != 0 && (evp(L, cv) != 0 || evp(C, cv) != 0)) hits++;
                    }
                }
            }
            assert(hits == 0);
            printf("  P=%lld 66A %s: %d F_P mu-roots, nondeg hits=0\n", (long long)P, mp.first, mcnt);
        }
    }
}

// =========================================================================
// Shared QP helper for symmetric (s=u+v, p=u*v) elimination
// =========================================================================
struct QP { Poly a, b; };
static Poly DEL2;
static QP qa(const QP &x, const QP &y) { return {padd(x.a, y.a), padd(x.b, y.b)}; }
static QP qs(const QP &x, const QP &y) { return {psub(x.a, y.a), psub(x.b, y.b)}; }
static QP qsc(const QP &x, int64_t c) { return {pscale(x.a, c), pscale(x.b, c)}; }
static QP qm(const QP &x, const QP &y) { return {padd(pmul(x.a, y.a), pmul(pmul(x.b, y.b), DEL2)), padd(pmul(x.a, y.b), pmul(x.b, y.a))}; }
static QP qpw(const QP &x, int e) { QP r={{1},{0}}; for(int i=0;i<e;++i) r=qm(r,x); return r; }
static QP det3q(QP A[3][3]) {
    return qs(qa(qm(A[0][0], qs(qm(A[1][1], A[2][2]), qm(A[1][2], A[2][1]))),
                 qm(A[0][2], qs(qm(A[1][0], A[2][1]), qm(A[1][1], A[2][0])))),
              qm(A[0][1], qs(qm(A[1][0], A[2][2]), qm(A[1][2], A[2][0]))));
}

// =========================================================================
// Section 3: No. 66B (V1) (mu = -(u^{-2} + v^{-2}))
// =========================================================================
static void build_66B_V1_at_s(int64_t sv, Poly &T3r, Poly &G12r, Poly &S13r, Poly &D13r, Poly *Den_out=nullptr, Poly *NR_out=nullptr, bool self_test=false) {
    int64_t s2v=mulp(sv,sv), s3v=mulp(s2v,sv), i2=invp(2);
    Poly s2={s2v}, s3={s3v}, p={0,1};
    DEL2 = psub(s2, {0,4});
    Poly Dp = psub(s2, p);
    QP u2={pscale(psub(s2,{0,2}),i2),{mulp(sv,i2)}}, v2={pscale(psub(s2,{0,2}),i2),{mulp(subp(0,sv),i2)}};
    QP u3={pscale(psub(s3,{0,mulp(3,sv)}),i2),pscale(Dp,i2)}, v3={pscale(psub(s3,{0,mulp(3,sv)}),i2),pscale(Dp,subp(0,i2))};
    QP D={{0},Dp}, Um1=qs(u3,{{1},{0}}), Vm1=qs(v3,{{1},{0}}), Um1Vm1=qm(Um1,Vm1);
    QP Nmu={psub({0,2},s2),{0}}, Dmu={{0,0,1},{0}};
    QP Nx=qm(Nmu,Vm1), Ny=qs({{0},{0}},qm(Nmu,Um1)), Dx=qm(Dmu,D);
    QP omx=qs(Dx,Nx), omy=qs(Dx,Ny);
    QP xmys={psub(psub(s3,{0,mulp(3,sv)}),{2}),{0}};
    QP Om={psub(psub(s2,{0,2}),{0,0,sv}),{0}};
    QP r0[4]={omx,omy,{{0},{0}},qm(Om,Dx)};
    QP u3v3=qm(u3,v3), c1=qm(Dmu,qs(qa(u3v3,u3v3),qa(u3,v3)));
    QP r1[4]={qs({{0},{0}},omx),omy,qa(qm(Dmu,xmys),qm(Dmu,xmys)),qm(Om,c1)};
    QP u4v4=qa(qpw(u2,2),qpw(v2,2)), c2=qm(D,qm(qpw(Dmu,2),qs(u4v4,{{sv},{0}})));
    QP r2[4]={qs({{0},{0}},qm(Nmu,Um1)),qm(Nmu,Vm1),qs({{0},{0}},qa(qm(Dmu,D),qm(Dmu,D))),c2};
    QP *M[3]={r0,r1,r2};
    auto cr=[&](int col, bool use_rhs)->QP{
        QP A[3][3];
        for(int r=0;r<3;++r) for(int c=0;c<3;++c) A[r][c]=(use_rhs&&c==col)?M[r][3]:M[r][c];
        return det3q(A);
    };
    QP Den=cr(-1,false), NP=qs({{0},{0}},cr(0,true)), NQ=qs({{0},{0}},cr(1,true)), NR=qs({{0},{0}},cr(2,true));
    for(int i=0;i<2;++i){NP.a=pdiv_exact(NP.a,p);NP.b=pdiv_exact(NP.b,p);NQ.a=pdiv_exact(NQ.a,p);NQ.b=pdiv_exact(NQ.b,p);NR.a=pdiv_exact(NR.a,p);NR.b=pdiv_exact(NR.b,p);Den.a=pdiv_exact(Den.a,p);Den.b=pdiv_exact(Den.b,p);}
    if(Den_out) *Den_out=pdiv_exact(Den.b,Dp);
    if(NR_out) *NR_out=pdiv_exact(NR.b,Dp);
    if(self_test){
        // Verify all 11 identities directly on (u,v)=(3,5) -> s=8, p=15, delta=P-2!
        int64_t uv=3, vv=5, pv=15, dl=subp(uv,vv);
        auto evq=[&](const QP &q){return addp(evp(q.a,pv),mulp(evp(q.b,pv),dl));};
        int64_t mu=subp(0,addp(invp(mulp(uv,uv)),invp(mulp(vv,vv))));
        int64_t u3_=powp(uv,3), v3_=powp(vv,3), Dv=subp(u3_,v3_);
        int64_t x=mulp(mulp(mu,subp(v3_,1)),invp(Dv)), y=subp(0,mulp(mulp(mu,subp(u3_,1)),invp(Dv)));
        int64_t W4=invp(mulp(mulp(uv,uv),x)), W5=invp(mulp(mulp(vv,vv),y));
        assert(evq(u3)==u3_ && evq(v3)==v3_ && evq(D)==Dv);
        assert(mulp(evq(Nmu),invp(evq(Dmu)))==mu);
        assert(mulp(evq(Nx),invp(evq(Dx)))==x && mulp(evq(Ny),invp(evq(Dx)))==y);
        assert(mulp(evq(Om),invp(mulp(evq(Nmu),evq(Vm1))))==subp(1,W4));
        assert(mulp(evq(Om),invp(mulp(evq(Nmu),evq(Um1))))==subp(1,W5));
        assert(subp(0,mulp(mulp(evq(D),evq(Om)),invp(mulp(evq(Nmu),evq(Um1Vm1)))))==subp(W4,W5));
        int64_t dnv=evq(Den), omv=evq(Om), iomv=invp(omv);
        int64_t Pv=mulp(mulp(evq(NP),invp(dnv)),iomv), Qv=mulp(mulp(evq(NQ),invp(dnv)),iomv), Rv=mulp(mulp(evq(NR),invp(dnv)),iomv);
        // F3z, F4z, F5z == 0 and F3w == F4w == F5w!
        assert(addp(addp(mulp(Pv,subp(1,x)),mulp(Qv,subp(1,y))),1)==0);
        assert(addp(addp(mulp(mu,mulp(Pv,subp(x,1))),mulp(Rv,subp(x,y))),mulp(u3_,x))==0);
        assert(addp(addp(mulp(mu,mulp(Qv,subp(y,1))),mulp(Rv,subp(y,x))),mulp(v3_,y))==0);
        int64_t F3w=addp(addp(mulp(Pv,subp(1,W4)),mulp(Qv,subp(1,W5))),1);
        int64_t F4w=addp(addp(mulp(mu,mulp(Pv,subp(W4,1))),mulp(Rv,subp(W4,W5))),mulp(u3_,W4));
        int64_t F5w=addp(addp(mulp(mu,mulp(Qv,subp(W5,1))),mulp(Rv,subp(W5,W4))),mulp(v3_,W5));
        assert(F3w==F4w && F3w==F5w);
        int64_t t1=mulp(mulp(Pv,Pv),mulp(powp(subp(1,x),3),powp(subp(1,W4),3)));
        int64_t t2=mulp(mulp(Qv,Qv),mulp(powp(subp(1,y),3),powp(subp(1,W5),3)));
        int64_t t3=mulp(mulp(Rv,Rv),mulp(powp(subp(x,y),3),powp(subp(W4,W5),3)));
        QP G12c=qs(qm(qm(NP,NP),qm(qpw(omx,3),qpw(Um1,3))),qm(qm(NQ,NQ),qm(qpw(omy,3),qpw(Vm1,3))));
        QP G13c=qa(qm(qm(NP,NP),qm(qpw(omx,3),qpw(Um1,3))),qm(qm(NR,NR),qm(qpw(xmys,3),qm(qpw(D,3),qpw(Nmu,3)))));
        QP G23c=qa(qm(qm(NQ,NQ),qm(qpw(omy,3),qpw(Vm1,3))),qm(qm(NR,NR),qm(qpw(xmys,3),qm(qpw(D,3),qpw(Nmu,3)))));
        QP T3c=qa(qm(qm(NR,NR),qm(qpw(xmys,3),Om)),qm(qm(Den,Den),qm(qpw(Dmu,3),qpw(Um1Vm1,3))));
        int64_t scale1=mulp(mulp(dnv,dnv),mulp(powp(evq(Dx),3),powp(evq(Nmu),3)));
        int64_t inv_sc=invp(mulp(scale1,powp(evq(Um1Vm1),3)));
        assert(mulp(mulp(evq(G12c),omv),inv_sc) == subp(t1,t2));
        assert(mulp(mulp(evq(G13c),omv),inv_sc) == subp(t1,t3));
        assert(mulp(mulp(evq(G23c),omv),inv_sc) == subp(t2,t3));
        int64_t scale_t3=mulp(mulp(dnv,dnv),mulp(powp(evq(Dmu),3),powp(evq(Um1Vm1),3)));
        assert(evq(T3c) == mulp(subp(1,t3),scale_t3));
        printf("  No. 66B (V1): ALL 11 identities + tie formulas ASSERT-VERIFIED on (u,v)=(3,5) mod %lld!\n",(long long)P);
    }
    QP T3=qa(qm(qm(NR,NR),qm(qpw(xmys,3),Om)),qm(qm(Den,Den),qm(qpw(Dmu,3),qpw(Um1Vm1,3))));
    QP G12=qs(qm(qm(NP,NP),qm(qpw(omx,3),qpw(Um1,3))),qm(qm(NQ,NQ),qm(qpw(omy,3),qpw(Vm1,3))));
    QP G13=qa(qm(qm(NP,NP),qm(qpw(omx,3),qpw(Um1,3))),qm(qm(NR,NR),qm(qpw(xmys,3),qm(qpw(D,3),qpw(Nmu,3)))));
    QP G23=qa(qm(qm(NQ,NQ),qm(qpw(omy,3),qpw(Vm1,3))),qm(qm(NR,NR),qm(qpw(xmys,3),qm(qpw(D,3),qpw(Nmu,3)))));
    QP S13=qa(G13,G23), D13=qs(G13,G23);
    assert(T3.b.size()==1&&T3.b[0]==0 && G12.b.size()==1&&G12.b[0]==0 && S13.a.size()==1&&S13.a[0]==0 && D13.b.size()==1&&D13.b[0]==0);
    T3r=pdiv_exact(pdiv_exact(T3.a,Dp),DEL2);
    Poly G=G12.a; strip_poly(G,p); strip_poly(G,Dp); strip_poly(G,DEL2); G12r=std::move(G);
    Poly S=S13.b; strip_poly(S,p); strip_poly(S,Dp); strip_poly(S,DEL2); S13r=std::move(S);
    Poly Dm=D13.a; strip_poly(Dm,p); strip_poly(Dm,Dp); strip_poly(Dm,DEL2); D13r=std::move(Dm);
}
static void run_66B_V1() {
    printf("=== [3] No. 66B (V1) (mu = -(u^{-2}+v^{-2})) ===\n");
    P = 100057;
    { Poly a,b,c,d; build_66B_V1_at_s(8,a,b,c,d,nullptr,nullptr,true); }
    for (int64_t Pv : {100057, 100069}) {
        P = Pv;
        Poly T3r,G12r,S13r,D13r,Dn0,NR0;
        build_66B_V1_at_s(7,T3r,G12r,S13r,D13r);
        int dT=(int)T3r.size()-1, dG=(int)G12r.size()-1, dS=(int)S13r.size()-1, dD=(int)D13r.size()-1;
        assert(dT==30 && dG==32 && dS==34 && dD==32);
        std::vector<int64_t> xs, yTG, yTS, yTD;
        for (int sv=3; (int)xs.size()<2200; ++sv) {
            build_66B_V1_at_s(sv,T3r,G12r,S13r,D13r);
            if((int)T3r.size()-1!=dT||(int)G12r.size()-1!=dG||(int)S13r.size()-1!=dS||(int)D13r.size()-1!=dD) continue;
            xs.push_back(sv); yTG.push_back(syl_res(T3r,G12r,dT,dG)); yTD.push_back(syl_res(T3r,D13r,dT,dD));
            yTS.push_back(syl_res(T3r,S13r,dT,dS));
        }
        auto r1=newton_interp(std::vector<int64_t>(xs.begin(),xs.begin()+1900),std::vector<int64_t>(yTG.begin(),yTG.begin()+1900));
        auto r2=newton_interp(xs,yTG);
        auto d1=newton_interp(std::vector<int64_t>(xs.begin(),xs.begin()+1900),std::vector<int64_t>(yTD.begin(),yTD.begin()+1900));
        auto d2=newton_interp(xs,yTD);
        auto s1=newton_interp(std::vector<int64_t>(xs.begin(),xs.begin()+1900),std::vector<int64_t>(yTS.begin(),yTS.begin()+1900));
        auto s2=newton_interp(xs,yTS);
        assert(r1==r2 && d1==d2 && s1==s2);
        Poly g=pgcd(pgcd(r2,d2),s2);
        assert((int)g.size()-1==1172);
        assert(strip_poly(g,{0,1})==250);
        assert(strip_poly(g,{P-1,1})==30);
        assert(strip_poly(g,{1,1})==133);
        assert(strip_poly(g,{P-2,1})==91);
        assert(strip_poly(g,{1,1,1})==30);
        assert(strip_poly(g,{1,P-1,1})==129);
        assert((int)g.size()-1==350);
        Poly sqf=psqf(g);
        assert((int)sqf.size()-1==36);
        build_66B_V1_at_s(7,T3r,G12r,S13r,D13r,&Dn0,&NR0);
        int dDn=(int)Dn0.size()-1, dNR=(int)NR0.size()-1;
        std::vector<int64_t> xs2, yDN;
        for(int sv=3;(int)xs2.size()<400;++sv){
            build_66B_V1_at_s(sv,T3r,G12r,S13r,D13r,&Dn0,&NR0);
            if((int)Dn0.size()-1!=dDn||(int)NR0.size()-1!=dNR) continue;
            xs2.push_back(sv); yDN.push_back(syl_res(Dn0,NR0,dDn,dNR));
        }
        Poly rDN=newton_interp(xs2,yDN);
        assert((int)rDN.size()-1==112);
        Poly g_sd=pgcd(sqf,rDN);
        assert((int)g_sd.size()-1==36);
        // Also check Den=NR=0 3-tie inconsistency over all F_P roots of rDN!
        int rk2=0, tie_hits=0;
        for(int64_t sv=1;sv<P;++sv) if(evp(rDN,sv)==0){
            build_66B_V1_at_s(sv,T3r,G12r,S13r,D13r,&Dn0,&NR0);
            Poly gp=pgcd(Dn0,NR0);
            for(int64_t pv=1;pv<P;++pv) if(evp(gp,pv)==0){
                int64_t dl=find_sqrt(subp(mulp(sv,sv),mulp(4,pv))); if(dl<0) continue;
                for(int sg:{1,-1}){
                    int64_t dlt=sg==1?dl:subp(0,dl), i2=invp(2);
                    int64_t u=mulp(addp(sv,dlt),i2), v=mulp(subp(sv,dlt),i2);
                    if(!u||!v) continue;
                    int64_t u2=mulp(u,u), v2=mulp(v,v), u3=mulp(u2,u), v3=mulp(v2,v), Dv=subp(u3,v3);
                    if(!Dv||u3==1||v3==1) continue;
                    int64_t mu=subp(0,addp(invp(u2),invp(v2))); if(!mu) continue;
                    int64_t x=mulp(mulp(mu,subp(v3,1)),invp(Dv)), y=mulp(subp(0,mulp(mu,subp(u3,1))),invp(Dv));
                    if(!x||!y) continue;
                    int64_t W4=invp(mulp(u2,x)), W5=invp(mulp(v2,y));
                    int64_t z12=subp(1,x), z13=subp(1,y), z23=subp(x,y), w12=subp(1,W4), w13=subp(1,W5), w23=subp(W4,W5);
                    if(!z12||!z13||!z23||!w12||!w13||!w23) continue;
                    rk2++;
                    Poly Pp={0,1}, Qp={subp(0,invp(z13)),subp(0,mulp(z12,invp(z13)))}, Rp={subp(0,mulp(mulp(u3,x),invp(z23))),mulp(mulp(mu,z12),invp(z23))};
                    Poly e1=psub(pscale(pmul(Pp,Pp),mulp(z12,powp(w12,3))),{1});
                    Poly e2=psub(pscale(pmul(Qp,Qp),mulp(z13,powp(w13,3))),{1});
                    Poly e3=psub(pscale(pmul(Rp,Rp),mulp(z23,powp(w23,3))),{1});
                    if(pgcd(pgcd(e1,e2),e3).size()>1) tie_hits++;
                    if(sg==1&&dl==0) break;
                }
            }
        }
        assert(tie_hits==0);
        printf("  P=%lld: Res_TG=%d, Res_TD=%d, Res_TS=%d, sqf=36=gcd(sqf,Res_DN) -> REM=0; Den=NR=0 (%d pts) tie_hits=0!\n",
               (long long)P,(int)r2.size()-1,(int)d2.size()-1,(int)s2.size()-1,rk2);
    }
}

// =========================================================================
// Section 4: No. 66B (V2) (mu + s4*x^{-1/2} + s5*y^{-1/2} = 0)
// =========================================================================
struct TP { Poly a0, a1, a2; };
static Poly Wp_t;
static TP ta(const TP &x, const TP &y) { return {padd(x.a0,y.a0), padd(x.a1,y.a1), padd(x.a2,y.a2)}; }
static TP ts(const TP &x, const TP &y) { return {psub(x.a0,y.a0), psub(x.a1,y.a1), psub(x.a2,y.a2)}; }
static TP tsc(const TP &x, int64_t k) { return {pscale(x.a0,k), pscale(x.a1,k), pscale(x.a2,k)}; }
static TP tm(const TP &x, const TP &y) {
    return {
        padd(pmul(x.a0,y.a0), pmul(Wp_t, padd(pmul(x.a1,y.a2), pmul(x.a2,y.a1)))),
        padd(padd(pmul(x.a0,y.a1), pmul(x.a1,y.a0)), pmul(Wp_t, pmul(x.a2,y.a2))),
        padd(padd(pmul(x.a0,y.a2), pmul(x.a1,y.a1)), pmul(x.a2,y.a0))
    };
}
static TP tpw(const TP &x, int e) { TP r={{1},{0},{0}}; for(int i=0;i<e;++i) r=tm(r,x); return r; }
static Poly det3t(const TP &r0, const TP &r1, const TP &r2) {
    return psub(padd(pmul(r0.a0, psub(pmul(r1.a1, r2.a2), pmul(r1.a2, r2.a1))),
                     pmul(r0.a2, psub(pmul(r1.a0, r2.a1), pmul(r1.a1, r2.a0)))),
                pmul(r0.a1, psub(pmul(r1.a0, r2.a2), pmul(r1.a2, r2.a0))));
}
static void build_T_fixed(int64_t k, int64_t mu, TP &T1, TP &T2, TP &T3, TP &L1, TP &C1, Poly &S, Poly &v) {
    int64_t k2=mulp(k,k), k4=mulp(k2,k2), dv=addp(1,k2);
    int64_t dz12=addp(dv,mulp(mu,k2)), dz13=addp(dv,mu), dz23=subp(1,k2);
    S={subp(0,dv),0,0,1}; Wp_t=pscale(S,k4);
    v={0,1}; Poly v2={0,0,1};
    TP St={S,{0},{0}}, v2t={v2,{0},{0}}, wt={{0},{1},{0}};
    TP DEN=tsc(tm(St,v2t),subp(0,k2)), W4sc=tm(wt,v2t), W4n=tsc(W4sc,dv), W5n=tsc(St,mulp(dv,k2));
    TP w12=tsc(ts(tsc(DEN,mu),W4n),mulp(dz13,dz23));
    TP w13=tsc(ts(tsc(DEN,mu),W5n),mulp(dz12,dz23));
    TP w23=tsc(ts(W4n,W5n),mulp(dz12,dz13));
    int64_t DD=mulp(mulp(dz12,dz13),dz23);
    L1=ts(ts(tsc(w12,addp(1,mu)),w13),w23);
    C1=ta(tsc(ta(ts(tsc(DEN,mulp(mu,DD)),tsc(w13,dv)),tm(St,w23)),k2), tsc(tm(St,W4sc),mulp(dv,DD)));
    TP omw4=ta(tsc(St,mulp(mu,k2)),tsc(wt,dv)), dw4=tsc(St,k2);
    TP omw5={padd(pscale(v2,mu),{dv}),{0},{0}}, dw5={v2,{0},{0}};
    int64_t mudv3=powp(mulp(mu,dv),3), k4c=mulp(k2,k2);
    T1=ts(tsc(tm(tpw(C1,2),tpw(omw4,3)),dz12), tsc(tm(tpw(L1,2),tpw(dw4,3)),mulp(mudv3,k4c)));
    TP num13=ts(C1,tsc(L1,mulp(k2,dv)));
    T2=ts(tsc(tm(tpw(num13,2),tpw(omw5,3)),dz13), tsc(tm(tpw(L1,2),tpw(dw5,3)),mulp(mudv3,k4c)));
    TP num23=ta(C1,tsc(tm(St,L1),k2));
    TP omw23=ts(W4sc,tsc(St,k2));
    T3=ts(tsc(tm(tpw(num23,2),tpw(omw23,3)),dz23), tsc(tm(tpw(L1,2),tpw(DEN,3)),k4c));
}
static void build_D_fixed(int64_t k, int64_t mu, Poly &D123, Poly &D13w, Poly &D23w, Poly &D12w) {
    TP T1,T2,T3,L1,C1; Poly S,v; build_T_fixed(k,mu,T1,T2,T3,L1,C1,S,v);
    TP wt={{0},{1},{0}};
    for(int i=0;i<3;++i){T1.a0=pdiv_exact(T1.a0,S);T1.a1=pdiv_exact(T1.a1,S);T1.a2=pdiv_exact(T1.a2,S);}
    for(int i=0;i<4;++i){T2.a0=pdiv_exact(T2.a0,v);T2.a1=pdiv_exact(T2.a1,v);T2.a2=pdiv_exact(T2.a2,v);}
    for(int i=0;i<3;++i){T3.a0=pdiv_exact(T3.a0,S);T3.a1=pdiv_exact(T3.a1,S);T3.a2=pdiv_exact(T3.a2,S);}
    for(int i=0;i<4;++i){T3.a0=pdiv_exact(T3.a0,v);T3.a1=pdiv_exact(T3.a1,v);T3.a2=pdiv_exact(T3.a2,v);}
    D123=pdiv_exact(det3t(T1,T2,T3),v);
    D13w=det3t(T1,T3,tm(wt,T1));
    D23w=det3t(T2,T3,tm(wt,T3));
    D12w=det3t(T1,T2,tm(wt,T1));
    strip_poly(D13w,v); strip_poly(D23w,v); strip_poly(D12w,v);
}
static void run_66B_V2() {
    printf("=== [4] No. 66B (V2) (mu + s4*x^{-1/2} + s5*y^{-1/2} = 0) ===\n");
    P = 37;
    for (auto sol : {std::vector<int64_t>{18,28,23,13}, std::vector<int64_t>{2,28,22,19}}) {
        Poly D1,D2,D3,D4; build_D_fixed(sol[0],sol[1],D1,D2,D3,D4);
        assert(evp(D1,sol[2])==0 && evp(D2,sol[2])==0 && evp(D3,sol[2])==0 && evp(D4,sol[2])==0);
    }
    printf("  mod-37 self-test PASS on BOTH real sols (18,28,23,13) & (2,28,22,19)!\n");
    for (int64_t Pv : {100057, 100069}) {
        P = Pv;
        int64_t ii = find_sqrt(P-1), w = find_w(), w2 = mulp(w,w), i3 = invp(3), ce = cbrt_exp();
        auto strip_k = [&](int sc, int64_t k, int64_t mu, Poly &D1, Poly &D2, Poly &D3, Poly &D4) {
            build_D_fixed(k, mu, D1, D2, D3, D4);
            if (sc == 0) {
                Poly gp={mulp(k,mu), addp(k,1)}; Poly gp2=pmul(gp,gp);
                int64_t kp1_2=mulp(addp(k,1),addp(k,1));
                D1=pscale(pdiv_exact(D1,gp2),kp1_2); D2=pscale(pdiv_exact(D2,gp2),kp1_2);
                D3=pscale(pdiv_exact(D3,gp2),kp1_2); D4=pscale(pdiv_exact(D4,gp2),kp1_2);
            }
            D1=pscale(D1,invp(powp(k,16))); D2=pscale(D2,invp(powp(k,22)));
            D3=pscale(D3,invp(powp(k,16))); D4=pscale(D4,invp(powp(k,16)));
        };
        for (int sc : {0, 1, 2}) {
            int d1=(sc==0)?31:33, d2=(sc==0)?32:34, d3=(sc==0)?33:35, d4=(sc==0)?33:35;
            int N=7500, Nc=6800;
            std::vector<int64_t> ks,a0,a1,a2,b0,b1,b2,c0,c1,c2;
            for (int64_t k=2; k<P && (int)ks.size()<N; ++k) {
                int64_t k2=mulp(k,k), d=addp(1,k2), s=(sc==2)?addp(1,mulp(ii,k)):addp(k,1);
                if(!d||!subp(1,k2)||!s) continue;
                int64_t R=mulp(mulp(d,mulp(s,s)),invp(k2)); if(sc!=1) R=subp(0,R);
                if(!R||powp(R,(P-1)/3)!=1) continue;
                int64_t mu=powp(R,ce); assert(powp(mu,3)==R);
                int64_t r12[3],r13[3],r14[3]; bool ok=true;
                for(int r=0;r<3;++r){
                    int64_t mur=mulp(mu,r==0?1:(r==1?w:w2));
                    if(!addp(d,mulp(mur,k2))||!addp(d,mur)){ok=false;break;}
                    Poly D1,D2,D3,D4; strip_k(sc,k,mur,D1,D2,D3,D4);
                    if((int)D1.size()-1!=d1||(int)D2.size()-1!=d2||(int)D3.size()-1!=d3||(int)D4.size()-1!=d4){ok=false;break;}
                    r12[r]=syl_res(D1,D2,d1,d2); r13[r]=syl_res(D1,D3,d1,d3); r14[r]=syl_res(D1,D4,d1,d4);
                }
                if(!ok) continue;
                int64_t im=invp(mu), im2=mulp(im,im), ksc=powp(k,1600);
                ks.push_back(k);
                a0.push_back(mulp(mulp(addp(addp(r12[0],r12[1]),r12[2]),i3),ksc));
                a1.push_back(mulp(mulp(mulp(addp(addp(r12[0],mulp(r12[1],w2)),mulp(r12[2],w)),i3),im),ksc));
                a2.push_back(mulp(mulp(mulp(addp(addp(r12[0],mulp(r12[1],w)),mulp(r12[2],w2)),i3),im2),ksc));
                b0.push_back(mulp(mulp(addp(addp(r13[0],r13[1]),r13[2]),i3),ksc));
                b1.push_back(mulp(mulp(mulp(addp(addp(r13[0],mulp(r13[1],w2)),mulp(r13[2],w)),i3),im),ksc));
                b2.push_back(mulp(mulp(mulp(addp(addp(r13[0],mulp(r13[1],w)),mulp(r13[2],w2)),i3),im2),ksc));
                c0.push_back(mulp(mulp(addp(addp(r14[0],r14[1]),r14[2]),i3),ksc));
                c1.push_back(mulp(mulp(mulp(addp(addp(r14[0],mulp(r14[1],w2)),mulp(r14[2],w)),i3),im),ksc));
                c2.push_back(mulp(mulp(mulp(addp(addp(r14[0],mulp(r14[1],w)),mulp(r14[2],w2)),i3),im2),ksc));
            }
            auto subk=std::vector<int64_t>(ks.begin(),ks.begin()+Nc);
            auto A0=newton_interp(ks,a0), A0c=newton_interp(subk,std::vector<int64_t>(a0.begin(),a0.begin()+Nc));
            auto A1=newton_interp(ks,a1), A2=newton_interp(ks,a2);
            auto B0=newton_interp(ks,b0), B1=newton_interp(ks,b1), B2=newton_interp(ks,b2);
            auto C0=newton_interp(ks,c0), C0c=newton_interp(subk,std::vector<int64_t>(c0.begin(),c0.begin()+Nc));
            auto C1=newton_interp(ks,c1), C2=newton_interp(ks,c2);
            assert(A0==A0c && C0==C0c);
            Poly s_pol=(sc==2)?Poly{1,ii}:Poly{1,1};
            Poly Q=pmul(Poly{1,0,1},pmul(s_pol,s_pol)); if(sc!=1) Q=pscale(Q,P-1);
            auto norm3=[&](const Poly &x0,const Poly &x1,const Poly &x2)->Poly{
                return psub(padd(padd(pshift(ppw(x0,3),6),pshift(pmul(Q,ppw(x1,3)),4)),pshift(pmul(pmul(Q,Q),ppw(x2,3)),2)),
                            pscale(pshift(pmul(Q,pmul(pmul(x0,x1),x2)),4),3));
            };
            Poly g=pgcd(pgcd(norm3(A0,A1,A2),norm3(B0,B1,B2)),norm3(C0,C1,C2));
            Poly d_p={1,0,1}, dz12_n=padd(ppw(d_p,3),pshift(Q,4)), dz13_n=padd(pshift(ppw(d_p,3),2),Q);
            for(auto f:{Poly{0,1},{1,0,1},{1,P-1},{1,1},{1,ii},{1,P-ii},{1,1,1},{1,P-1,1}}) strip_poly(g,f);
            Poly sqf=psqf(g);
            for(auto f:{dz12_n,dz13_n}){Poly gg=pgcd(sqf,f); if(gg.size()>1) sqf=pdiv_exact(sqf,gg);}
            std::vector<int64_t> klc,l0,l1,l2; int dL=-1,dC=-1;
            for(int64_t k=2; k<P && (int)klc.size()<1500; ++k){
                int64_t k2=mulp(k,k), d=addp(1,k2), s=(sc==2)?addp(1,mulp(ii,k)):addp(k,1);
                if(!d||!subp(1,k2)||!s) continue;
                int64_t R=mulp(mulp(d,mulp(s,s)),invp(k2)); if(sc!=1) R=subp(0,R);
                if(!R||powp(R,(P-1)/3)!=1) continue;
                int64_t mu=powp(R,ce);
                int64_t rv[3]; bool ok=true;
                for(int r=0;r<3;++r){
                    int64_t mur=mulp(mu,r==0?1:(r==1?w:w2));
                    TP T1,T2,T3,L1,C1; Poly So,vo; build_T_fixed(k,mur,T1,T2,T3,L1,C1,So,vo);
                    TP wt={{0},{1},{0}};
                    Poly NL=det3t(L1,tm(wt,L1),tm(tm(wt,wt),L1)), NC=det3t(C1,tm(wt,C1),tm(tm(wt,wt),C1));
                    strip_poly(NL,vo); strip_poly(NC,vo); strip_poly(NL,So); strip_poly(NC,So);
                    if(dL<0){dL=(int)NL.size()-1; dC=(int)NC.size()-1;}
                    if((int)NL.size()-1!=dL||(int)NC.size()-1!=dC){ok=false;break;}
                    rv[r]=syl_res(NL,NC,dL,dC);
                }
                if(!ok) continue;
                int64_t im=invp(mu), im2=mulp(im,im), ksc=powp(k,400);
                klc.push_back(k);
                l0.push_back(mulp(mulp(addp(addp(rv[0],rv[1]),rv[2]),i3),ksc));
                l1.push_back(mulp(mulp(mulp(addp(addp(rv[0],mulp(rv[1],w2)),mulp(rv[2],w)),i3),im),ksc));
                l2.push_back(mulp(mulp(mulp(addp(addp(rv[0],mulp(rv[1],w)),mulp(rv[2],w2)),i3),im2),ksc));
            }
            auto L0=newton_interp(klc,l0), L0c=newton_interp(std::vector<int64_t>(klc.begin(),klc.begin()+1200),std::vector<int64_t>(l0.begin(),l0.begin()+1200));
            assert(L0==L0c);
            auto L1p=newton_interp(klc,l1), L2p=newton_interp(klc,l2);
            Poly gl=pgcd(sqf,norm3(L0,L1p,L2p)); sqf=pdiv_exact(sqf,gl);
            sqf=pscale(sqf,invp(sqf.back()));
            Poly tgt=(sc==2)?pmul(Poly{P-2,subp(0,mulp(2,ii)),1},Poly{1,mulp(2,ii),P-1,0,P-1,mulp(2,ii),1})
                            :psub(pmul({0,0,0,0,1},ppw({1,0,1},2)),ppw({1,1},4));
            tgt=pscale(tgt,invp(tgt.back()));
            assert(sqf==tgt);
            printf("  P=%lld sc=%d: deg A=%d B=%d C=%d, LC_stripped=%d, FINAL SQF EXACT MATCH deg=8!\n",
                   (long long)P,sc,(int)A0.size()-1,(int)B0.size()-1,(int)C0.size()-1,(int)gl.size()-1);
        }
        // Check k = w and L1=C1=0 asserted 3-tie inconsistency!
        for (int sc : {0, 1}) {
            int64_t k = w, k2 = mulp(k,k), d = addp(1, k2);
            for (int r=0; r<3; ++r) {
                int64_t mu = mulp(sc==0?1:P-1, r==0?1:(r==1?w:w2));
                int64_t dz12 = addp(d, mulp(mu, k2)), dz13 = addp(d, mu);
                if (sc == 0 && r == 1) { assert(dz13 == 0); continue; } // Z_3 = Z_5 collision!
                if (sc == 0 && r == 2) { assert(dz12 == 0); continue; } // Z_3 = Z_4 collision!
                Poly D1,D2,D3,D4; build_D_fixed(k,mu,D1,D2,D3,D4);
                if(sc==0){Poly gp={mulp(k,mu),addp(k,1)}; Poly gp2=pmul(gp,gp); strip_poly(D1,gp2);strip_poly(D2,gp2);strip_poly(D3,gp2);strip_poly(D4,gp2);}
                Poly g=pgcd(pgcd(D1,D2),pgcd(D3,D4));
                Poly v3m1={P-1,0,0,1}; while(pgcd(g,v3m1).size()>1) g=pdiv_exact(g,pgcd(g,v3m1));
                assert(g.size()==1);
            }
        }
        int tot_lc = 0, tot_tie = 0;
        for (int sc : {0, 1, 2}) {
            for (int64_t k=2; k<P; ++k) {
                int64_t k2=mulp(k,k), k4=mulp(k2,k2), dv=addp(1,k2), s=(sc==2)?addp(1,mulp(ii,k)):addp(k,1);
                if(!dv||!subp(1,k2)||!s) continue;
                int64_t R=mulp(mulp(dv,mulp(s,s)),invp(k2)); if(sc!=1) R=subp(0,R);
                if(!R||powp(R,(P-1)/3)!=1) continue;
                int64_t mu0=powp(R,ce);
                for(int r=0;r<3;++r){
                    int64_t muv=mulp(mu0,r==0?1:(r==1?w:w2));
                    TP T1,T2,T3,L1,C1; Poly So,vo; build_T_fixed(k,muv,T1,T2,T3,L1,C1,So,vo);
                    TP wt={{0},{1},{0}};
                    Poly NL=det3t(L1,tm(wt,L1),tm(tm(wt,wt),L1)), NC=det3t(C1,tm(wt,C1),tm(tm(wt,wt),C1));
                    strip_poly(NL,vo); strip_poly(NC,vo); strip_poly(NL,So); strip_poly(NC,So);
                    if(syl_res(NL,NC,(int)NL.size()-1,(int)NC.size()-1)==0){
                        Poly g=pgcd(NL,NC);
                        for(int64_t vv=1;vv<P;++vv) if(evp(g,vv)==0){
                            int64_t Sv=subp(powp(vv,3),dv), Wpv=mulp(k4,Sv);
                            if(!Sv||powp(Wpv,(P-1)/3)!=1) continue;
                            int64_t w0=powp(Wpv,ce);
                            for(int q=0;q<3;++q){
                                int64_t wv=mulp(w0,q==0?1:(q==1?w:w2));
                                auto evT=[&](const TP &t){return addp(addp(evp(t.a0,vv),mulp(evp(t.a1,vv),wv)),mulp(evp(t.a2,vv),mulp(wv,wv)));};
                                if(evT(L1)==0 && evT(C1)==0){
                                    int64_t b=mulp(subp(0,k2),invp(dv)), b1=invp(dv), u=mulp(wv,invp(mulp(dv,b)));
                                    int64_t u3=powp(u,3), W4=invp(mulp(mulp(u,u),b)), W5=subp(0,invp(mulp(mulp(vv,vv),b1)));
                                    int64_t z12=subp(invp(muv),b), z13=addp(invp(muv),b1), z23=addp(mulp(2,b),1);
                                    int64_t w12=subp(muv,W4), w13=subp(muv,W5), w23=subp(W4,W5);
                                    if(!z12||!z13||!z23||!w12||!w13||!w23) continue;
                                    int64_t r12=mulp(w12,invp(z12)), r13=mulp(w13,invp(z13)), r23=mulp(w23,invp(z23));
                                    assert(subp(subp(mulp(addp(1,muv),r12),r13),mulp(muv,r23))==0);
                                    assert(addp(subp(subp(muv,mulp(invp(muv),r13)),mulp(u3,W4)),mulp(mulp(b,u3),r23))==0);
                                    tot_lc++;
                                    Poly s12={0,1}, s13={subp(0,invp(muv)),P-1}, s23={subp(0,mulp(b,u3)),muv};
                                    Poly e1=psub(pscale(pmul(s12,s12),mulp(z12,powp(w12,3))),{1});
                                    Poly e2=psub(pscale(pmul(s13,s13),mulp(z13,powp(w13,3))),{1});
                                    Poly e3=psub(pscale(pmul(s23,s23),mulp(z23,powp(w23,3))),{1});
                                    if(pgcd(pgcd(e1,e2),e3).size()>1) tot_tie++;
                                }
                            }
                        }
                    }
                }
            }
        }
        assert(tot_tie==0);
        printf("  P=%lld: k=w ONLY v^3=1; L1=C1=0 (%d asserted pts) tie_hits=0!\n", (long long)P, tot_lc);
    }
    // S=0 check at P = 100129!
    P = 100129;
    {
        int64_t ii=find_sqrt(P-1), w=find_w(), w2=mulp(w,w), ce=cbrt_exp();
        Poly p01=psub(pmul({0,0,0,0,1},ppw({1,0,1},2)),ppw({1,1},4));
        Poly p2={1,mulp(2,ii),P-1,0,P-1,mulp(2,ii),1};
        int nonS=0;
        for (int sc : {0, 1, 2}) {
            Poly fp=(sc==2)?p2:p01;
            for(int64_t k=2;k<P;++k) if(evp(fp,k)==0){
                int64_t k2=mulp(k,k), d=addp(1,k2), s=(sc==2)?addp(1,mulp(ii,k)):addp(k,1);
                int64_t R=mulp(mulp(d,mulp(s,s)),invp(k2)); if(sc!=1) R=subp(0,R);
                if(!R||powp(R,(P-1)/3)!=1) continue;
                int64_t mu0=powp(R,ce);
                for(int r=0;r<3;++r){
                    int64_t mu=mulp(mu0,r==0?1:(r==1?w:w2));
                    Poly D1,D2,D3,D4; build_D_fixed(k,mu,D1,D2,D3,D4);
                    Poly S={subp(0,d),0,0,1}, gg=pgcd(pgcd(D1,D2),pgcd(D3,D4));
                    while(pgcd(gg,S).size()>1) gg=pdiv_exact(gg,pgcd(gg,S));
                    if(sc==0){Poly gp={mulp(k,mu),addp(k,1)}; strip_poly(gg,gp);}
                    if(gg.size()>1) nonS++;
                }
            }
        }
        assert(nonS==0);
        printf("  P=100129: S=0 check on sc=0,1,2 -> non-S hits = 0!\n");
    }
}

// =========================================================================
// Section 5: No. 66B unrestricted core at special mu0 (alpha >= 10/13)
// =========================================================================
static void build_66B_sym_H(int64_t muv, int64_t svv, Poly &h12, Poly &sh, Poly &tabs,
                            Poly *dn_o=nullptr, Poly *np_a=nullptr, Poly *np_b=nullptr, Poly *omx_n=nullptr, Poly *omw4_n=nullptr) {
    int64_t s2vv=mulp(svv,svv), s3vv=mulp(s2vv,svv), ii2=invp(2);
    Poly s2p={s2vv}, s3p={s3vv}, pp={0,1};
    DEL2=psub(s2p,{0,4}); Poly Dpp=psub(s2p,pp);
    QP u2_={pscale(psub(s2p,{0,2}),ii2),{mulp(svv,ii2)}}, v2_={pscale(psub(s2p,{0,2}),ii2),{mulp(subp(0,svv),ii2)}};
    QP u3_={pscale(psub(s3p,{0,mulp(3,svv)}),ii2),pscale(Dpp,ii2)}, v3_={pscale(psub(s3p,{0,mulp(3,svv)}),ii2),pscale(Dpp,subp(0,ii2))};
    QP D_={{0},Dpp}, Um1_=qs(u3_,{{1},{0}}), Vm1_=qs(v3_,{{1},{0}}), Nx_=qsc(Vm1_,muv), Ny_=qsc(Um1_,subp(0,muv));
    QP omx_=qs(D_,Nx_), omy_=qs(D_,Ny_), xmy_={pscale(psub(psub(s3p,{0,mulp(3,svv)}),{2}),muv),{0}};
    QP c2_=qm(v2_,Um1_), c3_=qm(u2_,Vm1_), omw4_=qs(qsc(c3_,muv),D_), omw5_=qa(qsc(c2_,muv),D_), w4m5_=qm(D_,qa(c2_,c3_));
    QP M2_=qsc(qm(c2_,c3_),muv);
    QP R0[4]={omx_,omy_,{{0},{0}},qs({{0},{0}},D_)};
    QP R2[4]={qsc(qm(omw4_,c2_),subp(0,addp(2,muv))),qsc(qm(omw5_,c3_),subp(0,addp(2,muv))),{{0},{0}},qs(qa(M2_,M2_),qm(D_,qs(qm(c2_,u3_),qm(c3_,v3_))))};
    QP dn2=qs(qm(R0[0],R2[1]),qm(R0[1],R2[0])), np=qs(qm(R0[3],R2[1]),qm(R0[1],R2[3])), nq=qs(qm(R0[0],R2[3]),qm(R0[3],R2[0]));
    QP nr=qs(qm(qsc(omx_,muv),np),qm(qm(u3_,Nx_),dn2));
    QP u1=qm(qm(np,np),qm(qpw(qm(omx_,omw4_),3),qpw(c2_,3)));
    QP u2v=qm(qm(nq,nq),qm(qpw(qm(omy_,omw5_),3),qpw(c3_,3)));
    QP u3v=qm(qm(nr,nr),qm(qpw(w4m5_,3),xmy_));
    QP g12=qs(u1,u2v), g13=qs(u1,u3v), g23=qs(u2v,u3v), s13=qa(g13,g23);
    QP Tabs=qs(qa(u1,u2v),qsc(qm(qm(dn2,dn2),qm(qpw(D_,3),qpw(M2_,3))),2));
    assert(g12.b.size()==1&&g12.b[0]==0 && s13.a.size()==1&&s13.a[0]==0 && Tabs.a.size()==1&&Tabs.a[0]==0);
    auto clp=[&](Poly r){strip_poly(r,pp);strip_poly(r,Dpp);strip_poly(r,DEL2);return r;};
    h12=clp(g12.a); sh=clp(s13.b); tabs=clp(Tabs.b);
    if(dn_o) *dn_o=clp(dn2.a);
    if(np_a) *np_a=clp(np.a);
    if(np_b) *np_b=clp(np.b);
    if(omx_n) *omx_n=clp(psub(pmul(omx_.a,omx_.a),pmul(pmul(omx_.b,omx_.b),DEL2)));
    if(omw4_n) *omw4_n=clp(psub(pmul(omw4_.a,omw4_.a),pmul(pmul(omw4_.b,omw4_.b),DEL2)));
}
static void run_66B_sp() {
    printf("=== [5] No. 66B unrestricted core at special mu0 (mu=5, 65*mu^2+82*mu-595=0) ===\n");
    P = 37;
    { Poly h12,sh,tabs; build_66B_sym_H(28,addp(22,23),h12,sh,tabs); int64_t pv=mulp(22,23); assert(evp(h12,pv)==0&&evp(sh,pv)==0&&evp(tabs,pv)==0); }
    for (int64_t Pv : {100057, 100069}) {
        P = Pv;
        std::vector<int64_t> mus = {5};
        int64_t sd = find_sqrt(161424 % P);
        if (sd >= 0) { mus.push_back(mulp(subp(sd,82),invp(130))); mus.push_back(mulp(subp(subp(0,sd),82),invp(130))); }
        for (int64_t muv : mus) {
            Poly h12,sh,tabs; build_66B_sym_H(muv,7,h12,sh,tabs);
            int d1=(int)h12.size()-1, d2=(int)sh.size()-1, d3=(int)tabs.size()-1;
            std::vector<int64_t> xs,y1,y2;
            for(int64_t svv=3;(int)xs.size()<2200;++svv){
                build_66B_sym_H(muv,svv,h12,sh,tabs);
                if((int)h12.size()-1!=d1||(int)sh.size()-1!=d2||(int)tabs.size()-1!=d3) continue;
                xs.push_back(svv); y1.push_back(syl_res(h12,tabs,d1,d3)); y2.push_back(syl_res(sh,tabs,d2,d3));
            }
            auto a1=newton_interp(std::vector<int64_t>(xs.begin(),xs.begin()+1900),std::vector<int64_t>(y1.begin(),y1.begin()+1900));
            auto a2=newton_interp(xs,y1);
            auto b1=newton_interp(std::vector<int64_t>(xs.begin(),xs.begin()+1900),std::vector<int64_t>(y2.begin(),y2.begin()+1900));
            auto b2=newton_interp(xs,y2);
            assert(a1==a2 && b1==b2);
            Poly g=pgcd(a2,b2);
            assert((int)g.size()-1==1146);
            for(auto f:{Poly{0,1},{P-1,1},{1,1},{P-2,1},{1,1,1},{1,P-1,1}}) strip_poly(g,f);
            assert((int)g.size()-1==308);
            Poly sqf=psqf(g);
            assert((int)sqf.size()-1==24);
            Poly d0,na,nb,ox,ow; build_66B_sym_H(muv,7,h12,sh,tabs,&d0,&na,&nb,&ox,&ow);
            int dd=(int)d0.size()-1, da=(int)na.size()-1, db=(int)nb.size()-1, dox=(int)ox.size()-1, dow=(int)ow.size()-1;
            std::vector<int64_t> xs2,ya,yb,yox,yow;
            for(int64_t svv=3;(int)xs2.size()<500;++svv){
                build_66B_sym_H(muv,svv,h12,sh,tabs,&d0,&na,&nb,&ox,&ow);
                if((int)d0.size()-1!=dd||(int)na.size()-1!=da||(int)nb.size()-1!=db||(int)ox.size()-1!=dox||(int)ow.size()-1!=dow) continue;
                xs2.push_back(svv); ya.push_back(syl_res(d0,na,dd,da)); yb.push_back(syl_res(d0,nb,dd,db));
                yox.push_back(syl_res(d0,ox,dd,dox)); yow.push_back(syl_res(d0,ow,dd,dow));
            }
            Poly rdn=pgcd(newton_interp(xs2,ya),newton_interp(xs2,yb));
            sqf=pdiv_exact(sqf,pgcd(sqf,rdn));
            sqf=pdiv_exact(sqf,pgcd(sqf,newton_interp(xs2,yox)));
            sqf=pdiv_exact(sqf,pgcd(sqf,newton_interp(xs2,yow)));
            sqf=pscale(sqf,invp(sqf.back()));
            Poly f1={P-2,0,0,1}, f2={subp(0,mulp(muv,muv)),0,0,0,1}, f3={subp(0,mulp(muv,invp(addp(muv,1)))),0,0,1};
            assert(sqf == pmul(pmul(f1,f2),f3));
            printf("  P=%lld mu=%lld: EXACT MATCH rem2 = (s^3-2)(s^4-mu^2)((mu+1)s^3-mu)!\n", (long long)P, (long long)muv);
        }
    }
    // Split prime P = 1069: verify rem2 factors ONLY give p = 0 (u*v = 0)!
    P = 1069;
    {
        int64_t mu = 5, w = find_w(), w2 = mulp(w,w), ce = cbrt_exp();
        std::vector<int64_t> ss;
        int64_t c2 = powp(2, ce); for(int64_t u : {int64_t(1),w,w2}) ss.push_back(mulp(c2,u));
        int64_t s5 = find_sqrt(5), sm5 = find_sqrt(P-5); assert(s5>=0 && sm5>=0);
        ss.push_back(s5); ss.push_back(sm5);
        int64_t c56 = powp(mulp(5,invp(6)), ce); for(int64_t u : {int64_t(1),w,w2}) ss.push_back(mulp(c56,u));
        for (int64_t sv : ss) {
            Poly h12,sh,tabs; build_66B_sym_H(mu,sv,h12,sh,tabs);
            Poly gg=pgcd(pgcd(h12,sh),tabs);
            strip_poly(gg,{0,1});
            assert(gg.size()==1);
        }
        printf("  P=1069 (mu=5, all 8 split roots of rem2): gcd == p^k ONLY (u*v=0)!\n");
    }
}

int main() {
    run_66A_LC_and_sp();
    run_66B_V1();
    run_66B_sp();
    run_66B_V2();
    printf("ALL NO. 66 V!=0 C++ CHECKS PASSED (exit 0)!\n");
    return 0;
}

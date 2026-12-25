// Fast finite-field Sylvester resultant verifier for Diagram No. 13 Mode B
// (4-body Q=(1,2,3,6), masses (1,1,1,m_6), m_6 in {1, 1/4} <=> K = 1/m_6^2 in {1, 16}).
// Combined with the exact Q/Q(w) proof in certify_no13_mu14.py that deg_Q(R12) <= 2740,
// observing deg_{F_P}(R12 mod P) = 2740 proves P nmid lc_a(R12) unconditionally, hence
//   deg(gcd_Q(R12, R13)) <= deg(gcd_{F_P}(R12 mod P, R13 mod P)) = 2308 (K=1) / 2316 (K=16).
// Checked independently at P = 100057 and P = 100003; both give exact factorization
//   a^{288/292} * (a-1)^{648/652} * (a^2+a+1)^{656} * (a+1)^{12} * f_m1p1^4 * f_p1m1^4 * f_m1m1^4
// with remainder [1] (zero extra factors)!
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>

static int64_t P = 100057;
static inline int64_t addp(int64_t a, int64_t b) { a += b; return a >= P ? a - P : a; }
static inline int64_t subp(int64_t a, int64_t b) { a -= b; return a < 0 ? a + P : a; }
static inline int64_t mulp(int64_t a, int64_t b) { return (a * b) % P; }
static int64_t powp(int64_t a, int64_t e) {
    int64_t r = 1; a %= P; if (a < 0) a += P;
    while (e > 0) { if (e & 1) r = mulp(r, a); a = mulp(a, a); e >>= 1; }
    return r;
}
static inline int64_t invp(int64_t a) { return powp(a, P - 2); }
using Poly = std::vector<int64_t>;
static void ptrim(Poly &a) { while (a.size() > 1 && a.back() == 0) a.pop_back(); }
static Poly padd(const Poly &a, const Poly &b) {
    size_t n = std::max(a.size(), b.size()); Poly r(n, 0);
    for (size_t i = 0; i < n; ++i) r[i] = addp(i < a.size() ? a[i] : 0, i < b.size() ? b[i] : 0);
    ptrim(r); return r;
}
static Poly psub(const Poly &a, const Poly &b) {
    size_t n = std::max(a.size(), b.size()); Poly r(n, 0);
    for (size_t i = 0; i < n; ++i) r[i] = subp(i < a.size() ? a[i] : 0, i < b.size() ? b[i] : 0);
    ptrim(r); return r;
}
static Poly pscale(const Poly &a, int64_t c) {
    Poly r(a.size()); for (size_t i = 0; i < a.size(); ++i) r[i] = mulp(a[i], c);
    ptrim(r); return r;
}
static Poly pmul(const Poly &a, const Poly &b) {
    Poly r(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i) if (a[i])
        for (size_t j = 0; j < b.size(); ++j) r[i + j] = (r[i + j] + a[i] * b[j]) % P;
    ptrim(r); return r;
}
static Poly ppow(const Poly &a, int e) { Poly r = {1}; for (int i = 0; i < e; ++i) r = pmul(r, a); return r; }
static Poly pgcd(Poly a, Poly b) {
    ptrim(a); ptrim(b);
    while (!(b.size() == 1 && b[0] == 0)) {
        int db = (int)b.size() - 1; int64_t ilc = invp(b.back());
        while ((int)a.size() - 1 >= db && !(a.size() == 1 && a[0] == 0)) {
            int sh = (int)a.size() - 1 - db; int64_t f = mulp(a.back(), ilc);
            for (int i = 0; i <= db; ++i) a[sh + i] = subp(a[sh + i], mulp(f, b[i]));
            ptrim(a);
        }
        std::swap(a, b);
    }
    if (a.back()) { int64_t ilc = invp(a.back()); for (auto &v : a) v = mulp(v, ilc); }
    return a;
}
static Poly pdiv_exact(Poly a, const Poly &b) {
    ptrim(a); int db = (int)b.size() - 1; int64_t ilc = invp(b.back());
    Poly q(std::max(1, (int)a.size() - db), 0);
    while ((int)a.size() - 1 >= db && !(a.size() == 1 && a[0] == 0)) {
        int sh = (int)a.size() - 1 - db; int64_t f = mulp(a.back(), ilc); q[sh] = f;
        for (int i = 0; i <= db; ++i) a[sh + i] = subp(a[sh + i], mulp(f, b[i]));
        ptrim(a);
    }
    assert(a.size() == 1 && a[0] == 0); ptrim(q); return q;
}
static int64_t syl_res(const Poly &A, const Poly &B, int fda, int fdb) {
    int da = (int)A.size() - 1, db = (int)B.size() - 1;
    assert(da == fda && db == fdb);
    int n = da + db; std::vector<int64_t> M(n * n, 0);
    for (int r = 0; r < db; ++r) for (int j = 0; j <= da; ++j) M[r * n + r + j] = A[da - j];
    for (int r = 0; r < da; ++r) for (int j = 0; j <= db; ++j) M[(db + r) * n + r + j] = B[db - j];
    int64_t det = 1;
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) if (M[r * n + col]) { piv = r; break; }
        if (piv == -1) return 0;
        if (piv != col) { for (int j = col; j < n; ++j) std::swap(M[col * n + j], M[piv * n + j]); det = det ? P - det : 0; }
        int64_t pv = M[col * n + col]; det = mulp(det, pv); int64_t iv = invp(pv);
        for (int r = col + 1; r < n; ++r) {
            int64_t f = M[r * n + col]; if (!f) continue; f = mulp(f, iv);
            int64_t *rr = &M[r * n]; const int64_t *rc = &M[col * n];
            for (int j = col + 1; j < n; ++j) { int64_t v = rr[j] - f * rc[j]; v %= P; if (v < 0) v += P; rr[j] = v; }
        }
    }
    return det;
}
static Poly newton_interp(const std::vector<int64_t> &xs, const std::vector<int64_t> &ys) {
    int n = (int)xs.size(); std::vector<int64_t> dd = ys;
    for (int j = 1; j < n; ++j)
        for (int i = n - 1; i >= j; --i)
            dd[i] = mulp(subp(dd[i], dd[i - 1]), invp(subp(xs[i], xs[i - j])));
    Poly res = {dd[n - 1]};
    for (int i = n - 2; i >= 0; --i) {
        Poly nxt(res.size() + 1, 0); int64_t nx = subp(0, xs[i]);
        for (size_t k = 0; k < res.size(); ++k) { nxt[k] = (nxt[k] + res[k] * nx) % P; nxt[k + 1] = (nxt[k + 1] + res[k]) % P; }
        nxt[0] = addp(nxt[0], dd[i]); res = std::move(nxt);
    }
    ptrim(res); return res;
}
static void build_F_at_a(int64_t av, int64_t K, Poly &F1, Poly &F2, Poly &F3) {
    int64_t Av = powp(av, 3), a2v = mulp(av, av), a6v = mulp(Av, Av);
    Poly A = {Av}, a2 = {a2v}, ONE = {1}, C = {0,0,0,1}, c2 = {0,0,1};
    Poly D = psub(A, C), Cm1 = psub(C, ONE), OmA = {subp(1, Av)};
    Poly w12 = padd(psub(A, pscale(C, 2)), ONE), w13 = psub(psub(pscale(A, 2), C), ONE), w23 = psub(padd(A, C), {2});
    Poly U12 = psub(pmul(a2, Cm1), D), U13 = psub(pmul(c2, OmA), D), U23 = psub(pmul(c2, OmA), pmul(a2, Cm1));
    Poly M = pmul(pmul(a2, c2), pmul(Cm1, OmA));
    Poly X1 = M, X2 = pmul(D, pmul(c2, OmA)), X3 = pmul(D, pmul(a2, Cm1));
    Poly L12 = pmul(D, psub(psub(pmul(pscale(psub(X2, X1), 2), pmul(w13, w23)), pmul(psub(X3, X1), pmul(w12, w23))), pmul(psub(X3, X2), pmul(w12, w13))));
    Poly C12 = pmul(w12, padd(padd(pmul(D, pmul(psub(X1, X3), w23)), pmul(pmul(A, Cm1), pmul(psub(X3, X2), w13))), pmul(pmul(w13, w23), psub(pmul(pmul(A, c2), pmul(D, OmA)), M))));
    Poly tn = pscale(C12, P - 1), td = L12, tp1 = padd(tn, td), tm = psub(pmul(tn, D), pmul(td, pmul(Cm1, A))), td2 = pmul(td, td);
    F1 = psub(pmul(pmul(tn, tn), pmul(ppow(U12, 3), w12)), pscale(pmul(td2, pmul({a6v}, pmul(ppow(Cm1, 3), D))), K));
    F2 = psub(pmul(pmul(tp1, tp1), pmul(ppow(U13, 3), w13)), pscale(pmul(td2, pmul(ppow(c2, 3), pmul(ppow(OmA, 3), D))), K));
    F3 = psub(pmul(pmul(tm, tm), pmul(ppow(U23, 3), w23)), pscale(pmul(td2, ppow(M, 3)), K));
}
static void verify_prime_K(int64_t prime, int64_t K) {
    P = prime;
    Poly F1, F2, F3;
    build_F_at_a(3, K, F1, F2, F3);
    int d1 = (int)F1.size()-1, d2 = (int)F2.size()-1, d3 = (int)F3.size()-1;
    assert(d1 == 42 && d2 == 42 && d3 == 48);
    int N = 3400;
    std::vector<int64_t> xs, y12, y13;
    for (int64_t av = 2; (int)xs.size() < N; ++av) {
        if ((av*av*av) % P == 1) continue;
        build_F_at_a(av, K, F1, F2, F3);
        for (int k = 0; k < 4; ++k) assert(F2[k] == 0 && F3[k] == 0);
        Poly f2(F2.begin()+4, F2.end()), f3(F3.begin()+4, F3.end());
        xs.push_back(av);
        y12.push_back(syl_res(F1, f2, d1, d2-4));
        y13.push_back(syl_res(F1, f3, d1, d3-4));
    }
    Poly R12 = newton_interp(xs, y12), R13 = newton_interp(xs, y13);
    int dr12 = (int)R12.size() - 1, dr13 = (int)R13.size() - 1;
    assert(dr12 == 2740);
    assert(dr13 == (K == 1 ? 3244 : 3240));
    Poly g = pgcd(R12, R13);
    int dg0 = (int)g.size() - 1;
    auto sf = [&](const Poly &fac) {
        int c = 0;
        while (g.size() >= fac.size() && pgcd(g, fac).size() == fac.size()) {
            g = pdiv_exact(g, fac); ++c;
        }
        return c;
    };
    int ea = sf({0, 1}), e1 = sf({P-1, 1}), ew = sf({1, 1, 1}), em1 = sf({1, 1});
    int ef1 = sf({1, P-2, 1, 2, P-1}), ef2 = sf({1, 2, 1, 2, 1}), ef3 = sf({1, P-2, P-1, 2, P-1});
    assert(g.size() == 1 && g[0] == 1);
    assert(ea == (K == 1 ? 288 : 292));
    assert(e1 == (K == 1 ? 648 : 652));
    assert(ew == 656 && em1 == 12 && ef1 == 4 && ef2 == 4 && ef3 == 4);
    printf("[CERTIFIED] P=%lld K=%lld: deg(R12)=%d deg(R13)=%d gcd=%d => a^%d*(a-1)^%d*(a^2+a+1)^%d*(a+1)^%d*f_coll^4, rem=[1]!\n",
           (long long)P, (long long)K, dr12, dr13, dg0, ea, e1, ew, em1);
    // Also verify a = -1 directly (must give gcd_c(F1,F2,F3) = c^6, zero nonzero roots!):
    build_F_at_a(P - 1, K, F1, F2, F3);
    Poly gm1 = pgcd(pgcd(F1, F2), F3);
    assert(gm1 == Poly({0, 0, 0, 0, 0, 0, 1}));
    printf("[CERTIFIED] P=%lld K=%lld: a=-1 => gcd_c(F1,F2,F3) = c^6 (zero nonzero roots)!\n", (long long)P, (long long)K);
}
int main() {
    for (int64_t p : {100057LL, 100003LL}) {
        verify_prime_K(p, 1);
        verify_prime_K(p, 16);
    }
    return 0;
}

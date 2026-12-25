// 100% ZERO-FLOAT exact __int128 outward-interval certifier for Diagram No. 98 Case 3:
//   A in {Eul(1,1,1), Lag(0,0,1)} x B = (1,1,mu) Euler, ALL 4 sign classes, ALL 36 triples,
//   covering mu in (0, 100] (except [0.9999, 1.0001] for (1,1),(-1,-1),(-1,1) and [4.8, 4.9] for (1,-1),
//   which are certified by exact QBox in src/certify_no98_all_mu.py!).
//
// IEEE-754 doubles are used ONLY as untrusted hints to propose Aberth-Ehrlich disk centers and
// sqrt midpoints; every exclusion, disjointness, Rouche inequality, sqrt enclosure, and inverse
// enclosure is proved strictly with exact outward-rounded __int128 integer arithmetic (S = 10^11).
// Overflow safety: safe_mul asserts |a| * |b| <= 1e37 before multiplying; any box exceeding
// 1e13 * S triggers clean bisection or abort!
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <vector>

using i64 = long long;
using i128 = __int128;
using u128 = unsigned __int128;
using cd = std::complex<double>;

static constexpr i128 S = 100000000000LL; // 10^11
static constexpr i128 LIM = (i128)1000000000000000000LL * (i128)1000000000000000000LL * (i128)100; // 1e38

static inline i128 abs128(i128 x) { return x < 0 ? -x : x; }
static inline i128 fdiv(i128 a, i128 b) {
    // exact floor(a / b) for b > 0
    assert(b > 0);
    i128 q = a / b, r = a % b;
    if (r < 0) --q;
    return q;
}
static inline i128 cdiv(i128 a, i128 b) {
    assert(b > 0);
    i128 q = a / b, r = a % b;
    if (r > 0) ++q;
    return q;
}
static inline i128 smul(i128 a, i128 b) {
    u128 ua = a < 0 ? (u128)(-a) : (u128)a;
    u128 ub = b < 0 ? (u128)(-b) : (u128)b;
    if (ua != 0 && ub > ((u128)1 << 126) / ua) {
        std::fprintf(stderr, "OVERFLOW in smul!\n");
        std::exit(2);
    }
    return a * b;
}

struct IBox {
    i128 x0, x1, y0, y1; // scaled by S
    bool excludes_zero() const { return (x0 > 0 || x1 < 0 || y0 > 0 || y1 < 0); }
    i128 abs_hi() const {
        i128 mx = std::max(abs128(x0), abs128(x1));
        i128 my = std::max(abs128(y0), abs128(y1));
        return mx + my;
    }
    i128 abs_lo() const {
        i128 mx = (x0 <= 0 && 0 <= x1) ? 0 : std::min(abs128(x0), abs128(x1));
        i128 my = (y0 <= 0 && 0 <= y1) ? 0 : std::min(abs128(y0), abs128(y1));
        return std::max(mx, my);
    }
    i128 mod_lo2() const {
        i128 mx = (x0 <= 0 && 0 <= x1) ? 0 : std::min(abs128(x0), abs128(x1));
        i128 my = (y0 <= 0 && 0 <= y1) ? 0 : std::min(abs128(y0), abs128(y1));
        return smul(mx, mx) + smul(my, my);
    }
    i128 mod_hi2() const {
        i128 mx = std::max(abs128(x0), abs128(x1));
        i128 my = std::max(abs128(y0), abs128(y1));
        return smul(mx, mx) + smul(my, my);
    }
};

static inline IBox ic(i128 rx, i128 ry = 0) { return {smul(rx, S), smul(rx, S), smul(ry, S), smul(ry, S)}; }
static inline IBox badd(const IBox& a, const IBox& b) { return {a.x0 + b.x0, a.x1 + b.x1, a.y0 + b.y0, a.y1 + b.y1}; }
static inline IBox bsub(const IBox& a, const IBox& b) { return {a.x0 - b.x1, a.x1 - b.x0, a.y0 - b.y1, a.y1 - b.y0}; }
static inline IBox bneg(const IBox& a) { return {-a.x1, -a.x0, -a.y1, -a.y0}; }
static inline IBox bmul(const IBox& a, const IBox& b) {
    i128 p0 = smul(a.x0, b.x0), p1 = smul(a.x0, b.x1), p2 = smul(a.x1, b.x0), p3 = smul(a.x1, b.x1);
    i128 q0 = smul(a.y0, b.y0), q1 = smul(a.y0, b.y1), q2 = smul(a.y1, b.y0), q3 = smul(a.y1, b.y1);
    i128 r0 = smul(a.x0, b.y0), r1 = smul(a.x0, b.y1), r2 = smul(a.x1, b.y0), r3 = smul(a.x1, b.y1);
    i128 s0 = smul(a.y0, b.x0), s1 = smul(a.y0, b.x1), s2 = smul(a.y1, b.x0), s3 = smul(a.y1, b.x1);
    i128 px_lo = std::min(std::min(p0, p1), std::min(p2, p3)), px_hi = std::max(std::max(p0, p1), std::max(p2, p3));
    i128 qy_lo = std::min(std::min(q0, q1), std::min(q2, q3)), qy_hi = std::max(std::max(q0, q1), std::max(q2, q3));
    i128 rx_lo = std::min(std::min(r0, r1), std::min(r2, r3)), rx_hi = std::max(std::max(r0, r1), std::max(r2, r3));
    i128 sy_lo = std::min(std::min(s0, s1), std::min(s2, s3)), sy_hi = std::max(std::max(s0, s1), std::max(s2, s3));
    return {fdiv(px_lo - qy_hi, S), cdiv(px_hi - qy_lo, S), fdiv(rx_lo + sy_lo, S), cdiv(rx_hi + sy_hi, S)};
}

static bool binv(const IBox& a, IBox& out) {
    if (!a.excludes_zero()) return false;
    // a.x, a.y scaled by S; dlo, dhi scaled by S^2.
    // Divide dlo, dhi outward by S so they are scaled by S -> num * S / d_s is scaled by S!
    i128 dlo = fdiv(a.mod_lo2(), S), dhi = cdiv(a.mod_hi2(), S);
    if (dlo <= 0) {
        // Fallback for tiny |a| < S^{-1/2}: scale numerator by S and use exact long-div or fail to bisect!
        return false;
    }
    auto rng_div = [&](i128 num_lo, i128 num_hi, i128& olo, i128& ohi) {
        i128 a1 = smul(num_lo, S), a2 = smul(num_hi, S);
        i128 v[4] = {fdiv(a1, dlo), fdiv(a1, dhi), fdiv(a2, dlo), fdiv(a2, dhi)};
        i128 w[4] = {cdiv(a1, dlo), cdiv(a1, dhi), cdiv(a2, dlo), cdiv(a2, dhi)};
        olo = std::min(std::min(v[0], v[1]), std::min(v[2], v[3]));
        ohi = std::max(std::max(w[0], w[1]), std::max(w[2], w[3]));
    };
    i128 rx0, rx1, ry0, ry1;
    rng_div(a.x0, a.x1, rx0, rx1);
    rng_div(-a.y1, -a.y0, ry0, ry1);
    out = {rx0, rx1, ry0, ry1};
    return true;
}

static bool bsqrt(const IBox& a, IBox& out) {
    if (!a.excludes_zero()) return false;
    cd zc(0.5 * (double)(a.x0 + a.x1) / (double)S, 0.5 * (double)(a.y0 + a.y1) / (double)S);
    cd sc = std::sqrt(zc);
    i128 sx = (i128)std::llround(sc.real() * (double)S);
    i128 sy = (i128)std::llround(sc.imag() * (double)S);
    if (abs128(sx) > (i128)100000000LL * S || abs128(sy) > (i128)100000000LL * S) return false;
    IBox s0 = {sx, sx, sy, sy};
    IBox diff = bsub(bmul(s0, s0), a);
    i128 d1 = diff.abs_hi();
    i128 lin = 2 * std::max(abs128(sx), abs128(sy));
    if (lin <= 0) return false;
    // Need d1 + 2*eps^2/S < eps*lin/S  <==>  d1*S + 2*eps^2 < eps*lin!
    // Pick eps = max(cdiv(2 * d1 * S, lin), 10)!
    i128 eps = std::max(cdiv(smul(2 * d1, S), lin), (i128)10);
    // Avoid overflow in eps*eps:
    if (eps > (i128)100000000LL * S) return false;
    if (smul(d1, S) + 2 * smul(eps, eps) >= smul(eps, lin)) return false;
    out = {sx - eps, sx + eps, sy - eps, sy + eps};
    return true;
}

static std::vector<cd> aberth_hint(const std::vector<IBox>& P) {
    int d = (int)P.size() - 1;
    std::vector<cd> pc(d + 1);
    double mx = 0;
    for (int k = 0; k <= d; ++k) {
        pc[k] = cd(0.5 * (double)(P[k].x0 + P[k].x1) / (double)S, 0.5 * (double)(P[k].y0 + P[k].y1) / (double)S);
        mx = std::max(mx, std::abs(pc[k]));
    }
    if (mx > 0) for (auto& c : pc) c /= mx;
    std::vector<cd> zs(d);
    for (int k = 0; k < d; ++k) {
        double ang = 2.0 * M_PI * k / d + 0.1234567;
        zs[k] = cd(std::cos(ang), std::sin(ang));
    }
    for (int it = 0; it < 120; ++it) {
        double ms = 0;
        for (int i = 0; i < d; ++i) {
            cd z = zs[i], wi;
            if (std::abs(z) <= 1.0) {
                cd v = pc[d], dv = 0;
                for (int k = d - 1; k >= 0; --k) { dv = dv * z + v; v = v * z + pc[k]; }
                if (std::abs(v) == 0) continue;
                wi = dv / v;
            } else {
                cd u = 1.0 / z, v = pc[0], dv = 0;
                for (int k = 1; k <= d; ++k) { dv = dv * u + v; v = v * u + pc[k]; }
                if (std::abs(v) == 0) continue;
                wi = (double)d / z - dv / (z * z * v);
            }
            cd s = 0;
            for (int j = 0; j < d; ++j) if (j != i) s += 1.0 / (z - zs[j]);
            cd den = wi - s;
            if (std::abs(den) == 0) continue;
            cd st = 1.0 / den;
            zs[i] -= st;
            ms = std::max(ms, std::abs(st) / std::max(1.0, std::abs(zs[i])));
        }
        if (ms < 1e-13) break;
    }
    return zs;
}

static bool certify_disks(const std::vector<IBox>& P, std::vector<IBox>& out) {
    int d = (int)P.size() - 1;
    auto zs = aberth_hint(P);
    if ((int)zs.size() != d) return false;
    std::vector<i128> cx(d), cy(d);
    for (int i = 0; i < d; ++i) {
        if (!std::isfinite(zs[i].real()) || !std::isfinite(zs[i].imag())) return false;
        if (std::max(std::abs(zs[i].real()), std::abs(zs[i].imag())) > 1e5) return false;
        cx[i] = (i128)std::llround(zs[i].real() * (double)S);
        cy[i] = (i128)std::llround(zs[i].imag() * (double)S);
    }
    // Try exact Rouche with shrinking candidate radii based on pairwise separation:
    std::vector<i128> sep(d, 100 * S);
    for (int i = 0; i < d; ++i) {
        for (int j = i + 1; j < d; ++j) {
            double dx = (double)(cx[i] - cx[j]) / (double)S;
            double dy = (double)(cy[i] - cy[j]) / (double)S;
            i128 dist = (i128)std::floor(std::hypot(dx, dy) * (double)S);
            if (dist < sep[i]) sep[i] = dist;
            if (dist < sep[j]) sep[j] = dist;
        }
    }
    // First compute Taylor shifts for each center:
    std::vector<std::vector<IBox>> T(d);
    for (int i = 0; i < d; ++i) {
        IBox cb = {cx[i], cx[i], cy[i], cy[i]};
        T[i] = P;
        for (int k = 0; k < d; ++k)
            for (int j = d - 1; j >= k; --j)
                T[i][j] = badd(T[i][j], bmul(T[i][j + 1], cb));
    }
    std::vector<i128> rad(d);
    for (int i = 0; i < d; ++i) {
        i128 r_max = std::min(sep[i] / 3, (i128)(S / 50));
        if (r_max <= 10) return false;
        i128 c1 = T[i][1].abs_lo();
        if (c1 <= 0) return false;
        // Start tight (2x the residual lower bound!) so shrinking [lo, hi] actually shrinks the root disk!
        i128 r_tight = std::max(cdiv(smul(2 * T[i][0].abs_hi(), S), c1), (i128)100);
        if (r_tight > r_max) return false;
        bool ok = false;
        i128 r = r_tight;
        for (int tr = 0; tr < 12 && r <= r_max; ++tr) {
            i128 lhs = T[i][0].abs_hi();
            i128 rp = r;
            bool ovf = false;
            for (int k = 2; k <= d; ++k) {
                rp = cdiv(smul(rp, r), S);
                lhs += cdiv(smul(T[i][k].abs_hi(), rp), S);
                if (lhs > (i128)1000000000LL * S) { ovf = true; break; }
            }
            i128 rhs = fdiv(smul(c1, r), S);
            if (!ovf && lhs < rhs) { rad[i] = r; ok = true; break; }
            if (r == r_max) break;
            r = std::min(r * 2, r_max);
        }
        if (!ok) return false;
    }
    // Check strict mutual disjointness!
    for (int i = 0; i < d; ++i) {
        for (int j = i + 1; j < d; ++j) {
            i128 dx = cx[i] - cx[j], dy = cy[i] - cy[j], rr = rad[i] + rad[j];
            if (smul(dx, dx) + smul(dy, dy) <= smul(rr, rr)) return false;
        }
    }
    out.resize(d);
    for (int i = 0; i < d; ++i) out[i] = {cx[i] - rad[i], cx[i] + rad[i], cy[i] - rad[i], cy[i] + rad[i]};
    return true;
}

static std::vector<IBox> build_P_div_mu(const IBox& mb, int e13, int e23) {
    if (e13 == -1 && e23 == 1) return {bsub(ic(-1), mb), ic(1), ic(1)};
    if (e13 == 1 && e23 == -1) return {badd(ic(1), mb), mb, badd(ic(1), mb), ic(2), ic(1)};
    // (2t+1)*t^2*(t+1)^2 - e13*t^2 - e23*(t+1)^2 + mu*(e13*t^3 - e23*(t+1)^3)
    return {
        bsub(ic(-e23), bmul(ic(e23), mb)),
        bsub(ic(-2 * e23), bmul(ic(3 * e23), mb)),
        bsub(ic(1 - e13 - e23), bmul(ic(3 * e23), mb)),
        badd(ic(4), bmul(ic(e13 - e23), mb)),
        ic(5),
        ic(2)
    };
}

struct Triple { int k0, k1, k2; };
static IBox B4[4];
static std::vector<Triple> triples;
static i64 g_boxes = 0;
static int g_max_depth = 0;

static bool check_interval(i128 lo, i128 hi, int e13, int e23, int depth = 0) {
    IBox mb = {lo, hi, 0, 0};
    auto P = build_P_div_mu(mb, e13, e23);
    std::vector<IBox> disks;
    bool ok = certify_disks(P, disks);
    if (ok) {
        for (const auto& tv : disks) {
            IBox Z1 = bsub(bsub(ic(-1), mb), bmul(mb, tv));
            IBox Z2 = bsub(ic(1), bmul(mb, tv));
            IBox Z3 = badd(ic(1), bmul(ic(2), tv));
            IBox sq1, sq2, sq3, iv1, iv2, iv3;
            if (!bsqrt(Z1, sq1) || !bsqrt(Z2, sq2) || !bsqrt(Z3, sq3)) { ok = false; break; }
            if (!binv(sq1, iv1) || !binv(sq2, iv2) || !binv(sq3, iv3)) { ok = false; break; }
            IBox a0 = iv1, a1 = iv2, a2 = bmul(mb, iv3);
            for (const auto& tr : triples) {
                IBox x0 = bmul(B4[tr.k0], a0), x1 = bmul(B4[tr.k1], a1), x2 = bmul(B4[tr.k2], a2);
                for (int s1 : {1, -1}) for (int s2 : {1, -1}) {
                    IBox tot = badd(badd(x0, s1 == 1 ? x1 : bneg(x1)), s2 == 1 ? x2 : bneg(x2));
                    if (!tot.excludes_zero()) { ok = false; break; }
                }
                if (!ok) break;
            }
            if (!ok) break;
        }
    }
    if (ok) {
        g_boxes++;
        if (depth > g_max_depth) g_max_depth = depth;
        return true;
    }
    i128 mid = lo + (hi - lo) / 2;
    if (mid == lo || mid == hi || depth >= 36) {
        std::fprintf(stderr, "FAIL to exclude (%+d,%+d) [%.12f, %.12f] depth=%d\n",
                     e13, e23, (double)lo / (double)S, (double)hi / (double)S, depth);
        return false;
    }
    return check_interval(lo, mid, e13, e23, depth + 1) && check_interval(mid, hi, e13, e23, depth + 1);
}

int main(int argc, char** argv) {
    // Expect 16 i64 strings on stdin: x0 x1 y0 y1 for B4[0..3] (scaled by S=10^11)!
    assert(argc == 1);
    for (int i = 0; i < 4; ++i) {
        i64 x0, x1, y0, y1;
        if (std::scanf("%lld %lld %lld %lld", &x0, &x1, &y0, &y1) != 4) {
            std::fprintf(stderr, "Expected 16 ints for B4!\n");
            return 1;
        }
        B4[i] = {x0, x1, y0, y1};
    }
    for (int k0 = 0; k0 < 4; ++k0)
        for (int k1 = k0; k1 < 4; ++k1)
            for (int k2 = 0; k2 < 4; ++k2)
                if (!(k0 == k1 && k1 == k2))
                    triples.push_back({k0, k1, k2});
    assert(triples.size() == 36);

    auto sc = [](long long num, long long den) -> i128 { return fdiv((i128)num * S, den); };
    // Cover [0, 100] skipping [0.9999, 1.0001] for (1,1),(-1,-1),(-1,1) and [4.8, 4.9] for (1,-1)!
    std::vector<std::pair<i128, i128>> segs_mu1 = {
        {0, sc(1, 100)}, {sc(1, 100), sc(1, 10)}, {sc(1, 10), sc(1, 2)},
        {sc(1, 2), sc(9999, 10000)}, {sc(10001, 10000), sc(2, 1)},
        {sc(2, 1), sc(10, 1)}, {sc(10, 1), sc(100, 1)}
    };
    std::vector<std::pair<i128, i128>> segs_p1m1 = {
        {0, sc(1, 100)}, {sc(1, 100), sc(1, 10)}, {sc(1, 10), sc(1, 2)},
        {sc(1, 2), sc(48, 10)}, {sc(49, 10), sc(10, 1)}, {sc(10, 1), sc(100, 1)}
    };
    for (int e13 : {1, -1}) for (int e23 : {1, -1}) {
        g_boxes = 0; g_max_depth = 0;
        const auto& segs = (e13 == 1 && e23 == -1) ? segs_p1m1 : segs_mu1;
        for (auto [lo, hi] : segs) {
            if (!check_interval(lo, hi, e13, e23, 0)) return 1;
        }
        std::printf("  C++ i128 certified (%+d,%+d) on (0,100]: %lld boxes, max_depth=%d\n", e13, e23, g_boxes, g_max_depth);
        std::fflush(stdout);
    }
    return 0;
}

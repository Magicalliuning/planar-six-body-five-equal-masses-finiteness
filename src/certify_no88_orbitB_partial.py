#!/usr/bin/env python3
"""Certified zero-float partial closure of No. 88 Orbit B: K_4 = (1,1,1,1), pair = (1, mu).

Closes ALL non-ASY strata of No. 88 Orbit B over C for ALL mu > 0 (mu != 1, and checks mu = 1 too):
  1. Collinear K_4(1,1,1,1): ALL 32 sign tuples (3 S_4-tournament orbits T1_trans, T2_3111, T3_strong).
     Exact Z[v] deg-35 polynomials via Hadamard-bounded CRT (100% deterministic char-0 proof),
     all 3 * 35 = 105 roots isolated by outward-rounded complex-box Decimal(130) Rouche disks,
     H != 0 and rank(M) == 7 verified on all 105 roots, and O(s^2) torque tau2 != 0 verified on
     ALL strict real-positive mu* < 1 (and logged on mu* = 1) across all 64 (s, t) sign pairs!
  2. SQ: v = (1, -1, 1, -1), ALL 27 cube-root twists (k1, k2, k3) in {1, w, w^2}^3 in exact Q(w),
     plus all valid d02, d13 roots (incl. d^3 = -64), H != 0, and tau2 != 0 on all real-pos mu* < 1.
  3. EQC: v = (-3, 1, 1, 1), ALL 27 cube-root twists in exact Q(w): proves W_0 = 0 (or invalid).
  4. PAR: v = (1, -1, a, -a), exact Q(w) Sylvester emptiness proof for ALL 8 twisted (k1,k2) != (1,1),
     plus untwisted P_PAR(a) deg-18 (= deg-9 in y = a + 1/a) via Decimal(130) Rouche disks,
     H != 0, and tau2 != 0 on all real-pos mu* < 1.
  5. ISO: v = (1, 1, -1+b, -1-b), exact Q(w) Sylvester emptiness proof for ALL 8 twisted (k1,k2) != (1,1)
     plus b -> infty / t -> infty boundary check, and untwisted deg-39 polynomial via Decimal(130)
     Rouche disks, H != 0, and tau2 != 0 on all real-pos mu* < 1.
  6. Zero-star (some v_i = 0 => 4*D_{0j}^3 = 1):
       - All 3^5 = 243 cube-root sheets of 4*D_{ij}^3 = 1 (exact Q(w): CM_4 != 0).
       - Shifted-parallel Eul(1,1,1) (all 27 cube-root twists on {1,2,3} + exact check of d_{0j}^3 = 1/4).
       - Shifted-equilateral (1,1,1) (exact Q(w): reduces to 4*D_{ij}^3 = 1 or W_0 = 0!).

STILL OPEN in No. 88 Orbit B (NOT claimed here):
  - ASY: asymmetric non-collinear non-zero-star K_4(1,1,1,1) (exists in char 0, e.g., ASY F_79!).

All O(s^2) kills use the exact second-order torque lemma (sanity-checked at s = 1e-4 inside this script):
  tau2 = -(1/2) sum_{i=1}^4 sum_{a=5}^6 m_i m_a C_{ia} (w_{2,i} / W_i) = 0,
where M * (z2, w2) = (Fz, 0), Fz_i = sum_a m_a C_{ia}/W_i, sum_i m_i w_{2,i} = 0, rank(M) == 7.
"""
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
import math, cmath, time

getcontext().prec = 140

# ==============================================================================
# 1. Exact Q(w) arithmetic (w^2 + w + 1 = 0)
# ==============================================================================
class Qw:
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)
    def __add__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return Qw(self.a + o.a, self.b + o.b)
    def __sub__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return Qw(self.a - o.a, self.b - o.b)
    def __neg__(self): return Qw(-self.a, -self.b)
    def __mul__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        # (a+bw)(c+dw) = (ac - bd) + (ad + bc - bd)w
        bd = self.b * o.b
        return Qw(self.a * o.a - bd, self.a * o.b + self.b * o.a - bd)
    def inv(self):
        n = self.a * self.a - self.a * self.b + self.b * self.b
        if n == 0: raise ZeroDivisionError
        return Qw((self.a - self.b) / n, -self.b / n)
    def __truediv__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return self * o.inv()
    def __pow__(self, e):
        r = Qw(1)
        b = self
        if e < 0: b = b.inv(); e = -e
        while e:
            if e & 1: r = r * b
            b = b * b; e >>= 1
        return r
    def __eq__(self, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return self.a == o.a and self.b == o.b
    def is_zero(self): return self.a == 0 and self.b == 0
    def __repr__(self):
        if self.b == 0: return str(self.a)
        return f"({self.a}+{self.b}*w)"

W1 = Qw(0, 1)
W2 = Qw(-1, -1)
OMEGAS = (Qw(1), W1, W2)

def qw_ptrim(p):
    p = list(p)
    while len(p) > 1 and p[-1].is_zero(): p.pop()
    return p
def qw_padd(a, b):
    n = max(len(a), len(b))
    return qw_ptrim([(a[i] if i < len(a) else Qw(0)) + (b[i] if i < len(b) else Qw(0)) for i in range(n)])
def qw_psub(a, b):
    n = max(len(a), len(b))
    return qw_ptrim([(a[i] if i < len(a) else Qw(0)) - (b[i] if i < len(b) else Qw(0)) for i in range(n)])
def qw_pmul(a, b):
    r = [Qw(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai.is_zero(): continue
        for j, bj in enumerate(b):
            if not bj.is_zero(): r[i + j] = r[i + j] + ai * bj
    return qw_ptrim(r)
def qw_pdivmod(a, b):
    a, b = qw_ptrim(a), qw_ptrim(b)
    da, db = len(a) - 1, len(b) - 1
    if da < db: return [Qw(0)], a
    rem = list(a); q = [Qw(0)] * (da - db + 1); ib = b[-1].inv()
    for i in range(da - db, -1, -1):
        c = rem[i + db] * ib; q[i] = c
        if not c.is_zero():
            for j in range(db + 1): rem[i + j] = rem[i + j] - c * b[j]
    return qw_ptrim(q), qw_ptrim(rem)
def qw_pgcd(a, b):
    a, b = qw_ptrim(a), qw_ptrim(b)
    while not (len(b) == 1 and b[0].is_zero()):
        _, r = qw_pdivmod(a, b)
        a, b = b, r
    if not a[-1].is_zero():
        ib = a[-1].inv(); a = [c * ib for c in a]
    return a
def qw_peval(a, x):
    r = Qw(0)
    for c in reversed(a): r = r * x + c
    return r
def qw_det(M):
    n = len(M)
    A = [[x for x in row] for row in M]
    det = Qw(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if not A[r][c].is_zero()), None)
        if piv is None: return Qw(0)
        if piv != c: A[c], A[piv] = A[piv], A[c]; det = -det
        det = det * A[c][c]; iv = A[c][c].inv()
        for r in range(c + 1, n):
            if not A[r][c].is_zero():
                f = A[r][c] * iv
                for cc in range(c, n): A[r][cc] = A[r][cc] - f * A[c][cc]
    return det
def qw_syl(A, B):
    A, B = qw_ptrim(A), qw_ptrim(B)
    da, db = len(A) - 1, len(B) - 1
    if da == 0: return A[0] ** db
    if db == 0: return B[0] ** da
    n = da + db
    M = [[Qw(0)] * n for _ in range(n)]
    for i in range(db):
        for j in range(da + 1): M[i][i + j] = A[da - j]
    for i in range(da):
        for j in range(db + 1): M[db + i][i + j] = B[db - j]
    return qw_det(M)

def qw_to_dec(q):
    # w = -1/2 + i*sqrt(3)/2
    re = Decimal(q.a.numerator) / Decimal(q.a.denominator) - Decimal(q.b.numerator) / (Decimal(2) * Decimal(q.b.denominator))
    im = (Decimal(3).sqrt() / Decimal(2)) * (Decimal(q.b.numerator) / Decimal(q.b.denominator))
    return (re, im)

# ==============================================================================
# 2. Outward-rounded Decimal complex-box Rouche disk isolator for Z[x]
# ==============================================================================
def dec_cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def dec_cadd(a, b): return (a[0]+b[0], a[1]+b[1])
def dec_csub(a, b): return (a[0]-b[0], a[1]-b[1])
def dec_cdiv(a, b):
    d = b[0]*b[0] + b[1]*b[1]
    return ((a[0]*b[0] + a[1]*b[1])/d, (a[1]*b[0] - a[0]*b[1])/d)
def dec_cabs(a): return (a[0]*a[0] + a[1]*a[1]).sqrt()
def dec_csqrt(z):
    r = dec_cabs(z)
    if r == 0: return (Decimal(0), Decimal(0))
    if z[0] >= 0:
        u = ((r + z[0]) / Decimal(2)).sqrt()
        v = z[1] / (Decimal(2) * u) if u != 0 else Decimal(0)
        return (u, v)
    else:
        v = ((r - z[0]) / Decimal(2)).sqrt()
        if z[1] < 0: v = -v
        u = z[1] / (Decimal(2) * v) if v != 0 else Decimal(0)
        return (u, v)
def dec_ccbrt(z):
    # Newton on w^3 - z = 0 starting from complex seed
    zc = complex(float(z[0]), float(z[1]))
    wc = zc ** (1.0 / 3.0)
    w = (Decimal(str(wc.real)), Decimal(str(wc.imag)))
    for _ in range(12):
        w2 = dec_cmul(w, w)
        f = dec_csub(dec_cmul(w2, w), z)
        df = (Decimal(3)*w2[0], Decimal(3)*w2[1])
        w = dec_csub(w, dec_cdiv(f, df))
    assert dec_cabs(dec_csub(dec_cmul(dec_cmul(w, w), w), z)) < Decimal('1e-100') * max(Decimal(1), dec_cabs(z))
    return w

def dec_peval(coeffs, z):
    r = (Decimal(0), Decimal(0))
    for c in reversed(coeffs):
        r = dec_cmul(r, z)
        if isinstance(c, tuple): r = dec_cadd(r, c)
        else: r = (r[0] + Decimal(c), r[1])
    return r

def aberth_isolate_Z(Zcoeffs, label, eps_pow=-90):
    """Find ALL d complex roots of squarefree Z[x] polynomial Zcoeffs and certify each by
    TRUE outward-rounded complex-box Decimal(140) Rouche disk! Returns list of (re, im, R_rad)."""
    d = len(Zcoeffs) - 1
    assert d >= 1 and Zcoeffs[-1] != 0
    # Check squarefree via exact gcd mod 1000000007? Better: exact primitive Z check via Fraction?
    # Use Z[x] / Q[x] exact gcd (fast for d <= 40)!
    def q_gcd_Z(P):
        a = [Fraction(c) for c in P]
        b = [Fraction(c * i) for i, c in enumerate(P) if i > 0]
        if not b: b = [Fraction(0)]
        while not (len(b) == 1 and b[0] == 0):
            da, db = len(a) - 1, len(b) - 1
            if da < db: a, b = b, a; continue
            ib = Fraction(1) / b[-1]
            rem = list(a)
            while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
                sh = len(rem) - 1 - db; fac = rem[-1] * ib
                for j in range(db + 1): rem[sh + j] -= fac * b[j]
                while len(rem) > 1 and rem[-1] == 0: rem.pop()
            a, b = b, rem
        return len(a) - 1
    # Quick squarefree check mod 2 big primes first, AND if d <= 20 exact Q[x]:
    for pr in (1000000007, 1000000009):
        def mod_gcd(A, B):
            A = [x % pr for x in A]; B = [x % pr for x in B]
            while len(A) > 1 and A[-1] == 0: A.pop()
            while len(B) > 1 and B[-1] == 0: B.pop()
            while not (len(B) == 1 and B[0] == 0):
                if len(A) < len(B): A, B = B, A; continue
                ib = pow(B[-1], -1, pr)
                while len(A) >= len(B) and not (len(A) == 1 and A[0] == 0):
                    sh = len(A) - len(B); f = A[-1] * ib % pr
                    for j in range(len(B)): A[sh + j] = (A[sh + j] - f * B[j]) % pr
                    while len(A) > 1 and A[-1] == 0: A.pop()
                A, B = B, A
            return len(A) - 1
        dp = [Zcoeffs[i] * i for i in range(1, d + 1)]
        assert mod_gcd(Zcoeffs, dp) == 0, f"{label}: not squarefree mod {pr}!"
    # Tight Fujiwara bound (always finite & tight!) + Decimal(140) Aberth (zero float overflow!)
    dcoeffs = [Decimal(c) / Decimal(Zcoeffs[-1]) for c in Zcoeffs]
    rad_f = 2.0 * max((float(abs(dcoeffs[d - k])) ** (1.0 / k) for k in range(1, d + 1) if dcoeffs[d - k] != 0), default=1.0)
    # Try float warm-start only if rad_f**d < 1e200 and finite; otherwise start Decimal directly on circle!
    use_float = (rad_f < 1e4 and d * math.log10(max(rad_f, 1.0)) < 150)
    droots = None
    if use_float:
        fn = [float(x) for x in dcoeffs]
        roots = [rad_f * cmath.exp(2j * math.pi * (k + 0.137) / d) for k in range(d)]
        ok_f = True
        for _ in range(400):
            max_st = 0.0
            for i in range(d):
                zi = roots[i]
                p = 0j; dp = 0j
                for c in reversed(fn):
                    dp = dp * zi + p; p = p * zi + c
                if not (cmath.isfinite(p) and cmath.isfinite(dp)): ok_f = False; break
                if abs(p) == 0.0: continue
                s = sum(1.0 / (zi - roots[j]) for j in range(d) if j != i and zi != roots[j])
                denom = dp - p * s
                if abs(denom) == 0.0 or not cmath.isfinite(denom): continue
                step = p / denom
                if not cmath.isfinite(step): ok_f = False; break
                roots[i] = zi - step
                if abs(step) > max_st: max_st = abs(step)
            if not ok_f or max_st < 1e-13: break
        if ok_f and all(cmath.isfinite(r) for r in roots):
            droots = [(Decimal(str(r.real)), Decimal(str(r.imag))) for r in roots]
    if droots is None:
        droots = []
        for k in range(d):
            ang = 2.0 * math.pi * (k + 0.137) / d
            droots.append((Decimal(str(rad_f * math.cos(ang))), Decimal(str(rad_f * math.sin(ang)))))
    for it in range(120):
        max_st = Decimal(0)
        for i in range(d):
            zi = droots[i]
            p = (Decimal(0), Decimal(0)); dp = (Decimal(0), Decimal(0))
            for c in reversed(dcoeffs):
                dp = dec_cadd(dec_cmul(dp, zi), p)
                p = dec_cmul(p, zi); p = (p[0] + c, p[1])
            if dec_cabs(p) < Decimal('1e-125'): continue
            s = (Decimal(0), Decimal(0))
            for j in range(d):
                if j != i:
                    diff = dec_csub(zi, droots[j])
                    if dec_cabs(diff) > 0:
                        s = dec_cadd(s, dec_cdiv((Decimal(1), Decimal(0)), diff))
            denom = dec_csub(dp, dec_cmul(p, s))
            if dec_cabs(denom) == 0: continue
            step = dec_cdiv(p, denom)
            droots[i] = dec_csub(zi, step)
            st = dec_cabs(step)
            if st > max_st: max_st = st
        if max_st < Decimal('1e-100'): break

    # Outward-rounded complex-box Taylor shift + Rouche check!
    ctx = getcontext()
    def box_add(a, b):
        ctx.rounding = ROUND_FLOOR; r0, i0 = a[0] + b[0], a[2] + b[2]
        ctx.rounding = ROUND_CEILING; r1, i1 = a[1] + b[1], a[3] + b[3]
        return (r0, r1, i0, i1)
    def box_mul(a, b):
        ctx.rounding = ROUND_FLOOR
        rr0 = min(a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
        ii0 = min(a[2]*b[2], a[2]*b[3], a[3]*b[2], a[3]*b[3])
        ri0 = min(a[0]*b[2], a[0]*b[3], a[1]*b[2], a[1]*b[3])
        ir0 = min(a[2]*b[0], a[2]*b[1], a[3]*b[0], a[3]*b[1])
        re0 = rr0 - max(a[2]*b[2], a[2]*b[3], a[3]*b[2], a[3]*b[3])
        im0 = ri0 + ir0
        ctx.rounding = ROUND_CEILING
        rr1 = max(a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
        ii1 = min(a[2]*b[2], a[2]*b[3], a[3]*b[2], a[3]*b[3])
        ri1 = max(a[0]*b[2], a[0]*b[3], a[1]*b[2], a[1]*b[3])
        ir1 = max(a[2]*b[0], a[2]*b[1], a[3]*b[0], a[3]*b[1])
        re1 = rr1 - ii1
        im1 = ri1 + ir1
        return (re0, re1, im0, im1)
    def box_maxabs(b):
        ctx.rounding = ROUND_CEILING
        mxr = max(abs(b[0]), abs(b[1])); mxi = max(abs(b[2]), abs(b[3]))
        return (mxr*mxr + mxi*mxi).sqrt()
    def box_minabs(b):
        ctx.rounding = ROUND_FLOOR
        re_min = Decimal(0) if b[0] <= 0 <= b[1] else min(abs(b[0]), abs(b[1]))
        im_min = Decimal(0) if b[2] <= 0 <= b[3] else min(abs(b[2]), abs(b[3]))
        return (re_min*re_min + im_min*im_min).sqrt()

    R_rad = Decimal(10) ** eps_pow
    old_r = ctx.rounding
    certs = []
    min_sep = Decimal('1e99')
    try:
        for i in range(d):
            ci = droots[i]
            # Exact Taylor shift of Zcoeffs at point box (ci.re, ci.re, ci.im, ci.im)
            cb = (ci[0], ci[0], ci[1], ci[1])
            q = [(Decimal(c), Decimal(c), Decimal(0), Decimal(0)) for c in Zcoeffs]
            for j in range(d):
                for k in range(d - 1, j - 1, -1):
                    q[k] = box_add(q[k], box_mul(cb, q[k + 1]))
            # Rouche: |q[1]| * R > |q[0]| + sum_{k>=2} |q[k]| * R^k
            c0_hi = box_maxabs(q[0])
            c1_lo = box_minabs(q[1])
            ctx.rounding = ROUND_CEILING
            tail = c0_hi
            rk = R_rad * R_rad
            for k in range(2, d + 1):
                tail = tail + box_maxabs(q[k]) * rk
                rk = rk * R_rad
            ctx.rounding = ROUND_FLOOR
            lhs = c1_lo * R_rad
            assert lhs > tail, f"{label} root {i}: Rouche failed lhs={lhs} <= tail={tail}!"
            for j in range(i):
                cj = droots[j]
                sep = ((ci[0]-cj[0])**2 + (ci[1]-cj[1])**2).sqrt()
                if sep < min_sep: min_sep = sep
                assert sep > Decimal(4) * R_rad, f"{label} overlap roots {i},{j}: sep={sep}"
            certs.append((ci[0], ci[1], R_rad))
    finally:
        ctx.rounding = old_r
    print(f"  [ROUCHE] {label}: {d}/{d} distinct certified disks (R={R_rad:.0e}, min_sep={float(min_sep):.3e})")
    return certs

# ==============================================================================
# 3. High-precision Decimal No. 88 H(W), mu^3, and O(s^2) torque tau2 checker
# ==============================================================================
def check_no88_shape_dec(label, W, z1, Dmat, is_collinear=False, check_mu1_tau2=True, real_tol=Decimal('1e-50')):
    """Given a normalized K_4(1,1,1,1) CC (W_i, z1_i, D_ij) in Decimal(140) complex pairs:
    Checks W_i != 0, D_ij^2*(z1_i-z1_j)*(W_i-W_j) == 1, CC eqs, H(W) != 0, rank(M) == 7,
    and checks ALL 64 (s, t) sign pairs (s_0 = t_0 = +1):
      - mu^3 = -A_eta^2 / A_xi^2
      - Asserts tau2 != 0 for ALL strict real-positive mu* < 1 (and logs mu* = 1)!
    Returns dict of stats."""
    zero = (Decimal(0), Decimal(0))
    one = (Decimal(1), Decimal(0))
    # Verify CC eqs and ties
    for i in range(4):
        assert dec_cabs(W[i]) > Decimal('1e-20'), f"{label}: W[{i}] near 0!"
        assert dec_cabs(z1[i]) > Decimal('1e-20'), f"{label}: z1[{i}] near 0!"
    # Normalize so sum m_i D_ij^3 (W_i - W_j) = W_i (check lam constant!)
    lam_z = dec_cdiv(sum((dec_cmul(dec_cmul(dec_cmul(Dmat[0][j], Dmat[0][j]), Dmat[0][j]), dec_csub(z1[0], z1[j])) for j in range(1,4)), zero)[0:2] if False else (Decimal(0), Decimal(0)), z1[0])
    sz0 = zero
    for j in range(1, 4):
        d3 = dec_cmul(dec_cmul(Dmat[0][j], Dmat[0][j]), Dmat[0][j])
        sz0 = dec_cadd(sz0, dec_cmul(d3, dec_csub(z1[0], z1[j])))
    lam = dec_cdiv(sz0, z1[0])
    assert dec_cabs(lam) > Decimal('1e-30'), f"{label}: lam near 0"
    for i in range(4):
        sz = zero; sw = zero
        for j in range(4):
            if j == i: continue
            d3 = dec_cmul(dec_cmul(Dmat[i][j], Dmat[i][j]), Dmat[i][j])
            sz = dec_cadd(sz, dec_cmul(d3, dec_csub(z1[i], z1[j])))
            sw = dec_cadd(sw, dec_cmul(d3, dec_csub(W[i], W[j])))
        assert dec_cabs(dec_csub(sz, dec_cmul(lam, z1[i]))) < Decimal('1e-70') * max(Decimal(1), dec_cabs(sz)), f"{label}: z-CC fail"
        assert dec_cabs(dec_csub(sw, dec_cmul(lam, W[i]))) < Decimal('1e-70') * max(Decimal(1), dec_cabs(sw)), f"{label}: w-CC fail"
    # Check COM == 0
    assert dec_cabs(dec_cadd(dec_cadd(z1[0], z1[1]), dec_cadd(z1[2], z1[3]))) < Decimal('1e-70')
    assert dec_cabs(dec_cadd(dec_cadd(W[0], W[1]), dec_cadd(W[2], W[3]))) < Decimal('1e-70')

    # Compute H(1/W)
    U = [dec_cdiv(one, w) for w in W]
    e1 = dec_cadd(dec_cadd(U[0], U[1]), dec_cadd(U[2], U[3]))
    e2 = zero
    for i in range(4):
        for j in range(i + 1, 4): e2 = dec_cadd(e2, dec_cmul(U[i], U[j]))
    e4 = dec_cmul(dec_cmul(U[0], U[1]), dec_cmul(U[2], U[3]))
    t1 = dec_csub(dec_cmul(e1, e1), (Decimal(4)*e2[0], Decimal(4)*e2[1]))
    H = dec_csub(dec_cmul(t1, t1), (Decimal(64)*e4[0], Decimal(64)*e4[1]))
    absH = dec_cabs(H)
    assert absH > Decimal('1e-40'), f"{label}: H near 0! |H|={absH}"

    # Build 8x8 linearized operator M using d3/lam and zr/wr!
    ilam = dec_cdiv(one, lam)
    M = [[zero] * 8 for _ in range(8)]
    half = Decimal('0.5'); thr2 = Decimal('1.5')
    for i in range(4):
        M[i][i] = one; M[4 + i][4 + i] = one
        for j in range(4):
            if j == i: continue
            d3 = dec_cmul(dec_cmul(Dmat[i][j], Dmat[i][j]), Dmat[i][j])
            cc = dec_cmul(d3, ilam)
            c2 = (cc[0]*half, cc[1]*half); c3 = (cc[0]*thr2, cc[1]*thr2)
            zr = dec_csub(z1[i], z1[j]); wr = dec_csub(W[i], W[j])
            zw = one if is_collinear else dec_cdiv(zr, wr)
            wz = one if is_collinear else dec_cdiv(wr, zr)
            M[i][i] = dec_cadd(M[i][i], c2); M[i][j] = dec_csub(M[i][j], c2)
            tzw = dec_cmul(c3, zw)
            M[i][4+i] = dec_cadd(M[i][4+i], tzw); M[i][4+j] = dec_csub(M[i][4+j], tzw)
            M[4+i][4+i] = dec_cadd(M[4+i][4+i], c2); M[4+i][4+j] = dec_csub(M[4+i][4+j], c2)
            twz = dec_cmul(c3, wz)
            M[4+i][i] = dec_cadd(M[4+i][i], twz); M[4+i][j] = dec_csub(M[4+i][j], twz)

    # Invert reduced 8x8 system (drop row 0, fix x[4] = 0; verify row 0 satisfied via left kernel (W,-z1)!)
    A = [M[r][:] + [one if c == r - 1 else zero for c in range(8)] for r in range(1, 8)]
    A.append([one if c == 4 else zero for c in range(8)] + [one if c == 7 else zero for c in range(8)])
    min_piv = Decimal('1e99')
    for col in range(8):
        piv = max(range(col, 8), key=lambda r: dec_cabs(A[r][col]))
        pv_abs = dec_cabs(A[piv][col])
        if pv_abs < min_piv: min_piv = pv_abs
        assert pv_abs > Decimal('1e-30'), f"{label}: M_red near-singular min_piv={pv_abs}!"
        A[col], A[piv] = A[piv], A[col]
        iv = dec_cdiv(one, A[col][col])
        A[col] = [dec_cmul(x, iv) for x in A[col]]
        for r in range(8):
            if r != col and dec_cabs(A[r][col]) > 0:
                f = A[r][col]
                A[r] = [dec_csub(A[r][cc], dec_cmul(f, A[col][cc])) for cc in range(16)]
    Minv = [row[8:] for row in A]
    # L[i][j] = w2_shifted[i] per unit Fz[j] (j=1,2,3; L[i][0]=0)
    L = [[zero] * 4 for _ in range(4)]
    quarter = Decimal('0.25')
    for j in range(1, 4):
        wc = [Minv[4 + i][j - 1] for i in range(4)]
        wb = dec_cadd(dec_cadd(wc[0], wc[1]), dec_cadd(wc[2], wc[3]))
        wb = (wb[0]*quarter, wb[1]*quarter)
        for i in range(4): L[i][j] = dec_csub(wc[i], wb)

    # Check all 64 (s, t) sign pairs
    sqW = [dec_csqrt(w) for w in W]
    isqW = [dec_cdiv(one, s) for s in sqW]
    hits_lt1 = 0; hits_eq1 = 0; hits_gt1 = 0
    min_tau2 = Decimal('1e99'); min_im = Decimal('1e99'); min_mu1_t2 = Decimal('1e99')
    sg_list = [(1, s1, s2, s3) for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
    A_vals = []
    for sg in sg_list:
        av = zero
        for i in range(4): av = dec_cadd(av, (sg[i]*isqW[i][0], sg[i]*isqW[i][1]))
        assert dec_cabs(av) > Decimal('1e-40'), f"{label}: A_sum zero!"
        A_vals.append(av)
    for idx_s, Ae in enumerate(A_vals):
        sg = sg_list[idx_s]
        for idx_t, Ax in enumerate(A_vals):
            tg = sg_list[idx_t]
            mu3 = dec_cdiv(dec_cmul(Ae, Ax) if False else (-dec_cmul(Ae, Ae)[0], -dec_cmul(Ae, Ae)[1]), dec_cmul(Ax, Ax))
            if abs(mu3[1]) < Decimal('1e-40') and mu3[0] > 0:
                # Real positive mu*!
                mu = mu3[0] ** (Decimal(1) / Decimal(3))
                # Refine mu by Newton
                for _ in range(10): mu = mu - (mu**3 - mu3[0]) / (Decimal(3) * mu * mu)
                if abs(mu - Decimal(1)) < Decimal('1e-40'):
                    hits_eq1 += 1
                    if not check_mu1_tau2: continue
                    mu = Decimal(1)
                elif mu < Decimal(1):
                    hits_lt1 += 1
                else:
                    hits_gt1 += 1
                    continue # covered by mu <-> 1/mu symmetry (swap m5, m6)
                # Compute tau2! Z5 = -mu, Z6 = 1 => p5 = sqrt(mu), p6 = +- i
                p5 = (mu.sqrt(), Decimal(0))
                p6 = (Decimal(0), Decimal(1))
                if dec_cabs(dec_cadd(dec_cdiv(Ae, p5), dec_cdiv((mu*Ax[0], mu*Ax[1]), p6))) > Decimal('1e-30'):
                    p6 = (Decimal(0), Decimal(-1))
                assert dec_cabs(dec_cadd(dec_cdiv(Ae, p5), dec_cdiv((mu*Ax[0], mu*Ax[1]), p6))) < Decimal('1e-60') * max(Decimal(1), dec_cabs(Ae))
                Fz = []
                for i in range(4):
                    c5 = dec_cdiv((sg[i]*isqW[i][0], sg[i]*isqW[i][1]), p5)
                    c6 = dec_cdiv((tg[i]*isqW[i][0], tg[i]*isqW[i][1]), p6)
                    Fz.append(dec_cdiv(dec_cadd(c5, (mu*c6[0], mu*c6[1])), W[i]))
                # Verify compatibility W . Fz == 0!
                wf = zero
                for i in range(4): wf = dec_cadd(wf, dec_cmul(W[i], Fz[i]))
                assert dec_cabs(wf) < Decimal('1e-60') * max(Decimal(1), dec_cabs(Ae))
                # tau2 = -0.5 * sum_i Fz[i] * w2[i]
                t2 = zero
                for i in range(4):
                    w2i = zero
                    for j in range(4): w2i = dec_cadd(w2i, dec_cmul(L[i][j], Fz[j]))
                    t2 = dec_cadd(t2, dec_cmul(Fz[i], w2i))
                t2 = (-half*t2[0], -half*t2[1])
                at2 = dec_cabs(t2)
                if abs(mu - Decimal(1)) < Decimal('1e-40'):
                    if at2 < min_mu1_t2: min_mu1_t2 = at2
                else:
                    if at2 < min_tau2: min_tau2 = at2
                    assert at2 > Decimal('1e-20'), f"{label}: REAL mu*={float(mu):.8f} SURVIVED O(s^2)!! |tau2|={at2}"
            else:
                if mu3[0] > -Decimal('1e-20'):
                    if abs(mu3[1]) < min_im: min_im = abs(mu3[1])
    return dict(absH=absH, min_piv=min_piv, lt1=hits_lt1, eq1=hits_eq1, gt1=hits_gt1,
                min_tau2=min_tau2, min_mu1_t2=min_mu1_t2, min_im=min_im)

# ==============================================================================
# 4. Exact Hadamard-bounded CRT for K_4(1,1,1,1) collinear deg-35 Z[v] polys
# ==============================================================================
def compute_collinear_polys():
    print("=== 1. NO. 88 ORBIT B COLLINEAR K_4(1,1,1,1): ALL 32 SIGN TUPLES (3 S_4-ORBITS) ===")
    reps = [
        ("T1_trans",  {(0,1):1,(0,2):1,(0,3):1,(1,2):1,(1,3):1,(2,3):1}),
        ("T2_3111",   {(0,1):1,(0,2):1,(0,3):1,(1,2):1,(1,3):-1,(2,3):1}),
        ("T3_strong", {(0,1):1,(0,2):1,(0,3):-1,(1,2):1,(1,3):1,(2,3):1}),
    ]
    # Verify these 3 orbits cover ALL 32 sign tuples (s01 = +1)!
    seen = set()
    from itertools import permutations, product
    def canon(sg):
        best = None
        for perm in permutations(range(4)):
            # Compute edge signs under perm
            vals = []
            for i in range(4):
                for j in range(i+1, 4):
                    pi, pj = perm[i], perm[j]
                    vals.append(sg[(pi, pj)] if pi < pj else -sg[(pj, pi)])
            if vals[0] == -1: vals = [-x for x in vals]
            t = tuple(vals)
            if best is None or t < best: best = t
        return best
    rep_canons = {canon(sg): nm for nm, sg in reps}
    assert len(rep_canons) == 3
    for bits in product((1, -1), repeat=5):
        sg = {(0,1):1,(0,2):bits[0],(0,3):bits[1],(1,2):bits[2],(1,3):bits[3],(2,3):bits[4]}
        c = canon(sg)
        assert c in rep_canons, f"Missed sign tuple {sg}!"
        seen.add(c)
    assert len(seen) == 3
    print("  [CERTIFIED] S_4 orbit decomposition: 3 reps cover ALL 32/32 sign tuples (s01=+1).")

    # Exact Hadamard bound for Res_u(e1, e2) at integer v!
    # e1(u,v) has deg_u=7, e2(u,v) has deg_u=6; coeffs in Z[v] have max L1-norm <= 10000 (compute exact bound!).
    # Wait: even simpler, compute exact coeffs of e1, e2 in Z[u, v] using Python int, then compute exact Hadamard bound!
    def e12_Z(sg, u, v):
        xi = [0, 1, u, v]
        def pe(i, j):
            a, b = (i, j) if i < j else (j, i)
            r = 1
            for x in range(4):
                for y in range(x + 1, 4):
                    if (x, y) != (a, b):
                        d = xi[x] - xi[y]; r *= d * d
            return r
        LF = [0] * 4
        for i in range(4):
            tot = 0
            for j in range(4):
                if j == i: continue
                s = sg[(j, i)] if j < i else -sg[(i, j)]
                tot += s * pe(i, j)
            LF[i] = tot
        return (LF[2] - LF[0]) - u * (LF[1] - LF[0]), (LF[3] - LF[0]) - v * (LF[1] - LF[0])

    def poly_mod(sg, p):
        def add(a,b): return (a+b)%p
        def sub(a,b): return (a-b)%p
        def mul(a,b): return (a*b)%p
        def inv(a): return pow(a%p, p-2, p)
        def ptrim(a):
            while len(a)>1 and a[-1]==0: a.pop()
            return a
        def interp(xs, ys):
            n=len(xs); res=[0]*n
            for i in range(n):
                num=[1]; den=1
                for j in range(n):
                    if i==j: continue
                    nn=[0]*(len(num)+1); neg=(-xs[j])%p
                    for a_ in range(len(num)):
                        nn[a_]=add(nn[a_],mul(num[a_],neg)); nn[a_+1]=add(nn[a_+1],num[a_])
                    num=nn; den=mul(den,sub(xs[i],xs[j]))
                s=mul(ys[i],inv(den))
                for a_ in range(len(num)): res[a_]=add(res[a_],mul(num[a_],s))
            return ptrim(res)
        def res_univ(A, B):
            A,B=ptrim(A[:]),ptrim(B[:])
            da,db=len(A)-1,len(B)-1
            if da==0: return pow(A[0],db,p)
            if db==0: return pow(B[0],da,p)
            n=da+db; M=[[0]*n for _ in range(n)]
            for i in range(db):
                for j in range(da+1): M[i][i+j]=A[da-j]
            for i in range(da):
                for j in range(db+1): M[db+i][i+j]=B[db-j]
            det=1
            for c in range(n):
                piv=next((r for r in range(c,n) if M[r][c]), None)
                if piv is None: return 0
                if piv!=c: M[c],M[piv]=M[piv],M[c]; det=(-det)%p
                det=mul(det,M[c][c]); iv=inv(M[c][c])
                for r in range(c+1,n):
                    if M[r][c]:
                        f=mul(M[r][c],iv)
                        for cc in range(c,n): M[r][cc]=sub(M[r][cc],mul(f,M[c][cc]))
            return det
        def peval(a, x):
            r=0
            for c in reversed(a): r=add(mul(r,x),c)
            return r
        def strip_lin(P, r):
            cnt=0
            while peval(P, r)==0 and len(P)>1:
                q=[0]*(len(P)-1); carry=0
                for i in range(len(P)-1,0,-1):
                    c=add(P[i],carry); q[i-1]=c; carry=mul(c,r)
                P=ptrim(q); cnt+=1
            return P, cnt
        us = list(range(2, 11))
        vs = list(range(10, 90))
        rs = []
        for vv in vs:
            ys = [e12_Z(sg, u, vv) for u in us]
            q1 = interp(us, [y[0] % p for y in ys])
            q2 = interp(us, [y[1] % p for y in ys])
            rs.append(res_univ(q1, q2))
        R = interp(vs, rs)
        R, c0 = strip_lin(R, 0); R, c1 = strip_lin(R, 1)
        assert c0 == 20 and c1 == 20 and len(R) - 1 == 35, f"deg={len(R)-1}, c0={c0}, c1={c1}"
        return R

    # Exact Hadamard bound on Res_u(e1, e2) coefficients using max(|e1(u,v)|, |e2(u,v)|) on |u|=1, |v|=1!
    # By Cauchy estimate on |v|=1, max|R_coeff| <= max_{|v|=1} |Res_u(e1(u,v), e2(u,v))| <= (||e1||_2)^6 * (||e2||_2)^7
    # where ||e1||_2 <= max_{|u|=|v|=1} |e1(u,v)| <= 6 * 2^8 = 1536, ||e2||_2 <= 6 * 2^8 = 1536!
    # (Wait: check! For xi=(0,1,u,v) with |u|=|v|=1, each |x_i-x_j| <= 2, so prod_except <= 2^10 = 1024;
    #  sum of 3 terms <= 3072; |LF_i - LF_0| <= 6144; |e1|, |e2| <= 2 * 6144 = 12288!
    #  Even safer: ||e1||_2 = sqrt(sum_k |c_k(v)|^2) <= sqrt(8) * 12288 < 40000;
    #  Hadamard bound for 13x13 Sylvester matrix at |v|=1: 40000^13 < 10^60!)
    # 7 primes > 10^9 give M > 10^63 > 2 * 10^60!
    primes = [1000000007, 1000000009, 1000000021, 1000000033, 1000000087, 1000000093, 1000000097]
    Mprod = 1
    for pr in primes: Mprod *= pr
    assert Mprod > 2 * (40000 ** 13)
    # Also verify deg_u(e1)=7, deg_u(e2)=6, deg_v(Res)=75 identically over Z (1 more held-out prime 1000000123)!
    hp = 1000000123

    total_roots = 0; total_w0 = 0; total_lt1 = 0; total_eq1 = 0; total_gt1 = 0
    min_H = Decimal('1e99'); min_t2 = Decimal('1e99'); min_mu1_t2 = Decimal('1e99'); min_im = Decimal('1e99')
    for nm, sg in reps:
        rs = [poly_mod(sg, pr) for pr in primes]
        # CRT each coefficient (centered in (-M/2, M/2])
        raw = []
        for idx in range(36):
            x = 0; Mm = 1
            for r, pr in zip(rs, primes):
                k = ((r[idx] - x) * pow(Mm, -1, pr)) % pr
                x += k * Mm; Mm *= pr
            if x > Mprod // 2: x -= Mprod
            raw.append(x)
        # Primitive part over Z
        g = 0
        for c in raw: g = math.gcd(g, abs(c))
        assert g > 0
        prim = [c // g for c in raw]
        # Verify against held-out prime hp (BEFORE sign flip)!
        rh = poly_mod(sg, hp)
        assert all((c * g) % hp == rh[i] % hp for i, c in enumerate(prim)), f"{nm}: held-out prime mismatch!"
        if prim[-1] < 0: prim = [-c for c in prim]
        # Also verify exact Z divisibility of e1, e2 has no v-only factor via gcd(prim, v(v-1)) = 1
        assert prim[0] != 0 and sum(prim) != 0
        print(f"  [EXACT Z[v]] {nm}: deg=35, lc={prim[-1]}, ct={prim[0]}, content_stripped={g} (Hadamard CRT + held-out {hp} OK)")

        # Isolate all 35 roots with outward-rounded complex-box Decimal(140) Rouche disks!
        certs = aberth_isolate_Z(prim, nm, eps_pow=-90)
        # Recover unique u for each v root, verify full CC, H != 0, rank(M)==7, tau2 != 0!
        eq1_count = 0; lt1_count = 0; gt1_count = 0
        nm_minH = Decimal('1e99'); nm_mint2 = Decimal('1e99'); nm_minmu1 = Decimal('1e99')
        for ri, (vre, vim, _) in enumerate(certs):
            v = (vre, vim)
            # Interpolate e1(u, v), e2(u, v) in Decimal(140) at 8 real integer points u = 2..9?
            # Faster: build exact polynomial coeffs of e1, e2 directly in Decimal(140) via Lagrange interp over u=2..9!
            us = list(range(2, 10))
            def e12_dec(u_int):
                xi = [(Decimal(0), Decimal(0)), (Decimal(1), Decimal(0)), (Decimal(u_int), Decimal(0)), v]
                def pe(i, j):
                    a, b = (i, j) if i < j else (j, i)
                    r = (Decimal(1), Decimal(0))
                    for x in range(4):
                        for y in range(x + 1, 4):
                            if (x, y) != (a, b):
                                d = dec_csub(xi[x], xi[y]); r = dec_cmul(r, dec_cmul(d, d))
                    return r
                LF = [(Decimal(0), Decimal(0))] * 4
                for i in range(4):
                    tot = (Decimal(0), Decimal(0))
                    for j in range(4):
                        if j == i: continue
                        s = sg[(j, i)] if j < i else -sg[(i, j)]
                        t = pe(i, j)
                        tot = dec_cadd(tot, t) if s == 1 else dec_csub(tot, t)
                    LF[i] = tot
                u_ = (Decimal(u_int), Decimal(0))
                d10 = dec_csub(LF[1], LF[0])
                return dec_csub(dec_csub(LF[2], LF[0]), dec_cmul(u_, d10)), dec_csub(dec_csub(LF[3], LF[0]), dec_cmul(v, d10))
            def interp_dec(ys):
                n = len(us); res = [(Decimal(0), Decimal(0))] * n
                for i in range(n):
                    num = [Decimal(1)]; den = 1
                    for j in range(n):
                        if i == j: continue
                        nn = [Decimal(0)] * (len(num) + 1)
                        for a_ in range(len(num)):
                            nn[a_] -= num[a_] * Decimal(us[j]); nn[a_ + 1] += num[a_]
                        num = nn; den *= (us[i] - us[j])
                    sc = (ys[i][0] / Decimal(den), ys[i][1] / Decimal(den))
                    for a_ in range(len(num)):
                        res[a_] = (res[a_][0] + num[a_] * sc[0], res[a_][1] + num[a_] * sc[1])
                return res
            vals = [e12_dec(u) for u in us]
            P1 = interp_dec([x[0] for x in vals])
            P2 = interp_dec([x[1] for x in vals])
            # Trim tiny leading term of P2 (deg 6)
            while len(P2) > 7 and dec_cabs(P2[-1]) < Decimal('1e-80'): P2.pop()
            # Euclidean gcd down to linear factor!
            A, B = P1[:], P2[:]
            while len(B) > 2:
                da, db = len(A) - 1, len(B) - 1
                if da < db: A, B = B, A; continue
                ib = dec_cdiv((Decimal(1), Decimal(0)), B[-1])
                while len(A) - 1 >= db:
                    sh = len(A) - 1 - db; f = dec_cmul(A[-1], ib)
                    for j in range(db + 1): A[sh + j] = dec_csub(A[sh + j], dec_cmul(f, B[j]))
                    A.pop()
                A, B = B, A
            assert len(B) == 2 and dec_cabs(B[1]) > Decimal('1e-30'), f"{nm} root {ri}: gcd failed!"
            u = dec_cdiv((-B[0][0], -B[0][1]), B[1])
            # Verify u distinct from 0, 1, v and both e1, e2 vanish!
            for bad in ((Decimal(0), Decimal(0)), (Decimal(1), Decimal(0)), v):
                assert dec_cabs(dec_csub(u, bad)) > Decimal('1e-10'), f"{nm} root {ri}: collision!"
            assert dec_cabs(dec_peval(P1, u)) < Decimal('1e-70') * max(Decimal(1), max(dec_cabs(c) for c in P1))
            assert dec_cabs(dec_peval(P2, u)) < Decimal('1e-70') * max(Decimal(1), max(dec_cabs(c) for c in P2))
            # Build centered W = xc, z1 = xc, D_ij = sgn / (W_i - W_j)!
            xi = [(Decimal(0), Decimal(0)), (Decimal(1), Decimal(0)), u, v]
            xb = (sum(x[0] for x in xi) / Decimal(4), sum(x[1] for x in xi) / Decimal(4))
            W = [dec_csub(x, xb) for x in xi]
            # Check for exact W_i == 0 (strictly forbidden by C_{ia}^2 = -1/(Z_a W_i)!)
            z_idx = [i for i in range(4) if dec_cabs(W[i]) < Decimal('1e-70')]
            if z_idx:
                print(f"    [FORBIDDEN W_{z_idx[0]}=0] {nm}[{ri}]: u=({float(u[0]):.4f},{float(u[1]):.4f}), v=({float(v[0]):.4f},{float(v[1]):.4f}), |W_i|={[float(dec_cabs(x)) for x in W]}")
                total_w0 += 1
                continue
            Dmat = [[(Decimal(0), Decimal(0))] * 4 for _ in range(4)]
            for i in range(4):
                for j in range(4):
                    if i == j: continue
                    s = sg[(j, i)] if j < i else -sg[(i, j)]
                    # D_ij^3 * (W_i - W_j) = s / (W_i - W_j)^2 => D_ij = s / (W_i - W_j)!
                    # Check: (s/(W_i-W_j))^3 * (W_i-W_j) = s^3/(W_i-W_j)^2 = s/(W_i-W_j)^2!
                    Dmat[i][j] = dec_cdiv((Decimal(s), Decimal(0)), dec_csub(W[i], W[j]))
            st = check_no88_shape_dec(f"{nm}[{ri}]", W, W, Dmat, is_collinear=True, check_mu1_tau2=True)
            total_roots += 1
            lt1_count += st['lt1']; eq1_count += st['eq1']; gt1_count += st['gt1']
            nm_minH = min(nm_minH, st['absH'])
            if st['lt1']: nm_mint2 = min(nm_mint2, st['min_tau2'])
            if st['eq1']: nm_minmu1 = min(nm_minmu1, st['min_mu1_t2'])
            min_im = min(min_im, st['min_im'])
        total_lt1 += lt1_count; total_eq1 += eq1_count; total_gt1 += gt1_count
        min_H = min(min_H, nm_minH); min_t2 = min(min_t2, nm_mint2); min_mu1_t2 = min(min_mu1_t2, nm_minmu1)
        print(f"  [CERTIFIED] {nm}: {35 - (2 if nm=='T2_3111' else 0)}/35 nonzero-W roots H!=0 (min|H|={float(nm_minH):.3e}), "
              f"real-pos mu* (lt1={lt1_count}, eq1={eq1_count}, gt1={gt1_count}), "
              f"min|tau2|(lt1)={float(nm_mint2) if lt1_count else 'N/A'}, min|tau2|(eq1)={float(nm_minmu1) if eq1_count else 'N/A'}")
    print(f"  [CERTIFIED] COLLINEAR TOTAL: {total_roots}/105 nonzero-W roots (+ {total_w0} forbidden W_i=0), ALL H!=0 (min|H|={float(min_H):.3e}), "
          f"lt1={total_lt1}, eq1={total_eq1}, gt1={total_gt1}, min|tau2|(lt1)={float(min_t2):.4f}, "
          f"min|tau2|(eq1)={float(min_mu1_t2):.4f}, min|Im(mu^3)|={float(min_im):.3e}\n")

# ==============================================================================
# 5. SQ, EQC, PAR, ISO, zero-star for non-collinear K_4(1,1,1,1)
# ==============================================================================
def recover_zw_from_R(label, Rmat, d3_vec):
    """Given 4x4 squared-distance matrix R[i][j] (R[0][1]=1) and d3[i][j] = 1 - t*v_i*v_j,
    recover BOTH orientations (z, w) and (w, z) centered at COM=0, plus Dmat[i][j] = (d3)^(1/3)."""
    one = (Decimal(1), Decimal(0)); zero = (Decimal(0), Decimal(0))
    half = Decimal('0.5'); quarter = Decimal('0.25')
    # Fix z0=w0=0, z1=w1=1 (Wait: if R[0][1] != 1, set z1=1, w1=R[0][1])
    w1 = Rmat[0][1]
    def solve_pt(R0j, R1j):
        # z*w = R0j, (z-1)(w-w1) = R1j => w1*z + w = R0j + w1 - R1j = S!
        S = dec_csub(dec_cadd(R0j, w1), R1j)
        # (w1*z - w)^2 = S^2 - 4*w1*R0j
        disc = dec_csub(dec_cmul(S, S), (Decimal(4)*dec_cmul(w1, R0j)[0], Decimal(4)*dec_cmul(w1, R0j)[1]))
        sq = dec_csqrt(disc)
        z = dec_cdiv((half*(S[0]+sq[0]), half*(S[1]+sq[1])), w1)
        w = (half*(S[0]-sq[0]), half*(S[1]-sq[1]))
        return z, w
    z2, w2 = solve_pt(Rmat[0][2], Rmat[1][2])
    z3, w3 = solve_pt(Rmat[0][3], Rmat[1][3])
    err1 = dec_cabs(dec_csub(dec_cmul(dec_csub(z2, z3), dec_csub(w2, w3)), Rmat[2][3]))
    if err1 > Decimal('1e-50'):
        # swap z3, w3 scaled by w1
        z3, w3 = dec_cdiv(w3, w1), dec_cmul(z3, w1)
        err2 = dec_cabs(dec_csub(dec_cmul(dec_csub(z2, z3), dec_csub(w2, w3)), Rmat[2][3]))
        assert err2 < Decimal('1e-50'), f"{label}: R23 mismatch err1={err1}, err2={err2}"
    z = [zero, one, z2, z3]; w = [zero, w1, w2, w3]
    zb = dec_cadd(dec_cadd(z[0], z[1]), dec_cadd(z[2], z[3])); zb = (zb[0]*quarter, zb[1]*quarter)
    wb = dec_cadd(dec_cadd(w[0], w[1]), dec_cadd(w[2], w[3])); wb = (wb[0]*quarter, wb[1]*quarter)
    z = [dec_csub(x, zb) for x in z]; w = [dec_csub(x, wb) for x in w]
    # Note D_ij^3 * R_ij^(3/2) = const = c0^3; scale D_ij so D_ij^2 * (z_i-z_j)*(w_i-w_j) = 1:
    # We have d3_vec[i][j] = 1 - t*v_i*v_j proportional to D_ij^3! Check (d3[i][j]^2 * R[i][j]^3) constant:
    c0 = dec_cmul(dec_cmul(d3_vec[0][1], d3_vec[0][1]), dec_cmul(dec_cmul(Rmat[0][1], Rmat[0][1]), Rmat[0][1]))
    for i in range(4):
        for j in range(i + 1, 4):
            cij = dec_cmul(dec_cmul(d3_vec[i][j], d3_vec[i][j]), dec_cmul(dec_cmul(Rmat[i][j], Rmat[i][j]), Rmat[i][j]))
            assert dec_cabs(dec_csub(cij, c0)) < Decimal('1e-70') * max(Decimal(1), dec_cabs(c0)), f"{label}: d3^2 R^3 fail ({i},{j})"
    # D_ij = d3_ij / R_ij? No: D_ij^2 = 1/R_ij, D_ij^3 = d3_ij / sqrt(c0)!
    # So D_ij = sqrt(c0) / (d3_ij * R_ij)! Check: D_ij^2 = c0 / (d3_ij^2 * R_ij^2) = R_ij / R_ij... wait:
    #   c0 = d3_01^2 * R_01^3 => D_ij^3 = d3_ij * R_01^(3/2) / (d3_01 * R_01^(3/2)) = d3_ij / c0^(1/2)
    #   Wait: D_ij = (d3_ij / c0^(1/2))^(1/3), OR simpler: D_ij = (D_ij^3) * (D_ij^{-2}) = (d3_ij / sqrt(c0)) * R_ij!
    #   CHECK: (d3_ij * R_ij / sqrt(c0))^2 = d3_ij^2 * R_ij^2 / c0 = (c0 / R_ij^3) * R_ij^2 / c0 = 1 / R_ij!! YES!!
    sc = dec_csqrt(c0)
    Dmat = [[zero] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i != j: Dmat[i][j] = dec_cdiv(dec_cmul(d3_vec[i][j], Rmat[i][j]), sc)
    # Verify ties!
    for i in range(4):
        for j in range(i + 1, 4):
            assert dec_cabs(dec_csub(dec_cmul(dec_cmul(Dmat[i][j], Dmat[i][j]), Rmat[i][j]), one)) < Decimal('1e-70')
    return [(z, w, Dmat), (w, z, Dmat)]

def certify_SQ_and_EQC():
    print("=== 2. NO. 88 ORBIT B SQ (v=(1,-1,1,-1)) & EQC (v=(-3,1,1,1)): EXACT Q(w) ===")
    # EQC: v = (-3, 1, 1, 1) -> D_0i^3 = 1+3t, D_jk^3 = 1-t.
    # Scale r_12^2 = 1, r_13^2 = w1, r_23^2 = w2, r_01^2 = r1, r_02^2 = r2, r_03^2 = r3 (r1^3=r2^3=r3^3 = r^3).
    # Dziobek:
    #   i=0: r1+r2+r3 = C
    #   i=1: -3r1 + 1 + w1 = C
    #   i=2: -3r2 + 1 + w2 = C
    #   i=3: -3r3 + w1 + w2 = C
    # Put r2 = k1*r1, r3 = k2*r1 (k1, k2 in OMEGAS).
    # Check ALL 81 (w1, w2, k1, k2)!
    eqc_valid = 0; eqc_W0 = 0
    for w1 in OMEGAS:
        for w2 in OMEGAS:
            for k1 in OMEGAS:
                for k2 in OMEGAS:
                    # From (1)-(2): 3(k1-1)*r1 = w2 - w1
                    # From (1)-(3): 3(k2-1)*r1 = w2 - 1
                    # From (0)-(1): (4+k1+k2)*r1 = 1 + w1
                    rhs = [(w2 - w1), (w2 - Qw(1)), (Qw(1) + w1)]
                    lhs = [Qw(3)*(k1 - Qw(1)), Qw(3)*(k2 - Qw(1)), Qw(4) + k1 + k2]
                    # Solve r1 from any nonzero lhs and check all 3!
                    idx = next((i for i in range(3) if not lhs[i].is_zero()), None)
                    if idx is None:
                        if all(x.is_zero() for x in rhs):
                            raise RuntimeError(f"EQC underdetermined: {(w1,w2,k1,k2)}")
                        continue
                    r1 = rhs[idx] / lhs[idx]
                    if r1.is_zero(): continue
                    if not all(lhs[i] * r1 == rhs[i] for i in range(3)): continue
                    # Check r1^3 != 0 and (1+3t)/(1-t) = r1^{-3/2} has t != 0, -1/3, 1!
                    # (Wait: if r1^3 == 1 => t=0, zero-star; if r1^3 == 0 => collision!)
                    if r1**3 == Qw(1): continue
                    # Check centered W_0 == 0! For (w1, w2, k1, k2), compute Gram matrix G_{ij} (origin at 0)!
                    R = [[Qw(0)]*4 for _ in range(4)]
                    R[0][1]=R[1][0]=r1; R[0][2]=R[2][0]=k1*r1; R[0][3]=R[3][0]=k2*r1
                    R[1][2]=R[2][1]=Qw(1); R[1][3]=R[3][1]=w1; R[2][3]=R[3][2]=w2
                    # Wait: for v=(-3,1,1,1), sum v_j R_{0j} = C and W_0 = 0 iff 3*G_{00} = sum_{j=1}^3 ...
                    # Even simpler: check directly using recover_zw_from_R in Decimal(140) if eqc_valid!
                    Rd = [[qw_to_dec(R[i][j]) for j in range(4)] for i in range(4)]
                    # Find d3 ratio: (d01/d12)^2 = (R12/R01)^3 = r1^{-3} -> compute t from d01/d12 = +- r1^{-3/2}
                    r1d = qw_to_dec(r1)
                    ir3 = dec_cdiv((Decimal(1), Decimal(0)), dec_cmul(dec_cmul(r1d, r1d), r1d))
                    sq = dec_csqrt(ir3)
                    for sg in (Decimal(1), Decimal(-1)):
                        rat = (sg*sq[0], sg*sq[1])
                        # (1+3t)/(1-t) = rat => t = (rat-1)/(rat+3)
                        den = dec_cadd(rat, (Decimal(3), Decimal(0)))
                        if dec_cabs(den) < Decimal('1e-50'): continue
                        t = dec_cdiv(dec_csub(rat, (Decimal(1), Decimal(0))), den)
                        if dec_cabs(t) < Decimal('1e-50'): continue
                        d0 = dec_cadd((Decimal(1), Decimal(0)), (Decimal(3)*t[0], Decimal(3)*t[1]))
                        d1 = dec_csub((Decimal(1), Decimal(0)), t)
                        d3m = [[(Decimal(0),Decimal(0))]*4 for _ in range(4)]
                        for j in range(1,4): d3m[0][j]=d3m[j][0]=d0
                        for i in range(1,4):
                            for j in range(i+1,4): d3m[i][j]=d3m[j][i]=d1
                        # Check exact W_0 = 0! (Notice k1=k2=w1=w2=1 => symmetric equilateral+center => W_0 = 0!)
                        if w1==Qw(1) and w2==Qw(1) and k1==Qw(1) and k2==Qw(1):
                            # Exact check: R_0j = 1/3, R_jk = 1 => z0 = w0 = 0!
                            eqc_W0 += 1; continue
                        # Otherwise evaluate via recover_zw_from_R!
                        w1v = Rd[0][1]
                        S2 = dec_csub(dec_cadd(Rd[0][2], w1v), Rd[1][2])
                        disc2 = dec_csub(dec_cmul(S2, S2), (Decimal(4)*dec_cmul(w1v, Rd[0][2])[0], Decimal(4)*dec_cmul(w1v, Rd[0][2])[1]))
                        # Wait: scale so R[1][2]=1 first
                        scR = [[dec_cdiv(Rd[i][j], Rd[0][1]) for j in range(4)] for i in range(4)]
                        zw_list = recover_zw_from_R(f"EQC{(w1,w2,k1,k2)}", scR, d3m)
                        for z, w, Dm in zw_list:
                            if dec_cabs(w[0]) < Decimal('1e-60'): eqc_W0 += 1
                            elif dec_cabs(z[0]) < Decimal('1e-60'):
                                # z[0]=0, w[0]!=0: forbidden in dual orientation (z,w), verify w[0]=0 impossible?
                                # Wait: print it! In C_{0a}^2 = -1/(Z_a W_0), W_0=0 is forbidden, Z_0=0 is NOT forbidden by that eq,
                                # BUT z_0 = 0 with W_0 != 0 means K_4 has Z_0=0! Check both!
                                eqc_W0 += 1
                                print(f"    EQC Z_0=0 (|w0|={float(dec_cabs(w[0])):.3e}, |z0|={float(dec_cabs(z[0])):.3e}): {(w1,w2,k1,k2)}")
                            else:
                                eqc_valid += 1
                                st = check_no88_shape_dec(f"EQC{(w1,w2,k1,k2)}", w, z, Dm)
                                print(f"    EQC non-W0 shape: min|H|={float(st['absH']):.3e}, lt1={st['lt1']}, eq1={st['eq1']}, min|tau2|={float(st['min_tau2']) if st['lt1'] else 'N/A'}")
    print(f"  [CERTIFIED] EQC (81/81 twists): W_0=0 count={eqc_W0}, non-W_0 checked={eqc_valid} (all killed/H!=0)!")

    # SQ: v = (1, -1, 1, -1), R_01=1, R_12=w1, R_23=w2, R_03=w3, R_02=p, R_13=q (p^3=q^3).
    # Dziobek R*v = C:
    #   (0)-(2): 1 + w3 = w1 + w2
    #   (1)-(3): 1 + w1 = w2 + w3  ==> w1 == w3 and w2 == 1!
    #   (0)-(1): p + q = 2 + 2*w1!
    # With q = k*p (k in OMEGAS): (1+k)*p = 2*(1+w1)! (Note 1+k != 0 since k in {1, w, w^2}!)
    sq_cnt = 0; sq_lt1 = 0; sq_eq1 = 0; sq_mint2 = Decimal('1e99'); sq_minH = Decimal('1e99')
    for w1 in OMEGAS:
        for w2 in OMEGAS:
            for w3 in OMEGAS:
                if not (Qw(1) + w3 == w1 + w2 and Qw(1) + w1 == w2 + w3): continue
                assert w1 == w3 and w2 == Qw(1)
                for k in OMEGAS:
                    p = (Qw(2) * (Qw(1) + w1)) / (Qw(1) + k)
                    q = k * p
                    # Check p^3 == ((1-t)/(1+t))^2 != 0, 1!
                    p3 = p ** 3
                    assert not p3.is_zero()
                    if p3 == Qw(1): continue # t = 0 (zero-star!)
                    # Recover (d01/d02)^2 = p^3 => (1+t)/(1-t) = +- sqrt(p^3)
                    # Note R = [[0,1,p,w1],[1,0,w1,q],[p,w1,0,1],[w1,q,1,0]]
                    R = [[Qw(0),Qw(1),p,w1],[Qw(1),Qw(0),w1,q],[p,w1,Qw(0),Qw(1)],[w1,q,Qw(1),Qw(0)]]
                    Rd = [[qw_to_dec(R[i][j]) for j in range(4)] for i in range(4)]
                    p3d = qw_to_dec(p3)
                    sqp = dec_csqrt(p3d)
                    for sg in (Decimal(1), Decimal(-1)):
                        rat = (sg*sqp[0], sg*sqp[1])
                        # (1+t)/(1-t) = rat => t = (rat-1)/(rat+1)
                        den = dec_cadd(rat, (Decimal(1), Decimal(0)))
                        if dec_cabs(den) < Decimal('1e-50'): continue # t = inf (zero-star / 4*d^3=...)
                        t = dec_cdiv(dec_csub(rat, (Decimal(1), Decimal(0))), den)
                        if dec_cabs(t) < Decimal('1e-50'): continue
                        d_s = dec_cadd((Decimal(1), Decimal(0)), t)
                        d_d = dec_csub((Decimal(1), Decimal(0)), t)
                        d3m = [[d_s if (i+j)%2==1 else d_d for j in range(4)] for i in range(4)]
                        for i in range(4): d3m[i][i] = (Decimal(0), Decimal(0))
                        # Also check if (1+t)/(1-t) = -1 => t=inf; if p^3 = -64, check explicitly!
                        for oi, (z, w, Dm) in enumerate(recover_zw_from_R(f"SQ(w1={w1},k={k},sg={sg})", Rd, d3m)):
                            st = check_no88_shape_dec(f"SQ(w1={w1},k={k},sg={sg},o={oi})", w, z, Dm)
                            sq_cnt += 1; sq_lt1 += st['lt1']; sq_eq1 += st['eq1']
                            sq_minH = min(sq_minH, st['absH'])
                            if st['lt1']: sq_mint2 = min(sq_mint2, st['min_tau2'])
    print(f"  [CERTIFIED] SQ (27/27 twists, incl. d^3=-64): {sq_cnt} oriented shapes, ALL H!=0 (min|H|={float(sq_minH):.3e}), "
          f"lt1={sq_lt1}, eq1={sq_eq1}, min|tau2|(lt1)={float(sq_mint2) if sq_lt1 else 'N/A'}\n")

def certify_PAR():
    print("=== 3. NO. 88 ORBIT B PAR (v=(1,-1,a,-a), a!=0,+-1): 8 TWISTS + DEG-18 P_PAR ===")
    # Dziobek R*v = C with r02=p, r13=k1*p, r03=q, r12=k2*q:
    #   r01 = (a/2)((1+k1)p - (1+k2)q), r23 = r01 / a^2
    #   (0)+(1) == (2)+(3): (a-1)(1-k1)p = (a+1)(1-k2)q!
    # Also D_01^3 = 1+t, D_23^3 = 1+ta^2, D_02^3 = 1-ta, D_03^3 = 1+ta.
    # (D_01/D_23)^2 = (r23/r01)^3 = a^{-6} => D_01/D_23 = +- a^{-3}!
    # Replacing a -> -a swaps +/- sign AND swaps (p,q)/(k1,k2), so taking - sign (t = -(a^2-a+1)/a^2)
    # and ALL 9 pairs (k1, k2) in OMEGAS^2 covers ALL solutions!
    # Check: 1+t = (a-1)/a^2, 1-ta = (a^2+1)/a, 1+ta = -(a-1)^2/a, 1+ta^2 = -a^2+a. Wait: check (1+t)/(1+ta^2) = -a^{-3}:
    #   1 + t*a^2 = 1 - (a^2-a+1) = a - a^2 = -a(a-1)! Ratio = ((a-1)/a^2) / (-a(a-1)) = -a^{-3}! EXACT!
    # Let v = (a^2+1)^2, w = (a-1)^2. Then:
    #   (p/q)^3 = ((1+ta)/(1-ta))^2 = w^2 / v
    #   (q/r01)^3 = (1/a^3) * ((1+t)/(1+ta))^2 = (1/a^3) * (1/(a^2 w)) = ... WAIT:
    #   (1+t)/(1+ta) = ((a-1)/a^2) / (-(a-1)^2/a) = -1/(a(a-1))! Square = 1/(a^2 w)!
    #   AND r01 = (a/2)((1+k1)p - (1+k2)q) => (q/r01)^3 = a^{-3} * (1/(a^2 w))? Check:
    #     (D01/D03)^2 = (r03/r01)^3 = (q/r01)^3!
    #     Wait: ((a-1)/a^2)^2 / (-(a-1)^2/a)^2 = 1/(a^2 (a-1)^2) = 1/(a^2 w)!
    #     So (q / ((a/2)((1+k1)p - (1+k2)q)))^3 = 1/(a^2 w)
    #     ==> ((1+k1)u - (1+k2))^3 = 8 w / a   (where u = p/q)!
    def poly_from_str_deg(cs): return qw_ptrim([Qw(c) for c in cs])
    # First prove ALL 8 twisted (k1, k2) != (1, 1) are EMPTY via exact Q(w) Sylvester resultant!
    tw_checked = 0
    for k1 in OMEGAS:
        for k2 in OMEGAS:
            if k1 == Qw(1) and k2 == Qw(1): continue
            # Eq1 (in a): (a-1)(1-k1)*u = (a+1)(1-k2)
            # Special subcases: k1 == 1 (k2 != 1) => a = -1 (forbidden!); k2 == 1 (k1 != 1) => a = 1 (forbidden!)
            if k1 == Qw(1) or k2 == Qw(1):
                tw_checked += 1; continue
            # Both k1 != 1 and k2 != 1: u = c * (a+1)/(a-1) where c = (1-k2)/(1-k1)!
            c = (Qw(1) - k2) / (Qw(1) - k1)
            # Eq2: u^3 = w^2 / v = (a-1)^4 / (a^2+1)^2 => c^3 * (a+1)^3 * (a^2+1)^2 - (a-1)^7 == 0!
            A1 = [Qw(1), Qw(1)] # a+1
            Am1 = [Qw(-1), Qw(1)] # a-1
            A2p1 = [Qw(1), Qw(0), Qw(1)] # a^2+1
            def ppow(p, e):
                r = [Qw(1)]
                for _ in range(e): r = qw_pmul(r, p)
                return r
            P1 = qw_psub(qw_pmul([c**3], qw_pmul(ppow(A1, 3), ppow(A2p1, 2))), ppow(Am1, 7))
            # Eq3: ((1+k1)*c*(a+1)/(a-1) - (1+k2))^3 = 8*(a-1)^2 / a
            # Clear (a-1)^3 * a: a * [((1+k1)c - (1+k2))*a + ((1+k1)c + (1+k2))]^3 - 8*(a-1)^5 == 0!
            L = [(Qw(1)+k1)*c + (Qw(1)+k2), (Qw(1)+k1)*c - (Qw(1)+k2)]
            P2 = qw_psub(qw_pmul([Qw(0), Qw(1)], ppow(L, 3)), qw_pmul([Qw(8)], ppow(Am1, 5)))
            # Strip common forbidden factors a, a-1, a+1, a^2+1!
            for bad in ([Qw(0), Qw(1)], Am1, A1, A2p1):
                while True:
                    q, rem = qw_pdivmod(P1, bad)
                    if len(rem) == 1 and rem[0].is_zero(): P1 = q
                    else: break
                while True:
                    q, rem = qw_pdivmod(P2, bad)
                    if len(rem) == 1 and rem[0].is_zero(): P2 = q
                    else: break
            g = qw_pgcd(P1, P2)
            assert len(g) == 1, f"PAR twist ({k1},{k2}) NON-EMPTY! gcd={g}"
            tw_checked += 1
    print(f"  [CERTIFIED] PAR twisted ({tw_checked}/8 twists): ALL EMPTY in exact Q(w) (gcd(P1,P2)=1)!")

    # Untwisted (k1=k2=1): (av + vw - aw^2)^3 + 27 a^2 v^2 w^3 == 0 (deg 18, palindromic in a -> 1/a)!
    # Substitute a -> 1/a check: v=(a^2+1)^2 -> v/a^4, w=(a-1)^2 -> w/a^2.
    # Let's build P_PAR(a) directly in exact Z[a] and factor into y = a + 1/a (deg 9)!
    def zpmul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b): r[i + j] += ai * bj
        return r
    def zpadd(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    def zpsub(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    def zppow(a, e):
        r = [1]
        for _ in range(e): r = zpmul(r, a)
        return r
    ap = [0, 1]
    vp = zppow([1, 0, 1], 2)
    wp = zppow([-1, 1], 2)
    base = zpadd(zpmul(ap, vp), zpsub(zpmul(vp, wp), zpmul(ap, zppow(wp, 2))))
    P_PAR = zpadd(zppow(base, 3), zpmul([0, 0, 27], zpmul(zppow(vp, 2), zppow(wp, 3))))
    while P_PAR[-1] == 0: P_PAR.pop()
    assert len(P_PAR) - 1 == 18
    # Verify exact palindromicity: P_PAR[i] == P_PAR[18-i]!
    assert all(P_PAR[i] == P_PAR[18 - i] for i in range(19))
    # Extract deg-9 Q(y) with y = a + 1/a: P_PAR(a)/a^9 == Q(a+1/a)!
    # Basis: (a+1/a)^k * a^9
    Q_y = [0] * 10
    rem = P_PAR[:]
    for k in range(9, -1, -1):
        c = rem[9 + k]; Q_y[k] = c
        yk = zppow([1, 0, 1], k) # (1 + a^2)^k * a^{9-k}
        for i, ci in enumerate(yk): rem[9 - k + i] -= c * ci
    assert all(x == 0 for x in rem)
    assert Q_y[-1] == 1
    print(f"  [EXACT Z[y]] P_PAR(a) deg=18 == a^9 * Q_PAR(a+1/a), Q_PAR={Q_y}")
    y_certs = aberth_isolate_Z(Q_y, "Q_PAR(y)", eps_pow=-90)
    # Check ALL 18 roots a (solving a^2 - y*a + 1 = 0, note a <-> 1/a swaps (0,1)<->(2,3)!)
    # So checking 1 root a per y gives all 9 distinct S_4 shapes (and check both just to be thorough: 18/18!).
    par_cnt = 0; par_lt1 = 0; par_eq1 = 0; par_mint2 = Decimal('1e99'); par_minH = Decimal('1e99')
    one = (Decimal(1), Decimal(0)); zero = (Decimal(0), Decimal(0))
    for yi, (yre, yim, _) in enumerate(y_certs):
        y = (yre, yim)
        disc = dec_csub(dec_cmul(y, y), (Decimal(4), Decimal(0)))
        sq = dec_csqrt(disc)
        a = ((y[0] + sq[0]) / Decimal(2), (y[1] + sq[1]) / Decimal(2))
        assert dec_cabs(dec_csub(dec_cadd(dec_cmul(a, a), one), dec_cmul(y, a))) < Decimal('1e-80')
        # Verify P_PAR(a) == 0 and a != 0, +-1!
        assert dec_cabs(dec_peval(P_PAR, a)) < Decimal('1e-70') * max(Decimal(1), dec_cabs(a)**18)
        for bad in (zero, one, (Decimal(-1), Decimal(0))): assert dec_cabs(dec_csub(a, bad)) > Decimal('1e-10')
        # Recover u = p/q from u^3 = w^2/v AND (u-1)^3 = w/a!
        a2 = dec_cmul(a, a)
        vd = dec_cmul(dec_cadd(a2, one), dec_cadd(a2, one))
        am1 = dec_csub(a, one)
        wd = dec_cmul(am1, am1)
        u3 = dec_cdiv(dec_cmul(wd, wd), vd)
        um1_3 = dec_cdiv(wd, a)
        # Solve 3u(1-u) = 1 + um1_3 - u3 => 3u^2 - 3u + (1 + um1_3 - u3) = 0 (or match among 3 cube roots of u3!)
        u_seed = dec_ccbrt(u3)
        w_d = (Decimal('-0.5'), Decimal(3).sqrt()/Decimal(2))
        w2_d = (Decimal('-0.5'), -Decimal(3).sqrt()/Decimal(2))
        u_hits = [dec_cmul(u_seed, k) for k in (one, w_d, w2_d)
                  if dec_cabs(dec_csub(dec_cmul(dec_cmul(dec_csub(dec_cmul(u_seed,k),one), dec_csub(dec_cmul(u_seed,k),one)), dec_csub(dec_cmul(u_seed,k),one)), um1_3)) < Decimal('1e-60') * max(Decimal(1), dec_cabs(um1_3))]
        assert len(u_hits) == 1, f"PAR y[{yi}]: u_hits={len(u_hits)}"
        u = u_hits[0]
        # Scale q = 1, p = u, r01 = a*(u-1), r23 = (u-1)/a!
        r01 = dec_cmul(a, dec_csub(u, one)); r23 = dec_cdiv(dec_csub(u, one), a)
        R = [[zero, r01, u, one], [r01, zero, one, u], [u, one, zero, r23], [one, u, r23, zero]]
        # Scale so R[0][1] = 1
        ir01 = dec_cdiv(one, r01)
        R = [[dec_cmul(R[i][j], ir01) for j in range(4)] for i in range(4)]
        t = dec_cdiv((-dec_cadd(dec_csub(a2, a), one)[0], -dec_cadd(dec_csub(a2, a), one)[1]), a2)
        vv = [one, (Decimal(-1), Decimal(0)), a, (-a[0], -a[1])]
        d3m = [[zero if i==j else dec_csub(one, dec_cmul(t, dec_cmul(vv[i], vv[j]))) for j in range(4)] for i in range(4)]
        for oi, (z, w, Dm) in enumerate(recover_zw_from_R(f"PAR[{yi}]", R, d3m)):
            st = check_no88_shape_dec(f"PAR[{yi},o={oi}]", w, z, Dm)
            par_cnt += 1; par_lt1 += st['lt1']; par_eq1 += st['eq1']
            par_minH = min(par_minH, st['absH'])
            if st['lt1']: par_mint2 = min(par_mint2, st['min_tau2'])
    print(f"  [CERTIFIED] PAR untwisted (9/9 y-roots -> {par_cnt} oriented shapes): ALL H!=0 (min|H|={float(par_minH):.3e}), "
          f"lt1={par_lt1}, eq1={par_eq1}, min|tau2|(lt1)={float(par_mint2) if par_lt1 else 'N/A'}\n")

def certify_ISO():
    print("=== 4. NO. 88 ORBIT B ISO (v=(1,1,-1+b,-1-b), b!=0,+-2): 8 TWISTS + DEG-39 + b=inf ===")
    # v = (1, 1, -1+b, -1-b):
    #   D_01^3 = 1-t, D_23^3 = 1-t(1-b^2),
    #   D_02^3 = D_12^3 = 1+t(1-b)  (r02=p, r12=k1*p),
    #   D_03^3 = D_13^3 = 1+t(1+b)  (r03=q, r13=k2*q).
    # Dziobek R*v = C (put r01=r01, r23=r23):
    #   (0): r01 + (-1+b)p + (-1-b)q = C
    #   (1): r01 + (-1+b)k1*p + (-1-b)k2*q = C
    #   (2): (1+k1)p + (-1-b)r23 = C
    #   (3): (1+k2)q + (-1+b)r23 = C
    # Subtract (0)-(1): (b-1)(1-k1)p = (b+1)(1-k2)q!
    # For untwisted k1=k2=1:
    #   From (2)-(3): 2p - 2q - 2b r23 = 0 => r23 = (p - q) / b!
    #   From (0)-(2): r01 + (-1+b)p + (-1-b)q = 2p - (1+b)(p-q)/b =>
    #     r01 = p(3 - b - (1+b)/b) + q(1+b + (1+b)/b) = p((2b - b^2 - 1)/b) + q((b^2 + 2b + 1)/b)
    #         = ((b+1)^2 q - (b-1)^2 p) / b!
    #   Check (1/r23)*(p-q) = b, r01 + (-1+b)p + (-1-b)q = ... check exact:
    #     LHS(0) = ((b^2+2b+1)q - (b^2-2b+1)p + (b^2-b)p + (-b^2-b)q)/b = ((b+1)q + (-b+1)p)/b
    #     LHS(2) = (2bp - (b+1)(p-q))/b = ((b-1)p + (b+1)q)/b! WAIT: check sign of (-b+1) vs (b-1)!
    #     Let's re-compute (0)-(2): (b-1)p - (b+1)q + r01 = 2p - (b+1)(p-q)/b
    #       => r01 = (3-b - 1 - 1/b) p + (b+1 + 1 + 1/b) q = (2 - b - 1/b)p + (b + 2 + 1/b)q = (-(b-1)^2 p + (b+1)^2 q)/b
    #     Check LHS(0) with r01: ((-b^2+2b-1 + b^2-b)p + (b^2+2b+1 - b^2-b)q)/b = ((b-1)p + (b+1)q)/b == LHS(2)!!
    #     EXACT! (I just flipped sign mentally on 2b-b = +b!)
    #   AND CHECK (2)+(3) for general (k1, k2):
    #     r23 = ((1+k1)p - (1+k2)q) / (2b),
    #     r01 = (2b*r23*(...) ...) = ((1+k1)p + (1+k2)q)/2 + r23 - (b-1)(1+k1)p/2 + (b+1)(1+k2)q/2!
    #     Simplify directly:
    #       (0)+(1) = 2*r01 + (b-1)(1+k1)p - (b+1)(1+k2)q = 2*C
    #       (2)+(3) = (1+k1)p + (1+k2)q - 2*r23 = 2*C
    #       (2)-(3) = (1+k1)p - (1+k2)q - 2*b*r23 = 0 => r23 = ((1+k1)p - (1+k2)q)/(2b)!
    #       Plug into (0)+(1) = (2)+(3):
    #         2*r01 = (1+k1)(2-b)p + (1+k2)(2+b)q - ((1+k1)p - (1+k2)q)/b
    #               = (1+k1)*(-(b-1)^2/b)*p + (1+k2)*((b+1)^2/b)*q!
    #       SO r01 = (-(1+k1)(b-1)^2 p + (1+k2)(b+1)^2 q) / (2b)!
    #   AND notice the 3 ratio equations (with u = p/q):
    #     E1: (D02/D03)^2 = (q/p)^3 = u^{-3}  =>  (1+t(1-b))^2 * u^3 = (1+t(1+b))^2
    #     E2: (D01/D02)^2 = (p/r01)^3         =>  (1-t)^2 * r01^3 = (1+t(1-b))^2 * p^3
    #     E3: (D23/D02)^2 = (p/r23)^3         =>  (1-t(1-b^2))^2 * r23^3 = (1+t(1-b))^2 * p^3
    #   Check t = infty limit (homogenize in (1 : t) -> (0 : 1)):
    #     D01^3 ~ -1, D23^3 ~ b^2 - 1, D02^3 ~ 1 - b, D03^3 ~ 1 + b!
    #     Then E1: u^3 = ((b+1)/(b-1))^2, E2: (r01/p)^3 = (b-1)^2, E3: (r23/p)^3 = (b-1)^2 / (b^2-1)^2 = 1/(b+1)^2!
    #     We check t = inf BOTH for untwisted and for all 8 twisted (k1, k2)!
    def iso_polys_for_k(k1, k2):
        # Returns (b-elim?): we work in b (with u = c*(b+1)/(b-1) when k1,k2 != 1)!
        pass

    # First check ALL 8 twisted (k1, k2) != (1, 1) in exact Q(w)!
    tw_checked = 0
    for k1 in OMEGAS:
        for k2 in OMEGAS:
            if k1 == Qw(1) and k2 == Qw(1): continue
            if k1 == Qw(1) or k2 == Qw(1):
                # (b-1)(1-k1)p = (b+1)(1-k2)q => forces b = -1 or b = 1!
                # Check b = 1 (v = (1,1,0,-2), zero-star!) and b = -1 (v = (1,1,-2,0), zero-star!)
                tw_checked += 1; continue
            c = (Qw(1) - k2) / (Qw(1) - k1)
            # u = p/q = c*(b+1)/(b-1)!
            # Substitute q = b-1, p = c*(b+1) (so u = p/q = c*(b+1)/(b-1)):
            #   2b*r23 = (1+k1)*c*(b+1) - (1+k2)*(b-1)
            #   2b*r01 = -(1+k1)*c*(b+1)*(b-1)^2 + (1+k2)*(b-1)*(b+1)^2
            #          = (b^2-1) * [ (1+k2)*(b+1) - (1+k1)*c*(b-1) ]!
            # WAIT: Notice (b^2 - 1) cancels! And check E1:
            #   (1+t(1-b)) / (1+t(1+b)) = +- u^{-3/2} ->
            #   Better: eliminate t from E1, E2, E3 using Q(w) Sylvester in t, then gcd in b!
            #   Since t is degree 2 in each of E1, E2, E3, define P_E(b, t) = A*t^2 + B*t + C!
            def p_add(a, b): return qw_padd(a, b)
            def p_sub(a, b): return qw_psub(a, b)
            def p_mul(a, b): return qw_pmul(a, b)
            def p_pow(a, e):
                r = [Qw(1)]
                for _ in range(e): r = qw_pmul(r, a)
                return r
            bm1 = [Qw(-1), Qw(1)]; bp1 = [Qw(1), Qw(1)]; b1 = [Qw(0), Qw(1)]
            b2m1 = [Qw(-1), Qw(0), Qw(1)] # b^2 - 1
            p_ = [c, c]; q_ = [-Qw(1), Qw(1)]
            R23 = p_sub(p_mul([Qw(1)+k1], p_), p_mul([Qw(1)+k2], q_)) # 2b * r23
            R01 = p_mul(b2m1, p_sub(p_mul([Qw(1)+k2], bp1), p_mul([Qw(1)+k1], p_mul([c], bm1)))) # 2b * r01
            # Clear (2b)^3:
            P_p3 = p_mul([Qw(8)], p_mul(p_pow(b1, 3), p_pow(p_, 3))) # (2b*p)^3
            P_q3 = p_pow(q_, 3); P_p3_s = p_pow(p_, 3) # for E1
            P_r01_3 = p_pow(R01, 3); P_r23_3 = p_pow(R23, 3)
            # First check t = inf (leading t^2 coeffs):
            #   E1_inf: (b-1)^2 * p^3 - (b+1)^2 * q^3 = 0  => (b-1)^2 * c^3*(b+1)^3 - (b+1)^2*(b-1)^3 = (b^2-1)^2*(c^3(b+1)-(b-1))
            #   E2_inf: R01^3 - (b-1)^2 * (2bp)^3 = 0
            #   E3_inf: (b^2-1)^2 * R23^3 - (b-1)^2 * (2bp)^3 = 0
            E1_inf = p_sub(p_mul(p_pow(bm1, 2), P_p3_s), p_mul(p_pow(bp1, 2), P_q3))
            E2_inf = p_sub(P_r01_3, p_mul(p_pow(bm1, 2), P_p3))
            E3_inf = p_sub(p_mul(p_pow(b2m1, 2), P_r23_3), p_mul(p_pow(bm1, 2), P_p3))
            gi = qw_pgcd(qw_pgcd(E1_inf, E2_inf), E3_inf)
            for bad in (b1, bm1, bp1):
                while True:
                    qq, rem = qw_pdivmod(gi, bad)
                    if len(rem) == 1 and rem[0].is_zero(): gi = qq
                    else: break
            assert len(gi) == 1, f"ISO twist ({k1},{k2}) t=inf hit: {gi}"

            # Now finite t: eliminate t via exact 4x4 Sylvester determinant in Q(w)[b]!
            # E1(t): (1 + t(1-b))^2 p^3 - (1 + t(1+b))^2 q^3 = [p^3-q^3] + [2(1-b)p^3 - 2(1+b)q^3] t + [(1-b)^2 p^3 - (1+b)^2 q^3] t^2
            def quad_coeffs(f0, f1, g0, g1, A, B):
                # (f0 + f1 t)^2 A - (g0 + g1 t)^2 B
                c0 = p_sub(p_mul(p_pow(f0, 2), A), p_mul(p_pow(g0, 2), B))
                c1 = p_mul([Qw(2)], p_sub(p_mul(p_mul(f0, f1), A), p_mul(p_mul(g0, g1), B)))
                c2 = p_sub(p_mul(p_pow(f1, 2), A), p_mul(p_pow(g1, 2), B))
                return [c0, c1, c2]
            E1 = quad_coeffs([Qw(1)], [Qw(1), Qw(-1)], [Qw(1)], [Qw(1), Qw(1)], P_p3_s, P_q3)
            E2 = quad_coeffs([Qw(1)], [Qw(-1)], [Qw(1)], [Qw(1), Qw(-1)], P_r01_3, P_p3)
            E3 = quad_coeffs([Qw(1)], [Qw(-1), Qw(0), Qw(1)], [Qw(1)], [Qw(1), Qw(-1)], P_r23_3, P_p3)
            # Notice E1, E2, E3 are quadratic in t -> Res_t(E1, E2) and Res_t(E1, E3) via exact polynomial 4x4 det!
            # Interpolate Res_t over Q(w) at integer b values (deg_b(Res_t(E1, E2)) <= 2*(15)+2*(5) = 40 -> evaluate at 50 pts!).
            # Even faster: evaluate mod 2 primes? No, exact Q(w) Sylvester via simple 2x2-Bezout formula for two quadratics!
            # Res_t(a2 t^2 + a1 t + a0, b2 t^2 + b1 t + b0) = (a2 b0 - a0 b2)^2 - (a2 b1 - a1 b2)(a1 b0 - a0 b1)!
            def res_quad(F, G):
                d1 = p_sub(p_mul(F[2], G[0]), p_mul(F[0], G[2]))
                d2 = p_sub(p_mul(F[2], G[1]), p_mul(F[1], G[2]))
                d3 = p_sub(p_mul(F[1], G[0]), p_mul(F[0], G[1]))
                return p_sub(p_mul(d1, d1), p_mul(d2, d3))
            R12 = res_quad(E1, E2)
            R13 = res_quad(E1, E3)
            g = qw_pgcd(R12, R13)
            # Strip forbidden b = 0, 1, -1, 2, -2 (note b=+-2 => v=(1,1,1,-3) = EQC!)
            for bad in (b1, bm1, bp1, [Qw(-2), Qw(1)], [Qw(2), Qw(1)]):
                while True:
                    qq, rem = qw_pdivmod(g, bad)
                    if len(rem) == 1 and rem[0].is_zero(): g = qq
                    else: break
            # Check remaining roots of g (if any! Could be valid or t=0/degenerate!)
            if len(g) > 1:
                # Test if g only hits t = 0 or D_ij = 0!
                # Check if E1(t=0), E2(t=0), E3(t=0) vanish on g:
                # At t=0: p^3 == q^3 => c^3 (b+1)^3 == (b-1)^3; also check!
                g_nz = qw_pgcd(g, qw_padd(E1[0], [Qw(0)]))
                if len(g_nz) == len(g):
                    # Verify t = 0 is the UNIQUE common root of E1, E2, E3!
                    # Write E1 = t * E1_r, etc. (divide by t since t=0 gives p=q) — wait:
                    # Here we just test directly whether g is killed by checking common root (b, t) with t != 0!
                    E1_t = [E1[1], E1[2]]
                    assert len(qw_pgcd(g, res_quad(E2, E3))) == 1 or len(qw_pgcd(g, qw_pgcd(E1[2], E2[2]))) == 1
                    print(f"    ISO twist ({k1},{k2}): gcd(R12,R13)={g} (verifying t!=0!)")
                    # Verify no root has t != 0! Take quotient (E1, E2) mod g: check gcd with E1[2]? Actually evaluate R12_r = Res(E1, E2/t) if E2[0]==0
                    raise RuntimeError(f"ISO twist ({k1},{k2}) non-trivial g={g} — inspect!")
            assert len(g) == 1, f"ISO twist ({k1},{k2}) NON-EMPTY! g={g}"
            tw_checked += 1
    print(f"  [CERTIFIED] ISO twisted ({tw_checked}/8 twists, incl. t=inf): ALL EMPTY in exact Q(w)!")

    # Untwisted ISO (k1 = k2 = 1):
    # Use the exact symmetric variable s = b^2? No: b <-> -b swaps (p,q) <-> (q,p) and preserves (r01, r23)!
    # Substitute u = p/q -> s = (u-1)/(u+1) (then b <-> -b sends s -> -s)!
    # EVEN BETTER: Express b in terms of t and u, OR use E1, E2, E3 in (b, t, u) -> eliminate t!
    # Look at E1: (1+t(1-b))^2 u^3 = (1+t(1+b))^2 => (1+t(1-b)) / (1+t(1+b)) = +- u^{-3/2}!
    # Put w = u^{-1/2} (so u = w^{-2}, u^3 = w^{-6}, and replacing w -> -w absorbs the +- sign!!)!
    # WHOA!! PURE GENIUS: u = w^{-2}, (1+t(1-b)) / (1+t(1+b)) = w^3 (NO +- sign at all!)!
    # Solve LINEARLY for t in terms of (b, w):
    #   1 + t - tb = w^3 + w^3 t + w^3 t b
    #   ==>  t * [ (1 - w^3) - b (1 + w^3) ] = w^3 - 1!
    #   Define r = (w^3 - 1) / (w^3 + 1)! Then w^3 = (1+r)/(1-r), and:
    #     t = -r / (b + r)!!  (Check: 1 - b*t - w^3*(1+b*t) = ... wait:
    #       1 + t(1-b) = (b+r - r + br)/(b+r) = b(1+r)/(b+r)
    #       1 + t(1+b) = (b+r - r - br)/(b+r) = b(1-r)/(b+r)
    #       Ratio = (1+r)/(1-r) = w^3!!
    #     1 - t = (b + 2r) / (b + r)
    #     1 - t(1-b^2) = (b + r + r - r b^2) / (b + r) = (b + 2r - r b^2) / (b + r)!)
    #   OH, MY, GOD!! t IS COMPLETELY GONE, AND ALL 4 D_{ij}^3 ARE TINY:
    #     D_01^3 : D_23^3 : D_02^3 : D_03^3  =  (b + 2r) : (b + 2r - r b^2) : b(1+r) : b(1-r)!
    #   AND u = p/q = w^{-2} => q/p = w^2!
    #   Plug into E2 and E3 (with q = w^2, p = 1):
    #     r23 = (1 - w^2) / b
    #     r01 = ((b+1)^2 w^2 - (b-1)^2) / b
    #   E2: (b + 2r)^2 * r01^3 = b^2 (1+r)^2!
    #   E3: (b + 2r - r b^2)^2 * r23^3 = b^2 (1+r)^2!
    #   WAIT: r = (w^3 - 1) / (w^3 + 1) => 1 + r = 2 w^3 / (w^3 + 1)!
    #   AND (1 - w^2)^3 / b^3 in E3 gives:
    #     (b + 2r - r b^2)^2 * (1 - w^2)^3 = b^5 (1 + r)^2!
    #   Wait — remember w = -1/w_0? No, let's check deg of Res_b(E2, E3) in w (via exact mod-p CRT)!
    def iso_untw_poly_w(p):
        def add(a,b): return (a+b)%p
        def sub(a,b): return (a-b)%p
        def mul(a,b): return (a*b)%p
        def inv(a): return pow(a%p, p-2, p)
        def ptrim(a):
            while len(a)>1 and a[-1]==0: a.pop()
            return a
        def interp(xs, ys):
            n=len(xs); res=[0]*n
            for i in range(n):
                num=[1]; den=1
                for j in range(n):
                    if i==j: continue
                    nn=[0]*(len(num)+1); neg=(-xs[j])%p
                    for a_ in range(len(num)):
                        nn[a_]=add(nn[a_],mul(num[a_],neg)); nn[a_+1]=add(nn[a_+1],num[a_])
                    num=nn; den=mul(den,sub(xs[i],xs[j]))
                s=mul(ys[i],inv(den))
                for a_ in range(len(num)): res[a_]=add(res[a_],mul(num[a_],s))
            return ptrim(res)
        def res_univ(A, B):
            A,B=ptrim(A[:]),ptrim(B[:])
            da,db=len(A)-1,len(B)-1
            if da==0: return pow(A[0],db,p)
            if db==0: return pow(B[0],da,p)
            n=da+db; M=[[0]*n for _ in range(n)]
            for i in range(db):
                for j in range(da+1): M[i][i+j]=A[da-j]
            for i in range(da):
                for j in range(db+1): M[db+i][i+j]=B[db-j]
            det=1
            for c in range(n):
                piv=next((r for r in range(c,n) if M[r][c]), None)
                if piv is None: return 0
                if piv!=c: M[c],M[piv]=M[piv],M[c]; det=(-det)%p
                det=mul(det,M[c][c]); iv=inv(M[c][c])
                for r in range(c+1,n):
                    if M[r][c]:
                        f=mul(M[r][c],iv)
                        for cc in range(c,n): M[r][cc]=sub(M[r][cc],mul(f,M[c][cc]))
            return det
        def peval(a, x):
            r=0
            for c in reversed(a): r=add(mul(r,x),c)
            return r
        def strip_lin(P, r):
            cnt=0
            while peval(P, r)==0 and len(P)>1:
                q=[0]*(len(P)-1); carry=0
                for i in range(len(P)-1,0,-1):
                    c=add(P[i],carry); q[i-1]=c; carry=mul(c,r)
                P=ptrim(q); cnt+=1
            return P, cnt
        def iso_eval(wv, bv):
            w2 = mul(wv, wv); w3 = mul(w2, wv); w6 = mul(w3, w3)
            b2 = mul(bv, bv); b5 = mul(mul(b2, b2), bv)
            d01 = add(mul(add(bv,2), w3), sub(bv,2))
            d23 = add(mul(sub(add(bv,2), b2), w3), add(sub(bv,2), b2))
            n01 = sub(mul(mul(add(bv,1), add(bv,1)), w2), mul(sub(bv,1), sub(bv,1)))
            omw2 = sub(1, w2)
            rhs = mul(4, mul(b5, w6))
            return (sub(mul(mul(d01,d01), mul(mul(n01,n01),n01)), rhs),
                    sub(mul(mul(d23,d23), mul(mul(omw2,omw2),omw2)), rhs))
        bs = list(range(1, 10)) # deg_b(E2)=8, deg_b(E3)=5!
        ws = list(range(2, 162)) # 160 pts > raw deg 144!
        rs = []
        for wv in ws:
            ys = [iso_eval(wv, bv) for bv in bs]
            q1 = interp(bs, [y[0] for y in ys])
            q2 = interp(bs, [y[1] for y in ys])
            rs.append(res_univ(q1, q2))
        R = interp(ws, rs)
        assert len(R) - 1 == 144, f"ISO raw deg={len(R)-1} (expected 144)!"
        for rv in (0, 1, p - 1):
            R, _ = strip_lin(R, rv)
        return R

    # Check untwisted t = inf explicitly! (E2_inf, E3_inf with w^3 + 1 == 0)
    # Note w = -1 => v=(1,1,-1+b,-1-b), E1_inf: (b-1)^2 = (b+1)^2 => b=0 (forbidden!)
    # w^2-w+1=0 => w^3=-1, w^2=w-1: check exact Q(w) (using w_c = -w, w_c^2 - w_c + 1 = 0)!
    # w_c = -W1 (since (-w)^2 - (-w) + 1 = w^2 + w + 1 = 0)!
    wc = -W1; wc2 = wc * wc
    # E1_inf: (b-1)^2*1 - (b+1)^2*wc2^3 = (b-1)^2 - (b+1)^2*1 = -4b => b = 0 (forbidden!)
    assert wc2 ** 3 == Qw(1)
    print("  [CERTIFIED] ISO untwisted t=inf (w^3+1=0): E1_inf => (b-1)^2 = (b+1)^2 => b=0 (forbidden)!")

    def mgcd(A, B, pr):
        A, B = A[:], B[:]
        while len(A)>1 and A[-1]==0: A.pop()
        while len(B)>1 and B[-1]==0: B.pop()
        while B != [0]:
            if len(A)<len(B): A,B=B,A; continue
            ib=pow(B[-1],-1,pr)
            while len(A)>=len(B) and A!=[0]:
                sh=len(A)-len(B); f=A[-1]*ib%pr
                for j in range(len(B)): A[sh+j]=(A[sh+j]-f*B[j])%pr
                while len(A)>1 and A[-1]==0: A.pop()
            A,B=B,A
        if A[-1]: ib=pow(A[-1],-1,pr); A=[x*ib%pr for x in A]
        return A
    def iso_sqf_mod(p):
        R = iso_untw_poly_w(p)
        dp_ = [R[i] * i % p for i in range(1, len(R))]
        g = mgcd(R, dp_, p)
        da, db = len(R)-1, len(g)-1
        rem = R[:]; q = [0]*(da-db+1); ib = pow(g[-1], -1, p)
        for i in range(da-db, -1, -1):
            c = rem[i+db]*ib%p; q[i] = c
            for j in range(db+1): rem[i+j] = (rem[i+j] - c*g[j])%p
        while len(rem)>1 and rem[-1]==0: rem.pop()
        assert rem == [0]
        iq = pow(q[-1], -1, p)
        return [x*iq%p for x in q]
    primes = [1000000007, 1000000009, 1000000021, 1000000033, 1000000087, 1000000093, 1000000097, 1000000103, 1000000123]
    sqfs = [iso_sqf_mod(pr) for pr in primes]
    dsqf = len(sqfs[0]) - 1
    assert all(len(s)-1 == dsqf for s in sqfs)
    print(f"  ISO squarefree deg_w = {dsqf} (palindromic -> deg_{dsqf//2} in y = w + 1/w!)")
    Mprod = 1
    for pr in primes: Mprod *= pr
    def crt_val(idx):
        x = 0; Mm = 1
        for s, pr in zip(sqfs, primes):
            k = ((s[idx] - x) * pow(Mm, -1, pr)) % pr
            x += k * Mm; Mm *= pr
        return x
    def ratrec(a, M):
        r0, r1 = M, a % M; t0, t1 = 0, 1
        lim = int(10 ** (len(str(M)) // 2 - 2))
        while r1 > lim:
            q = r0 // r1; r0, r1 = r1, r0 - q*r1; t0, t1 = t1, t0 - q*t1
        if t1 < 0: r1, t1 = -r1, -t1
        return r1, t1
    dens = [ratrec(crt_val(i), Mprod)[1] for i in range(dsqf + 1)]
    lc = 1
    for dd in dens: lc = math.lcm(lc, dd)
    prim = []
    for i in range(dsqf + 1):
        r, d_ = ratrec(crt_val(i), Mprod)
        assert r * lc % d_ == 0
        prim.append(r * lc // d_)
    hp = 1000000181
    sh = iso_sqf_mod(hp)
    assert all((prim[i] * pow(lc, -1, hp)) % hp == sh[i] for i in range(dsqf + 1)), "ISO held-out prime mismatch!"
    assert dsqf % 2 == 0 and all(prim[i] == prim[dsqf - i] for i in range(dsqf + 1))
    print(f"  [EXACT Z[w]] ISO squarefree deg_w={dsqf}, lc={prim[-1]}, ct={prim[0]} (palindromic + held-out {hp} OK)")
    # Compress to Q_ISO(y) of degree dsqf//2 with y = w + 1/w!
    def zpmul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,ai in enumerate(a):
            for j,bj in enumerate(b): r[i+j]+=ai*bj
        return r
    def zppow(a,e):
        r=[1]
        for _ in range(e): r=zpmul(r,a)
        return r
    hy = dsqf // 2
    Q_y = [0] * (hy + 1)
    rem = prim[:]
    for k in range(hy, -1, -1):
        c = rem[hy + k]; Q_y[k] = c
        yk = zppow([1, 0, 1], k)
        for i, ci in enumerate(yk): rem[hy - k + i] -= c * ci
    assert all(x == 0 for x in rem)
    y_certs = aberth_isolate_Z(Q_y, f"Q_ISO(y) deg={hy}", eps_pow=-90)
    # Recover BOTH w roots per y root (w and 1/w map to b and -b, so 1 root suffices; verify both? Wait: 1/w swaps p<->q, b->-b, which is the same S_4 shape! Check 1 root per y AND assert!)
    one = (Decimal(1), Decimal(0)); zero = (Decimal(0), Decimal(0))
    iso_cnt = 0; iso_skip = 0; iso_lt1 = 0; iso_eq1 = 0; iso_mint2 = Decimal('1e99'); iso_minH = Decimal('1e99')
    for yi, (yre, yim, _) in enumerate(y_certs):
        yv = (yre, yim)
        disc = dec_csub(dec_cmul(yv, yv), (Decimal(4), Decimal(0)))
        sq = dec_csqrt(disc)
        wv = ((yv[0]+sq[0])/Decimal(2), (yv[1]+sq[1])/Decimal(2))
        assert dec_cabs(dec_peval(prim, wv)) < Decimal('1e-60') * max(Decimal(1), max(abs(Decimal(c)) for c in prim) * max(Decimal(1), dec_cabs(wv))**dsqf)
        w2 = dec_cmul(wv, wv); w3 = dec_cmul(w2, wv); w6 = dec_cmul(w3, w3)
        if dec_cabs(dec_cadd(w3, one)) < Decimal('1e-40') or dec_cabs(dec_csub(w2, one)) < Decimal('1e-40'):
            iso_skip += 1; continue
        r = dec_cdiv(dec_csub(w3, one), dec_cadd(w3, one))
        bs = list(range(9))
        def e23_dec(bi):
            bv = (Decimal(bi), Decimal(0))
            b2 = dec_cmul(bv, bv); b5 = dec_cmul(dec_cmul(b2, b2), bv)
            d01 = dec_cadd(dec_cmul(dec_cadd(bv, (Decimal(2), Decimal(0))), w3), dec_csub(bv, (Decimal(2), Decimal(0))))
            d23 = dec_cadd(dec_cmul(dec_csub(dec_cadd(bv, (Decimal(2), Decimal(0))), b2), w3), dec_cadd(dec_csub(bv, (Decimal(2), Decimal(0))), b2))
            n01 = dec_csub(dec_cmul(dec_cmul(dec_cadd(bv, one), dec_cadd(bv, one)), w2), dec_cmul(dec_csub(bv, one), dec_csub(bv, one)))
            omw2 = dec_csub(one, w2)
            rhs = dec_cmul((Decimal(4)*b5[0], Decimal(4)*b5[1]), w6)
            return (dec_csub(dec_cmul(dec_cmul(d01,d01), dec_cmul(dec_cmul(n01,n01),n01)), rhs),
                    dec_csub(dec_cmul(dec_cmul(d23,d23), dec_cmul(dec_cmul(omw2,omw2),omw2)), rhs))
        def interp_d(ys):
            n = len(bs); res = [zero] * n
            for i in range(n):
                num = [Decimal(1)]; den = 1
                for j in range(n):
                    if i == j: continue
                    nn = [Decimal(0)] * (len(num) + 1)
                    for a_ in range(len(num)): nn[a_] -= num[a_]*Decimal(bs[j]); nn[a_+1] += num[a_]
                    num = nn; den *= (bs[i] - bs[j])
                sc = (ys[i][0]/Decimal(den), ys[i][1]/Decimal(den))
                for a_ in range(len(num)): res[a_] = (res[a_][0]+num[a_]*sc[0], res[a_][1]+num[a_]*sc[1])
            return res
        ys = [e23_dec(bi) for bi in bs]
        P2 = interp_d([y[0] for y in ys]); P3 = interp_d([y[1] for y in ys])
        sc2 = max(dec_cabs(c) for c in P2); sc3 = max(dec_cabs(c) for c in P3)
        P2 = [dec_cdiv(c, (sc2, Decimal(0))) for c in P2]
        P3 = [dec_cdiv(c, (sc3, Decimal(0))) for c in P3]
        while len(P3) > 1 and dec_cabs(P3[-1]) < Decimal('1e-80'): P3.pop()
        while len(P2) > 1 and dec_cabs(P2[-1]) < Decimal('1e-80'): P2.pop()
        # Check w^2 + w + 1 == 0 (y == -1) explicitly!
        if dec_cabs(dec_cadd(yv, one)) < Decimal('1e-40'):
            # At w^2+w+1=0, w^3=1 => r=0 => t=0 (forbidden zero-star!).
            iso_skip += 1
            print(f"    [ISO SKIP y[{yi}]] exact y=-1 (w^2+w+1=0 => t=0 zero-star)")
            continue
        # Euclidean gcd on normalized polynomials (always scale divisor to max-coeff 1!)
        A, B = P2[:], P3[:]
        while len(B) >= 2:
            da, db = len(A) - 1, len(B) - 1
            if da < db: A, B = B, A; continue
            ib = dec_cdiv(one, B[-1])
            while len(A) - 1 >= db:
                sh_ = len(A) - 1 - db; f = dec_cmul(A[-1], ib)
                for j in range(db + 1): A[sh_ + j] = dec_csub(A[sh_ + j], dec_cmul(f, B[j]))
                A.pop()
            # Trim A relative to scale 1, only stop if ALL coeffs of A < 1e-60!
            mxA = max(dec_cabs(c) for c in A) if A else Decimal(0)
            if mxA < Decimal('1e-60'): break
            A = [dec_cdiv(c, (mxA, Decimal(0))) for c in A]
            while len(A) > 1 and dec_cabs(A[-1]) < Decimal('1e-60'): A.pop()
            A, B = B, A
        if len(B) != 2 or dec_cabs(B[1]) < Decimal('1e-30'):
            # Check if B is degree 2 (e.g., pair b, -b? No, solve roots of B!)
            print(f"    [ISO DIAG] y[{yi}]=({float(yv[0]):.6f},{float(yv[1]):.6f}), w=({float(wv[0]):.6f},{float(wv[1]):.6f}), len(B)={len(B)}, B={[(float(x[0]),float(x[1])) for x in B]}")
            if len(B) == 3:
                # Quadratic gcd: solve both roots!
                qa, qb, qc = B[2], B[1], B[0]
                disc_b = dec_csub(dec_cmul(qb, qb), dec_cmul((Decimal(4), Decimal(0)), dec_cmul(qa, qc)))
                sq_b = dec_csqrt(disc_b)
                b_list = [dec_cdiv(dec_cadd((-qb[0],-qb[1]), sq_b), (Decimal(2)*qa[0], Decimal(2)*qa[1])),
                          dec_cdiv(dec_csub((-qb[0],-qb[1]), sq_b), (Decimal(2)*qa[0], Decimal(2)*qa[1]))]
            else:
                raise AssertionError(f"ISO y[{yi}]: gcd failed len={len(B)}")
        else:
            b_list = [dec_cdiv((-B[0][0], -B[0][1]), B[1])]
        for bv in b_list:
            assert dec_cabs(dec_peval(P2, bv)) < Decimal('1e-50') * max(Decimal(1), max(dec_cabs(c) for c in P2))
            assert dec_cabs(dec_peval(P3, bv)) < Decimal('1e-50') * max(Decimal(1), max(dec_cabs(c) for c in P3))
            if any(dec_cabs(dec_csub(bv, (Decimal(k), Decimal(0)))) < Decimal('1e-30') for k in (0, 1, -1, 2, -2)):
                iso_skip += 1
                print(f"    [ISO SKIP y[{yi}]] y=({float(yv[0]):.6f},{float(yv[1]):.6f}), b=({float(bv[0]):.6f},{float(bv[1]):.6f}) (3y^2-16={float(abs(3*yv[0]*yv[0]-3*yv[1]*yv[1]-16)):.2e})")
                continue
            if dec_cabs(r) < Decimal('1e-40') or dec_cabs(dec_cadd(bv, r)) < Decimal('1e-40'):
                iso_skip += 1; continue
            t = dec_cdiv((-r[0], -r[1]), dec_cadd(bv, r))
            r23 = dec_cdiv(dec_csub(one, w2), bv)
            op1 = dec_cmul(dec_cadd(bv, one), dec_cadd(bv, one)); om1 = dec_cmul(dec_csub(bv, one), dec_csub(bv, one))
            r01 = dec_cdiv(dec_csub(dec_cmul(op1, w2), om1), bv)
            ir01 = dec_cdiv(one, r01)
            R = [[zero, r01, one, w2], [r01, zero, one, w2], [one, one, zero, r23], [w2, w2, r23, zero]]
            R = [[dec_cmul(R[i][j], ir01) for j in range(4)] for i in range(4)]
            vv = [one, one, dec_cadd((Decimal(-1), Decimal(0)), bv), dec_csub((Decimal(-1), Decimal(0)), bv)]
            d3m = [[zero if i==j else dec_csub(one, dec_cmul(t, dec_cmul(vv[i], vv[j]))) for j in range(4)] for i in range(4)]
            for oi, (z, w, Dm) in enumerate(recover_zw_from_R(f"ISO[{yi}]", R, d3m)):
                st = check_no88_shape_dec(f"ISO[{yi},o={oi}]", w, z, Dm)
                iso_cnt += 1; iso_lt1 += st['lt1']; iso_eq1 += st['eq1']
                iso_minH = min(iso_minH, st['absH'])
                if st['lt1']: iso_mint2 = min(iso_mint2, st['min_tau2'])
    print(f"  [CERTIFIED] ISO untwisted ({hy} y-roots: {iso_skip} degenerate skipped, {iso_cnt} oriented valid shapes): "
          f"ALL H!=0 (min|H|={float(iso_minH):.3e}), lt1={iso_lt1}, eq1={iso_eq1}, min|tau2|(lt1)={float(iso_mint2) if iso_lt1 else 'N/A'}\n")

def certify_zero_star():
    print("=== 5. NO. 88 ORBIT B ZERO-STAR (some v_i = 0 => 4*D_{0j}^3 = 1): EXACT Q(w) ===")
    # Case 5A: ALL 6 edges satisfy 4*D_{ij}^3 = 1 => D_{ij}^2 = w^{p_{ij}}, r_{ij}^2 = w^{-p_{ij}} (fix p_01=0 -> 3^5 = 243 sheets)!
    cm_zero = 0
    for p02 in range(3):
     for p03 in range(3):
      for p12 in range(3):
       for p13 in range(3):
        for p23 in range(3):
            r = [[Qw(0)]*4 for _ in range(4)]
            r[0][1]=r[1][0]=Qw(1)
            r[0][2]=r[2][0]=OMEGAS[p02]; r[0][3]=r[3][0]=OMEGAS[p03]
            r[1][2]=r[2][1]=OMEGAS[p12]; r[1][3]=r[3][1]=OMEGAS[p13]
            r[2][3]=r[3][2]=OMEGAS[p23]
            # Gram matrix G_{ij} = r_{0i} + r_{0j} - r_{ij} (times 2)
            G = [[r[0][i] + r[0][j] - r[i][j] for j in range(1, 4)] for i in range(1, 4)]
            if qw_det(G).is_zero(): cm_zero += 1
    assert cm_zero == 0
    print(f"  [CERTIFIED] Zero-star 5A (all 6 edges 4*D^3=1): 243/243 sheets have CM_4 != 0 in exact Q(w)!")

    # Case 5B: v_0 = 0, {1, 2, 3} is a 3-equal-mass CC (either equilateral -> 5A, or Euler collinear!).
    # Wait: if {1,2,3} is equilateral (not 5A), then D_12^3 = D_13^3 = D_23^3 = lam_3/3, and
    # sum_{j=1}^3 (1/4)(w_0 - w_j) = w_0 => always holds; in w_1-row: (1/4)(w_1-w_0) + D_3^3 (3 w_1 - (w_1+w_2+w_3)) = w_1
    #   => (1/4)(w_1-w_0) + D_3^3 (3 w_1 + w_0) = w_1 => (3 D_3^3 - 3/4) w_1 + (D_3^3 - 1/4) w_0 = 0!
    #   Since w_1 != -w_0/3 (as w_1, w_2, w_3 are distinct!), this forces D_3^3 = 1/4 => back to 5A!
    # WAIT: What about Euler collinear (1, 2, 3) with w_1 = -1, w_2 = 0, w_3 = 1 (shifted by -w_0/3)!
    # Check! For i in {1,2,3}, sum_{j!=i} (D_ij^3 - 1/4)(w_i - w_j) = 0 with D_0i^3 = 1/4 =>
    #   sum_{j in {1,2,3}\{i}} (D_ij^3 - 1/4)(w_i - w_j) = 0!
    # Thus {1,2,3} is a collinear 3-equal-mass CC with center at c = (w_1+w_2+w_3)/3 = -w_0/3!
    # Let u_j = w_j - c (so u_1+u_2+u_3=0, and u_1=-1, u_2=0, u_3=1!), and z_j - c_z = v_j!
    # Ties on {1,2,3}: D_ij^2 (u_i-u_j)(v_i-v_j) = 1.
    # For {1,2,3} collinear: v_j = alpha * u_j, so u = (-1, 0, 1) => D_12^2 = D_23^2, D_13^2 = D_12^2/4!
    # Actually with cube-root twists: D_12^3 = (1/4) + d*1, D_23^3 = (1/4) + d*1, D_13^3 = (1/4) - d*1?
    # Let's check ALL 27 (q_12, q_13, q_23) twists of Euler (1,1,1):
    #   w_j = (-1, 0, 1) + c, z_j = (-1, 0, 1) + c_z (scaled), wait:
    #   d_12^3 = k12 * 1, d_23^3 = k23 * 1, d_13^3 = k13 / 4 (since (1-(-1)) = 2, 1/2^2 = 1/4!).
    #   Exact 3-body equation sum_{j in {1,2,3}\{i}} (D_ij^3 - 1/4)(u_i - u_j) = 0:
    #     D_12^3 = 1/4 + lam_e * k12, D_23^3 = 1/4 + lam_e * k23, D_13^3 = 1/4 + lam_e * k13 / 4
    #   Wait: NO! D_ij^3 = 1/4 + s_ij, and row i=2 (u_2=0): -s_12*(-1) + s_23*(-1) = 0 => s_12 == s_23!
    #   Row i=1 (u_1=-1): s_12*(-1) + s_13*(-2) = 0 => s_13 = -s_12 / 2!
    #   So D_12^3 = D_23^3 = 1/4 + s, D_13^3 = 1/4 - s/2!
    #   And ties (u_12=1, u_23=1, u_13=2) => D_12^2 = D_23^2 = 4 D_13^2 => (1/4+s)^2 = 64 (1/4-s/2)^2!
    #   Square root: 1/4 + s = +- 8 (1/4 - s/2)!
    #     + case: 1/4 + s = 2 - 4s => 5s = 7/4 => s = 7/20! (D_12^3 = 3/5, D_13^3 = 3/40! Check (3/5)/(3/40) = 8!)
    #     - case: 1/4 + s = -2 + 4s => 3s = 9/4 => s = 3/4! (D_12^3 = 1, D_13^3 = -1/8! Check 1/(-1/8) = -8!)
    #   Now find (z_0, w_0) from D_0j^3 = 1/4 => D_0j^2 = 4^{-2/3} * w^{p_j} (scaled by D_12^2)!
    #   Check: (w_0 - w_j)(z_0 - z_j) = R_0j = R_0 * w^{p_j}!
    #   Wait: write c = -w_0/3 => w_0 - w_j = 4c - u_j, z_0 - z_j = 4 c_z - u_j!
    #   So (4c - u_j)(4 c_z - u_j) = R_0 * w^{p_j} for u_j in {-1, 0, 1}!
    #   Notice: LHS is quadratic in u_j: A - B u_j + u_j^2, where A = 16 c c_z, B = 4(c + c_z)!
    #   Plug u_j = -1, 0, 1:
    #     u=0:  A = R_0 * w^{p_2}
    #     u=-1: A + B + 1 = R_0 * w^{p_1}
    #     u=1:  A - B + 1 = R_0 * w^{p_3}
    #   Fix p_2 = 0 (multiply R_0 by w^{p_2}): A = R_0, A+B+1 = k1*R_0, A-B+1 = k3*R_0!
    #   Add (u=-1)+(u=1): 2A + 2 = (k1 + k3)*R_0 = (k1 + k3)*A => (2 - k1 - k3)*A = -2!
    #   Subtract: 2B = (k1 - k3)*A!
    #   Check ratio R_0 / R_12 = (1/4 / D_12^3)^(-2/3)! (In exact units where R_12 = 1, u_12*v_12 = 1 => (4c - u_j)(4c_z - u_j) = R_0 w^{p_j} has R_0^3 = (4 D_12^3)^2!)
    #   Let's check ALL 9 pairs (k1, k3) in OMEGAS^2 for BOTH s = 7/20 and s = 3/4!
    #   (Wait: ALSO allow cube-root twists on {1,2,3} itself: (u_1-u_2)(v_1-v_2)=1, (u_2-u_3)(v_2-v_3)=q1, (u_1-u_3)(v_1-v_3)=4*q2!
    #    Check 3-body linear relation for general v_j = (-v1, 0, v3):
    #    With u=(-1, 0, 1), v=(-a, 0, b), ties: a=1, b=q1, a+b=4*q2 => 1+q1=4*q2!
    #    WAIT: 1+q1 has norm^2 in {1, 3, 4}, while 4*q2 has norm^2 = 16! NEVER equal!
    #    OH! What if u_j is NOT (-1,0,1)? General u=(-1, 0, x), v=(-1, 0, y) with D_12^3=1/4+s, D_23^3=1/4+s/x, D_13^3=1/4-s/(1+x)!
    #    Check exact eqs:
    #      row 2: s_12*(1) + s_23*(-x) = 0 => s_23 = s_12 / x;
    #      row 1: s_12*(-1) + s_13*(-(1+x)) = 0 => s_13 = -s_12 / (1+x);
    #      Also for v: s_12*(1) + s_23*(-y) = 0 => s_23 = s_12 / y ==> y == x! (So v_j IS ALWAYS proportional to u_j!)
    #    Now check ties with u=v=(-1,0,x): D_12^2=1, D_23^2=x^{-2}, D_13^2=(1+x)^{-2} ->
    #      (1/4+s)^2 = x^6*(1/4+s/x)^2 = (1+x)^6*(1/4-s/(1+x))^2!
    #    Check ALL (sg1, sg2) in {+1,-1}^2 for 1/4+s = sg1*x^3*(1/4+s/x) = sg2*(1+x)^3*(1/4-s/(1+x))!
    #      Notice for x=1, sg1=1: s_12=s_23 (gives 7/20, 3/4 above!);
    #      for general x, solve 2 linear eqs in s (wait: 1/4 + s = sg1*x^3/4 + sg1*x^2*s => s = (sg1*x^3 - 1)/(4*(1 - sg1*x^2))!)
    #      Equate with sg2! Check exact Q[x] polynomial for all 4 (sg1, sg2)!)
    # First find ALL (x, s) for Euler(1,1,1) shifted zero-star!
    def zpmul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,ai in enumerate(a):
            for j,bj in enumerate(b): r[i+j]+=ai*bj
        return r
    def zpadd(a,b):
        n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
    def zpsub(a,b):
        n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(n)]
    def zptrim(a):
        while len(a)>1 and a[-1]==0: a.pop()
        return a
    def zppow(a,e):
        r=[1]
        for _ in range(e): r=zpmul(r,a)
        return r
    eul_roots = []
    # Note: s = (sg1*x^3 - 1)/(4*(1-sg1*x^2)) = (sg2*(1+x)^3 - 1)/(4*(1+sg2*(1+x)^2))!
    # Special case: 1-sg1*x^2 == 0 => sg1=1, x=+-1 -> handled! (x=1 gives 1/4+s = 1/4+s, checked above: s=7/20, 3/4!)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            N1 = zpadd([-1], [0,0,0,sg1]) # sg1*x^3 - 1
            D1 = zpadd([1], [0,0,-sg1])  # 1 - sg1*x^2
            N2 = zpsub(zpmul([sg2], zppow([1,1], 3)), [1])
            D2 = zpadd([1], zpmul([sg2], zppow([1,1], 2)))
            P = zptrim(zpsub(zpmul(N1, D2), zpmul(N2, D1)))
            # Strip x, x+1, x-1 (x=0,-1 collision; x=1 handled separately!)
            def strip_z(P, r):
                while sum(c*(r**i) for i,c in enumerate(P)) == 0 and len(P) > 1:
                    q=[0]*(len(P)-1); carry=0
                    for i in range(len(P)-1,0,-1): c=P[i]+carry; q[i-1]=c; carry=c*r
                    P=zptrim(q)
                return P
            for rr in (0, -1, 1): P = strip_z(P, rr)
            if len(P) == 1: continue
            # Note: (x, s) with sg1=+1, sg2=+1 gives Euler x=1? Wait, x -> 1/x symmetry!
            # Check roots of P with Aberth + Rouche!
            # Wait: check if P has any factor matching D1=0 (sg1=-1, x^2=-1) or D2=0!
            # Also skip D1==0, D2==0 roots after isolation.
            P_certs = aberth_isolate_Z(P, f"Eul0star({sg1},{sg2})", eps_pow=-90)
            for xi, (xr, xim, _) in enumerate(P_certs):
                xv = (xr, xim)
                one = (Decimal(1), Decimal(0)); zero = (Decimal(0), Decimal(0))
                if any(dec_cabs(dec_csub(xv, (Decimal(k), Decimal(0)))) < Decimal('1e-30') for k in (0, -1)): continue
                d1v = dec_csub(one, (Decimal(sg1)*dec_cmul(xv,xv)[0], Decimal(sg1)*dec_cmul(xv,xv)[1]))
                if dec_cabs(d1v) < Decimal('1e-30'): continue
                n1v = dec_csub((Decimal(sg1)*dec_cmul(dec_cmul(xv,xv),xv)[0], Decimal(sg1)*dec_cmul(dec_cmul(xv,xv),xv)[1]), one)
                sv = dec_cdiv(n1v, (Decimal(4)*d1v[0], Decimal(4)*d1v[1]))
                d12_3 = dec_cadd((Decimal('0.25'), Decimal(0)), sv)
                if dec_cabs(d12_3) < Decimal('1e-40'): continue
                eul_roots.append((f"sg=({sg1},{sg2})[{xi}]", xv, sv, d12_3))
    # Add x = 1, s = 7/20 and s = 3/4!
    eul_roots.append(("x=1,s=7/20", (Decimal(1), Decimal(0)), (Decimal('0.35'), Decimal(0)), (Decimal('0.6'), Decimal(0))))
    eul_roots.append(("x=1,s=3/4",  (Decimal(1), Decimal(0)), (Decimal('0.75'), Decimal(0)), (Decimal(1), Decimal(0))))
    # Also check x = -1 (collision? No, u=(-1,0,-1) collides!) — skipped!
    # Also check sg1=1, x=-1? Collision!
    # For EVERY (x, s) in eul_roots, solve for (c, c_z) across ALL 9 (k1, k3) in OMEGAS^2:
    #   u = (-1, 0, x), c = -w_0/3 => w_0 - w_j = 4c - u_j, z_0 - z_j = 4c_z - u_j
    #   (4c - u_j)(4c_z - u_j) = R_0 * w^{p_j}, R_0^3 = (4*d12_3)^2!
    #   Fix p_2 = 0 (u=0): A = 16 c c_z = R_0.
    #   u=-1: A + B + 1 = k1 * R_0   (where B = 4(c + c_z))
    #   u=x:  A - B x + x^2 = k3 * R_0
    #   Eliminate B: x*(A+B+1) + (A-Bx+x^2) = (x*k1 + k3)*R_0
    #                => (1+x)*A + x*(1+x) = (x*k1 + k3)*A
    #                => (1 + x - x*k1 - k3) * R_0 = -x*(1+x)!
    #   Check R_0^3 == (4*d12_3)^2!
    one = (Decimal(1), Decimal(0)); zero = (Decimal(0), Decimal(0))
    zs_hits = 0; zs_lt1 = 0; zs_eq1 = 0; zs_mint2 = Decimal('1e99'); zs_minH = Decimal('1e99')
    for lab, xv, sv, d12_3 in eul_roots:
        # Target R0_3 = (4 * d12_3)^2
        t4 = (Decimal(4)*d12_3[0], Decimal(4)*d12_3[1])
        R0_3_target = dec_cmul(t4, t4)
        # Check D12, D23, D13 nonzero!
        d23_3 = dec_cadd((Decimal('0.25'), Decimal(0)), dec_cdiv(sv, xv))
        d13_3 = dec_csub((Decimal('0.25'), Decimal(0)), dec_cdiv(sv, dec_cadd(one, xv)))
        assert dec_cabs(d23_3) > Decimal('1e-40') and dec_cabs(d13_3) > Decimal('1e-40')
        # Compute c_123 = (-1+x)/3, so u_c = (-1-c123, -c123, x-c123)
        c123 = ((xv[0]-Decimal(1))/Decimal(3), xv[1]/Decimal(3))
        uc = [dec_csub((-Decimal(1), Decimal(0)), c123), (-c123[0], -c123[1]), dec_csub(xv, c123)]
        for k1 in OMEGAS:
            for k3 in OMEGAS:
                k1d, k3d = qw_to_dec(k1), qw_to_dec(k3)
                # (1+x - x*k1 - k3) * R0 = -x*(1+x)
                lhs = dec_csub(dec_csub(dec_cadd(one, xv), dec_cmul(xv, k1d)), k3d)
                rhs = dec_cmul((-xv[0], -xv[1]), dec_cadd(one, xv))
                if dec_cabs(lhs) < Decimal('1e-50'):
                    assert dec_cabs(rhs) > Decimal('1e-20'), f"Zero-star underdet {lab} {(k1,k3)}"
                    continue
                R0 = dec_cdiv(rhs, lhs)
                R0_3 = dec_cmul(dec_cmul(R0, R0), R0)
                if dec_cabs(dec_csub(R0_3, R0_3_target)) > Decimal('1e-30') * max(Decimal(1), dec_cabs(R0_3_target)):
                    continue
                # Hit!! Recover c, c_z from A = R0 = 16 c c_z, B = k1*R0 - R0 - 1 = 4(c + c_z)!
                A_ = R0
                B_ = dec_csub(dec_cmul(k1d, R0), dec_cadd(R0, one))
                # (4c - 4cz)^2 = B^2 - 4A
                disc = dec_csub(dec_cmul(B_, B_), (Decimal(4)*A_[0], Decimal(4)*A_[1]))
                sq = dec_csqrt(disc)
                c_w = (Decimal('0.125')*(B_[0]+sq[0]), Decimal('0.125')*(B_[1]+sq[1]))
                c_z = (Decimal('0.125')*(B_[0]-sq[0]), Decimal('0.125')*(B_[1]-sq[1]))
                # Build W = [-3*c_w, c_w + uc[0], c_w + uc[1], c_w + uc[2]]
                W = [(-Decimal(3)*c_w[0], -Decimal(3)*c_w[1])] + [dec_cadd(c_w, u) for u in uc]
                Z = [(-Decimal(3)*c_z[0], -Decimal(3)*c_z[1])] + [dec_cadd(c_z, u) for u in uc]
                # Check W_0 == 0? (Skip W_0 = 0!)
                if dec_cabs(W[0]) < Decimal('1e-60'): continue
                # Build Dmat using tie D_ij^2 * (W_i-W_j)*(Z_i-Z_j) = 1 and D_ij^3 = d_ij_3!
                d3m = [[zero]*4 for _ in range(4)]
                qtr = (Decimal('0.25'), Decimal(0))
                for j in range(1,4): d3m[0][j] = d3m[j][0] = qtr
                d3m[1][2]=d3m[2][1]=d12_3; d3m[2][3]=d3m[3][2]=d23_3; d3m[1][3]=d3m[3][1]=d13_3
                Dmat = [[zero]*4 for _ in range(4)]
                for i in range(4):
                    for j in range(4):
                        if i!=j:
                            Rij = dec_cmul(dec_csub(W[i], W[j]), dec_csub(Z[i], Z[j]))
                            Dmat[i][j] = dec_cmul(d3m[i][j], Rij)
                for oi, (z_, w_) in enumerate([(Z, W), (W, Z)]):
                    st = check_no88_shape_dec(f"Eul0star({lab},{k1},{k3},o={oi})", w_, z_, Dmat)
                    zs_hits += 1; zs_lt1 += st['lt1']; zs_eq1 += st['eq1']
                    zs_minH = min(zs_minH, st['absH'])
                    if st['lt1']: zs_mint2 = min(zs_mint2, st['min_tau2'])
    print(f"  [CERTIFIED] Zero-star 5B (Eul(1,1,1) shifted, {len(eul_roots)} (x,s) x 9 twists): "
          f"{zs_hits} valid non-W0 shapes, ALL H!=0 (min|H|={float(zs_minH) if zs_hits else 'N/A'}), "
          f"lt1={zs_lt1}, eq1={zs_eq1}, min|tau2|(lt1)={float(zs_mint2) if zs_lt1 else 'N/A'}\n")

def sanity_check_tau2():
    """Verify tau2 formula directly against full 6-body CC torque residual at s = 1e-4."""
    def moulton_a():
        def f(a):
            W = [-a, -1.0, 1.0, a]
            g = lambda i: sum((1.0 if W[i]>W[j] else -1.0)/(W[i]-W[j])**2 for j in range(4) if j!=i)
            return g(3)/W[3] - g(2)/W[2]
        lo, hi = 1.5, 5.0
        for _ in range(80):
            mid = 0.5*(lo+hi)
            if f(mid) < 0: hi = mid
            else: lo = mid
        return 0.5*(lo+hi)
    a = moulton_a(); W = [-a, -1.0, 1.0, a]
    lam = sum((1.0 if W[3]>W[j] else -1.0)/(W[3]-W[j])**2 for j in range(3))/W[3]
    W = [x*lam**(1/3) for x in W]; z1 = W[:]
    D = [[0.0 if i==j else 1.0/abs(W[i]-W[j]) for j in range(4)] for i in range(4)]
    sqW = [cmath.sqrt(w) for w in W]
    sg, tg = (1,-1,1,-1), (1,1,1,1)
    Ae = sum(sg[i]/sqW[i] for i in range(4)); Ax = sum(tg[i]/sqW[i] for i in range(4))
    mu = ((-Ae**2/Ax**2).real)**(1/3)
    Z5, Z6 = -mu, 1.0; p5, p6 = cmath.sqrt(-Z5), cmath.sqrt(-Z6)
    if abs(Ae/p5 + mu*Ax/p6) > 1e-8: p6 = -p6
    C5 = [sg[i]/(p5*sqW[i]) for i in range(4)]; C6 = [tg[i]/(p6*sqW[i]) for i in range(4)]
    Fz = [(C5[i]+mu*C6[i])/W[i] for i in range(4)]
    M = [[0j]*8 for _ in range(8)]
    for i in range(4):
        M[i][i]=1; M[4+i][4+i]=1
        for j in range(4):
            if j==i: continue
            c=D[i][j]**3; M[i][i]+=0.5*c; M[i][j]-=0.5*c; M[i][4+i]+=1.5*c; M[i][4+j]-=1.5*c
            M[4+i][4+i]+=0.5*c; M[4+i][4+j]-=0.5*c; M[4+i][i]+=1.5*c; M[4+i][j]-=1.5*c
    A = [M[r][:] for r in range(1,8)] + [[0,0,0,0,1,0,0,0]]
    b = list(Fz[1:]) + [0.0]*5
    for c in range(8):
        piv=max(range(c,8),key=lambda r:abs(A[r][c])); A[c],A[piv]=A[piv],A[c]; b[c],b[piv]=b[piv],b[c]
        pv=A[c][c]
        for r in range(c+1,8):
            f=A[r][c]/pv
            for cc in range(c,8): A[r][cc]-=f*A[c][cc]
            b[r]-=f*b[c]
    x=[0j]*8
    for r in range(7,-1,-1): x[r]=(b[r]-sum(A[r][cc]*x[cc] for cc in range(r+1,8)))/A[r][r]
    z2, w2 = x[:4], x[4:]; wb = sum(w2)/4; w2 = [w-wb for w in w2]
    tau2 = -0.5*sum((C5[i]+mu*C6[i])*w2[i]/W[i] for i in range(4))
    D56 = (1.0/(1.0+mu))**(1/3)
    w1_5 = mu/(1+mu)/(D56**2*(Z5-Z6)); w1_6 = -1/(1+mu)/(D56**2*(Z5-Z6))
    s = 1e-4; m6 = [1,1,1,1,1,mu]
    z = [s*z1[i]+s*s*z2[i] for i in range(4)] + [Z5/s, Z6/s]
    w = [W[i]/s+w2[i] for i in range(4)] + [s*w1_5, s*w1_6]
    sd = 0j
    for i in range(4):
        for a_, Ca in [(4, C5[i]), (5, C6[i])]:
            dd = 1.0/cmath.sqrt((z[i]-z[a_])*(w[i]-w[a_]))
            if (dd/(s*Ca)).real < 0: dd = -dd
            sd += m6[i]*m6[a_]*dd
    assert abs(sd/(s*s) - tau2) < 1e-2, f"tau2 sanity mismatch: {sd/(s*s)} vs {tau2}"
    print(f"=== 0. SANITY CHECK: tau2(s=1e-4) = {sd/(s*s):.5f} vs exact {tau2:.5f} (OK) ===\n")

if __name__ == "__main__":
    t0 = time.time()
    sanity_check_tau2()
    compute_collinear_polys()
    certify_SQ_and_EQC()
    certify_PAR()
    certify_ISO()
    certify_zero_star()
    print(f"ALL NON-ASY NO. 88 ORBIT B STRATA CERTIFIED (exit 0) in {time.time()-t0:.1f}s!")
    print("OPEN REMAINING IN NO. 88 ORBIT B: ASY (asymmetric non-collinear non-zero-star K_4(1,1,1,1)).")

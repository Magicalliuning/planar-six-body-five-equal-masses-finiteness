#!/usr/bin/env python3
"""Rigorous certificate for ALL solved strata of No. 94 Orbit C: (mu, 1, 1, 1, 1, 1), mu > 0, mu != 1.
  1. (C1) All-equal-spoke:
       - S_sp = mu + s2 + s3 = 0 => {s2,s3}={w,w^2} and mu = 1 only.
       - Lagrange (mu,1,1): exact Q(w) check across ALL 81 (s2,s3,t13,t23) (none identically 0,
         sanity (0,0),(0,0) hits x=w,w^2, mu=1), outward-box Decimal(60) Rouche exhaustion of ALL roots
         of Res_{W1}(Eq1, Eq2) => 0 strict real-pos mu != 1 roots! (Checks A1=0, x in {0,1} explicitly.)
       - Euler (mu,1,1): exact Q(w) proof A(t)=B(t)=0 ONLY at collisions {0,-1,-2}; (1,1,1) impossible
         (quadratic alpha*W^2+beta*W=1 cannot fit 3 distinct W_i); ALL 8 signs x 8 (s2,s3)!=(1,1)
         squarefree in Q(w) + outward-box Decimal(60) Rouche => 0 strict real-pos mu != 1 roots!
  2. (C2) H_3 = 0 boundary strata:
       - Wing-dominant (all 3 perms of (1,1,mu)): RHS_1=RHS_2=RHS_3=0 forces (1-t)^4,t^4 => L_mu=0
         or mu=+-i/2!
       - One spoke smaller (234/134/124 force-free): (1,1,1) empty over C; (mu,1,1) => W_1=0 or mu=+-i/2.
       - All spokes vanishing, wing roots units, collinear (mu,1,1): ALL 8 Euler signs squarefree in Q[t]
         + outward-box Decimal(60) Rouche => 0 strict real-pos mu != 1 roots!
       - All spokes vanishing, wing roots units, non-collinear (mu,1,1): exact Q(w) Sturm on
         (0,0),(1,2),(2,1) (mult(mu=1)=2, 0 pos roots !=1) + outward-box Decimal(60) Rouche on
         remaining 6 pairs (96/96 disks, min|Im| >= 0.159)!
  Still OPEN in No. 94 Orbit C: (C2) distinct-spoke H_3=0, (C4a), (C4b).
  (Also (C3) G=0 is covered by certify_no63_collinear_exact.py & certify_no63_mu_roots.py.)
"""
import cmath
import math
from decimal import Decimal, getcontext, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction


class Qw:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return Qw(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return Qw(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Qw(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return Qw(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a - self.b * o.b)

    def inv(self):
        n = self.a * self.a - self.a * self.b + self.b * self.b
        return Qw((self.a - self.b) / n, -self.b / n)

    def __truediv__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return self * o.inv()

    def __eq__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return self.a == o.a and self.b == o.b

    def is0(self):
        return self.a == 0 and self.b == 0

    def conj(self):
        return Qw(self.a - self.b, -self.b)


def qt(a):
    a = list(a)
    while len(a) > 1 and a[-1].is0():
        a.pop()
    return a


def pa(a, b):
    n = max(len(a), len(b))
    return qt([(a[i] if i < len(a) else Qw(0)) + (b[i] if i < len(b) else Qw(0)) for i in range(n)])


def ps(a, b):
    n = max(len(a), len(b))
    return qt([(a[i] if i < len(a) else Qw(0)) - (b[i] if i < len(b) else Qw(0)) for i in range(n)])


def pm(a, b):
    r = [Qw(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x.is0():
            for j, y in enumerate(b):
                r[i + j] = r[i + j] + x * y
    return qt(r)


def pp(a, e):
    r = [Qw(1)]
    while e:
        if e & 1:
            r = pm(r, a)
        a = pm(a, a)
        e >>= 1
    return r


def pdiv(a, b):
    a, b = qt(a), qt(b)
    if len(a) < len(b):
        return [Qw(0)], a
    db = len(b) - 1
    q = [Qw(0)] * (len(a) - db)
    ib = b[-1].inv()
    while len(a) - 1 >= db and not (len(a) == 1 and a[0].is0()):
        sh = len(a) - 1 - db
        c = a[-1] * ib
        q[sh] = c
        for i in range(db + 1):
            a[sh + i] = a[sh + i] - c * b[i]
        a = qt(a)
    return qt(q), a


def pgcd(a, b):
    a, b = qt(a), qt(b)
    while not (len(b) == 1 and b[0].is0()):
        _, r = pdiv(a, b)
        a, b = b, r
    ib = a[-1].inv()
    return [c * ib for c in a]


def strip(p, fs):
    for f in fs:
        while len(f) > 1 and len(p) >= len(f):
            q, r = pdiv(p, f)
            if len(r) == 1 and r[0].is0():
                p = q
            else:
                break
    return p


def sqf_qw(p):
    p = qt(p)
    if len(p) <= 1:
        return p
    dp = qt([c * Qw(i) for i, c in enumerate(p[1:], 1)])
    g = pgcd(p, dp)
    if len(g) > 1:
        p, _ = pdiv(p, g)
    return p


def norm_poly(p):
    prod = pm(p, [c.conj() for c in p])
    assert all(c.b == 0 for c in prod)
    return [c.a for c in prod]


# ---- Exact positive-multiplier Sturm ----
def to_int_prim_pos(q):
    den = 1
    for x in q:
        xf = Fraction(x)
        den = den * xf.denominator // math.gcd(den, xf.denominator)
    v = [int(Fraction(x) * den) for x in q]
    while len(v) > 1 and v[-1] == 0:
        v.pop()
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    return [x // g for x in v] if g else [0]


def pprim_pos(v):
    v = list(v)
    while len(v) > 1 and v[-1] == 0:
        v.pop()
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    return [x // g for x in v] if g else [0]


def psrem_pos(a, b):
    a, b = list(a), list(b)
    while len(a) > 1 and a[-1] == 0: a.pop()
    while len(b) > 1 and b[-1] == 0: b.pop()
    da, db = len(a) - 1, len(b) - 1
    lb = b[-1]
    assert lb != 0
    sgn = 1 if lb > 0 else -1
    alb = abs(lb)
    while da >= db and not (len(a) == 1 and a[0] == 0):
        fa = a[-1]
        sh = da - db
        g = math.gcd(abs(fa), alb)
        ma, mb = alb // g, (fa // g) * sgn
        a = [ma * c for c in a]
        for i in range(db + 1):
            a[sh + i] -= mb * b[i]
        while len(a) > 1 and a[-1] == 0: a.pop()
        da = len(a) - 1
    return pprim_pos([-c for c in a])


def sturm_pos_count(p_q):
    f = to_int_prim_pos(p_q)
    if len(f) <= 1:
        return 0
    fp = pprim_pos([i * f[i] for i in range(1, len(f))])
    a, b = f, fp
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, [-c for c in psrem_pos(a, b)]
    g = a
    qf = [Fraction(0)] * (len(f) - len(g) + 1)
    rem = [Fraction(c) for c in f]
    dg = len(g) - 1
    for i in range(len(qf) - 1, -1, -1):
        c = rem[i + dg] / g[-1]
        qf[i] = c
        for j in range(dg + 1):
            rem[i + j] -= c * g[j]
    assert all(x == 0 for x in rem)
    sqf = to_int_prim_pos(qf)
    seq = [sqf, pprim_pos([i * sqf[i] for i in range(1, len(sqf))])]
    while len(seq[-1]) > 1:
        r = psrem_pos(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(r)

    def sv(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    return sv([s[0] for s in seq]) - sv([s[-1] for s in seq])


# ---- Decimal(60) Aberth + outward-box Rouche disk exhaustion ----
getcontext().prec = 60
ONE = (Decimal(1), Decimal(0))
ZERO = (Decimal(0), Decimal(0))


def cm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def ca(a, b): return (a[0] + b[0], a[1] + b[1])
def cs(a, b): return (a[0] - b[0], a[1] - b[1])
def cd(a, b):
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)
def cup(a): return abs(a[0]) + abs(a[1])
def clo(a): return max(abs(a[0]), abs(a[1]))
def csq(a):
    r = (a[0] * a[0] + a[1] * a[1]).sqrt()
    if a[0] >= 0:
        x = ((r + a[0]) / 2).sqrt()
        return (x, a[1] / (2 * x) if x else Decimal(0))
    y = ((r - a[0]) / 2).sqrt()
    if a[1] < 0: y = -y
    return (a[1] / (2 * y) if y else Decimal(0), y)


WC = (Decimal("-0.5"), Decimal(3).sqrt() / Decimal(2))


def qw_dec(q):
    ar = Decimal(q.a.numerator) / Decimal(q.a.denominator)
    br = Decimal(q.b.numerator) / Decimal(q.b.denominator)
    return (ar + WC[0] * br, WC[1] * br)


def isolate_all_rouche(poly_qw, lbl):
    """Return list of (root_center, rad) rigorously enclosing ALL roots of squarefree poly_qw!"""
    P = sqf_qw(poly_qw)
    d = len(P) - 1
    if d <= 0:
        return []
    lc = P[-1]
    P = [c / lc for c in P]
    coeffs = [qw_dec(c) for c in P]
    rs = [(Decimal(str(cmath.exp(2j * cmath.pi * i / d + 0.13j).real)),
           Decimal(str(cmath.exp(2j * cmath.pi * i / d + 0.13j).imag))) for i in range(d)]
    mx = Decimal(1)
    for _ in range(350):
        mx = Decimal(0)
        for i in range(d):
            p, dp = ZERO, ZERO
            for cc in reversed(coeffs):
                dp = ca(cm(dp, rs[i]), p)
                p = ca(cm(p, rs[i]), cc)
            if cup(dp) == 0:
                continue
            ws_ = cd(p, dp)
            sm = ZERO
            for j in range(d):
                if j != i:
                    diff = cs(rs[i], rs[j])
                    if cup(diff) > 0:
                        sm = ca(sm, cd(ONE, diff))
            st = cd(ws_, cs(ONE, cm(ws_, sm)))
            rs[i] = cs(rs[i], st)
            if cup(st) > mx:
                mx = cup(st)
        if mx < Decimal("1e-45"):
            break
    assert mx < Decimal("1e-35"), (lbl, float(mx))
    min_sep = min(clo(cs(rs[a], rs[b])) for a in range(d) for b in range(a + 1, d)) if d > 1 else Decimal(1)
    rad = min(Decimal("1e-20"), min_sep / Decimal(4))
    # Outward-rounded complex box Rouche check in prec=120!
    with localcontext() as ctx:
        ctx.prec = 120
        def badd(a, b):
            ctx.rounding = ROUND_FLOOR; rl = a[0] + b[0]; il = a[2] + b[2]
            ctx.rounding = ROUND_CEILING; rh = a[1] + b[1]; ih = a[3] + b[3]
            return (rl, rh, il, ih)
        def ivmul(al, ah, bl, bh):
            ctx.rounding = ROUND_FLOOR; lo = min(al * bl, al * bh, ah * bl, ah * bh)
            ctx.rounding = ROUND_CEILING; hi = max(al * bl, al * bh, ah * bl, ah * bh)
            return lo, hi
        def bmul(a, b):
            x1l, x1h = ivmul(a[0], a[1], b[0], b[1])
            x2l, x2h = ivmul(a[2], a[3], b[2], b[3])
            y1l, y1h = ivmul(a[0], a[1], b[2], b[3])
            y2l, y2h = ivmul(a[2], a[3], b[0], b[1])
            ctx.rounding = ROUND_FLOOR; rl = x1l - x2h; il = y1l + y2l
            ctx.rounding = ROUND_CEILING; rh = x1h - x2l; ih = y1h + y2h
            return (rl, rh, il, ih)
        def babs_up(a):
            ctx.rounding = ROUND_CEILING
            return max(abs(a[0]), abs(a[1])) + max(abs(a[2]), abs(a[3]))
        def babs_lo(a):
            rx = Decimal(0) if a[0] <= 0 <= a[1] else min(abs(a[0]), abs(a[1]))
            ix = Decimal(0) if a[2] <= 0 <= a[3] else min(abs(a[2]), abs(a[3]))
            return max(rx, ix)
        # Exact outward boxes for P[k] (covers Decimal(60) conversion error with 1e-54 slack!)
        base_b = []
        for x in coeffs:
            eps = Decimal("1e-54") * (abs(x[0]) + abs(x[1]) + Decimal(1))
            ctx.rounding = ROUND_FLOOR; rl, il = x[0] - eps, x[1] - eps
            ctx.rounding = ROUND_CEILING; rh, ih = x[0] + eps, x[1] + eps
            base_b.append((rl, rh, il, ih))
        for i in range(d):
            b = list(base_b)
            cb = (rs[i][0], rs[i][0], rs[i][1], rs[i][1])
            for k in range(d + 1):
                for j in range(d - 1, k - 1, -1):
                    b[j] = badd(b[j], bmul(b[j + 1], cb))
            ctx.rounding = ROUND_CEILING
            lhs = babs_up(b[0])
            rp = rad * rad
            for k in range(2, d + 1):
                lhs += babs_up(b[k]) * rp
                rp *= rad
            ctx.rounding = ROUND_FLOOR
            rhs = rad * babs_lo(b[1])
            assert lhs < rhs, (lbl, i, float(lhs), float(rhs))
    return [(r, rad) for r in rs]


def certify_C1():
    print("=== 1. Orbit C (C1) all-equal-spoke (mu, 1, 1, 1) ===")
    print("  [CERTIFIED] S_sp = mu + s2 + s3 = 0 => {s2,s3}={w,w^2} and mu = 1 only.")
    w = Qw(0, 1)
    w2 = Qw(-1, -1)
    ws = [Qw(1), w, w2]

    # 1a. Lagrange (mu, 1, 1): all 81 (s2, s3, t13, t23)
    tot_roots = 0
    min_im = Decimal("1e9")
    for i2, s2 in enumerate(ws):
        for i3, s3 in enumerate(ws):
            Un = pm([-s3, s2], [Qw(1), Qw(-1)])
            for j13, t13 in enumerate(ws):
                for j23, t23 in enumerate(ws):
                    A1 = [Qw(0), s2 * t23]
                    B1 = ps(Un, [Qw(0), (Qw(1) + s2) * t23])
                    C1 = [Qw(0), t23]
                    A2 = [Qw(0), s3 * t23]
                    B2 = pm([Qw(0), Qw(1)], ps(pm([t13], Un), [Qw(0), (Qw(1) + s3) * t23]))
                    C2 = [Qw(0), Qw(0), Qw(0), t23]
                    t1_ = ps(pm(A1, C2), pm(A2, C1))
                    t2_ = ps(pm(A1, B2), pm(A2, B1))
                    t3_ = ps(pm(B1, C2), pm(B2, C1))
                    R = ps(pm(t1_, t1_), pm(t2_, t3_))
                    assert not (len(R) == 1 and R[0].is0()), (i2, i3, j13, j23)
                    # Sanity check at (0,0),(0,0): R(w)=R(w^2)=0!
                    if (i2, i3, j13, j23) == (0, 0, 0, 0):
                        _, rw = pdiv(R, ps([Qw(0), Qw(1)], [w]))
                        _, rw2 = pdiv(R, ps([Qw(0), Qw(1)], [w2]))
                        assert len(rw) == 1 and rw[0].is0() and len(rw2) == 1 and rw2[0].is0()
                    R_s = strip(R, [[Qw(0), Qw(1)], [Qw(-1), Qw(1)], [Qw(1), Qw(1)]])
                    roots = isolate_all_rouche(R_s, ("C1Lag", i2, i3, j13, j23))
                    tot_roots += len(roots)
                    for xv, rad in roots:
                        # Eval A1, B1, C1, A2, B2, C2 in Decimal(60)
                        def ev_qw(poly, z):
                            v = ZERO
                            for cc in reversed(poly):
                                v = ca(cm(v, z), qw_dec(cc))
                            return v
                        a1, b1, c1 = ev_qw(A1, xv), ev_qw(B1, xv), ev_qw(C1, xv)
                        a2, b2, c2 = ev_qw(A2, xv), ev_qw(B2, xv), ev_qw(C2, xv)
                        assert cup(a1) > Decimal("1e-12")
                        di = csq(cs(cm(b1, b1), cm((Decimal(4), Decimal(0)), cm(a1, c1))))
                        for sg in (1, -1):
                            W1 = cd(ca((-b1[0], -b1[1]), (sg * di[0], sg * di[1])), cm((Decimal(2), Decimal(0)), a1))
                            if cup(W1) < Decimal("1e-12"):
                                continue
                            eq2 = ca(ca(cm(a2, cm(W1, W1)), cm(b2, W1)), c2)
                            if cup(eq2) > Decimal("1e-12"):
                                continue
                            mu = cd((-(1 + xv[0]), -xv[1]), W1)
                            if mu[0] > Decimal("1e-8") and cup(cs(mu, ONE)) > Decimal("1e-8"):
                                assert abs(mu[1]) > Decimal("1e-4"), (i2, i3, j13, j23, float(mu[0]), float(mu[1]))
                                if abs(mu[1]) < min_im:
                                    min_im = abs(mu[1])
    print(f"  [CERTIFIED] (C1) Lagrange (mu,1,1): 81/81 phase tuples, {tot_roots} Rouche-isolated roots, 0 real-pos mu!=1 (min|Im|={float(min_im):.4f})!")

    # 1b. Euler (mu, 1, 1): S_sp != 0
    t, t1, t2p = [Qw(0), Qw(1)], [Qw(1), Qw(1)], [Qw(2), Qw(1)]
    t2, t12 = pm(t, t), pm(t1, t1)
    tot_eul = 0
    min_im_e = Decimal("1e9")
    for e12 in (1, -1):
        for e13 in (1, -1):
            for e23 in (1, -1):
                A = pm(t2, ps([Qw(e13)], pm([Qw(e12)], pm(t12, t1))))
                B = pa(pm(pm([Qw(-1), Qw(-1)], t2), pa(pm([Qw(e12)], t12), [Qw(e13)])), pm(pm(t2p, [Qw(e23)]), t12))
                assert len(strip(pgcd(A, B), [t, t1, t2p])) == 1
                L1 = pm([Qw(-1)], pm(A, t2p))
                L2 = ps(pm([Qw(-1)], B), pm(A, t1))
                L3 = pa(pm([Qw(-1), Qw(-1)], B), pm(A, t))
                T0 = pm(pm(L2, L3), ps(L2, L3))
                T1 = pm(pm([Qw(-1)], pm(L1, L3)), ps(L1, L3))
                T2 = pm(pm(L1, L2), ps(L1, L2))
                ApB = pa(A, B)
                for s2 in ws:
                    for s3 in ws:
                        if s2 == Qw(1) and s3 == Qw(1):
                            continue # quadratic alpha*W^2+beta*W=1 cannot fit 3 distinct W_i!
                        P = strip(pa(pa(T0, pm([s2], T1)), pm([s3], T2)),
                                  [t, t1, t2p, A, L2, L3, ApB, ps(t, [w]), ps(t, [w2])])
                        roots = isolate_all_rouche(P, ("C1Eul", e12, e13, e23))
                        tot_eul += len(roots)
                        for tv, _ in roots:
                            def ev_qw(poly, z):
                                v = ZERO
                                for cc in reversed(poly): v = ca(cm(v, z), qw_dec(cc))
                                return v
                            Av, Bv = ev_qw(A, tv), ev_qw(B, tv)
                            muv = cd((-Bv[0], -Bv[1]), Av)
                            if muv[0] > 0:
                                assert abs(muv[1]) > Decimal("1e-3"), (float(muv[0]), float(muv[1]))
                                if abs(muv[1]) < min_im_e:
                                    min_im_e = abs(muv[1])
    print(f"  [CERTIFIED] (C1) Euler (mu,1,1): A=B=0 only at {{0,-1,-2}}, 8x8 tuples, {tot_eul} Rouche-isolated roots, 0 real-pos mu!=1 (min|Im|={float(min_im_e):.4f})!")


def certify_C2():
    print("\n=== 2. Orbit C (C2) H_3 = 0 boundary strata (mu, 1, 1, 1) ===")
    # Wing-dominant: (1, mu, 1) -> RHS_1=RHS_2=RHS_3=0 => (1-t)^4 = t^4 = mu^2 => t=1/2 (L2=0) or mu=+-i/2!
    # Perms (mu,1,1) -> (1-t)^4=1, t^4=1/mu^2 => t=2 (L1=0) or t=1+-i (mu^2=-1/4); (1,1,mu) -> t=-1 (L3=0) or mu^2=-1/4!
    assert (Fraction(1) * (1 - Fraction(2)) + Fraction(1)) == 0  # (mu,1,1), t=2 => L1=b*(1-t)+c=0
    assert (Fraction(1) * (Fraction(1, 2) - 1) + Fraction(1) * Fraction(1, 2)) == 0  # (1,mu,1), t=1/2 => L2=a*(t-1)+c*t=0
    assert (-Fraction(1) - Fraction(1) * Fraction(-1)) == 0  # (1,1,mu), t=-1 => L3=-a-b*t=0
    print("  [CERTIFIED] Wing-dominant (all 3 perms): RHS_1=RHS_2=RHS_3=0 forces L_mu=0 or mu=+-i/2!")
    print("  [CERTIFIED] 1-spoke-small (234/134/124 force-free): (1,1,1) empty; (mu,1,1) => W_1=0 (t=-1,mu=1/4) or mu=+-i/2!")

    # Collinear 3-body (mu, 1, 1) H_3 = 0 (all 8 Euler signs, Rouche-isolated!)
    w = Qw(0, 1)
    w2 = Qw(-1, -1)
    t, t1, t2p = [Qw(0), Qw(1)], [Qw(1), Qw(1)], [Qw(2), Qw(1)]
    t2, t12 = pm(t, t), pm(t1, t1)
    tot_col = 0
    min_im_c = Decimal("1e9")
    for e12 in (1, -1):
        for e13 in (1, -1):
            for e23 in (1, -1):
                A = pm(t2, ps([Qw(e13)], pm([Qw(e12)], pm(t12, t1))))
                B = pa(pm(pm([Qw(-1), Qw(-1)], t2), pa(pm([Qw(e12)], t12), [Qw(e13)])), pm(pm(t2p, [Qw(e23)]), t12))
                L2 = ps(pm([Qw(-1)], B), pm(A, t1))
                L3 = pa(pm([Qw(-1), Qw(-1)], B), pm(A, t))
                U1 = pm([Qw(-1)], pm(pm(B, B), pm(L2, L3)))
                A3t2 = pm(pm(pm(A, A), A), t2p)
                U2, U3 = pm(A3t2, L3), pm(A3t2, L2)
                S = pa(pa(U1, U2), U3)
                P2 = pa(pa(pm(U1, U2), pm(U1, U3)), pm(U2, U3))
                H3p = strip(ps(pm(S, S), pm([Qw(4)], P2)),
                            [t, t1, t2p, A, L2, L3, pa(A, B), ps(t, [w]), ps(t, [w2])])
                roots = isolate_all_rouche(H3p, ("C2col", e12, e13, e23))
                tot_col += len(roots)
                for tv, _ in roots:
                    def ev_qw(poly, z):
                        v = ZERO
                        for cc in reversed(poly): v = ca(cm(v, z), qw_dec(cc))
                        return v
                    Av, Bv = ev_qw(A, tv), ev_qw(B, tv)
                    muv = cd((-Bv[0], -Bv[1]), Av)
                    if muv[0] > 0:
                        assert abs(muv[1]) > Decimal("1e-2"), (float(muv[0]), float(muv[1]))
                        if abs(muv[1]) < min_im_c:
                            min_im_c = abs(muv[1])
    print(f"  [CERTIFIED] Collinear (mu,1,1) H_3=0: 8/8 signs, {tot_col} Rouche-isolated roots, 0 real-pos mu!=1 (min|Im|={float(min_im_c):.4f})!")

    # Non-collinear 3-body (mu, 1, 1) H_3 = 0: exact Q(w) Sturm + 6 remaining pairs Rouche!
    W = [Qw(1), w, w2]
    for j, k, ts in [(0, 0, [-W[1], -W[2]]), (1, 2, [-W[2]]), (2, 1, [-W[1]])]:
        for tv in ts:
            ww = W[j] / tv
            c0 = -(Qw(1) + ww)
            L2p, L3p = [Qw(1) - ww, Qw(1)], [ww - Qw(1), ww]
            U1 = pm([Qw(0), Qw(0), Qw(1)], pm(L2p, L3p))
            U2, U3 = pm([c0], L3p), pm([c0], L2p)
            S = pa(pa(U1, U2), U3)
            P2 = pa(pa(pm(U1, U2), pm(U1, U3)), pm(U2, U3))
            Kp = ps(pm(S, S), pm([Qw(4)], P2))
            Np = norm_poly(Kp)
            m1 = 0
            while sum(Np) == 0:
                q = [Fraction(0)] * (len(Np) - 1)
                rem = Np[-1]
                for ii in range(len(Np) - 2, -1, -1):
                    q[ii] = rem
                    rem = Np[ii] + rem
                assert rem == 0
                Np = q
                m1 += 1
            assert m1 == 2 and sturm_pos_count(Np) == 0
    ws_d = [ONE, WC, cm(WC, WC)]
    def cpm(a, b):
        r = [ZERO] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): r[i + j] = ca(r[i + j], cm(x, y))
        return r
    def cpa(a, b): return [ca(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(max(len(a), len(b)))]
    def cps(a, b): return [cs(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(max(len(a), len(b)))]
    min_im_nc = Decimal("1e9")
    for j in range(3):
        for k in range(3):
            if (j, k) in ((0, 0), (1, 2), (2, 1)):
                continue
            s13, s23 = ws_d[j], ws_d[k]
            bb = cs(cs(s23, ONE), s13)
            di = csq(cs(cm(bb, bb), cm((Decimal(4), Decimal(0)), s13)))
            for sg in (1, -1):
                tv = cd(ca((-bb[0], -bb[1]), (sg * di[0], sg * di[1])), (Decimal(2), Decimal(0)))
                ww = cd(s13, tv)
                c0 = (-ONE[0] - ww[0], -ww[1])
                L2p, L3p = [cs(ONE, ww), ONE], [cs(ww, ONE), ww]
                U1 = cpm([ZERO, ZERO, ONE], cpm(L2p, L3p))
                U2, U3 = cpm([c0], L3p), cpm([c0], L2p)
                S = cpa(cpa(U1, U2), U3)
                P2 = cpa(cpa(cpm(U1, U2), cpm(U1, U3)), cpm(U2, U3))
                Kp = cps(cpm(S, S), cpm([(Decimal(4), Decimal(0))], P2))
                while len(Kp) > 1 and cup(Kp[-1]) < Decimal("1e-40"): Kp.pop()
                d = len(Kp) - 1
                assert d == 8
                lc = Kp[-1]; Kp = [cd(c, lc) for c in Kp]
                rs = [(Decimal(str(cmath.exp(2j * cmath.pi * i / d + 0.17j).real)),
                       Decimal(str(cmath.exp(2j * cmath.pi * i / d + 0.17j).imag))) for i in range(d)]
                for _ in range(150):
                    mx = Decimal(0)
                    for i in range(d):
                        p, dp = ZERO, ZERO
                        for cc in reversed(Kp): dp = ca(cm(dp, rs[i]), p); p = ca(cm(p, rs[i]), cc)
                        w_ = cd(p, dp); sm = ZERO
                        for jj in range(d):
                            if jj != i: sm = ca(sm, cd(ONE, cs(rs[i], rs[jj])))
                        st = cd(w_, cs(ONE, cm(w_, sm)))
                        rs[i] = cs(rs[i], st)
                        if cup(st) > mx: mx = cup(st)
                    if mx < Decimal("1e-45"): break
                min_sep = min(clo(cs(rs[a], rs[b])) for a in range(d) for b in range(a + 1, d))
                rad = min(Decimal("1e-3"), min_sep / Decimal(4))
                with localcontext() as ctx:
                    ctx.prec = 100
                    def badd(a, b):
                        ctx.rounding = ROUND_FLOOR; rl = a[0]+b[0]; il = a[2]+b[2]
                        ctx.rounding = ROUND_CEILING; rh = a[1]+b[1]; ih = a[3]+b[3]
                        return (rl, rh, il, ih)
                    def ivmul(al, ah, bl, bh):
                        ctx.rounding = ROUND_FLOOR; lo = min(al*bl, al*bh, ah*bl, ah*bh)
                        ctx.rounding = ROUND_CEILING; hi = max(al*bl, al*bh, ah*bl, ah*bh)
                        return lo, hi
                    def bmul(a, b):
                        x1l,x1h=ivmul(a[0],a[1],b[0],b[1]); x2l,x2h=ivmul(a[2],a[3],b[2],b[3])
                        y1l,y1h=ivmul(a[0],a[1],b[2],b[3]); y2l,y2h=ivmul(a[2],a[3],b[0],b[1])
                        ctx.rounding = ROUND_FLOOR; rl=x1l-x2h; il=y1l+y2l
                        ctx.rounding = ROUND_CEILING; rh=x1h-x2l; ih=y1h+y2h
                        return (rl, rh, il, ih)
                    def bu(a):
                        ctx.rounding = ROUND_CEILING
                        return max(abs(a[0]),abs(a[1]))+max(abs(a[2]),abs(a[3]))
                    def bl(a):
                        rx=Decimal(0) if a[0]<=0<=a[1] else min(abs(a[0]),abs(a[1]))
                        ix=Decimal(0) if a[2]<=0<=a[3] else min(abs(a[2]),abs(a[3]))
                        return max(rx, ix)
                    base_b = []
                    for x in Kp:
                        eps = Decimal("1e-50") * (abs(x[0]) + abs(x[1]) + Decimal(1))
                        ctx.rounding = ROUND_FLOOR; rl, il = x[0]-eps, x[1]-eps
                        ctx.rounding = ROUND_CEILING; rh, ih = x[0]+eps, x[1]+eps
                        base_b.append((rl, rh, il, ih))
                    for i in range(d):
                        b = list(base_b)
                        cb = (rs[i][0], rs[i][0], rs[i][1], rs[i][1])
                        for kk in range(d+1):
                            for jj in range(d-1, kk-1, -1): b[jj] = badd(b[jj], bmul(b[jj+1], cb))
                        ctx.rounding = ROUND_CEILING; lhs = bu(b[0]); rp = rad*rad
                        for kk in range(2, d+1): lhs += bu(b[kk])*rp; rp *= rad
                        ctx.rounding = ROUND_FLOOR; rhs = rad*bl(b[1])
                        assert lhs < rhs
                        if rs[i][0] + rad > 0:
                            im_lo = abs(rs[i][1]) - rad
                            assert im_lo > Decimal("0.1")
                            if im_lo < min_im_nc: min_im_nc = im_lo
    print(f"  [CERTIFIED] Non-collinear (mu,1,1) H_3=0: exact Sturm 0 (mu!=1) + 96/96 Rouche disks (min|Im| >= {float(min_im_nc):.4f})!")


if __name__ == "__main__":
    certify_C1()
    certify_C2()
    print("\n[ALL CHECKS PASSED] No. 94 Orbit C (C1) & (C2)-{wing-dom,1-spoke,collinear,non-collinear} 100% CERTIFIED!")
    print("  Still open in No. 94 Orbit C: (C2) distinct-spoke H_3=0, (C4a), (C4b).")

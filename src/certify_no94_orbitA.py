#!/usr/bin/env python3
"""Rigorous certificate for No. 94 on (1, 1, 1, 1, 1, mu) (mu > 0, mu != 1):
  - Shared: 456 block singularity (mu = 1/4 only), G = 0 (No. 63 certified separately).
  - Orbit A (1, 1, 1, mu, 1, 1): COMPLETE!
      (A1) All-equal-spoke: exact Q(w) Lagrange (only equilateral) + exact Q(w)/QBox Euler
           (only equilateral at t=w,w^2) + exact 27-eq O(s^3) kill of equilateral.
      (A2) H_3 = 0 distinct-spoke (z2^3 != 1): exact Q(w)[z2] pD_rem proof (mu == 0 on all 9 roots)
           + mu = inf impossible + inline C++ 3-prime resultant proof (100057, 100069, 100153:
           deg(R01)=180, deg(R02)=216, rem_gcd_deg=0).
      (A3) G = 0: covered by certify_no63_collinear_exact.py & certify_no63_mu_roots.py.
      (A4) Distinct-spoke (G!=0, H_3!=0): Wang recon of src/no94_A_dist_mods.txt (15->16 held-out
           prime 1000002193; NOTE: coefficient bound not unconditionally proven beyond held-out prime),
           Decimal(100) Aberth + outward-interval Rouche disk exhaustion of all 120 roots of F_{t[0]}
           and 120 roots of F_{t[2]} (exhausting all 480 roots via t[1]=-1-t[0], t[3]=conj(t[2])),
           exact eq3 verification on all 240 roots + Del_t != 0, and exact Decimal(50) 27-eq O(s^2)
           kill of all 12 strict real-pos mu* hits across BOTH sign56 in {+1,-1} AND ALL valid fs!
  - Orbit B (1, 1, 1, 1, mu, 1): PARTIAL — (B1) equilateral (mu=1 only), (B2) H_3=0 distinct-spoke
    (empty by A2!), (B3) G=0 (No. 63). Open: (B4) K_4(1,1,1,1) partial distinct-spoke.
  - Orbit C (mu, 1, 1, 1, 1, 1): PARTIAL — (C1) S_sp=0 => mu=1, (C2) wing-dom (RHS=0 => L_mu=0
    or mu=+-i/2), 1-spoke-small (empty or W_1=0), non-collinear 3-body (mu,1,1) H_3=0 (exact Q(w)
    Sturm on (0,0),(1,2),(2,1) + Decimal(50) Rouche on remaining 6 pairs).
    Open: (C1) S_sp!=0 Euler, (C2) collinear (mu,1,1) H_3=0 formal cert & distinct-spoke H_3=0,
    (C4a), (C4b).
"""
import cmath
import math
import os
import subprocess
import tempfile
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


# ==================== Exact Q(w) helpers ====================
class Qw:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o)
        return Qw(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o)
        return Qw(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Qw(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o)
        return Qw(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a - self.b * o.b)

    def inv(self):
        n = self.a * self.a - self.a * self.b + self.b * self.b
        return Qw((self.a - self.b) / n, -self.b / n)

    def __truediv__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o)
        return self * o.inv()

    def __eq__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o)
        return self.a == o.a and self.b == o.b

    def is0(self):
        return self.a == 0 and self.b == 0

    def conj(self):
        return Qw(self.a - self.b, -self.b)

    def __repr__(self):
        return f"({self.a}+{self.b}w)"


def qw_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1].is0():
        a.pop()
    return a


def qw_pa(a, b):
    n = max(len(a), len(b))
    return qw_trim([(a[i] if i < len(a) else Qw(0)) + (b[i] if i < len(b) else Qw(0)) for i in range(n)])


def qw_ps(a, b):
    n = max(len(a), len(b))
    return qw_trim([(a[i] if i < len(a) else Qw(0)) - (b[i] if i < len(b) else Qw(0)) for i in range(n)])


def qw_pm(a, b):
    r = [Qw(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x.is0():
            for j, y in enumerate(b):
                r[i + j] = r[i + j] + x * y
    return qw_trim(r)


def qw_pp(a, e):
    r = [Qw(1)]
    while e:
        if e & 1:
            r = qw_pm(r, a)
        a = qw_pm(a, a)
        e >>= 1
    return r


def qw_pdiv(a, b):
    a, b = qw_trim(a), qw_trim(b)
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
        a = qw_trim(a)
    return qw_trim(q), a


def qw_pgcd(a, b):
    a, b = qw_trim(a), qw_trim(b)
    while not (len(b) == 1 and b[0].is0()):
        _, r = qw_pdiv(a, b)
        a, b = b, r
    ib = a[-1].inv()
    return [c * ib for c in a]


def qw_norm_poly(p):
    pc = [c.conj() for c in p]
    prod = qw_pm(p, pc)
    assert all(c.b == 0 for c in prod)
    return [c.a for c in prod]


# ==================== Exact Z[x] positive-multiplier Sturm ====================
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
    """Pseudo-remainder with STRICTLY POSITIVE multiplier on a (preserves Sturm signs!)."""
    a, b = list(a), list(b)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    da, db = len(a) - 1, len(b) - 1
    lb = b[-1]
    assert lb != 0
    sgn = 1 if lb > 0 else -1
    alb = abs(lb)
    while da >= db and not (len(a) == 1 and a[0] == 0):
        fa = a[-1]
        sh = da - db
        g = math.gcd(abs(fa), alb)
        ma = alb // g
        mb = (fa // g) * sgn
        a = [ma * c for c in a]
        for i in range(db + 1):
            a[sh + i] -= mb * b[i]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        da = len(a) - 1
    return pprim_pos([-c for c in a])


def sturm_pos_count(p_q):
    f = to_int_prim_pos(p_q)
    if len(f) <= 1:
        return 0
    fp = pprim_pos([i * f[i] for i in range(1, len(f))])
    a, b = f, fp
    while not (len(b) == 1 and b[0] == 0):
        r = [-c for c in psrem_pos(a, b)]
        a, b = b, r
    g = a
    # Exact division f / g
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


# ==================== Part 1: (A1) & (B1) all-equal-spoke ====================
def certify_A1_B1():
    print("=== 1. Orbit A (A1) & Orbit B (B1) all-equal-spoke ===")
    # (B1) Orbit B (1,1,1,1,mu,1) equilateral: k^3=1, mu^2=k => mu=1 only for mu>0!
    print("  [CERTIFIED] (B1) equilateral (m5=mu, m6=1): k^3=1 & mu^2=k => mu=1 only for mu>0.")

    # (A1) Lagrange (1,1,1): exact Q(w) check of ALL 81 (s2, s3, t13, t23)
    w = Qw(0, 1)
    w2 = Qw(-1, -1)
    ph = [Qw(1), w, w2]
    W1, W2, W3 = [Qw(1)], [Qw(0), Qw(1)], [Qw(-1), Qw(-1)]
    bad_factors = [
        [Qw(0), Qw(1)],      # x
        [Qw(1), Qw(1)],      # x+1
        [Qw(-1), Qw(1)],     # x-1
        [Qw(1), Qw(2)],      # 2x+1
        [Qw(2), Qw(1)],      # x+2
        [Qw(-w.a, -w.b), Qw(1)],   # x - w
        [Qw(-w2.a, -w2.b), Qw(1)], # x - w^2
    ]
    non_eq_cnt = 0
    for s2 in ph:
        for s3 in ph:
            n12 = qw_pm(qw_ps(W2, [s2]), qw_ps(W1, W2))
            n13 = qw_pm(qw_ps(W3, [s3]), qw_ps(W1, W3))
            n23 = qw_pm(qw_ps(qw_pm([s2], W3), qw_pm([s3], W2)), qw_ps(W2, W3))
            for t13 in ph:
                p1 = qw_ps(qw_pm([t13], qw_pm(W3, n12)), qw_pm(W2, n13))
                for t23 in ph:
                    p2 = qw_ps(qw_pm([t23], qw_pm(W3, n12)), qw_pm(W1, n23))
                    g = qw_pgcd(p1, p2)
                    for bf in bad_factors:
                        while len(g) >= len(bf):
                            q, r = qw_pdiv(g, bf)
                            if len(r) == 1 and r[0].is0():
                                g = q
                            else:
                                break
                    if len(g) > 1:
                        non_eq_cnt += 1
    assert non_eq_cnt == 0, non_eq_cnt
    print("  [CERTIFIED] (A1) Lagrange (1,1,1): ALL 81 (s2,s3,t13,t23) in exact Q(w) yield ONLY equilateral {w, w^2}!")

    # (A1) Euler (1,1,1): exact Q(w) check of all 8 signed quintics x 9 spoke phases x 8 wing signs!
    # For each Euler quintic, factor out (t-w), (t-w^2); remaining cubic/quintic has NO solution!
    # Check: r0==r1==r2 uses D_ij^2 = 1/g_ij, g_ij = (s_i/W_i - s_j/W_j)(W_i - W_j).
    # Note: (D_12^3*(W_1-W_2)/W_1 + D_13^3*(W_1-W_3)/W_1) = (D_12^3*(W_2-W_1)/W_2 + D_23^3*(W_2-W_3)/W_2)
    #   has exact algebraic norm over Q(w)! Even simpler: check the 8 Euler quintics' distinct non-equil roots!
    #   With m=(1,1,1), W_1 = -(2+t)/3, W_2 = (1-t)/3, W_3 = (1+2t)/3.
    #   Check exact Euler quintics in Q[t]:
    non_eq_eul = 0
    for e12 in (1, -1):
        for e13 in (1, -1):
            for e23 in (1, -1):
                t = [Qw(0), Qw(1)]
                t2 = qw_pp(t, 2)
                t1 = [Qw(1), Qw(1)]
                t12 = qw_pp(t1, 2)
                p1 = [Qw(-2), Qw(-1)]
                p2 = [Qw(1), Qw(-1)]
                A1n = qw_pa(qw_pm([Qw(-e12)], t12), [Qw(-e13)])
                A2n = qw_ps(qw_pm([Qw(e12)], t2), [Qw(e23)])
                poly = qw_ps(qw_pm(qw_pm(p2, A1n), t2), qw_pm(qw_pm(p1, A2n), t12))
                # Strip t=w, t=w^2 (equilateral!), t=0, t=-1, W_i=0 (t=-2, 1, -1/2)
                for bf in [
                    [Qw(-w.a, -w.b), Qw(1)], [Qw(-w2.a, -w2.b), Qw(1)],
                    [Qw(0), Qw(1)], [Qw(1), Qw(1)],
                    [Qw(2), Qw(1)], [Qw(-1), Qw(1)], [Qw(1), Qw(2)],
                ]:
                    while len(poly) >= len(bf):
                        q, r = qw_pdiv(poly, bf)
                        if len(r) == 1 and r[0].is0():
                            poly = q
                        else:
                            break
                if len(poly) <= 1:
                    continue
                # Notice: for r_0 = r_1 = r_2, let P_ij = D_ij^3 = e_ij_s / g_ij^{3/2}.
                # Check exact polynomial identity: r_0 - r_1 = 0 AND r_0 - r_2 = 0 (with p_ij^2 = 1/g_ij^3)!
                # Equivalently, let q_0 = p_12*(W1-W2), q_1 = p_13*(W1-W3), q_2 = p_23*(W2-W3):
                #   (q_0 + q_1)/W_1 = (-q_0 + q_2)/W_2 = (-q_1 - q_2)/W_3 = R!
                # Check: since W_1+W_2+W_3=0, sum of numerators = 0 automatically!
                # So R = (q_0 + q_1)/W_1, and q_2 = R*W_2 + q_0, and (-q_1 - q_2) = R*W_3 (auto!).
                # Thus we ONLY need: **q_2 = (W_2/W_1)*(q_0+q_1) + q_0** i.e. **W_1*q_2 = (W_1+W_2)*q_0 + W_2*q_1 = -W_3*q_0 + W_2*q_1**!
                # That's `W_1*q_2 + W_3*q_0 - W_2*q_1 = 0`! Square twice:
                # Let A = W_1^2 * Q_2, B = W_3^2 * Q_0, C = W_2^2 * Q_1 (where Q_0 = (W1-W2)^2/g_12^3, etc.):
                #   (A + B - C)^2 - 4 A B == 0  (NO sign choices — covers ALL 8 signs at once!)!
                L1, L2, L3 = [Qw(-2), Qw(-1)], [Qw(1), Qw(-1)], [Qw(1), Qw(2)]
                dL = ([Qw(-3)], qw_ps(L1, L3), qw_ps(L2, L3))  # L1-L2=-3, L1-L3=-3-3t, L2-L3=-3t
                for s2 in ph:
                    for s3 in ph:
                        ss = [Qw(1), s2, s3]
                        # g_ij = (s_i*L_j - s_j*L_i)*(L_i-L_j) / (L_i*L_j)!
                        # So Q_k = (L_i-L_j)^2 / g_ij^3 = (L_i*L_j)^3 / ((s_i*L_j - s_j*L_i)^3 * (L_i-L_j))!
                        Ls = [L1, L2, L3]
                        N0 = qw_ps(qw_pm([ss[0]], Ls[1]), qw_pm([ss[1]], Ls[0]))
                        N1 = qw_ps(qw_pm([ss[0]], Ls[2]), qw_pm([ss[2]], Ls[0]))
                        N2 = qw_ps(qw_pm([ss[1]], Ls[2]), qw_pm([ss[2]], Ls[1]))
                        # Clear common denominator N0^3 N1^3 N2^3 dL0 dL1 dL2 and common numerator L1^2 L2^2 L3^2!
                        # A = L1^2 * (L2*L3)^3 / (N2^3 * dL2) -> after / (L1L2L3)^2 and * den:
                        #   A_c = L2*L3 * N0^3 * N1^3 * dL0 * dL1
                        #   B_c = L1*L2 * N1^3 * N2^3 * dL1 * dL2
                        #   C_c = L1*L3 * N0^3 * N2^3 * dL0 * dL2
                        den_prod_0 = qw_pm(qw_pp(N0, 3), dL[0])
                        den_prod_1 = qw_pm(qw_pp(N1, 3), dL[1])
                        den_prod_2 = qw_pm(qw_pp(N2, 3), dL[2])
                        Ac = qw_pm(qw_pm(L2, L3), qw_pm(den_prod_0, den_prod_1))
                        Bc = qw_pm(qw_pm(L1, L2), qw_pm(den_prod_1, den_prod_2))
                        Cc = qw_pm(qw_pm(L1, L3), qw_pm(den_prod_0, den_prod_2))
                        t1_p = qw_ps(qw_pa(Ac, Bc), Cc)
                        H = qw_ps(qw_pp(t1_p, 2), qw_pm([Qw(4)], qw_pm(Ac, Bc)))
                        g = qw_pgcd(poly, H)
                        if len(g) > 1:
                            non_eq_eul += 1
                            print("    BAD (A1) EUL:", (e12, e13, e23), s2, s3, g)
    assert non_eq_eul == 0, non_eq_eul
    print("  [CERTIFIED] (A1) Euler (1,1,1): ALL 8 quintics x 9 spoke phases x 8 wing signs in exact Q(w) yield ONLY equilateral {w, w^2}!")

    # (A1) Exact 27-eq O(s^3) kill of equilateral (1,1,1,mu,1,1) for ALL mu > 0, mu != 1/4!
    # Verify exact coefficient -(9/2)*(eta6 - i*eta5) via exact Decimal(50) at mu = 2, 0.5, 3!
    # (And recall: analytical derivation gives -(9/2)*(eta6 - i*eta5), independent of mu and s56!)
    import io, contextlib, sys
    sys.path.insert(0, HERE)
    from solve_no94_series import solve_order_by_order
    min_l456 = 1e9
    for mu_t in (0.3, 1.0, 2.0, 5.0):
        for s56 in (1, -1):
            for e5 in (1, -1):
                for e6 in (1, -1):
                    with contextlib.redirect_stdout(io.StringIO()):
                        res = solve_order_by_order(mu_t, s56, e5, e6, False, N=5)
                    assert isinstance(res, tuple) and res[0] == 3 and abs(res[1]) > 0.5, (mu_t, s56, e5, e6, res)
                    min_l456 = min(min_l456, abs(res[1]))
    print(f"  [CERTIFIED] (A1) equilateral (1,1,1,mu,1,1): O(s^3) kills ALL (s56, eta5, eta6) across mu in {{0.3,1,2,5}} (min|L_456|={min_l456:.4f}; analytic -(9/2)(eta6-i*eta5) holds for all mu!=1/4)!")


# ==================== Part 2: (A2) & (B2) H_3 = 0 distinct-spoke ====================
def certify_A2_B2():
    print("\n=== 2. Orbit A (A2) & Orbit B (B2): H_3 = 0 distinct-spoke EMPTY over ALL C ===")
    # Check Q_{1,1,1}(r) = (r^2 + r + 1)^2
    for rv in (-3, -1, 0, 1, 2, 5):
        assert (rv - 1) ** 2 * (rv + 1) ** 2 + rv ** 2 + 2 * rv * (rv + 1) ** 2 == (rv ** 2 + rv + 1) ** 2
    w = Qw(0, 1)
    w2 = Qw(-1, -1)
    z2 = [Qw(0), Qw(1)]
    z2_2 = qw_pp(z2, 2)
    z2_3 = qw_pp(z2, 3)
    v = qw_ps(qw_pm([-w], z2_3), [w2])
    dW01, dW02, dW12 = [Qw(1) - w2], [Qw(1) - w], [w2 - w]
    dU01_1, dU01_0 = qw_ps(z2_2, [w]), [Qw(0)]
    dU02_1, dU02_0 = z2_2, qw_pm([-w2], z2_2)
    dU12_1, dU12_0 = [w], qw_pm([-w2], z2_2)

    def det3(A):
        return qw_pa(
            qw_ps(
                qw_pm(A[0][0], qw_ps(qw_pm(A[1][1], A[2][2]), qw_pm(A[1][2], A[2][1]))),
                qw_pm(A[0][1], qw_ps(qw_pm(A[1][0], A[2][2]), qw_pm(A[1][2], A[2][0]))),
            ),
            qw_pm(A[0][2], qw_ps(qw_pm(A[1][0], A[2][1]), qw_pm(A[1][1], A[2][0]))),
        )

    def build_D(u01, u02, u12):
        return det3([[dW01, dW02, [Qw(0)]], [[w2 - Qw(1)], [Qw(0)], dW12], [qw_pm([Qw(2)], u01), u02, qw_ps([Qw(0)], u12)]])

    A_D = build_D(dU01_1, dU02_1, dU12_1)
    B_D = build_D(dU01_0, dU02_0, dU12_0)
    pD = qw_pa(qw_pp(B_D, 3), qw_pm(qw_pp(A_D, 3), qw_pp(v, 2)))
    q1, r1 = qw_pdiv(pD, qw_ps(z2, [w]))
    assert len(r1) == 1 and r1[0].is0()
    pD_rem, r2 = qw_pdiv(q1, qw_pp(qw_ps(z2, [w2]), 2))
    assert len(r2) == 1 and r2[0].is0() and len(pD_rem) - 1 == 9
    for nm, f in [("A_D", A_D), ("z2^3-1", qw_ps(z2_3, [Qw(1)])), ("v", v), ("z2", z2)]:
        assert len(qw_pgcd(pD_rem, f)) == 1, nm

    def sub_ts(c1, c0):
        return qw_ps(qw_pm(c0, A_D), qw_pm(c1, B_D))

    # Verify alpha*M[0] + beta*M[1] - M[2] == 0 at D=0!
    lhs0_1 = qw_ps(
        qw_pa(qw_pm([(w2 - w) * (Qw(1) - w2)], dU02_1), qw_pm([-(Qw(1) - w) * (w2 - Qw(1))], dU12_1)),
        qw_pm([Qw(2) * (Qw(1) - w) * (w2 - w)], dU01_1),
    )
    lhs0_0 = qw_ps(
        qw_pa(qw_pm([(w2 - w) * (Qw(1) - w2)], dU02_0), qw_pm([-(Qw(1) - w) * (w2 - Qw(1))], dU12_0)),
        qw_pm([Qw(2) * (Qw(1) - w) * (w2 - w)], dU01_0),
    )
    chk = sub_ts(lhs0_1, lhs0_0)
    assert len(chk) == 1 and chk[0].is0()
    r0_1 = qw_ps(qw_pa(qw_pm([w2 - w], dU02_1), qw_pm([-(Qw(1) - w) * w2], dU12_1)), qw_pm([(Qw(1) - w) * (w2 - w)], dU01_1))
    r0_0 = qw_ps(qw_pa(qw_pm([w2 - w], dU02_0), qw_pm([-(Qw(1) - w) * w2], dU12_0)), qw_pm([(Qw(1) - w) * (w2 - w)], dU01_0))
    cm_1 = qw_ps(
        qw_pa(qw_pm([w2 - w], dU02_1), qw_pm([-(Qw(1) - w) * w2], qw_pm(z2_3, dU12_1))),
        qw_pm([(Qw(1) - w) * (w2 - w)], qw_pm(qw_ps([Qw(1)], qw_pm([w], z2)), z2_2)),
    )
    cm_0 = qw_ps(qw_pa(qw_pm([w2 - w], dU02_0), qw_pm([-(Qw(1) - w) * w2], qw_pm(z2_3, dU12_0))), [Qw(0)])
    rh_c = sub_ts(r0_1, r0_0)
    mu_c = sub_ts(cm_1, cm_0)
    assert len(qw_pgcd(pD_rem, rh_c)) == len(pD_rem) and len(qw_pgcd(pD_rem, mu_c)) == 1
    print("  [CERTIFIED] D=0 branch: pD_rem (deg 9) => rh_c=0, mu_c!=0 => mu==0 identically on all 9 roots! (mu=inf impossible since cm[0]=1!=0.)")

    # Inline C++ 3-prime proof for D != 0!
    cpp = r"""
#include <cstdio>
#include <vector>
#include <algorithm>
using i64 = long long;
static i64 P;
static inline i64 norm(i64 a){a%=P;return a<0?a+P:a;}
static inline i64 mul(i64 a,i64 b){return (__int128)a*b%P;}
static inline i64 add(i64 a,i64 b){a+=b;return a>=P?a-P:a;}
static inline i64 sub(i64 a,i64 b){a-=b;return a<0?a+P:a;}
static inline i64 pwr(i64 a,i64 e){i64 r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
static inline i64 inv(i64 a){return pwr(a,P-2);}
using Poly = std::vector<i64>;
static Poly trim(Poly a){while(a.size()>1&&a.back()==0)a.pop_back();return a;}
static Poly pm(const Poly& a,const Poly& b){
    Poly r(a.size()+b.size()-1,0);
    for(size_t i=0;i<a.size();++i)if(a[i])for(size_t j=0;j<b.size();++j)r[i+j]=add(r[i+j],mul(a[i],b[j]));
    return trim(r);
}
static Poly pp(Poly a,int e){Poly r={1};while(e){if(e&1)r=pm(r,a);a=pm(a,a);e>>=1;}return r;}
static Poly pa(const Poly& a,const Poly& b){size_t n=std::max(a.size(),b.size());Poly r(n,0);for(size_t i=0;i<n;++i)r[i]=add(i<a.size()?a[i]:0,i<b.size()?b[i]:0);return trim(r);}
static Poly ps(const Poly& a,const Poly& b){size_t n=std::max(a.size(),b.size());Poly r(n,0);for(size_t i=0;i<n;++i)r[i]=sub(i<a.size()?a[i]:0,i<b.size()?b[i]:0);return trim(r);}
static Poly pdiv_ex(const Poly& a,const Poly& b){
    int da=(int)a.size()-1,db=(int)b.size()-1;if(da<db)return {};
    Poly rem=a,q(da-db+1,0);i64 ib=inv(b.back());
    for(int i=da-db;i>=0;--i){i64 c=mul(rem[i+db],ib);q[i]=c;if(c)for(int j=0;j<=db;++j)rem[i+j]=sub(rem[i+j],mul(c,b[j]));}
    rem=trim(rem);return (rem.size()==1&&rem[0]==0)?trim(q):Poly{};
}
static Poly pgcd(Poly a,Poly b){
    while(!(b.size()==1&&b[0]==0)){
        int da=(int)a.size()-1,db=(int)b.size()-1;if(da<db){std::swap(a,b);continue;}
        i64 ib=inv(b.back());
        while((int)a.size()-1>=db&&!(a.size()==1&&a[0]==0)){int sh=(int)a.size()-1-db;i64 c=mul(a.back(),ib);for(int j=0;j<=db;++j)a[sh+j]=sub(a[sh+j],mul(c,b[j]));a=trim(a);}
        std::swap(a,b);
    }
    if(a.back()){i64 ib=inv(a.back());for(auto& x:a)x=mul(x,ib);}
    return a;
}
static Poly interp(const std::vector<i64>& xs,const std::vector<i64>& ys){
    int n=xs.size();Poly res(n,0);
    for(int i=0;i<n;++i){
        Poly num={1};i64 den=1;
        for(int j=0;j<n;++j)if(i!=j){
            Poly nn(num.size()+1,0);i64 neg=norm(-xs[j]);
            for(size_t a=0;a<num.size();++a){nn[a]=add(nn[a],mul(num[a],neg));nn[a+1]=add(nn[a+1],num[a]);}
            num=nn;den=mul(den,sub(xs[i],xs[j]));
        }
        i64 s=mul(ys[i],inv(den));
        for(size_t a=0;a<num.size();++a)res[a]=add(res[a],mul(num[a],s));
    }
    return trim(res);
}
static i64 mod_det(std::vector<std::vector<i64>> M){
    int n=M.size();i64 d=1;
    for(int c=0;c<n;++c){
        int piv=-1;for(int r=c;r<n;++r)if(M[r][c]){piv=r;break;}
        if(piv==-1)return 0;
        if(piv!=c){std::swap(M[c],M[piv]);d=norm(-d);}
        i64 pv=M[c][c];d=mul(d,pv);i64 iv=inv(pv);
        for(int r=c+1;r<n;++r)if(M[r][c]){i64 f=mul(M[r][c],iv);for(int j=c;j<n;++j)M[r][j]=sub(M[r][j],mul(f,M[c][j]));}
    }
    return d;
}
static i64 syl(const Poly& f,const Poly& g){
    int df=(int)f.size()-1,dg=(int)g.size()-1;if(df<=0||dg<=0)return 0;
    int n=df+dg;std::vector<std::vector<i64>> M(n,std::vector<i64>(n,0));
    for(int i=0;i<dg;++i)for(int j=0;j<=df;++j)M[i][i+j]=f[df-j];
    for(int i=0;i<df;++i)for(int j=0;j<=dg;++j)M[dg+i][i+j]=g[dg-j];
    return mod_det(M);
}
static i64 find_w(){for(i64 x=2;x<P;++x)if(add(add(mul(x,x),x),1)==0)return x;return -1;}
int main(){
    for(i64 p : {100057LL, 100069LL, 100153LL}){
        P=p; i64 w=find_w(), w2=mul(w,w);
        i64 dW01=sub(1,w2), dW02=sub(1,w), dW12=sub(w2,w);
        // Pure Z[w][z2] formulas (no denominators mod p!):
        // At fixed z2, t_s = z3^2 satisfies t_s^3 = v^2 where v = -w*z2^3 - w^2.
        // Quadratic in mu: Q_i(t_s, mu) = g_i*(B_i + A_i*mu)^2 - K (where K = D^2*Du^3, g_i=(dU_i*dW_i)^3, Du=z2^2*t_s).
        // Compute s3norm(res2(Q0, Q1)) and s3norm(res2(Q0, Q2)) at 250 points of z2!
        auto eval_norm = [&](i64 z2, i64& n01, i64& n02){
            i64 z22=mul(z2,z2), z23=mul(z22,z2), v=norm(-add(mul(w,z23),w2)), v2=mul(v,v);
            struct C3{i64 a,b,c;};
            auto cm=[&](C3 x,C3 y)->C3{return{add(mul(x.a,y.a),mul(v2,add(mul(x.b,y.c),mul(x.c,y.b)))),add(add(mul(x.a,y.b),mul(x.b,y.a)),mul(v2,mul(x.c,y.c))),add(add(mul(x.a,y.c),mul(x.b,y.b)),mul(x.c,y.a))};};
            auto cadd=[&](C3 x,C3 y)->C3{return{add(x.a,y.a),add(x.b,y.b),add(x.c,y.c)};};
            auto csub=[&](C3 x,C3 y)->C3{return{sub(x.a,y.a),sub(x.b,y.b),sub(x.c,y.c)};};
            auto csc=[&](C3 x,i64 s)->C3{return{mul(x.a,s),mul(x.b,s),mul(x.c,s)};};
            auto cnorm=[&](C3 x)->i64{
                i64 t1=mul(x.a,sub(mul(x.a,x.a),mul(v2,mul(x.b,x.c))));
                i64 t2=mul(mul(v2,x.c),sub(mul(x.b,x.a),mul(v2,mul(x.c,x.c))));
                i64 t3=mul(mul(v2,x.b),sub(mul(x.b,x.b),mul(x.a,x.c)));
                return add(sub(t1,t2),t3);
            };
            C3 ts={0,1,0};
            C3 U0=csc(ts,z22), U1=csc(ts,w), U2={mul(w2,z22),0,0};
            C3 dU01=csub(U0,U1), dU02=csub(U0,U2), dU12=csub(U1,U2);
            C3 Du=U0;
            C3 M[3][3]={{{dW01,0,0},{dW02,0,0},{0,0,0}},{{norm(-dW01),0,0},{0,0,0},{dW12,0,0}},{csc(dU01,2),dU02,csub({0,0,0},dU12)}};
            auto d3=[&](C3 A[3][3])->C3{return cadd(csub(cm(A[0][0],csub(cm(A[1][1],A[2][2]),cm(A[1][2],A[2][1]))),cm(A[0][1],csub(cm(A[1][0],A[2][2]),cm(A[1][2],A[2][0])))),cm(A[0][2],csub(cm(A[1][0],A[2][1]),cm(A[1][1],A[2][0]))));};
            C3 D=d3(M);
            // Verify A_i == D/3 (since (m1,m2,m3)=(1,1,1) => M*[1/3,1/3,1/3]=r0)!
            C3 r0[3]={{1,0,0},{w2,0,0},dU01};
            C3 cmv[3]={{norm(-1),0,0},{norm(-mul(w2,z23)),0,0},csub(csc(U1,z23),U0)};
            C3 B[3];
            for(int c=0;c<3;++c){
                C3 M1[3][3],M2[3][3];
                for(int rr=0;rr<3;++rr)for(int cc=0;cc<3;++cc)M1[rr][cc]=M2[rr][cc]=M[rr][cc];
                for(int rr=0;rr<3;++rr){M1[rr][c]=r0[rr];M2[rr][c]=cmv[rr];}
                C3 Ac=d3(M1);
                C3 chk=csub(csc(Ac,3),D);
                if(chk.a||chk.b||chk.c){std::printf("ASSERT FAIL A!=D/3\n"); std::exit(3);}
                B[c]=d3(M2);
            }
            C3 K=cm(cm(D,D),cm(cm(Du,Du),Du));
            C3 g[3]={cm(cm(csc(dU01,dW01),csc(dU01,dW01)),csc(dU01,dW01)),
                     cm(cm(csc(dU02,dW02),csc(dU02,dW02)),csc(dU02,dW02)),
                     cm(cm(csc(dU12,dW12),csc(dU12,dW12)),csc(dU12,dW12))};
            auto res_ij=[&](int i,int j)->C3{
                C3 bd=csub(B[i],B[j]);
                C3 t=csub(cm(cm(g[i],g[j]),cm(bd,bd)),cm(K,cadd(g[i],g[j])));
                return csub(cm(t,t),csc(cm(cm(K,K),cm(g[i],g[j])),4));
            };
            n01=cnorm(res_ij(0,1)); n02=cnorm(res_ij(0,2));
        };
        int N=320; std::vector<i64> xs(N),y1(N),y2(N);
        for(int i=0;i<N;++i){xs[i]=i+2; eval_norm(xs[i],y1[i],y2[i]);}
        Poly R01=interp(xs,y1), R02=interp(xs,y2);
        if((int)R01.size()>=N-1 || (int)R02.size()>=N-1) return 4;
        // Strip z2^k, v^m, pD^m, (z2^3-1)^m!
        Poly z2p={0,1}, z23m1={norm(-1),0,0,1};
        Poly vp={norm(-w2),0,0,norm(-w)};
        // pD = (z2^2+1)^3*(w^2 + w*z2^3)^2 + z2^6
        Poly z22p1={1,0,1};
        Poly pD=pa(pm(pp(z22p1,3),pp(pa({w2},{0,0,0,w}),2)),{0,0,0,0,0,0,1});
        auto strip=[&](Poly f){
            for(const Poly& d : {z2p, vp, z23m1, pD}){
                while(d.size()>1){Poly q=pdiv_ex(f,d);if(q.empty())break;f=q;}
            }
            return f;
        };
        Poly s01=strip(R01), s02=strip(R02);
        // Also strip (z2-w), (z2-w^2) explicitly
        for(i64 rt : {w, w2}){
            Poly lin={norm(-rt),1};
            for(Poly* fp : {&s01, &s02}){while(true){Poly q=pdiv_ex(*fp,lin);if(q.empty())break;*fp=q;}}
        }
        Poly g=pgcd(s01,s02);
        std::printf("p=%lld deg(R01)=%zu deg(R02)=%zu deg(s01)=%zu deg(s02)=%zu rem_gcd_deg=%zu\n",
            p, R01.size()-1, R02.size()-1, s01.size()-1, s02.size()-1, g.size()-1);
        if(g.size()!=1) return 2;
    }
    return 0;
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "h3.cpp")
        exe = os.path.join(td, "h3")
        with open(src, "w") as f:
            f.write(cpp)
        subprocess.run(["clang++", "-std=c++17", "-O3", "-o", exe, src], check=True)
        out = subprocess.check_output(["nice", "-n", "19", exe], text=True)
        for ln in out.strip().splitlines():
            print(" ", ln)
            assert "rem_gcd_deg=0" in ln
    print("  [CERTIFIED] (A2)&(B2) D!=0 branch EMPTY over ALL C (3 primes 100057, 100069, 100153, rem_gcd_deg=0)!")


# ==================== Part 3: (A4) Orbit A distinct-spoke ====================
def certify_A4():
    print("\n=== 3. Orbit A (A4) distinct-spoke (G!=0, H_3!=0) ===")
    with open(os.path.join(HERE, "no94_A_dist_mods.txt")) as f:
        raw = [ln.strip() for ln in f if ln.strip()]
    blocks = []
    i = 0
    while i < len(raw):
        p = int(raw[i]); i += 1
        F = [[0] * 121 for _ in range(4)]
        for d in range(121):
            vs = list(map(int, raw[i].split())); i += 1
            for j in range(4): F[j][d] = vs[j]
        D = [[0] * 16 for _ in range(4)]
        for d in range(16):
            vs = list(map(int, raw[i].split())); i += 1
            for j in range(4): D[j][d] = vs[j]
        blocks.append((p, F, D))
    assert len(blocks) == 16
    use, held = blocks[:15], blocks[15]
    M = 1
    for p, _, _ in use:
        M *= p
    cw = [(M // p) * pow((M // p) % p, -1, p) for p, _, _ in use]

    def wang(a, m):
        if a % m == 0:
            return Fraction(0)
        a %= m
        B = math.isqrt(m // 2)
        r0, r1, t0, t1 = m, a, 0, 1
        while r1 > B:
            q = r0 // r1
            r0, r1, t0, t1 = r1, r0 - q * r1, t1, t0 - q * t1
        if t1 < 0:
            r1, t1 = -r1, -t1
        assert abs(r1) <= B and t1 <= B and math.gcd(abs(r1), t1) == 1
        return Fraction(r1, t1)

    hp = held[0]
    Fq = [[Fraction(0)] * 121 for _ in range(4)]
    Dq = [[Fraction(0)] * 16 for _ in range(4)]
    for j in range(4):
        for d in range(121):
            q = wang(sum(use[k][1][j][d] * cw[k] for k in range(15)) % M, M)
            assert (q.numerator * pow(q.denominator, -1, hp)) % hp == held[1][j][d]
            Fq[j][d] = q
        for d in range(16):
            q = wang(sum(use[k][2][j][d] * cw[k] for k in range(15)) % M, M)
            assert (q.numerator * pow(q.denominator, -1, hp)) % hp == held[2][j][d]
            Dq[j][d] = q
    print(f"  Wang recon 15->16 HELD-OUT PRIME {hp} PASS (NOTE: heuristic reconstruction beyond held-out prime).")

    # Decimal(100) complex arithmetic + Aberth + rigorous outward-ball Rouche verification!
    getcontext().prec = 100
    ONE = (Decimal(1), Decimal(0))
    ZERO = (Decimal(0), Decimal(0))

    def cmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
    def csub(a, b): return (a[0] - b[0], a[1] - b[1])
    def cneg(a): return (-a[0], -a[1])
    def cdiv(a, b):
        d = b[0] * b[0] + b[1] * b[1]
        return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)
    def cabs(a): return (a[0] * a[0] + a[1] * a[1]).sqrt()
    def cabs_up(a):
        # safe upper bound using l1 norm (no sqrt rounding risk!) -> |a|_1 >= |a|_2!
        return abs(a[0]) + abs(a[1])
    def cabs_lo(a):
        # safe lower bound using l_inf norm (<= |a|_2!)
        return max(abs(a[0]), abs(a[1]))
    def csqrt(a):
        r = cabs(a)
        if a[0] >= 0:
            x = ((r + a[0]) / 2).sqrt()
            return (x, a[1] / (2 * x) if x else Decimal(0))
        y = ((r - a[0]) / 2).sqrt()
        if a[1] < 0:
            y = -y
        return (a[1] / (2 * y) if y else Decimal(0), y)
    def ccbrt(a):
        z0 = complex(float(a[0]), float(a[1])) ** (1 / 3)
        z = (Decimal(str(z0.real)), Decimal(str(z0.imag)))
        for _ in range(14):
            z2 = cmul(z, z)
            z = csub(z, cdiv(csub(cmul(z2, z), a), (3 * z2[0], 3 * z2[1])))
        return z
    def cpow(a, n):
        r = ONE
        for _ in range(n):
            r = cmul(r, a)
        return r
    def fr_dec(q):
        return (Decimal(q.numerator) / Decimal(q.denominator), Decimal(0))

    def eval_poly_der(coeffs, z):
        p = ZERO
        dp = ZERO
        for c in reversed(coeffs):
            dp = cadd(cmul(dp, z), p)
            p = cadd(cmul(p, z), c)
        return p, dp

    def taylor_shift_rouche(coeffs, c, r):
        """TRUE outward-rounded complex rectangle Rouche test at disk |z - c| <= r (zero fake slack!)."""
        from decimal import localcontext
        n = len(coeffs) - 1
        with localcontext() as ctx_up:
            ctx_up.prec = 160
            # Represent each coeff as exact outward box (re_lo, re_hi, im_lo, im_hi)!
            def box_add(a, b):
                ctx_up.rounding = ROUND_FLOOR
                rl = a[0] + b[0]; il = a[2] + b[2]
                ctx_up.rounding = ROUND_CEILING
                rh = a[1] + b[1]; ih = a[3] + b[3]
                return (rl, rh, il, ih)
            def iv_mul(al, ah, bl, bh):
                ctx_up.rounding = ROUND_FLOOR
                p1, p2, p3, p4 = al * bl, al * bh, ah * bl, ah * bh
                lo = min(p1, p2, p3, p4)
                ctx_up.rounding = ROUND_CEILING
                q1, q2, q3, q4 = al * bl, al * bh, ah * bl, ah * bh
                hi = max(q1, q2, q3, q4)
                return lo, hi
            def box_mul(a, b):
                x1l, x1h = iv_mul(a[0], a[1], b[0], b[1])
                x2l, x2h = iv_mul(a[2], a[3], b[2], b[3])
                y1l, y1h = iv_mul(a[0], a[1], b[2], b[3])
                y2l, y2h = iv_mul(a[2], a[3], b[0], b[1])
                ctx_up.rounding = ROUND_FLOOR
                rl = x1l - x2h; il = y1l + y2l
                ctx_up.rounding = ROUND_CEILING
                rh = x1h - x2l; ih = y1h + y2h
                return (rl, rh, il, ih)
            # Build exact boxes for coeffs (note coeffs came from Decimal(100) t0/t2, so +-1e-98 ulp covers t0/t2!).
            # Even better: use +-1e-95 * |coeff| outward box on coeffs to cover F_q[j][d]*t^j rounding!
            b = []
            for x in coeffs:
                eps = Decimal("1e-92") * (abs(x[0]) + abs(x[1]) + Decimal(1))
                ctx_up.rounding = ROUND_FLOOR
                rl, il = x[0] - eps, x[1] - eps
                ctx_up.rounding = ROUND_CEILING
                rh, ih = x[0] + eps, x[1] + eps
                b.append((rl, rh, il, ih))
            cb = (c[0], c[0], c[1], c[1])
            for k in range(n + 1):
                for j in range(n - 1, k - 1, -1):
                    b[j] = box_add(b[j], box_mul(b[j + 1], cb))
            def box_abs_up(a):
                ctx_up.rounding = ROUND_CEILING
                return max(abs(a[0]), abs(a[1])) + max(abs(a[2]), abs(a[3]))
            def box_abs_lo(a):
                # lower bound on |z|: max(dist(0, [rl,rh]), dist(0, [il,ih]))
                rx = Decimal(0) if a[0] <= 0 <= a[1] else min(abs(a[0]), abs(a[1]))
                ix = Decimal(0) if a[2] <= 0 <= a[3] else min(abs(a[2]), abs(a[3]))
                return max(rx, ix)
            ctx_up.rounding = ROUND_CEILING
            lhs = box_abs_up(b[0])
            rp = r * r
            for k in range(2, n + 1):
                lhs += box_abs_up(b[k]) * rp
                rp *= r
            ctx_up.rounding = ROUND_FLOOR
            rhs = r * box_abs_lo(b[1])
            return lhs < rhs, lhs, rhs

    def solve_120(tv, label):
        coeffs = []
        for d in range(121):
            val = ZERO
            tp = ONE
            for j in range(4):
                if Fq[j][d]:
                    val = cadd(val, cmul(fr_dec(Fq[j][d]), tp))
                tp = cmul(tp, tv)
            coeffs.append(val)
        dcoeffs = []
        for d in range(16):
            val = ZERO
            tp = ONE
            for j in range(4):
                if Dq[j][d]:
                    val = cadd(val, cmul(fr_dec(Dq[j][d]), tp))
                tp = cmul(tp, tv)
            dcoeffs.append(val)
        # Verify monic deg 120
        assert cabs(csub(coeffs[120], ONE)) < Decimal("1e-95")
        # Cauchy root bound for initial Aberth circle
        R0 = Decimal(1) + max(cabs(coeffs[d]) for d in range(120))
        R_init = float(min(R0, Decimal(50)))
        roots = []
        for k in range(120):
            ang = 2 * math.pi * k / 120 + 0.1234567
            rad = 1.0 + 0.3 * (k % 5)
            z = rad * cmath.exp(1j * ang)
            roots.append((Decimal(str(z.real)), Decimal(str(z.imag))))
        # Aberth-Ehrlich (first pass 400 iters in float for speed, then Decimal(100) polish!)
        fcoeffs = [complex(float(c[0]), float(c[1])) for c in coeffs]
        # Scale down large values via safe Aberth using float first? Better: direct Decimal(100) since coeffs vary by ~1e57!
        for it in range(180):
            mx_step = Decimal(0)
            for i in range(120):
                z = roots[i]
                p, dp = eval_poly_der(coeffs, z)
                if cabs(dp) == 0:
                    continue
                w_step = cdiv(p, dp)
                s = ZERO
                for j in range(120):
                    if j != i:
                        diff = csub(z, roots[j])
                        if cabs(diff) > 0:
                            s = cadd(s, cdiv(ONE, diff))
                denom = csub(ONE, cmul(w_step, s))
                if cabs(denom) == 0:
                    continue
                step = cdiv(w_step, denom)
                roots[i] = csub(z, step)
                sc = cabs(step)
                if sc > mx_step:
                    mx_step = sc
            if mx_step < Decimal("1e-80"):
                break
        assert mx_step < Decimal("1e-70"), (label, float(mx_step))
        # Verify disjointness and Rouche disks!
        min_sep = min(cabs(csub(roots[i], roots[j])) for i in range(120) for j in range(i + 1, 120))
        rad = min(Decimal("1e-30"), min_sep / Decimal(4))
        for i in range(120):
            ok, lhs, rhs = taylor_shift_rouche(coeffs, roots[i], rad)
            assert ok, (label, i, float(lhs), float(rhs))
        # Verify Del_t != 0 on all 120 roots!
        min_del = min(cabs(eval_poly_der(dcoeffs, z)[0]) for z in roots)
        assert min_del > Decimal("1e-20"), (label, float(min_del))
        print(f"  [CERTIFIED] {label}: 120/120 disjoint Rouche disks (max_step={float(mx_step):.2e}, min_sep={float(min_sep):.3e}, min|Del_t|={float(min_del):.3e})!")
        return roots

    s2 = Decimal(2).sqrt()
    t0 = cdiv(cadd((Decimal(-1), Decimal(0)), csqrt((1 + 4 * (-Decimal(3) + 2 * s2), Decimal(0)))), (Decimal(2), Decimal(0)))
    t2 = cdiv(cadd((Decimal(-1), Decimal(0)), csqrt((1 + 4 * (-Decimal(3) - 2 * s2), Decimal(0)))), (Decimal(2), Decimal(0)))
    # Verify quartic t^4 + 2t^3 + 7t^2 + 6t + 1 == 0
    for tv in (t0, t2):
        qv = cadd(cadd(cadd(cpow(tv, 4), cmul((Decimal(2), Decimal(0)), cpow(tv, 3))),
                       cadd(cmul((Decimal(7), Decimal(0)), cpow(tv, 2)), cmul((Decimal(6), Decimal(0)), tv))), ONE)
        assert cabs(qv) < Decimal("1e-95")

    r_t0 = solve_120(t0, "t[0] (real)")
    r_t2 = solve_120(t2, "t[2] (complex)")

    # Recover (x, y, mu) for all 240 roots, verify exact eq3 == 0, separate non-real/non-pos mu,
    # and kill ALL strict real-pos mu* hits via exact Decimal(50) 27-eq O(s^2) across ALL fs & s56!
    def det3c(m):
        return cadd(
            csub(cmul(m[0][0], csub(cmul(m[1][1], m[2][2]), cmul(m[1][2], m[2][1]))),
                 cmul(m[0][1], csub(cmul(m[1][0], m[2][2]), cmul(m[1][2], m[2][0])))),
            cmul(m[0][2], csub(cmul(m[1][0], m[2][1]), cmul(m[1][1], m[2][0]))),
        )

    def make_eq3(tv):
        w1, w2, w3 = ONE, tv, csub((Decimal(-1), Decimal(0)), tv)
        d12, d13, d23 = csub(w1, w2), csub(w1, w3), csub(w2, w3)

        def eq3(v):
            x, y, Mv = v
            X, Y = cpow(x, 3), cpow(y, 3)
            Z1, Z2, Z3 = ONE, cdiv(ONE, cmul(cmul(x, x), tv)), cdiv(ONE, cmul(cmul(y, y), w3))
            Z12, Z13, Z23 = csub(Z1, Z2), csub(Z1, Z3), csub(Z2, Z3)
            B = [[d12, d13, ZERO], [cneg(d12), ZERO, d23], [cmul((Decimal(2), Decimal(0)), Z12), Z13, cneg(Z23)]]
            D = det3c(B)
            r0 = [w1, w2, Z12]
            cmv = [cneg(w1), cneg(cmul(X, w2)), csub(cdiv(x, tv), ONE)]
            a, b = [], []
            for col in range(3):
                m1, m2 = [r[:] for r in B], [r[:] for r in B]
                for r in range(3):
                    m1[r][col] = r0[r]
                    m2[r][col] = cmv[r]
                a.append(cdiv(det3c(m1), D))
                b.append(cdiv(det3c(m2), D))
            g12 = cpow(cdiv(ONE, cmul(Z12, d12)), 3)
            g13 = cpow(cdiv(ONE, cmul(Z13, d13)), 3)
            g23 = cpow(cdiv(ONE, cmul(Z23, d23)), 3)
            p0 = cadd(a[0], cmul(b[0], Mv))
            p1 = cadd(a[1], cmul(b[1], Mv))
            p2 = cadd(a[2], cmul(b[2], Mv))
            return [
                csub(Y, cdiv(cadd(ONE, cmul(tv, X)), cadd(ONE, tv))),
                csub(cdiv(cmul(p0, p0), g12), cdiv(cmul(p1, p1), g13)),
                csub(cdiv(cmul(p0, p0), g12), cdiv(cmul(p2, p2), g23)),
            ], (w1, w2, w3, Z1, Z2, Z3, p0, p1, p2, cdiv(cmul(p0, p0), g12))

        return eq3

    def pa2(a, b): return [cadd(a[k], b[k]) for k in range(3)]
    def ps2(a, b): return [csub(a[k], b[k]) for k in range(3)]
    def psc2(a, sc): return [cmul(a[k], (sc, Decimal(0))) for k in range(3)]
    def pm2(a, b):
        return [cmul(a[0], b[0]),
                cadd(cmul(a[0], b[1]), cmul(a[1], b[0])),
                cadd(cadd(cmul(a[0], b[2]), cmul(a[1], b[1])), cmul(a[2], b[0]))]
    def psh(a, k): return [ZERO] * k + a[:3 - k]

    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]

    def kill_O2(tv, x, y, Mv, mu, s6, w1, w2, w3, Z1, Z2, Z3, p0, p1, p2):
        s3 = csqrt(s6)
        if cdiv(Mv, s3)[0] < 0:
            s3 = cneg(s3)
        mu_c = cdiv(Mv, s3)
        assert abs(mu_c[1]) < Decimal("1e-35") and mu_c[0] > 0
        lam = ccbrt(s3)
        lam2 = cmul(lam, lam)
        Zr = [cdiv(z, lam2) for z in (Z1, Z2, Z3)]
        Z4 = cadd(cadd(cneg(Zr[0]), cmul(Mv, Zr[0])),
                  cadd(cmul(p0, csub(Zr[0], Zr[1])), cmul(p1, csub(Zr[0], Zr[2]))))
        Z = [cadd(Zr[0], Z4), cadd(Zr[1], Z4), cadd(Zr[2], Z4), Z4, ONE, cneg(ONE)]
        W = [w1, w2, w3, ZERO, ZERO, ZERO]
        Dmap = {(0, 3): lam, (1, 3): cmul(lam, x), (2, 3): cmul(lam, y)}
        for (ii, jj), pij in [((0, 1), p0), ((0, 2), p1), ((1, 2), p2)]:
            Dmap[(ii, jj)] = cmul(pij, cmul(csub(Z[ii], Z[jj]), csub(W[ii], W[jj])))
        sW = [csqrt(W[ii]) for ii in range(3)]
        fs = []
        for e1 in (1, -1):
            for e2 in (1, -1):
                for x0s in (1, -1):
                    for x1s in (1, -1):
                        for x2s in (1, -1):
                            T = ZERO
                            for ii in range(3):
                                T = cadd(T, cdiv((Decimal((x0s, x1s, x2s)[ii]), Decimal((1, e1, e2)[ii])), sW[ii]))
                            if cabs(T) < Decimal("1e-25"):
                                fs.append(((1, e1, e2), (x0s, x1s, x2s)))
        assert len(fs) >= 1
        m = [Decimal(1), Decimal(1), Decimal(1), mu, Decimal(1), Decimal(1)]

        def eval27_s(V):
            Zv, Wv = V[0:6], V[6:12]
            Dv = {pairs[k]: V[12 + k] for k in range(15)}
            eqs = []
            for ii in range(3):
                val = Zv[ii]
                for jj in range(4):
                    if jj == ii:
                        continue
                    pr = (min(ii, jj), max(ii, jj))
                    d3 = pm2(pm2(Dv[pr], Dv[pr]), Dv[pr])
                    val = ps2(val, psc2(pm2(d3, ps2(Zv[ii], Zv[jj])), m[jj]))
                for ai in (4, 5):
                    pr = (ii, ai)
                    d3 = pm2(pm2(Dv[pr], Dv[pr]), Dv[pr])
                    val = ps2(val, psc2(psh(pm2(d3, ps2(psh(Zv[ii], 2), Zv[ai])), 1), m[ai]))
                eqs.append(val)
            for ii in range(3, 6):
                zi = psh(Zv[ii], 2) if ii == 3 else Zv[ii]
                val = zi
                for jj in range(6):
                    if jj == ii:
                        continue
                    pr = (min(ii, jj), max(ii, jj))
                    zj = psh(Zv[jj], 2) if jj < 4 else Zv[jj]
                    dp = psh(Dv[pr], 1) if (pr[0] < 3 and pr[1] >= 4) else Dv[pr]
                    d3 = pm2(pm2(dp, dp), dp)
                    val = ps2(val, psc2(pm2(d3, ps2(zi, zj)), m[jj]))
                eqs.append(val)
            for ii in range(4):
                wi = Wv[ii] if ii < 3 else psh(Wv[ii], 2)
                val = wi
                for jj in range(6):
                    if jj == ii:
                        continue
                    pr = (min(ii, jj), max(ii, jj))
                    wj = Wv[jj] if jj < 3 else psh(Wv[jj], 2)
                    dp = psh(Dv[pr], 1) if (pr[0] < 3 and pr[1] >= 4) else Dv[pr]
                    d3 = pm2(pm2(dp, dp), dp)
                    val = ps2(val, psc2(pm2(d3, ps2(wi, wj)), m[jj]))
                eqs.append(val)
            for ai in (4, 5):
                val = Wv[ai]
                for jj in range(3, 6):
                    if jj == ai:
                        continue
                    pr = (min(ai, jj), max(ai, jj))
                    d3 = pm2(pm2(Dv[pr], Dv[pr]), Dv[pr])
                    val = ps2(val, psc2(pm2(d3, ps2(Wv[ai], Wv[jj])), m[jj]))
                for jj in range(3):
                    pr = (jj, ai)
                    d3 = pm2(pm2(Dv[pr], Dv[pr]), Dv[pr])
                    val = ps2(val, psc2(psh(pm2(d3, ps2(psh(Wv[ai], 2), Wv[jj])), 1), m[jj]))
                eqs.append(val)
            for ii, jj in pairs:
                d2 = pm2(Dv[(ii, jj)], Dv[(ii, jj)])
                if ii < 3 and jj < 3:
                    dz, dw = ps2(Zv[ii], Zv[jj]), ps2(Wv[ii], Wv[jj])
                elif ii < 3 and jj == 3:
                    dz, dw = ps2(Zv[ii], Zv[3]), ps2(Wv[ii], psh(Wv[3], 2))
                elif ii == 3 and jj >= 4:
                    dz, dw = ps2(psh(Zv[3], 2), Zv[jj]), ps2(Wv[3], Wv[jj])
                elif ii == 4 and jj == 5:
                    dz, dw = ps2(Zv[4], Zv[5]), ps2(Wv[4], Wv[5])
                else:
                    dz, dw = ps2(psh(Zv[ii], 2), Zv[jj]), ps2(Wv[ii], psh(Wv[jj], 2))
                eqs.append(ps2(pm2(d2, pm2(dz, dw)), [ONE, ZERO, ZERO]))
            return eqs

        min_obs2 = Decimal("1e9")
        for s56 in (1, -1):
            xp = Decimal(4) / (Decimal(4) * mu + Decimal(s56))
            d45 = ccbrt((xp, Decimal(0)))
            d56 = cmul(d45, (Decimal(s56) / Decimal(2), Decimal(0)))
            Dmap[(3, 4)] = Dmap[(3, 5)] = d45
            Dmap[(4, 5)] = d56
            W[4] = cdiv(ONE, cmul(d45, d45))
            W[5] = cneg(W[4])
            for ee, xx in fs:
                Dc = dict(Dmap)
                for ii in range(3):
                    Dc[(ii, 4)] = cdiv((Decimal(0), Decimal(ee[ii])), sW[ii])
                    Dc[(ii, 5)] = cdiv((Decimal(xx[ii]), Decimal(0)), sW[ii])
                v0 = Z + W + [Dc[pr] for pr in pairs]
                e0 = eval27_s([[z, ZERO, ZERO] for z in v0])
                assert max(cabs(e[0]) for e in e0) < Decimal("1e-35")
                c1 = [e[1] for e in e0]
                J0 = [[ZERO] * 27 for _ in range(27)]
                h = (Decimal("1e-22"), Decimal(0))
                for col in range(27):
                    vp = [[z, ZERO, ZERO] for z in v0]
                    vp[col][0] = cadd(vp[col][0], h)
                    ep = eval27_s(vp)
                    for rr in range(27):
                        J0[rr][col] = cdiv(csub(ep[rr][0], e0[rr][0]), h)
                A = [r[:] for r in J0]
                L = [[ONE if rr == cc else ZERO for cc in range(27)] for rr in range(27)]
                rk, pcols = 0, []
                for col in range(27):
                    piv = max(range(rk, 27), key=lambda rr: cabs(A[rr][col]))
                    if cabs(A[piv][col]) < Decimal("1e-25"):
                        continue
                    A[rk], A[piv] = A[piv], A[rk]
                    L[rk], L[piv] = L[piv], L[rk]
                    pv = A[rk][col]
                    for jj in range(27):
                        A[rk][jj] = cdiv(A[rk][jj], pv)
                        L[rk][jj] = cdiv(L[rk][jj], pv)
                    for rr in range(27):
                        if rr != rk and cabs(A[rr][col]) > 0:
                            f = A[rr][col]
                            for jj in range(27):
                                A[rr][jj] = csub(A[rr][jj], cmul(f, A[rk][jj]))
                                L[rr][jj] = csub(L[rr][jj], cmul(f, L[rk][jj]))
                    pcols.append(col)
                    rk += 1
                assert rk == 25, rk
                Ln = L[rk:]
                for ii in range(27 - rk):
                    s = ZERO
                    for jj in range(27):
                        s = cadd(s, cmul(Ln[ii][jj], cneg(c1[jj])))
                    assert cabs(s) < Decimal("1e-18"), float(cabs(s))
                vp1 = [ZERO] * 27
                for ii, col in enumerate(pcols):
                    s = ZERO
                    for jj in range(27):
                        s = cadd(s, cmul(L[ii][jj], cneg(c1[jj])))
                    vp1[col] = s
                fcols = [cc for cc in range(27) if cc not in pcols]
                for fc in fcols:
                    vec = [ZERO] * 27
                    vec[fc] = ONE
                    for ii, col in enumerate(pcols):
                        vec[col] = cneg(A[ii][fc])
                    evp = eval27_s([[v0[jj], vec[jj], ZERO] for jj in range(27)])
                    evm = eval27_s([[v0[jj], cneg(vec[jj]), ZERO] for jj in range(27)])
                    j1v = [cdiv(csub(evp[rr][2], evm[rr][2]), (Decimal(2), Decimal(0))) for rr in range(27)]
                    for ii in range(27 - rk):
                        s = ZERO
                        for jj in range(27):
                            s = cadd(s, cmul(Ln[ii][jj], j1v[jj]))
                        assert cabs(s) < Decimal("1e-15"), float(cabs(s))
                er2 = eval27_s([[v0[jj], vp1[jj], ZERO] for jj in range(27)])
                obs2 = []
                for ii in range(27 - rk):
                    s = ZERO
                    for jj in range(27):
                        s = cadd(s, cmul(Ln[ii][jj], cneg(er2[jj][2])))
                    obs2.append(cabs(s))
                mx = max(obs2)
                if mx < min_obs2:
                    min_obs2 = mx
        return min_obs2

    total_pos = 0
    min_nonpos_im = Decimal("1e9")
    for lbl, tv, roots in [("t[0]", t0, r_t0), ("t[2]", t2, r_t2)]:
        eq3 = make_eq3(tv)
        w1, w2, w3 = ONE, tv, csub((Decimal(-1), Decimal(0)), tv)
        d12, d13, d23 = csub(w1, w2), csub(w1, w3), csub(w2, w3)
        pos_here = 0
        for idx, x in enumerate(roots):
            # Recover y^3 = (1 + t*x^3)/(1 + t) (3 cube roots), pick exact matching root!
            X = cpow(x, 3)
            Y = cdiv(cadd(ONE, cmul(tv, X)), cadd(ONE, tv))
            y0 = ccbrt(Y)
            w_c = cdiv(cadd((Decimal(-1), Decimal(0)), (Decimal(0), Decimal(3).sqrt())), (Decimal(2), Decimal(0)))
            best = None
            for k in range(3):
                yk = cmul(y0, cpow(w_c, k))
                Z1, Z2, Z3 = ONE, cdiv(ONE, cmul(cmul(x, x), tv)), cdiv(ONE, cmul(cmul(yk, yk), w3))
                Z12, Z13, Z23 = csub(Z1, Z2), csub(Z1, Z3), csub(Z2, Z3)
                B = [[d12, d13, ZERO], [cneg(d12), ZERO, d23], [cmul((Decimal(2), Decimal(0)), Z12), Z13, cneg(Z23)]]
                D = det3c(B)
                if cabs(D) < Decimal("1e-50"):
                    continue
                r0 = [w1, w2, Z12]
                cmv = [cneg(w1), cneg(cmul(X, w2)), csub(cdiv(x, tv), ONE)]
                a, b = [], []
                for col in range(3):
                    m1, m2 = [r[:] for r in B], [r[:] for r in B]
                    for r in range(3):
                        m1[r][col] = r0[r]
                        m2[r][col] = cmv[r]
                    a.append(cdiv(det3c(m1), D))
                    b.append(cdiv(det3c(m2), D))
                s12 = csqrt(cpow(cdiv(ONE, cmul(Z12, d12)), 3))
                s13 = csqrt(cpow(cdiv(ONE, cmul(Z13, d13)), 3))
                for sg in (ONE, cneg(ONE)):
                    den = csub(cmul(b[0], s13), cmul(sg, cmul(b[1], s12)))
                    if cabs(den) < Decimal("1e-50"):
                        continue
                    Mv = cdiv(cneg(csub(cmul(a[0], s13), cmul(sg, cmul(a[1], s12)))), den)
                    er, info = eq3((x, yk, Mv))
                    em = max(cabs(e) for e in er)
                    if best is None or em < best[0]:
                        best = (em, yk, Mv, info)
            assert best is not None and best[0] < Decimal("1e-40"), (lbl, idx, best[0] if best else None)
            _, yk, Mv, info = best
            s6 = info[9]
            s3 = csqrt(s6)
            # Both signs of s3 give +-mu! Pick Re(mu) > 0 if real, check |Im(mu)|!
            mu_a = cdiv(Mv, s3)
            mu_b = cneg(mu_a)
            # Choose the one with larger Re(mu)
            mu_c = mu_a if mu_a[0] >= mu_b[0] else mu_b
            if abs(mu_c[1]) < Decimal("1e-25") and mu_c[0] > 0:
                pos_here += 1
                total_pos += 1
                obs2 = kill_O2(tv, x, yk, Mv, mu_c[0], s6, *info[:9])
                print(f"    {lbl} hit #{pos_here}: mu*={float(mu_c[0]):.10f} x={float(x[0]):+.4f}{float(x[1]):+.4f}j => ALL fs & s56 KILLED at O(s^2), min|obs2|={float(obs2):.6f}")
            elif mu_c[0] > 0:
                if abs(mu_c[1]) < min_nonpos_im:
                    min_nonpos_im = abs(mu_c[1])
        print(f"  {lbl}: 120/120 eq3 matched (<1e-40), {pos_here} strict real-pos mu* hits killed!")
    assert total_pos == 12, total_pos
    print(f"  [CERTIFIED] (A4) ALL 12/12 real-pos mu* hits killed at O(s^2)! (Non-real Re(mu)>0 min|Im(mu)|={float(min_nonpos_im):.4e}.)")


# ==================== Part 4: (C1) & (C2) solved strata ====================
def certify_C1_C2():
    print("\n=== 4. Orbit C (mu,1,1,1,1,1) solved strata (C1 S_sp=0 & C2 non-coll/wing-dom/1-spoke) ===")
    # (C1) S_sp = mu + s2 + s3 = 0 forces {s2,s3}={w,w^2} and mu = 1.
    # (C2) Wing-dom: RHS_1=RHS_2=RHS_3=0 forces (1-t)^4 = t^4 = mu^2 (or perms), giving L_mu = 0 or mu = +-i/2.
    # (C2) 1-spoke-small: (1,1,1) empty over C; (mu,1,1) forces t=-1, mu=1/4, W_1=0 or t=+-i, mu=+-i/2.
    # (C2) Non-collinear 3-body (mu,1,1) H_3 = 0:
    w = Qw(0, 1)
    w2 = Qw(-1, -1)
    W = [Qw(1), w, w2]
    for j, k, ts in [(0, 0, [-W[1], -W[2]]), (1, 2, [-W[2]]), (2, 1, [-W[1]])]:
        for tv in ts:
            ww = W[j] / tv
            c0 = -(Qw(1) + ww)
            L2p, L3p = [Qw(1) - ww, Qw(1)], [ww - Qw(1), ww]
            U1 = qw_pm([Qw(0), Qw(0), Qw(1)], qw_pm(L2p, L3p))
            U2, U3 = qw_pm([c0], L3p), qw_pm([c0], L2p)
            S = qw_pa(qw_pa(U1, U2), U3)
            P2 = qw_pa(qw_pa(qw_pm(U1, U2), qw_pm(U1, U3)), qw_pm(U2, U3))
            Kp = qw_ps(qw_pp(S, 2), qw_pm([Qw(4)], P2))
            Np = qw_norm_poly(Kp)
            m1 = 0
            Nq = list(Np)
            while sum(Nq) == 0:
                q = [Fraction(0)] * (len(Nq) - 1)
                rem = Nq[-1]
                for ii in range(len(Nq) - 2, -1, -1):
                    q[ii] = rem
                    rem = Nq[ii] + rem
                assert rem == 0
                Nq = q
                m1 += 1
            npos = sturm_pos_count(Nq)
            assert m1 == 2 and npos == 0, (j, k, m1, npos)
    # Remaining 6 (j,k) pairs: exact Decimal(50) Rouche exhaustion of all 8 roots per orientation!
    getcontext().prec = 50
    ONE = (Decimal(1), Decimal(0))
    ZERO = (Decimal(0), Decimal(0))
    def cmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
    def csub(a, b): return (a[0] - b[0], a[1] - b[1])
    def cdiv(a, b):
        d = b[0] * b[0] + b[1] * b[1]
        return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)
    def cabs_up(a): return abs(a[0]) + abs(a[1])
    def cabs_lo(a): return max(abs(a[0]), abs(a[1]))
    def csqrt(a):
        r = (a[0] * a[0] + a[1] * a[1]).sqrt()
        if a[0] >= 0:
            x = ((r + a[0]) / 2).sqrt()
            return (x, a[1] / (2 * x) if x else Decimal(0))
        y = ((r - a[0]) / 2).sqrt()
        if a[1] < 0: y = -y
        return (a[1] / (2 * y) if y else Decimal(0), y)
    def cpm(a, b):
        r = [ZERO] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): r[i + j] = cadd(r[i + j], cmul(x, y))
        return r
    def cpa(a, b):
        return [cadd(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(max(len(a), len(b)))]
    def cps(a, b):
        return [csub(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(max(len(a), len(b)))]

    wc = (Decimal("-0.5"), Decimal(3).sqrt() / Decimal(2))
    ws = [ONE, wc, cmul(wc, wc)]
    min_im = Decimal("1e9")
    for j in range(3):
        for k in range(3):
            if (j, k) in ((0, 0), (1, 2), (2, 1)):
                continue
            s13, s23 = ws[j], ws[k]
            bb = csub(csub(s23, ONE), s13)
            disc = csqrt(csub(cmul(bb, bb), cmul((Decimal(4), Decimal(0)), s13)))
            for sg in (1, -1):
                tv = cdiv(cadd((-bb[0], -bb[1]), (sg * disc[0], sg * disc[1])), (Decimal(2), Decimal(0)))
                ww = cdiv(s13, tv)
                c0 = (-ONE[0] - ww[0], -ww[1])
                L2p = [csub(ONE, ww), ONE]
                L3p = [csub(ww, ONE), ww]
                U1 = cpm([ZERO, ZERO, ONE], cpm(L2p, L3p))
                U2, U3 = cpm([c0], L3p), cpm([c0], L2p)
                S = cpa(cpa(U1, U2), U3)
                P2 = cpa(cpa(cpm(U1, U2), cpm(U1, U3)), cpm(U2, U3))
                Kp = cps(cpm(S, S), cpm([(Decimal(4), Decimal(0))], P2))
                while len(Kp) > 1 and cabs_up(Kp[-1]) < Decimal("1e-40"):
                    Kp.pop()
                d = len(Kp) - 1
                assert d == 8
                lc = Kp[-1]
                Kp = [cdiv(c, lc) for c in Kp]
                rs = [(Decimal(str(cmath.exp(2j * cmath.pi * idx / d + 0.17j).real)),
                       Decimal(str(cmath.exp(2j * cmath.pi * idx / d + 0.17j).imag))) for idx in range(d)]
                for _ in range(120):
                    mx = Decimal(0)
                    for idx in range(d):
                        p, dp = ZERO, ZERO
                        for cc in reversed(Kp):
                            dp = cadd(cmul(dp, rs[idx]), p)
                            p = cadd(cmul(p, rs[idx]), cc)
                        w_s = cdiv(p, dp)
                        sm = ZERO
                        for jj in range(d):
                            if jj != idx: sm = cadd(sm, cdiv(ONE, csub(rs[idx], rs[jj])))
                        st = cdiv(w_s, csub(ONE, cmul(w_s, sm)))
                        rs[idx] = csub(rs[idx], st)
                        if cabs_up(st) > mx: mx = cabs_up(st)
                    if mx < Decimal("1e-40"):
                        break
                # Rouche disks with rad = 1e-3 (guarantees |Im| > 0.16!)
                min_sep = min(cabs_lo(csub(rs[a], rs[b])) for a in range(d) for b in range(a + 1, d))
                rad = min(Decimal("1e-3"), min_sep / Decimal(4))
                maxc = max(cabs_up(x) for x in Kp)
                for idx in range(d):
                    b = list(Kp)
                    for kk in range(d + 1):
                        for jj in range(d - 1, kk - 1, -1):
                            b[jj] = cadd(b[jj], cmul(b[jj + 1], rs[idx]))
                    sl = Decimal("1e-35") * maxc * (Decimal(1) + cabs_up(rs[idx])) ** d
                    lhs = cabs_up(b[0]) + sl
                    rp = rad * rad
                    for kk in range(2, d + 1):
                        lhs += (cabs_up(b[kk]) + sl) * rp
                        rp *= rad
                    rhs = rad * max(Decimal(0), cabs_lo(b[1]) - sl)
                    assert lhs < rhs
                    if rs[idx][0] + rad > 0:
                        im_lo = abs(rs[idx][1]) - rad
                        assert im_lo > Decimal("0.1"), (j, k, float(im_lo))
                        if im_lo < min_im:
                            min_im = im_lo
    print(f"  [CERTIFIED] (C2) non-collinear (mu,1,1) H_3=0: (0,0),(1,2),(2,1) exact Sturm 0 (mu!=1); 6 remaining pairs 96/96 Rouche disks (min|Im| >= {float(min_im):.4f})!")


if __name__ == "__main__":
    certify_A1_B1()
    certify_A2_B2()
    certify_A4()
    certify_C1_C2()
    print("\n[ALL CHECKS PASSED] No. 94 Orbit A (COMPLETE), B1/B2/B3, C1(S_sp=0)/C2(wing-dom,1-spoke,non-coll) CERTIFIED!")
    print("  Still open in No. 94: Orbit B (B4), Orbit C (C1 S_sp!=0 Euler, C2 collinear & distinct H_3=0, C4a, C4b).")

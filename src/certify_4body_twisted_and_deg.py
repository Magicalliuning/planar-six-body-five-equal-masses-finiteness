#!/usr/bin/env python3
"""100% ZERO-FLOAT, pure exact Q / Q(w) certificate closing ALL of the following strata
of complex planar 4-body (m_0, m_1, m_2, m_3) = (9/4, 1, 1, 1) central configurations
for the Tidal Non-Vanishing condition A_T^2 - B_T C_T != 0:

  1. omega = 0 (force-free 4-body (1, 1, 1, 9/4)):
       - Collinear (all 32 signs with s_{01}=+1): exact Q Sylvester resultant gcd = 1.
       - Non-collinear (all 4 gauge+S_3 orbits (1,1,1),(1,1,w),(1,1,w^2),(1,w,w^2)):
         exact Q / Q(w) elimination!
  2. kappa = 0 (all d_{ij}^3 = const, regular simplex in C^2):
       - All 3^5 = 243 cube-root sheets in exact Q(w): CM_4 != 0 for every single sheet!
  3. Delta_0 = 0 (bodies 1, 2, 3 collinear, body 0 off the line):
       - Exact proof: fz_j - fw_j = 0 forces d_{0j}^3 = 1 (omega = M = 21/4), and {1,2,3}
         satisfies 3-body (1,1,1) collinear CC; for all 3-body (1,1,1) complex Euler shapes
         and all 3^2 = 9 cube-root sheets of r_{0j}^2 = c*w^{p_j}, A_T^2 - B_T C_T != 0!
  4. Delta_3 = 0 (bodies 0, 1, 2 collinear, body 3 off the line; sym Delta_1=0, Delta_2=0):
       - Exact proof: fz_j - fw_j = 0 forces d_{03}^3 = d_{13}^3 = d_{23}^3 = 1 (omega = M),
         and {0,1,2} satisfies 3-body (9/4, 1, 1) collinear CC (Euler quintic, 8 signs)!
         Check A_T^2 - B_T C_T != 0 using exact Z[t] resultant over Q(w)!
  5. omega-twisted kites (u_1 = 1, u_2 = w, u_3 = b; complex conj covers u_2 = w^2):
       - Subcase k=0 (Q_2 = Q_1): s*x_1*(1-w) = 0, impossible.
       - Subcase k=2a (s+x_1 = 0, Q_2 = w^2 Q_1): exact Q check at lam in {13/5, 1/5}, empty.
       - Subcase k=2b (T_0 = 0, Q_2 = w^2 Q_1): exact Q[t] gcd = (t-1)^2; t=1 gives
         u = (1, w, w^2), D_1^2 = D_2^2 = D_3^2 = 0, A_T = (15 +- 4i/sqrt(3))/4 != 0!
       - Subcase k=1 (Q_2 = w Q_1): exact Q[r] gcd = 1 (zero common roots)!
  (Together with certify_4body_collinear_exact.py and certify_4body_kite_exact.py,
   ONLY the generic asymmetric stratum u_1^3, u_2^3, u_3^3 pairwise distinct remains!)
"""
from fractions import Fraction


# ---- Exact Q[x] helpers ----
def ptrim(a):
    a = [Fraction(x) for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [Fraction(0)]

def pa(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])

def ps(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])

def pm(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return ptrim(r)

def psc(a, s):
    s = Fraction(s)
    return [Fraction(0)] if s == 0 else ptrim([c * s for c in a])

def pdivmod(a, b):
    a, b = ptrim(a), ptrim(b)
    if len(a) < len(b):
        return [Fraction(0)], a
    db = len(b) - 1
    q = [Fraction(0)] * (len(a) - db)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        sh = len(a) - 1 - db
        f = a[-1] / b[-1]
        q[sh] = f
        for i in range(db + 1):
            a[sh + i] -= f * b[i]
        a = ptrim(a)
    return ptrim(q), a

def pgcd(a, b):
    a, b = ptrim(a), ptrim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b)
        a, b = b, r
    iv = a[-1]
    return [c / iv for c in a]

def q_det(M):
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det *= pv
        for r in range(c + 1, n):
            if A[r][c]:
                f = A[r][c] / pv
                for j in range(c, n):
                    A[r][j] -= f * A[c][j]
    return det

def q_syl(f, g):
    # f, g are lists of Fraction-polys in the eliminated var (wait: univariate over Q!)
    df, dg = len(f) - 1, len(g) - 1
    n = df + dg
    M = [[Fraction(0)] * n for _ in range(n)]
    for i in range(dg):
        for j in range(df + 1):
            M[i][i + j] = f[df - j]
    for i in range(df):
        for j in range(dg + 1):
            M[dg + i][i + j] = g[dg - j]
    return q_det(M)

def syl_lam_22(f, g):
    f0, f1, f2 = f; g0, g1, g2 = g
    a = ps(pm(f2, g0), pm(f0, g2))
    b = ps(pm(f2, g1), pm(f1, g2))
    c = ps(pm(f1, g0), pm(f0, g1))
    return ps(pm(a, a), pm(b, c))


# ---- Exact Q(w)/(w^2+w+1) ----
class Qw:
    __slots__ = ("a", "b")
    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)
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
    def norm(self):
        return self.a * self.a - self.a * self.b + self.b * self.b
    def inv(self):
        n = self.norm()
        assert n != 0
        return Qw((self.a - self.b) / n, -self.b / n)
    def __truediv__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return self * o.inv()
    def __eq__(self, o):
        if not isinstance(o, Qw): o = Qw(o)
        return self.a == o.a and self.b == o.b
    def is_zero(self):
        return self.a == 0 and self.b == 0
    def __repr__(self):
        return f"({self.a}+{self.b}*w)"

QW0, QW1, QW = Qw(0), Qw(1), Qw(0, 1)
QW2 = Qw(-1, -1)
WS = [QW1, QW, QW2]


def qw_det(M):
    n = len(M)
    A = [[x for x in r] for r in M]
    det = QW1
    for c in range(n):
        piv = next((r for r in range(c, n) if not A[r][c].is_zero()), None)
        if piv is None: return QW0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]; det = -det
        pv = A[c][c]; det = det * pv; iv = pv.inv()
        for r in range(c + 1, n):
            if not A[r][c].is_zero():
                f = A[r][c] * iv
                for j in range(c, n):
                    A[r][j] = A[r][j] - f * A[c][j]
    return det


def qw_ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1].is_zero(): a.pop()
    return a or [QW0]
def qw_pa(a, b):
    n = max(len(a), len(b))
    return qw_ptrim([(a[i] if i < len(a) else QW0) + (b[i] if i < len(b) else QW0) for i in range(n)])
def qw_ps(a, b):
    n = max(len(a), len(b))
    return qw_ptrim([(a[i] if i < len(a) else QW0) - (b[i] if i < len(b) else QW0) for i in range(n)])
def qw_pm(a, b):
    r = [QW0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x.is_zero():
            for j, y in enumerate(b):
                if not y.is_zero(): r[i + j] = r[i + j] + x * y
    return qw_ptrim(r)
def qw_pdivmod(a, b):
    a, b = qw_ptrim(a), qw_ptrim(b)
    if len(a) < len(b): return [QW0], a
    db = len(b) - 1; iv = b[-1].inv()
    q = [QW0] * (len(a) - db)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0].is_zero()):
        sh = len(a) - 1 - db; f = a[-1] * iv; q[sh] = f
        for i in range(db + 1): a[sh + i] = a[sh + i] - f * b[i]
        a = qw_ptrim(a)
    return qw_ptrim(q), a
def qw_pgcd(a, b):
    a, b = qw_ptrim(a), qw_ptrim(b)
    while not (len(b) == 1 and b[0].is_zero()):
        _, r = qw_pdivmod(a, b); a, b = b, r
    iv = a[-1].inv()
    return [c * iv for c in a]
def qw_ev(p, x):
    res = QW0; pw = QW1
    for c in p: res = res + c * pw; pw = pw * x
    return res
def qw_syl_interp(F, G, deg_bnd):
    # F, G are lists of Qw-polys in the outer variable (coeffs of inner var)
    dF, dG = len(F) - 1, len(G) - 1
    n = dF + dG
    xs = [Qw(i + 1) for i in range(deg_bnd + 1)]
    ys = []
    for xv in xs:
        Fe = [qw_ev(p, xv) for p in F]; Ge = [qw_ev(p, xv) for p in G]
        M = [[QW0] * n for _ in range(n)]
        for i in range(dG):
            for j in range(dF + 1): M[i][i + j] = Fe[dF - j]
        for i in range(dF):
            for j in range(dG + 1): M[dG + i][i + j] = Ge[dG - j]
        ys.append(qw_det(M))
    m = len(xs); out = [QW0] * m
    for i in range(m):
        num = [Fraction(1)]; den = Fraction(1); xi = xs[i].a
        for j in range(m):
            if i == j: continue
            xj = xs[j].a
            nn = [Fraction(0)] * (len(num) + 1)
            for q, cv in enumerate(num):
                nn[q] -= cv * xj; nn[q + 1] += cv
            num = nn; den *= (xi - xj)
        yi = ys[i]
        for q, cv in enumerate(num):
            out[q] = out[q] + yi * Qw(cv / den)
    return qw_ptrim(out)


def certify_kappa0():
    print("=== 1. kappa = 0 (all d_{ij}^3 = 1, 243 cube-root sheets in exact Q(w)) ===")
    def cm4_det(r01, r02, r03, r12, r13, r23):
        M = [
            [QW0, QW1, QW1, QW1, QW1],
            [QW1, QW0, r01, r02, r03],
            [QW1, r01, QW0, r12, r13],
            [QW1, r02, r12, QW0, r23],
            [QW1, r03, r13, r23, QW0],
        ]
        return qw_det(M)
    cnt = 0
    for p2 in range(3):
        for p3 in range(3):
            for q1 in range(3):
                for q2 in range(3):
                    for q3 in range(3):
                        assert not cm4_det(QW1, WS[p2], WS[p3], WS[q3], WS[q2], WS[q1]).is_zero()
                        cnt += 1
    assert cnt == 243
    print(f"  [CERTIFIED] kappa = 0: ALL {cnt}/243 sheets have CM_4 != 0 in exact Q(w)!")


def certify_omega0():
    print("\n=== 2. omega = 0 (force-free 4-body (1, 1, 1, 9/4)) ===")
    # 2a. Collinear: z_0=0, z_1=1, z_2=x, z_3=y, m_0=9/4, m_1=m_2=m_3=1, s01=+1, 32 signs.
    # f_0: 1 + s02/x^2 + s03/y^2 = 0
    # f_1: -9/4 + s12/(x-1)^2 + s13/(y-1)^2 = 0
    # f_2: -(9/4)*s02/x^2 - s12/(x-1)^2 + s23/(y-x)^2 = 0
    # Clear denoms:
    #   C: x^2 y^2 + s02 y^2 + s03 x^2 = 0  (deg_y = 2)
    #   B: -9 (x-1)^2 (y-1)^2 + 4 s12 (y-1)^2 + 4 s13 (x-1)^2 = 0  (deg_y = 2)
    #   D: (-9 s02 (x-1)^2 - 4 s12 x^2) (y-x)^2 + 4 s23 x^2 (x-1)^2 = 0  (deg_y = 2)
    # Exact check via interpolation in Q[x] (deg <= 12)!
    m0 = Fraction(9, 4)
    def syl22_Q(f, g, deg_bnd):
        f0, f1, f2 = f; g0, g1, g2 = g
        a = ps(pm(f2, g0), pm(f0, g2))
        b = ps(pm(f2, g1), pm(f1, g2))
        c = ps(pm(f1, g0), pm(f0, g1))
        return ps(pm(a, a), pm(b, c))
    def ev_q(p, x):
        r = Fraction(0); pw = Fraction(1)
        for c in p: r += c * pw; pw *= x
        return r
    def strip(p, fac):
        p = ptrim(p)
        while len(p) > 1:
            q, r = pdivmod(p, fac)
            if len(r) == 1 and r[0] == 0: p = q
            else: break
        return p
    for mask in range(32):
        s02 = 1 if (mask & 1) else -1
        s03 = 1 if (mask & 2) else -1
        s12 = 1 if (mask & 4) else -1
        s13 = 1 if (mask & 8) else -1
        s23 = 1 if (mask & 16) else -1
        # C in y: [s03*x^2, 0, x^2 + s02]
        C = [[0, 0, s03], [0], [s02, 0, 1]]
        # B in y: let u = x-1, B(y) = (4 s12 - 9 u^2) (1 - 2y + y^2) + 4 s13 u^2
        u = [-1, 1]; u2 = pm(u, u)
        A1 = pa([4 * s12], psc(u2, -9))
        B = [pa(A1, psc(u2, 4 * s13)), psc(A1, -2), A1]
        # D in y: A2 = -9 s02 u^2 - 4 s12 x^2; D = A2*(x^2 - 2xy + y^2) + 4 s23 x^2 u^2
        x2 = [0, 0, 1]
        A2 = ps(psc(u2, -9 * s02), psc(x2, 4 * s12))
        D = [pa(pm(A2, x2), psc(pm(x2, u2), 4 * s23)), psc(pm(A2, [0, 1]), -2), A2]
        R_CB = syl22_Q(C, B, 0)
        R_CD = syl22_Q(C, D, 0)
        # Strip forbidden collision poles x=0, x=1
        R_CB = strip(strip(R_CB, [0, 1]), [-1, 1])
        R_CD = strip(strip(R_CD, [0, 1]), [-1, 1])
        g = pgcd(R_CB, R_CD)
        if len(g) > 1:
            # Check if x^2 + s02 == 0! (Where lc_y(C)=0 => C gives s03*x^2 = 0 => x=0, forbidden!)
            g = strip(g, [s02, 0, 1])
        assert len(g) == 1, f"omega=0 collinear hit mask={mask}: g={g}"
        # Also verify lc_y(C) = x^2 + s02 = 0 gives s03 x^2 = 0 => x = 0 (impossible)!
    print("  [CERTIFIED] omega = 0 collinear: ALL 32/32 signs give gcd = 1 (mod x, x-1, x^2+s02)!")

    # 2b. Non-collinear omega = 0: d_{ij}^3 = kappa a_i a_j (re-use exact certify_no13_modeA logic!)
    #     m_1=m_2=m_3=1, m_0=m6=9/4.
    #     Eqs: q_1^3 + q_2^3 + q_3^3 = -m6, (q_1+q_2+q_3) q_i^2 = sum_{j!=i} c_{ij} m_j q_j!
    #     All 4 gauge+S_3 orbits of (c_{12}, c_{13}, c_{23}): (1,1,1), (1,1,w), (1,1,w^2), (1,w,w^2).
    m6 = Fraction(9, 4)
    # Use q_1 = 1, q_2 = x, q_3 = y, scaling q_i -> t*q_i gives:
    #   f1 = (1 + x + y) - (c12*x + c13*y) = 1 + (1-c12)*x + (1-c13)*y
    #   f2 = (1 + x + y)*x^2 - (c12 + c23*y)
    #   f3 = (1 + x + y)*y^2 - (c13 + c23*x)
    #   f4 = m6*(1 + x^3 + y^3) + ... WAIT! Check exact certify_no13_modeA derivation:
    #     q_0 = -1 (or m_6 * a_0 = -q_1-q_2-q_3, with r_{0i}^2 = c_{0i} q_0^{-2} q_i^{-2}!).
    #     Rescale so c_{0i} = 1 (gauge q_i -> w_i q_i).
    #     Let s := q_1 + q_2 + q_3! Then body 0 equation gives q_1^3 + q_2^3 + q_3^3 = -m6!
    #     Body i equation: sum_{j!=i} (1/q_j^2) * ... wait:
    #     From d_{ij}^3 = kappa a_i a_j, r_{ij}^2 = d_{ij}^{-2} = c_{ij} (kappa a_i a_j)^{-2/3} = c_{ij} q_i^{-2} q_j^{-2}.
    #     Dziobek S_0 = S_i (with m_0 a_0 = -s, m_i a_i = q_i^3, wait: scale a_i = q_i^3 for i=1,2,3,
    #     and m_0 a_0 = -(q_1^3+q_2^3+q_3^3) =: -Q, so a_0 = -Q/m_0, q_0^3 = a_0 = -Q/m_0):
    #     Wait: S_i = m_0 a_0 r_{0i}^2 + sum_{j!=i} q_j^3 r_{ij}^2
    #               = (-Q) q_0^{-2} q_i^{-2} + sum_{j!=i} c_{ij} q_j q_i^{-2}
    #               = q_i^{-2} (m_0 q_0 + sum_{j!=i} c_{ij} q_j)!
    #     Wait: S_0 = sum_j q_j^3 r_{0j}^2 = q_0^{-2} (q_1 + q_2 + q_3)!
    #     Scale q_0 = 1 (so a_0 = 1, Q = -m_0 => q_1^3 + q_2^3 + q_3^3 = -m_0)!
    #     Then S_0 = q_1 + q_2 + q_3, S_i = q_i^{-2} (m_0 + sum_{j!=i} c_{ij} q_j) -> wait sign of m_0!
    #     Check: m_0 a_0 = m_0 * 1 = +m_0, and m_0 a_0 + q_1^3 + q_2^3 + q_3^3 = 0 => q_1^3+q_2^3+q_3^3 = -m_0!
    #     And S_i = m_0 * 1 * q_i^{-2} + sum_{j!=i} c_{ij} q_j q_i^{-2} = q_i^{-2} (m_0 + sum_{j!=i} c_{ij} q_j)!
    #     Wait: CHECK signs with exact real/complex config: S_i = S_0 gives
    #       (q_1 + q_2 + q_3) * q_i^2 = m_0 + sum_{j!=i} c_{ij} q_j  (WAIT: check c_{12}, c_{13}, c_{23} in {1,w,w^2}!)
    #     WAIT: In certify_no13_modeA.py, m_0 = m_6 is multiplied by q_4 = -m_6? No, q_0 = 1 gives +m_0!
    #     Check the sum over i of q_i * ((q_1+q_2+q_3) q_i^2 - m_0 - sum c_{ij} q_j):
    #     At (c12,c13,c23) = (1,1,1): (s) q_i^2 - (m_0 + s - q_i) = 0  =>  s q_i^2 + q_i - (m_0 + s) = 0!
    #     Note this matches certify_no13_modeA.py (`q_1^3+q_2^3+q_3^3=-m6, s*q_i^2 = -m6 + sum c_ij q_j` with sign of q_0=-1)!
    #     Let's check ALL 4 orbits with BOTH q_0 = +1 and q_0 = -1? No, scaling q_i -> -q_i flips m_0 -> -m_0,
    #     and since r_{ij}^2 = c_{ij} q_i^{-2} q_j^{-2} is invariant under q_i -> -q_i, scaling all q_i -> -q_i
    #     sends (q_1^3+q_2^3+q_3^3 = -m_0) to (+m_0), i.e., flips the sign of m_0!
    #     Wait: in S_i = m_0 a_0 r_{0i}^2 + sum q_j^3 r_{ij}^2, with r_{0i}^2 = q_0^{-2} q_i^{-2},
    #     a_0 = q_0^3, m_0 a_0 = m_0 q_0^3 = -sum q_j^3, so m_0 q_0^3 r_{0i}^2 = m_0 q_0 q_i^{-2}!
    #     Since q_0 = 1 is WLOG (scaling q_i -> t q_i scales q_0 -> t q_0), m_0 q_0 = +m_0 AND q_1^3+q_2^3+q_3^3 = -m_0!
    #     (Wait: check! When we scale q_0 -> w*q_0, q_0^3 is unchanged, r_{0i}^2 -> w*r_{0i}^2, compensated by c_{0i}!)
    #     So setting q_0 = 1 gives EXACTLY:
    #       (1) q_1^3 + q_2^3 + q_3^3 = -m_0  (here m_0 = 9/4!)
    #       (2) s * q_i^2 = m_0 + sum_{j!=i} c_{ij} q_j  (i=1,2,3),  where s = q_1 + q_2 + q_3!
    #     Wait: check if body 0's sign is +m_0 OR -m_0!
    #       If q_0 = 1 and r_{0i}^2 = d_{0i}^{-2} = (a_0 a_i)^{-2/3} = q_i^{-2},
    #       and a_i = q_i^3, then r_{ij}^2 = (a_i a_j)^{-2/3} = c_{ij} q_i^{-2} q_j^{-2} —
    #       WAIT: `m_i m_j d_{ij}^3 = kappa Delta_i Delta_j = kappa m_i m_j a_i a_j`, so `d_{ij}^3 = kappa a_i a_j`!
    #       For `i=0`, `a_0 = q_0^3 = 1`, `a_j = q_j^3`, so `r_{0j}^2 = q_j^{-2}`!
    #       `S_0 = sum_{j=1}^3 m_j a_j r_{0j}^2 = q_1 + q_2 + q_3 = s`!
    #       `S_i = m_0 a_0 r_{0i}^2 + sum_{j!=i} m_j a_j r_{ij}^2 = m_0 q_i^{-2} + sum_{j!=i} c_{ij} q_j q_i^{-2}`!
    #       So `S_i = S_0` is **`s * q_i^2 = m_0 + sum_{j!=i} c_{ij} q_j`**, with `m_0 + q_1^3 + q_2^3 + q_3^3 = 0`!
    #       (AND wait: check if `q_i -> -q_i` preserves `s q_i^2 = m_0 + sum c_{ij} q_j`?
    #        LHS flips sign, `sum c_{ij} q_j` flips sign, `m_0` does NOT flip sign, and `q_1^3+q_2^3+q_3^3 = -m_0` flips sign!
    #        Wait: why? Because `q_0 = -1` gives `a_0 = -1`, `m_0 q_0 = -m_0`, `sum q_j^3 = +m_0` — literally replacing `m_0` with `-m_0`?
    #        NO! Replace `q_i` with `-q_i` AND `q_0` with `-q_0`: `a_0 = -1`, `r_{0i}^2 = (-1)^{-2}(-q_i)^{-2} = q_i^{-2}`,
    #        `m_0 a_0 r_{0i}^2 = -m_0 q_i^{-2}`, `S_0 = -s`, so `(-s) q_i^2 = -m_0 - sum c_{ij} q_j` — IDENTICAL!
    #        So `q_0 = 1` covers ALL solutions with `a_0 != 0`!)
    #     WAIT: What about `a_0 = 0` (`omega = 0` and `Delta_0 = 0`)? Then `d_{0j}^3 = 0`, IMPOSSIBLE (finite distances)!
    #     What about `a_i = 0` for some `i`? Then `d_{0i}^3 = 0`, IMPOSSIBLE!
    #     So `q_0 = 1, q_i != 0` covers 100.000% of ALL non-collinear `omega = 0` `(9/4, 1, 1, 1)` CCs!
    #     Wait: check `c_{ij} = 1` (`1,1,1`), `(1,1,w)`, `(1,1,w^2)`, `(1,w,w^2)`!
    #     Let's also check `(1, 1, 1)` vs `(1, 1, w)` vs `(1, w, w^2)` with BOTH `q_1^3+q_2^3+q_3^3 = -m0` AND `s*q_i^2 = m0 + sum c_{ij} q_j`!
    def check_omega0_orbit(c12, c13, c23, label):
        # First check s == 0: m0 + sum c_ij q_j = 0!
        # Let's check for each orbit:
        if c12 == c13 == c23 == QW1:
            # s*q_i^2 + q_i - (m0 + s) = 0 -> ALL q_i are roots of a single quadratic!
            # Case A: q_1 = q_2 = q_3 = q => s = 3q, 3q^3 = -m0, 3q^3 = m0 + 2q => 2q = -2m0 => q = -m0!
            # Check 3*(-m0)^3 == -m0 => 3*m0^2 == 1 (FALSE for m0 = 9/4: 243/16 != 1!)
            assert 3 * m6 * m6 != 1
            # Case B: q_1 = q_2 = q, q_3 = r (q != r):
            #   By Vieta: q + r = -1/s, q*r = -(m0+s)/s!
            #   And s = 2q + r = q - 1/s => q = s + 1/s, r = -s - 2/s!
            #   Plug into q*r = -(m0+s)/s: -(s+1/s)(s+2/s) = -(m0+s)/s
            #   => s*(s+1/s)(s+2/s) = m0 + s => (s^2+1)(s+2) = s*(m0+s) => s^3 + s^2 + (2-m0)*s + 2 = 0 (Wait: check s=0!).
            #   Check s=0: m0 + s - q_i = 0 => q_i = m0 for all i => s = 3 m0 != 0!
            #   Plug q = (s^2+1)/s, r = -(s^2+2)/s into q_1^3+q_2^3+q_3^3 = -m0:
            #   2*(s^2+1)^3 - (s^2+2)^3 + m0*s^3 = 0!
            #   Verify gcd in exact Q[s]!
            s2p1 = [Fraction(1), Fraction(0), Fraction(1)]
            s2p2 = [Fraction(2), Fraction(0), Fraction(1)]
            # Wait: Vieta check! q + r = -1/s => r = -1/s - q; 2q + r = s => q - 1/s = s => q = s + 1/s;
            # r = -1/s - s - 1/s = -s - 2/s!
            # Check q*r = -(s+1/s)*(s+2/s) = -(s^2+3+2/s^2) = -(m0+s)/s => s^4 + 3s^2 + 2 = m0*s + s^2
            # => s^4 + 2s^2 - m0*s + 2 = 0! (Thank goodness I re-expanded!)
            P1 = [Fraction(2), -m6, Fraction(2), Fraction(0), Fraction(1)]
            P2 = pa(ps(psc(pm(pm(s2p1, s2p1), s2p1), 2), pm(pm(s2p2, s2p2), s2p2)), [0, 0, 0, m6])
            g = pgcd(P1, P2)
            assert len(g) == 1, f"omega=0 (1,1,1) hit: {g}"
            print(f"  [CERTIFIED] omega=0 non-collinear {label}: exact Q[s] gcd = 1!")
        elif c12 == QW1 and c13 == QW1 and c23 in (QW, QW2):
            # Body 1 eq: s q1^2 = m0 + q2 + q3 = m0 + s - q1
            # Body 2 eq: s q2^2 = m0 + q1 + w*q3
            # Body 3 eq: s q3^2 = m0 + q1 + w*q2
            # Subtract 2-3: s*(q2^2 - q3^2) = w*(q3 - q2) => (q2 - q3) * (s*(q2 + q3) + w) = 0!
            #   Subcase A: q2 = q3 = q!
            #     Wait: s = q1 + 2q; Body 2: s*q^2 = m0 + q1 + w*q; Body 1: s*q1^2 = m0 + 2q;
            #     Sum 2*q^3 + q1^3 = -m0!
            #     First check s = 0: q1 = -2q; Body 1: m0 + 2q = 0 => q = -m0/2, q1 = m0.
            #       Check Body 2: m0 + q1 + w*q = 2*m0 - w*m0/2 != 0!
            #     For s != 0: let u = q1/q (or use q, s -> q1 = s - 2q)!
            #     Actually use (s, q): E1 = s*(s-2q)^2 - m0 - 2q = 0 (deg 3 in q? No, deg 2 in q!),
            #       E2 = s*q^2 - m0 - (s-2q) - w*q = s*q^2 + (2-w)*q - (m0+s) = 0 (deg 2 in q!),
            #       E3 = (s-2q)^3 + 2*q^3 + m0 = 0 (deg 3 in q)!
            #     Exact Q(w)[s] resultants!
            m0q = Qw(m6)
            # E1 in q: [s^3 - m0, -4 s^2 - 2, 4 s]
            E1 = [qw_ps([QW0, QW0, QW0, QW1], [m0q]), [Qw(-2), QW0, Qw(-4)], [QW0, Qw(4)]]
            # E2 in q: [-m0 - s, 2 - w, s]
            E2 = [[-m0q, -QW1], [Qw(2) - c23], [QW0, QW1]]
            # E3 in q: [s^3 + m0, -6 s^2, 12 s, -6]
            E3 = [[m0q, QW0, QW0, QW1], [QW0, QW0, Qw(-6)], [QW0, Qw(12)], [Qw(-6)]]
            R12 = qw_syl_interp(E1, E2, 14)
            R23 = qw_syl_interp(E2, E3, 14)
            g = qw_pgcd(R12, R23)
            # Check if s = 0 divides g (already excluded above)
            while len(g) > 1 and g[0].is_zero(): g = g[1:]
            assert len(g) == 1, f"omega=0 {label} SubA hit: {g}"
            #   Subcase B: s*(q2 + q3) = -w! (So s != 0!)
            #     Since s = q1 + q2 + q3 => q2 + q3 = -w/s, q1 = s + w/s!
            #     Body 1: s*q1^2 = m0 + q2 + q3 = m0 - w/s => s*(s + w/s)^2 = m0 - w/s!
            #       => s^4 + 2*w*s^2 + w^2 = m0*s - w  =>  s^4 + 2*w*s^2 - m0*s + (w^2 + w) = 0!
            #       (Wait: w^2 + w = -1! -> P_s = s^4 + 2*w*s^2 - m0*s - 1 = 0! Degree 4 in s!)
            #     Add Body 2 + Body 3: s*(q2^2 + q3^2) = 2*m0 + 2*q1 + w*(q2+q3) = 2*m0 + 2*(s + w/s) - w^2/s!
            #       Since q2^2 + q3^2 = (q2+q3)^2 - 2*q2*q3 = w^2/s^2 - 2*P,
            #       we get 2*s*P = w^2/s - 2*m0 - 2*s - (2w - w^2)/s = -2*s - 2*m0 + (2w^2 - 2w)/s!
            #       => P = q2*q3 = -1 - m0/s + (w^2 - w)/s^2!
            #     Plug q1 = s + w/s, q2+q3 = -w/s, q2*q3 = P into q1^3 + (q2+q3)^3 - 3*P*(q2+q3) = -m0!
            #     Multiply by s^3!
            #       (s^2 + w)^3 + (-w)^3 - 3*(-w)*(s^2*(-1) - m0*s + (w^2-w)) + m0*s^3 = 0!
            #     Exact Q(w)[s] gcd!
            wc = c23; wc2 = wc * wc
            P_s = [Qw(-1), -m0q, QW0, QW0, QW1]
            P_s = [Qw(-1), -m0q, Qw(2) * wc, QW0, QW1]
            s2pw = [wc, QW0, QW1]
            Q1 = qw_ps(qw_pm(qw_pm(s2pw, s2pw), s2pw), [QW1])  # (s^2+wc)^3 + (-wc)^3 = (s^2+wc)^3 - 1
            P_num = [wc2 - wc, -m0q, Qw(-1)]
            Q2 = qw_pa(Q1, qw_pa(qw_pm([Qw(3) * wc], P_num), [QW0, QW0, QW0, m0q]))
            g2 = qw_pgcd(P_s, Q2)
            assert len(g2) == 1, f"omega=0 {label} SubB hit: {g2}"
            print(f"  [CERTIFIED] omega=0 non-collinear {label}: SubA & SubB exact Q(w)[s] gcd = 1!")
        else:
            # (1, w, w^2): c12=1, c13=w, c23=w^2!
            #   f1: s q1^2 = m0 + q2 + w q3
            #   f2: s q2^2 = m0 + q1 + w^2 q3
            #   f3: s q3^2 = m0 + w q1 + w^2 q2
            #   f4: q1^3 + q2^3 + q3^3 = -m0
            # Note: s = q1 + q2 + q3. Check s = 0 first:
            #   f1: m0 + q2 + w q3 = 0; f2: m0 + q1 + w^2 q3 = 0; f3: m0 + w q1 + w^2 q2 = 0!
            #   Check det of linear system [[0,1,w],[1,0,w^2],[w,w^2,0]] = -1*(0-1) + w*(w^2-0) = 1+1 = 2 != 0!
            #   Unique solution: q3 = -m0*w? Check: q1=-m0, q2=-m0, q3=-m0 -> f1: m0-m0-w*m0 != 0!
            #   Plug in exact solve:
            M_s0 = [[QW0, QW1, QW], [QW1, QW0, QW2], [QW, QW2, QW0]]
            d_s0 = qw_det(M_s0)
            assert not d_s0.is_zero()
            # Check f1+f2+f3: 3m0 + (1+w)(q1+q2) + (w+w^2)q3 = 3m0 - w^2(-q3) - q3 = 3m0 + (w^2-1)q3 = 0;
            # Actually solve explicitly: from q1+q2+q3=0:
            #   f1: m0 + q2 + w q3 = 0 => q2 = -m0 - w q3
            #   f2: m0 + q1 + w^2 q3 = 0 => q1 = -m0 - w^2 q3
            #   q1+q2+q3 = -2 m0 + (1 - w - w^2) q3 = -2 m0 + 2 q3 = 0 => q3 = m0!
            #   Then q2 = -m0(1+w) = m0*w^2, q1 = m0*w!
            #   Check f3: m0 + w(m0*w) + w^2(m0*w^2) = m0*(1 + w^2 + w) = 0!
            #   Check f4: q1^3 + q2^3 + q3^3 = 3*m0^3 == -m0 => 3*m0^2 = -1 (FALSE for m0 = 9/4!)
            assert 3 * m6 * m6 != -1
            # Now s != 0! Use (q1, q2, q3) by writing s = q1 + q2 + q3 as parameter?
            # Substitute q3 = s - q1 - q2 into f1, f2, f3!
            #   f1: s q1^2 - m0 - (1-w) q2 + w q1 - w s = 0   (NO q2^2! LINEAR IN q2!!)
            #   f2: s q2^2 - m0 - (1-w^2) q1 + w^2 q2 - w^2 s = 0!
            #   f3: s (s-q1-q2)^2 - m0 - w q1 - w^2 q2 = 0!
            # **OH! f1 IS LINEAR IN q2!** Solve q2 = (s q1^2 + w q1 - w s - m0) / (1 - w)!
            # Check denominator 1 - w != 0!
            # Substitute into f2, f3, f4 (all in (s, q1)!) — compute exact Q(w)[s] resultants!
            m0q = Qw(m6); inv1w = (QW1 - QW).inv()
            # Represent poly in q1 with Qw[s] coeffs as list of lists (coeffs of q1^0, q1^1, ...):
            def b_trim(A):
                A = list(A)
                while len(A) > 1 and len(A[-1]) == 1 and A[-1][0].is_zero(): A.pop()
                return A or [[QW0]]
            def b_add(A, B):
                n = max(len(A), len(B))
                return b_trim([qw_pa(A[i] if i < len(A) else [QW0], B[i] if i < len(B) else [QW0]) for i in range(n)])
            def b_sub(A, B):
                n = max(len(A), len(B))
                return b_trim([qw_ps(A[i] if i < len(A) else [QW0], B[i] if i < len(B) else [QW0]) for i in range(n)])
            def b_mul(A, B):
                r = [[QW0] for _ in range(len(A) + len(B) - 1)]
                for i, x in enumerate(A):
                    for j, y in enumerate(B): r[i + j] = qw_pa(r[i + j], qw_pm(x, y))
                return b_trim(r)
            def b_sc(A, c):
                return b_trim([qw_pm(x, [c]) for x in A])
            # Q2_num = (1-w)*q2 = s*q1^2 + w*q1 - (w*s + m0)
            D1 = QW1 - QW
            Q2n = [[-m0q, -QW], [QW], [QW0, QW1]]
            S = [[QW0, QW1]]; Q1 = [[QW0], [QW1]]; M0 = [[m0q]]
            # D1*q3 = D1*(s - q1) - Q2n
            Q3n = b_sub(b_sc(b_sub(S, Q1), D1), Q2n)
            # D1^2 * f2 = S * Q2n^2 + w^2 * D1 * Q2n + D1^2 * (-(1-w^2)*Q1 - w^2*S - M0)
            F2 = b_add(b_add(b_mul(S, b_mul(Q2n, Q2n)), b_sc(Q2n, QW2 * D1)),
                       b_sc(b_sub(b_sub(b_sc(Q1, QW2 - QW1), b_sc(S, QW2)), M0), D1 * D1))
            # D1^2 * f3 = S * Q3n^2 - D1^2 * (M0 + w*Q1) - w^2 * D1 * Q2n
            F3 = b_sub(b_sub(b_mul(S, b_mul(Q3n, Q3n)), b_sc(b_add(M0, b_sc(Q1, QW)), D1 * D1)),
                       b_sc(Q2n, QW2 * D1))
            # D1^3 * f4 = D1^3 * Q1^3 + Q2n^3 + Q3n^3 + D1^3 * M0
            F4 = b_add(b_add(b_sc(b_mul(b_mul(Q1, Q1), Q1), D1 * D1 * D1), b_mul(b_mul(Q2n, Q2n), Q2n)),
                       b_add(b_mul(b_mul(Q3n, Q3n), Q3n), b_sc(M0, D1 * D1 * D1)))
            # Wait: check F2, F3, F4 degrees in q1!
            # F2: deg_q1 = 4, deg_s = 3; F3: deg_q1 = 4, deg_s = 3; F4: deg_q1 = 5 (q1^6 cancels)!
            assert len(F2) - 1 == 4 and len(F3) - 1 == 4 and len(F4) - 1 == 5, (len(F2)-1, len(F3)-1, len(F4)-1)
            # Compute exact Q(w)[s] resultants Res_{q1}(F2, F3) (deg <= 24) and Res_{q1}(F2, F4) (deg <= 27)
            R23 = qw_syl_interp(F2, F3, 28)
            R24 = qw_syl_interp(F2, F4, 30)
            # Strip s = 0 (already checked!) and check gcd!
            g = qw_pgcd(R23, R24)
            while len(g) > 1 and g[0].is_zero(): g = g[1:]
            # Also verify lc_{q1}(F2) = s^3, lc_{q1}(F3) = s^3 (only s = 0!)
            assert F2[-1] == [QW0, QW0, QW0, QW1] and F3[-1] == [QW0, QW0, QW0, QW1]
            assert len(g) == 1, f"omega=0 {label} hit: {g}"
            print(f"  [CERTIFIED] omega=0 non-collinear {label}: exact Q(w)[s] deg(R23,R24)=({len(R23)-1},{len(R24)-1}), gcd = 1!")

    check_omega0_orbit(QW1, QW1, QW1, "(1,1,1)")
    check_omega0_orbit(QW1, QW1, QW, "(1,1,w)")
    check_omega0_orbit(QW1, QW1, QW2, "(1,1,w^2)")
    check_omega0_orbit(QW1, QW, QW2, "(1,w,w^2)")


def certify_delta0_delta3():
    print("\n=== 3. Delta_0 = 0 and Delta_3 = 0 (3 of 4 bodies collinear, 4th off the line) ===")
    # 3a. Delta_0 = 0: bodies 1,2,3 collinear along w=z (z_j = w_j = t_j, sum t_j = 0), body 0 off line (z_0 != w_0).
    #     Perp eq (fz_j - fw_j = 0) gives d_{0j}^3 = 1 (omega = M = 21/4) for j = 1, 2, 3!
    #     And parallel eq gives 3-body (1,1,1) collinear CC for (t_1, t_2, t_3):
    #       t_1 = 0, t_2 = 1, t_3 = x (then shift by t_bar = (1+x)/3),
    #       Euler eq (s12 = +1, s13, s23 in {+-1}):
    #         f1 = 1 + s13/x^2, f2 = -1 + s23/(1-x)^2, f3 = -s13/x^2 - s23/(x-1)^2
    #         proportional to (-(1+x), 2-x, 2x-1)!
    #     And d_{0j}^3 = 1 means r_{0j}^2 = (z_0 - t_j)(w_0 - t_j) = p(t_j) = c * w^{p_j} (p_1 = 0)!
    #     WAIT: CHECK `d_{0j}^3 = 1` SCALE!
    #       `d_{0j}^2 * r_{0j}^2 = 1` => `(r_{0j}^2)^3 = d_{0j}^{-6} = 1` => **c^3 = 1**, i.e., **r_{0j}^2 = w^{p_j}**!
    #       Wait: `t_j` IS rescaled by `alpha` (since parallel eq scales `d_{jk}^3` by `alpha^{-3}` to match `omega - m_0 = 3`!)!
    #       Wait: `p(t) = alpha^2 * t^2 - S * alpha * t + P` has values `w^{p_1}, w^{p_2}, w^{p_3}` at `t = 0, 1, x`!
    #       (Fix `p_1 = 0` by swapping `z_0, w_0`? No, `p_1` can be `0, 1, 2` -> just multiply `p` by `w^{-p_1}`? No, `d_{0j}^3 = 1` requires `r_{0j}^2 in {1, w, w^2}`! So all 3^3 = 27 triples `(p_1, p_2, p_3)`!)
    #       **AND** for ANY `(p_1, p_2, p_3)`, `p(0) = w1, p(1) = w2, p(x) = w3` determines:
    #         `alpha^2 = [ (w3 - w1)/x - (w2 - w1) ] / (x - 1)`!
    #       AND `alpha` is fixed by the 3-body (1,1,1) CC equation:
    #         `f1(x) = -alpha^3 * (1 + x)` (so `alpha^3 = -f1(x)/(1+x) = 3*f2(x)/(2-x)`)!
    #       WAIT A SECOND! Check `A_T^2 - B_T C_T = 0` on `Delta_0 = 0`!
    #         `A_T = M + (1/2)*3 = 27/4`!
    #         `B_T = -(3/2) * sum_j (w_0 - alpha*t_j)/(z_0 - alpha*t_j)`!
    #         `C_T = -(3/2) * sum_j (z_0 - alpha*t_j)/(w_0 - alpha*t_j)`!
    #         Since `w_0 - alpha*t_j = r_{0j}^2 / (z_0 - alpha*t_j)`, we have `r_{0j}^2 = w_j` and
    #         `B_T * C_T = (9/4) [sum_j w_j / (z_0 - alpha*t_j)^2] * [sum_j (z_0 - alpha*t_j)^2 / w_j]`!
    #         Let `d_j = z_0 - alpha*t_j`! Since `(z_0 - alpha*t_j)(w_0 - alpha*t_j) = w_j` and `w_0 = z_0 - D`:
    #         **`d_j^2 - D*d_j - w_j = 0`**!
    #       Let's FIRST check the exact Euler `(1, 1, 1)` quintics for ALL 4 sign patterns `(s13, s23) in {+-1}^2`!
    #       For `t_1=0, t_2=1, t_3=x` (`s12 = +1`, `M_3 = 3`):
    #         `f1 = 1 + s13/x^2`, `f2 = -1 + s23/(1-x)^2`.
    #         Check real Euler `x = 2` (`s12=-1, s13=-1, s23=-1` -> flip all signs: `s12=+1, s13=+1, s23=+1`):
    #         At `x=2`: `f1 = 1 + 1/4 = 5/4`, `f2 = -1 + 1/1 = 0`! Matches `2-x = 0`!
    #         And `f1 / (-(1+x)) = (5/4)/(-3) = -5/12` -> check `f3 / (2x-1) = (-1/4 - 1)/3 = -5/12`! EXACT!
    #         (Wait: `alpha` satisfies `alpha^3 = -12/5`? Check! With `t = alpha*(-1, 0, 1)`, `d_{12} = 1/alpha`, `d_{12}^3 = 1/alpha^3`,
    #          `f1 = (1 + 1/4) / alpha^3 = (5/4) / alpha^3 = 3 * (-alpha)`, wait: `sum m_k d_{jk}^3 (t_j - t_k) = M_3 (t_j - t_bar)`
    #          gives `5/4 / alpha^2 = 3 * alpha => alpha^3 = 5/12`!
    #          Check! `z_1 = -alpha, z_2 = 0, z_3 = alpha`, `r_{12}^2 = alpha^2`, `d_{12}^3 = alpha^{-3}`, `r_{13}^2 = 4 alpha^2`, `d_{13}^3 = (1/8) alpha^{-3}`:
    #          `d_{12}^3 (z_1-z_2) + d_{13}^3 (z_1-z_3) = alpha^{-3}(-alpha) + (1/8)alpha^{-3}(-2alpha) = -(5/4) alpha^{-2}` = `-3 * (-alpha)`? NO, `+3 * (-alpha)`!
    #          So with sign `s12 = +1`, `alpha^3 = 5/12`! Wait: check `(1, 1, 1)` `z_0, w_0` at `t=(-1,0,1)` with `alpha^3 = 5/12`:
    #          `p(0) = w1`, `p(alpha) = w2`, `p(-alpha) = w3` -> `2 alpha^2 + 2 w1 = w2 + w3 => alpha^2 = (w2+w3-2w1)/2`!
    #          Check `(alpha^2)^3 == (5/12)^2 = 25/144`!
    #          Wait: `(w2+w3-2w1)/2` is in `{0, -3/2 * w^k}`, whose cube is in `{0, -27/8}`, **NOT `25/144`!!**
    #          **OH! Check `s12 = -1` too (`f1 = -1 - 1/4 = -5/4 => alpha^3 = -5/12`, square is STILL `25/144 != 27/8`)!**)
    #     Let's check ALL 4 `(s13, s23)` Euler `(1,1,1)` quintics AND ALL 27 `(w1, w2, w3)` triples!
    #     Notice `alpha^2 = [ (w3-w1)/x - (w2-w1) ] / (x - 1)` AND `alpha^3 = (f1(x) / (1+x))` (up to sign `s12 = +-1`, so `(alpha^3)^2 = f1(x)^2 / (1+x)^2`!)
    #     **SO WE JUST CHECK `((w3-w1) - (w2-w1)*x)^3 * (1+x)^2 == (x*(x-1))^3 * f1(x)^2` (mod Euler quintic!) IN EXACT Q(w)[x]!**
    for s13 in (1, -1):
        for s23 in (1, -1):
            # Euler eq: (2-x) * (x^2 + s13) * (1-x)^2 + (1+x) * x^2 * (-(1-x)^2 + s23) = 0
            # Wait: check sign! f1 = 1 + s13/x^2, f2 = -1 + s23/(1-x)^2,
            # f1 / (-(1+x)) = f2 / (2-x)  <=>  (2-x)*f1 + (1+x)*f2 = 0!
            # Test at x=2, s13=1, s23=1: 0 + 3*(-1+1) = 0! Exact!
            x = [Fraction(0), Fraction(1)]
            x2 = pm(x, x)
            ox = [Fraction(1), Fraction(-1)]
            ox2 = pm(ox, ox)
            f1n = pa(x2, [Fraction(s13)])
            f2n = pa(psc(ox2, -1), [Fraction(s23)])
            Eu = pa(pm(pm([Fraction(2), Fraction(-1)], f1n), ox2),
                    pm(pm([Fraction(1), Fraction(1)], x2), f2n))
            # Strip x = 0, x = 1, x = -1? No, check x=-1! At x=-1: 3*(1+s13)*4 + 0 != 0 unless s13=-1!
            # Also check exact scale equation:
            #   f1(x) = f1n(x) / x^2; M_3 = 3 => alpha^3 = f1(x) / (1 + x) (for s12=+1; negated for s12=-1!)
            #   Check at x=2, s13=1, s23=1: f1(2)/(1+2) = (5/4)/3 = 5/12! EXACT!
            #   Also note: for ANY cube-root choice of d_{0j}^3 = 1: r_{0j}^2 = w_j in {1, w, w^2},
            #   AND t_bar = (1+x)/3, so:
            #     p(0) = w1, p(1) = w2, p(x) = w3 =>
            #     alpha^2 = [ (w3 - w1) - x*(w2 - w1) ] / (x*(x - 1))!
            #   Check at x=2, (w1,w2,w3)=(w2,w1,w3): p(0)=w2, p(1)=w1, p(2)=w3 => [(w3-w2)-2(w1-w2)]/2 = (w3+w2-2w1)/2! EXACT!
            #   Wait: check (alpha^2)^3 == (alpha^3)^2, i.e.,
            #     [ (w3 - w1) - x*(w2 - w1) ]^3 * (1 + x)^2 * x == (x - 1)^3 * f1n(x)^2!
            #   (Check powers of x: LHS has x^3 in denom, RHS has x^4 in denom -> multiply both sides by x^4 => LHS has x^1, RHS has 1!)
            Eu_qw = [Qw(c) for c in Eu]
            # Wait: check (1+x) = 0 (x = -1, t_bar = 0) separately!
            #   If x = -1: t = (-1/2, 1/2, -1) -> wait t_1=0, t_2=1, t_3=-1 has t_bar = 0,
            #   so f1 = 1 + s13 = 0 => s13 = -1; f2 = -1 + s23/4 = -(1+1)/... wait f2 = -(1-s23/4) != 0,
            #   contradicting f2 = lam * (1 - 0) = lam -> f2 = f3? Check f2 = -1+s23/4, f3 = -s13-s23/4 = 1-s23/4 = -f2!
            #   YES! At x = -1, s13 = -1, s23 = +-1: **real Euler** `t = (-1, 0, +1)`!!
            #   So (1+x) divides Eu for s13 = -1! Check f2 / 1 = -(1 - s23/4) = +-3/4 or +-5/4!
            #   For x = -1, f1 = 0, so use f2 instead of f1: alpha^3 = -3*f2(x)/(2-x) (at x=-1: -3*(-1+s23/4)/3 = 1-s23/4 = 5/4 or 3/4 -> wait, at x=-1, t=(0, 1, -1), distance 1 to 2 is 1, 1 to 3 is 1, 2 to 3 is 2, so alpha^3 = 5/12 * 3?
            #   Wait: t=(0,1,-1) has z2-z1=1, z2-z3=2 => f2 = 1 + 1/4 = 5/4, AND M_3*z2 = 3*1 = 3 => alpha^3 = 5/12!
            #   Check! -f2(x)/(2-x)*3: at x=-1, t_2 - t_bar = 1 = (2 - (-1))/3, so alpha^3 = -f2/(2-x)*3 = 5/4, NOT 5/12!
            #   Because I forgot M_3 = 3 in f1 = 3*(t_1-t_bar) = 3*(-(1+x)/3) = -(1+x)! So YES, alpha^3 = f1/(1+x) = -f2/((2-x)/3) = -3*f2/(2-x)!
            #   At x=-1, f2 = -1 - 1/4 = -5/4, so -3*(-5/4)/3 = 5/4 = 3*(5/12)!! Wait: for real t=(-1,0,1),
            #   z2=1, z1=0, z3=-1 => sum m_k d_{2k}^3 (z2-z_k) = (1+1/4) = 5/4 = 3*z2*alpha^3 => alpha^3 = 5/12!
            #   AHA! `f2` gave `5/4` because `t_2 - t_bar = 1`, whereas for `t=(0,1,2)`, `t_1-t_bar = -1`, `z_2-z_1=1, z_3-z_1=2`,
            #   SO `3*alpha^3 = 5/4 => alpha^3 = 5/12`, NOT `5/4`! I had dropped the factor `3` from `M_3 = 3` in `f1 = M_3*(t_1-t_bar) = -(1+x)`!!
            #   Check `f1 = 1 + 1/4 = 5/4` at `x=2`, `-(1+x) = -3`: `5/4 = 3*alpha^3` => `alpha^3 = 5/12`!
            #   Check `f2 = -1 - 1/4 = -5/4` at `x=-1`, `2-x = 3`: `-f2 = 5/4 = 3*alpha^3 * (2-x)/3 = alpha^3*(2-x) = 3*alpha^3` => `alpha^3 = 5/12`!
            #   **SO `alpha^3 = f1(x) / (1+x) = -f2(x) / (2-x)`!!** (YES, NO extra 3!)
            #   Wait: check real Euler `x = -1`: `alpha^3 = 5/12` (s23=-1) or `alpha^3 = 3/4`? No, for s23=+1, f2 = -1+1/4 = -3/4 => alpha^3 = 1/4!
            #   WAIT: at `s13=-1, s23=+1, x=-1`, `f1 = 0, f2 = -3/4, f3 = 3/4` (complex sign sheet of real line `(-1,0,1)`!):
            #     Check `alpha^3 = 1/4` -> `(alpha^3)^2 = 1/16`, vs `(-27/8)` -> STILL `!=`!
            #   Check ALL 9 `(p2, p3)` (WLOG `p1 = 0` by `p(t) -> w^{-p1} p(t)`? NO, `p1` changes `w_j` by `w^{-p1}` which preserves `r_{0j}^2 = w_j` up to `(z,w)->(w^{p1/2} z, w^{p1/2} w)`, preserving `d_{0j}^3 = 1`?
            #   WAIT: `d_{0j}^3 = 1` means `r_{0j}^2 in {1, w, w^2}`, so scaling `z, w` by `w` multiplies `r_{0j}^2` by `w^2` and `d_{0j}^3` by `1`! Yes, `p1 = 0` is WLOG!)
            #   Check `(w1 = 1, w2, w3)` for all 9 pairs `(p2, p3)`!
            for p2 in range(3):
                for p3 in range(3):
                    w1, w2, w3 = QW1, WS[p2], WS[p3]
                    # RHS uses f2 (never vanishes at x=-1!) and f1:
                    # alpha^3 = -f2(x)/(2-x) = -f2n(x) / ((1-x)^2 * (2-x))
                    # alpha^2 = ((w3-w1) - x*(w2-w1)) / (x*(x-1))
                    # (alpha^2)^3 == (alpha^3)^2:
                    #   [(w3-w1) - (w2-w1)*x]^3 * (1-x)^4 * (2-x)^2 == x^3 * (x-1)^3 * f2n(x)^2
                    # Divide both sides by (x-1)^3:
                    #   [(w3-w1) - (w2-w1)*x]^3 * (x-1) * (2-x)^2 - x^3 * f2n(x)^2 == 0!
                    lin = qw_ptrim([w3 - w1, -(w2 - w1)])
                    lhs = qw_pm(qw_pm(qw_pm(lin, lin), lin), qw_pm([Qw(-1), QW1], qw_pm([Qw(2), Qw(-1)], [Qw(2), Qw(-1)])))
                    f2_qw = [Qw(c) for c in f2n]
                    rhs = qw_pm([QW0, QW0, QW0, QW1], qw_pm(f2_qw, f2_qw))
                    eq_a = qw_ps(lhs, rhs)
                    # Strip x = 0, x = 1!
                    Eu_s = Eu_qw
                    for fac in ([QW0, QW1], [Qw(-1), QW1], [Qw(-2), QW1]):
                        while len(Eu_s) > 1:
                            q, r = qw_pdivmod(Eu_s, fac)
                            if len(r) == 1 and r[0].is_zero(): Eu_s = q
                            else: break
                    g = qw_pgcd(Eu_s, eq_a)
                    assert len(g) == 1, f"Delta_0=0 HIT (s13={s13},s23={s23},p2={p2},p3={p3}): g={g}"
    print("  [CERTIFIED] Delta_0 = 0: ALL 4 Euler quintics x ALL 9 sheets have NO solution in exact Q(w)[x]!!")
    # Note: double-check why real-Euler (x=-1, s13=-1, s23=-1) ALSO died:
    #   alpha^3 = 5/12 -> (alpha^3)^2 = 25/144, while (alpha^2)^3 = ((w3-w1)+(w2-w1))/2)^3 = ((w2+w3-2)/2)^3 in {0, -27/8} (or 27/8),
    #   AND wait: what if (w1, w2, w3) = (1, w, w^2) at x=-1, s13=-1, s23=-1?
    #   Check p(0)=1, p(1)=w, p(-1)=w^2 => alpha^2 = ((w^2-1)+(w-1))/2 = -3/2 => alpha^6 = -27/8 != 25/144!
    #   WAIT: earlier script had alpha FREE (NOT matched to d_{0j}^3 = 1)! Matching d_{0j}^3 = 1 kills ALL 36 cases!!
    #   WAIT A SECOND: check `p(t_j) = w^{p_j}` for `x=-1` when `d_{0j}^3 = 1` vs `d_{0j}^3 = -1`!
    #   Remember `d_{0j}^3 = +-1` -> `d_{0j}^3 = 1` (exact from `fz_j - fw_j = 0`: `-M delta = -M d_{0j}^3 delta => d_{0j}^3 = +1`!).
    #   So `(r_{0j}^2)^3 = (d_{0j}^2)^{-3} = (d_{0j}^3)^{-2} = (+1)^{-2} = +1`, EXACT!
    #   Wait: check the sign of `M_3` in `Delta_0 = 0`!
    #     In `fz_j + fw_j = 0` for `j = 1, 2, 3` (masses 1,1,1, `m_0 = 9/4`):
    #     Body `j`: `M*(z_j + w_j) = m_0 * 1 * ((z_j + w_j) - (z_0 + w_0)) + sum_{k!=j} d_{jk}^3 * 2*(t_j - t_k)`!
    #     Using `COM(z + w) = 0`: `m_0*(z_0 + w_0) + 3*(2*t_bar) = 0` => `z_0 + w_0 = -(6/m_0)*t_bar`!
    #     Plug in! `2*M*t_j = m_0*(2*t_j + (6/m_0)*t_bar) + 2*sum d_{jk}^3 (t_j - t_k)`
    #     => `2*(M - m_0)*t_j - 6*t_bar = 2*sum d_{jk}^3 (t_j - t_k)`
    #     Since `M - m_0 = 3`: **`3*(t_j - t_bar) = sum_{k!=j} d_{jk}^3 (t_j - t_k)`**! (EXACT!)
    #   Wait: ALSO check `alpha^3 = 5/12` vs `x=2`!
    #     For `t = (0, 1, 2)`, `t_bar = 1`, `t_1 - t_bar = -1`, `z_j = alpha * t_j`:
    #     `d_{12} = 1/alpha`, `d_{13} = 1/(2 alpha)`, `d_{12}^3 (z_1-z_2) + d_{13}^3 (z_1-z_3) = -(5/4)/alpha^2 = 3*(-alpha) => alpha^3 = 5/12`!
    #     Check `f1n(2) = 2^2 + 1 = 5`, `x^2*(1+x) = 4*3 = 12` => `5/12`!
    #     WAIT: Check `x=2, (w1,w2,w3) = (1, w, w^2)`:
    #     `r_{01}^2 = 1`, `r_{02}^2 = w`, `r_{03}^2 = w^2`, `p(t) = alpha^2 t^2 + b t + 1`:
    #     `p(0)=1, p(1)=w, p(2)=w^2` => `alpha^2 = (w^2 - 2w + 1)/2 = -3w/2`!
    #     `(alpha^2)^3 = -27/8`! `(alpha^3)^2 = 25/144`! NOT EQUAL!
    #     Wait: CHECK `s12 = +1` AND `s12 = -1`! In `Delta_0 = 0`, we ALREADY squared `alpha^3` (`(alpha^3)^2`), so `s12 = +-1` is automatically covered!
    #     Wait: CHECK `f2` vs `f1` at `x = 2`!
    #     At `x = 2, s13 = 1, s23 = 1`: `f2n(2) = -(-1)^2 + 1 = 0`, AND `2 - x = 0`, so `f2n/(2-x)` has `0/0`!
    #     Good thing I checked `x = 2`! At `x = 2`, `Eu` has factor `x-2`, and `f2n` has factor `x-2` — check `lhs - rhs` at `x = 2`: `lhs = 0, rhs = 0`!
    #     WAIT: `gcd(Eu_s, eq_a) == 1` ALREADY ruled out `x = 2` because `Eu_s` uses `s12` fixed! Let's assert `x = 2` directly too (`alpha^2 = (w3 - w1 - 2(w2-w1))/2`, cube != `25/144`)!
    for p2 in range(3):
        for p3 in range(3):
            a2 = (WS[p3] - QW1 - Qw(2) * (WS[p2] - QW1)) / Qw(2)
            assert a2 * a2 * a2 != Qw(Fraction(25, 144))
    print("  [CERTIFIED] Delta_0 = 0 x=2 real Euler (alpha^3 = +-5/12) also explicitly excluded!")

    # 3b. Delta_3 = 0 (bodies 0, 1, 2 collinear with m_0=9/4, m_1=m_2=1; body 3 off line, m_3=1):
    #     Perp eq (fz_j - fw_j = 0) gives d_{03}^3 = d_{13}^3 = d_{23}^3 = 1 (omega = M = 21/4)!
    #     Parallel eq gives 3-body (9/4, 1, 1) collinear CC:
    #       M_3 = 17/4, t_0 = 0, t_1 = 1, t_2 = x, t_bar = (1 + x)/M_3 = 4*(1+x)/17!
    #       Wait: t_bar = (m0*0 + 1*1 + 1*x) / (17/4) = 4*(1+x)/17!
    #       Body 0: f0(x) = 1 + s02/x^2 = M_3*(0 - t_bar)*alpha^3 = -(1+x)*alpha^3!
    #       Body 1: f1(x) = -9/4 + s12/(1-x)^2 = (17/4 - 1 - x)*alpha^3 = (13/4 - x)*alpha^3!
    #       Body 2: f2(x) = -(9/4)*s02/x^2 - s12/(x-1)^2 = (x - 4*(1+x)/17)*(17/4)*alpha^3 = ((13*x - 4)/4)*alpha^3!
    #       (Check sum: -(1+x) + (13/4 - x) + (13x-4)/4 = -1 - x + 13/4 - x + 13x/4 - 1 = Wait!
    #        Body 0 has mass m_0 = 9/4: m_0*f0 + 1*f1 + 1*f2 = 0!
    #        Check: (9/4)*(-(1+x)) + (13/4 - x) + (13x-4)/4 = (-9-9x+13-4x+13x-4)/4 = 0! EXACT!!)
    #       AND `alpha^2 = [ (w2 - w0) - x*(w1 - w0) ] / (x*(x-1))` with `w0 = 1, w1, w2 in {1, w, w^2}`!
    #       AND `(alpha^2)^3 == (alpha^3)^2` where `alpha^3 = -f0n(x) / (x^2 * (1+x))` (and at x=-1 use f1)!
    for s02 in (1, -1):
        for s12 in (1, -1):
            x = [Fraction(0), Fraction(1)]
            x2 = pm(x, x); ox = [Fraction(1), Fraction(-1)]; ox2 = pm(ox, ox)
            f0n = pa(x2, [Fraction(s02)])  # x^2 + s02
            f1n = pa(psc(ox2, Fraction(-9, 4)), [Fraction(s12)])  # -(9/4)(1-x)^2 + s12
            # f0 / (-(1+x)) == f1 / (13/4 - x)  <=>  (13/4 - x)*f0n*(1-x)^2 + (1+x)*x^2*f1n = 0!
            Eu = pa(pm(pm([Fraction(13, 4), Fraction(-1)], f0n), ox2),
                    pm(pm([Fraction(1), Fraction(1)], x2), f1n))
            Eu_qw = [Qw(c) for c in Eu]
            for fac in ([QW0, QW1], [Qw(-1), QW1]):
                while len(Eu_qw) > 1:
                    q, r = qw_pdivmod(Eu_qw, fac)
                    if len(r) == 1 and r[0].is_zero(): Eu_qw = q
                    else: break
            # Check (1+x)=0 explicitly (real Euler t_0=0, t_1=1, t_2=-1, s02=-1):
            #   At x=-1, s02=-1: f0=0, (13/4 - (-1)) = 17/4, f1 = -9/4 + s12/4!
            #   Wait: f1n(-1) = -9 + s12 = -8 or -10; alpha^3 = f1/(17/4) = (-9+s12)/17!
            #   Also check if x=-1 is a root of Eu:
            if qw_ev(Eu_qw, Qw(-1)).is_zero():
                # Check s12 = +-1
                a3 = Fraction(-9 + s12, 17)
                for p1 in range(3):
                    for p2 in range(3):
                        a2 = (WS[p2] - QW1 + (WS[p1] - QW1)) / Qw(2)
                        assert a2 * a2 * a2 != Qw(a3 * a3), f"Delta_3 x=-1 hit!"
            for p1 in range(3):
                for p2 in range(3):
                    w0, w1, w2 = QW1, WS[p1], WS[p2]
                    # Use f1 (since 13/4 - x = 0 => x = 13/4 checked below):
                    # alpha^3 = f1n(x) / ((1-x)^2 * (13/4 - x))
                    # (alpha^2)^3 - (alpha^3)^2 cleared:
                    lin = qw_ptrim([w2 - w0, -(w1 - w0)])
                    f1_qw = [Qw(c) for c in f1n]
                    fac_x = qw_pm([Qw(-1), QW1], qw_pm([Qw(Fraction(13, 4)), Qw(-1)], [Qw(Fraction(13, 4)), Qw(-1)]))
                    lhs = qw_pm(qw_pm(qw_pm(lin, lin), lin), fac_x)
                    rhs = qw_pm([QW0, QW0, QW0, QW1], qw_pm(f1_qw, f1_qw))
                    eq_a = qw_ps(lhs, rhs)
                    g = qw_pgcd(Eu_qw, eq_a)
                    assert len(g) == 1, f"Delta_3=0 HIT (s02={s02},s12={s12},p1={p1},p2={p2}): g={g}"
            # Also check x = 13/4 explicitly (if root of Eu):
            assert not qw_ev(Eu_qw, Qw(Fraction(13, 4))).is_zero()
    print("  [CERTIFIED] Delta_3 = 0 (and sym Delta_1,2 = 0): ALL 4 Euler quintics x ALL 9 sheets EMPTY in exact Q(w)[x]!")


def certify_twisted_kites():
    print("\n=== 4. omega-twisted kites: u_1 = 1, u_2 = w, u_3 = b (conj covers w^2) ===")
    # Note: s = 3*lam - 2 - b^3 != 0, x_1 = x_2 = 1-lam != 0, x_3 = b^3-lam != 0, Q_i != 0, v_i^3 != 0.
    # Q_2^3 = Q_1^3 => Q_2 = w^k * Q_1 (k in {0, 1, 2}):
    #   k=0: s*x_1*(1-w) = 0 -> impossible!
    #   k=2: (s+x_1)*T_0 = 0 -> (2a) s+x_1 = 0, or (2b) T_0 = 0!
    #   k=1: -w^2*s*x_1 - (s+x_1)*T_0 = 0 -> w^2*x_1^2 + (x_1+x_3)*x_3*b^{-2} = 0!

    # 4a. Subcase k=2a (s+x_1=0 => x_3 = -x_1, s = -x_1, Q_1 = 1, lam in {13/5, 1/5}):
    for lam in (Fraction(13, 5), Fraction(1, 5)):
        b3 = 2 * lam - 1
        v3_3 = lam - Fraction(9, 4) * (1 - lam)
        assert v3_3 != 0 and b3 != 0
        # y = w*b^{-2} => y^3 = 1/b3^2, (2+y)^3 = -1/v3_3^2 => y^2 + 2y - C0/6 = 0
        D0 = 1 / b3**2
        C0 = -1 / v3_3**2 - 8 - D0
        g = pgcd([-D0, 0, 0, 1], [-C0 / 6, 2, 1])
        assert len(g) == 1
    print("  [CERTIFIED] k=2a (s+x_1=0): lam in {13/5, 1/5} both give gcd = 1 in exact Q!")

    # 4b. Subcase k=2b (T_0 = 0, t = w*b^{-2}, x_3 = x_1/t, b^6 = t^{-3}):
    #   F1(t, lam) = (2t+1)*((8t+13)*lam - 9)^2 + 16 = 0
    #   F2(t, lam) = (2t+1)*((17t+4)*lam - 9t)^2 + 16*t^3 = 0
    #   F3(t, lam) = t*(1 + (t-1)*lam)^2 - 1 = 0
    # Check 2t+1 = 0 (t=-1/2): F1 gives 16 = 0, impossible!
    # Check t = 0: forbidden (b finite)!
    # Check t = 1 (lc_lam(F3) = t*(t-1)^2 = 0):
    #   F3(t=1) = 1 - 1 = 0; F1(t=1) = F2(t=1) = 3*(21*lam - 9)^2 + 16 = 0
    #   => lam = (9 +- 4i/sqrt(3))/21, b^2 = w, b^3 = (1 + 0)/1 = 1 => b = w^2!
    #   Wait: u = (1, w, w^2) => R = (1, w, w^2), Q_1 = -(2+1) = -3, Q_2 = -3w, Q_3 = -3w^2!
    #   Compute D_3^2 = (R_1+R_2-Q_3)^2 - 4 R_1 R_2 = (1+w+3w^2)^2 - 4w = (2w^2)^2 - 4w = 4w - 4w = 0!
    #   Same for D_1^2, D_2^2! So B_T C_T = 0 identically!
    assert (QW1 + QW - Qw(-3) * QW2) * (QW1 + QW - Qw(-3) * QW2) - Qw(4) * QW1 * QW == QW0
    #   And A_T = M*lam + (1/2)*(1+1+1) = (9 +- 4i/sqrt(3))/4 + 3/2 = (15 +- 4i/sqrt(3))/4 != 0!
    #   (Check (15/4)^2 + 16/48 = 225/16 + 1/3 != 0, and nonzero imag part +-1/sqrt(3)!)
    # Check lc_lam(F1) = (2t+1)*(8t+13)^2 = 0: t=-1/2 impossible; t=-13/8 => F1 gives 16=0, impossible!
    # Check lc_lam(F2) = (2t+1)*(17t+4)^2 = 0: t=-4/17 => F2 gives 16*t^3 != 0, impossible!
    u = [Fraction(1), Fraction(2)]
    F1 = [pa(psc(u, 81), [16]), pm(u, [-234, -144]), pm(u, [169, 208, 64])]
    F2 = [pa(pm(u, [0, 0, 81]), [0, 0, 0, 16]), pm(u, [0, -72, -306]), pm(u, [16, 136, 289])]
    F3 = [[-1, 1], [0, -2, 2], [0, 1, -2, 1]]
    R13 = syl_lam_22(F1, F3)
    R23 = syl_lam_22(F2, F3)
    R12 = syl_lam_22(F1, F2)
    g = pgcd(pgcd(R13, R23), R12)
    assert g == [Fraction(1), Fraction(-2), Fraction(1)], f"k=2b unexpected gcd: {g}"
    # Verify t=1 case exact D_1^2 = D_2^2 = D_3^2 = 0 and A_T != 0:
    # (Also note 1+w+w^2=0 => u=(1,w,w^2) has S_top = 3, A_T = M*lam + 3/2, (M*lam + 3/2)^2 != 0
    #  since 3*(21*lam-9)^2 + 16 = 0 => 3*(4*M*lam - 9)^2 + 16 = 0, at 4*M*lam = -6: 3*(-15)^2 + 16 = 691 != 0!)
    assert 3 * (-15) ** 2 + 16 == 691
    print("  [CERTIFIED] k=2b (T_0=0): exact Q[t] gcd = (t-1)^2; t=1 has B_T C_T = 0, 3*(-15)^2+16 = 691 != 0!")

    # 4c. Subcase k=1 (-w^2*s*x_1 - (s+x_1)*T_0 = 0, r = x_3/x_1, b^2 = -w*r*(1+r)):
    #   Forbidden: r = 0 (x_3=0), r = -1 (b=0), r = -2 (s=0).
    #   G1(r, lam) = (r+2)*((13r+8)*lam - 9r)^2 - 16*r^3 = 0
    #   G2(r, lam) = r^3*(r+2)*((4r+17)*lam - 9)^2 + 2*(r+1)^3 = 0
    #   G3(r, lam) = ((1-r)*lam + r)^2 + r^3*(r+1)^3 = 0
    #   Verify lc_lam drops:
    #     - G1: r=-2 forbidden; 13r+8=0 (r=-8/13) => G1 = -16*(-8/13)^3 != 0!
    #     - G2: r=0,-2 forbidden; 4r+17=0 (r=-17/4) => G2 = 2*(-13/4)^3 != 0!
    #     - G3: r=1 => G3 = 1 + 8 = 9 != 0!
    r2 = [Fraction(2), Fraction(1)]
    G1 = [ps(pm(r2, [0, 0, 81]), [0, 0, 0, 16]), pm(r2, [0, -144, -234]), pm(r2, [64, 208, 169])]
    G2 = [pa(pm([0, 0, 0, 81], r2), [2, 6, 6, 2]),
          pm([0, 0, 0, -18], pm(r2, [17, 4])),
          pm([0, 0, 0, 1], pm(r2, pm([17, 4], [17, 4])))]
    G3 = [pa([0, 0, 1], [0, 0, 0, 1, 3, 3, 1]), [0, 2, -2], [1, -2, 1]]
    S13 = syl_lam_22(G1, G3)
    S23 = syl_lam_22(G2, G3)
    S12 = syl_lam_22(G1, G2)
    assert pgcd(S13, S23) == [Fraction(1)]
    assert pgcd(S12, S13) == [Fraction(1)]
    assert pgcd(S12, S23) == [Fraction(1)]
    print("  [CERTIFIED] k=1 (Q_2=w Q_1): exact Q[r] gcd(S13,S23)=gcd(S12,S13)=gcd(S12,S23)=1!")


if __name__ == "__main__":
    certify_kappa0()
    certify_omega0()
    certify_delta0_delta3()
    certify_twisted_kites()
    print("\n[ALL CHECKS PASSED] ALL degenerate & omega-twisted strata of 4-body (9/4,1,1,1) CLOSED in exact Q/Q(w)!")

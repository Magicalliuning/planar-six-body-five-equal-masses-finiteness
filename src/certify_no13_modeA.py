#!/usr/bin/env python3
"""Exact zero-float char-0 certificate proving Mode A of Diagram No. 13's
4-body cluster Q=(1,2,3,6) (masses (1,1,1,m_6), m_6 in {1, 1/4}) has NO
nondegenerate solution over ALL of C (ALL 2^6=64 sign patterns, collinear
and non-collinear):

  Mode A:   fw_i = 0  and  fz_i = 0   for all i in {1, 2, 3, 6}.

Let S_{ij} = m_i m_j d_{ij}^3 (i != j), S_{ii} = -sum_{j!=i} S_{ij}.
Then S*1 = 0, S*w = 0, S*z = 0 (with S_{ij} != 0 for all i != j).
Hence either:
  (1) Collinear: z = alpha*w + beta*1 (shift/scale to z = w, w_1 = 1, w_6 = 0,
      w_2 = x, w_3 = y, all pairwise distinct), giving for signs s_{ij} in {+1, -1}:
        e_i := sum_{j!=i} m_j * s_{ij} / (w_i - w_j)^2 = 0   (i = 1, 2, 3, 6).
      (Note: s_{ji} = +s_{ij}, so the term in fw_i is m_j*(w_j-w_i)*s_{ij}^3/(w_j-w_i)^3
      = m_j*s_{ij}/(w_j-w_i)^2! Wait: check sign!
      d_{ij} = s_{ij}/(w_i - w_j)  ==>  d_{ij}^3*(w_j - w_i) = -s_{ij}/(w_i - w_j)^2!
      Since s_{ji} = -s_{ij} makes d_{ji} = +d_{ij}!! CHECK:
        d_{ji} = s_{ji}/(w_j - w_i) = (-s_{ij})/(-(w_i - w_j)) = +s_{ij}/(w_i - w_j) = d_{ij}!
      So let sigma_{ij} := sigma_{ji} = +1 or -1 denote the sign of d_{ij}*(w_i - w_j):
        d_{ij} = sigma_{ij}/(w_i - w_j)  ==>  (w_j - w_i)*d_{ij}^3 = -sigma_{ij}/(w_i - w_j)^2!
      Note sigma_{ji} = sigma_{ij} for i < j, and by overall flip we fix sigma_{16} = +1 -> 32 sign patterns!
      With S_3(1,2,3) symmetry, only 12 orbits!)
  (2) Non-collinear: 1, z, w are linearly independent, so rank(S) = 1.
      Since S is symmetric with S*1 = 0, S = t*t^T with t_i != 0, sum t_i = 0.
      Setting q_i = (t_i/m_i)^{1/3} (scaled so q_6 = 1), we get d_{ij}^3 = q_i^3 q_j^3,
      r_{ij}^2 = c_{ij} q_i^{-2} q_j^{-2} (c_{ij}^3 = 1), and the 4-body Dziobek relation
      sum_{j!=i} r_{ij}^2 t_j = K (independent of i) yields:
        K = q_1 + q_2 + q_3,
        K * q_1^2 = c_{12} q_2 + c_{13} q_3 + m_6,
        K * q_2^2 = c_{12} q_1 + c_{23} q_3 + m_6,
        K * q_3^2 = c_{13} q_1 + c_{23} q_2 + m_6,
        q_1^3 + q_2^3 + q_3^3 = -m_6.
      Gauge q_i -> w^{g_i} q_i fixes c_{16}=c_{26}=c_{36}=c_{12}=1; S_3 + shift leaves
      EXACTLY 4 orbits: (c12,c13,c23) in {(1,1,1), (1,1,w), (1,1,w^2), (1,w,w^2)}!
      We certify ALL 4 orbits for m_6 in {1, 1/4} directly in exact Q(w)!
      (Note: (1,1,w) and (1,1,w^2) are Galois conjugates, and we check BOTH explicitly!)
"""
from fractions import Fraction as F
import sys

DIR = __import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
sys.path.insert(0, f"{DIR}/src")
from certify_no43_48_58_all_mu import pa, pm, ppow, pgcd, pdiv_exact, peval, trim
from certify_tidal_2_3body_mu14 import psylvester_res
from certify_no29_mu14 import (
    K0, K1, W, W2, kadd, ksub, kneg, kmul, kinv, kdiv, k_is_zero,
    kp_trim, kp_add, kp_sub, kp_mul, kp_pow, kp_gcd, kp_eval,
)


def p_sub(a, b):
    return pa(a, [-c for c in b])


# ============================================================
# Part 1: Collinear Mode A (ALL 64 signs via 12 S_3 orbits, exact Q!)
# ============================================================
def certify_collinear_modeA():
    print("=== Part 1: Collinear Mode A (m_6 in {1, 1/4}, ALL 64 signs, exact Q!) ===")
    # 6 pairs ordered: (0,1), (0,2), (1,2), (0,3), (1,3), (2,3)  [indices 0,1,2=bodies 1,2,3; 3=body 6]
    # Note: overall sign flip sigma -> -sigma preserves equations, so fix sigma_{01} = +1 (wait: better fix sigma_{03}=+1).
    # Actually let's compute S_3(0,1,2) orbits on ALL 64 sign vectors mod overall flip (32 vectors)!
    pairs = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
    from itertools import permutations
    seen = set()
    orbits = []
    for mask in range(64):
        s = tuple(1 if (mask >> k) & 1 else -1 for k in range(6))
        if s[3] == -1:
            continue
        # Canonicalize under S_3(0,1,2) and overall flip:
        canon = None
        for perm in permutations((0, 1, 2)):
            p4 = perm + (3,)
            sp = tuple(s[pairs.index((min(p4[a], p4[b]), max(p4[a], p4[b])))] for a, b in pairs)
            for t in (sp, tuple(-v for v in sp)):
                if canon is None or t < canon:
                    canon = t
        if canon not in seen:
            seen.add(canon)
            orbits.append(canon)
    print(f"  Total S_3 x { '{+-1}' } orbits of 64 sign patterns: {len(orbits)}")

    # For each orbit, eliminate using the 4 equations e_0, e_1, e_2, e_3 = 0 with w=(1, x, y, 0):
    #   WAIT: check exact sign of d_{ij}^3*(w_j - w_i) when d_{ij} = s_{ij}/(w_i - w_j) [s_{ij}=s_{ji}]:
    #     For (i, j): d_{ij}^3*(w_j - w_i) = -s_{ij}/(w_i - w_j)^2.
    #     Check antisymmetry: swapping i<->j gives -s_{ji}/(w_j - w_i)^2 = -s_{ij}/(w_i - w_j)^2 -> WAIT!!
    #     (w_j - w_i)^2 = +(w_i - w_j)^2, so f_{w,i} has m_j * (-s_{ij}) / (w_i - w_j)^2,
    #     while f_{w,j} has m_i * (+s_{ij}) / (w_i - w_j)^2!
    #     GOOD CATCH!! Check: if d_{ij} = s_{ij} / (w_i - w_j) with s_{ji} = -s_{ij} (so d_{ji} = +d_{ij}):
    #       term in fw_i = m_j * (w_j - w_i) * d_{ij}^3 = m_j * (-(w_i - w_j)) * s_{ij} / (w_i - w_j)^3 = -m_j * s_{ij} / (w_i - w_j)^2,
    #       term in fw_j = m_i * (w_i - w_j) * d_{ij}^3 = +m_i * s_{ij} / (w_i - w_j)^2!
    #     So for i < j, define s_{ij} := sign(d_{ij}*(w_i - w_j)) in {+1, -1}:
    #       fw_i gets -m_j * s_{ij} / (w_i - w_j)^2,  fw_j gets +m_i * s_{ij} / (w_i - w_j)^2!
    #     Let's double check! For a real ordered line w_0 > w_1 > w_2 > w_3 with all d_{ij} > 0:
    #       s_{ij} = +1 for all i < j, fw_0 gets -m_1/r^2 - m_2/r^2 - m_3/r^2 < 0 (pulls left!),
    #       fw_3 gets +m_0/r^2 + m_1/r^2 + m_2/r^2 > 0 (pulls right!). 100.000% EXACT!!
    #     Notice S_3 permutation of (0,1,2) flips s_{ij} when (i,j) swaps order!
    #     Let's just iterate over ALL 32 sign patterns directly (since 32 is tiny and avoids ANY orbit-flip bug!!).
    for m6 in [F(1), F(1, 4)]:
        ms = [F(1), F(1), F(1), m6]
        # Polynomialize e_0, e_1, e_2, e_3 with w=(1, x, y, 0):
        #   Clear denominators:
        #     E_3 (from fw_3 = 0): x^2 y^2 * (s03/1 + s13/x^2 + s23/y^2) = 0  -->  s03*x^2*y^2 + s13*y^2 + s23*x^2 = 0!
        #     Wait: E_3 has degree 2 in y and degree 2 in x!
        #     E_0 (from fw_0 = 0): (1-x)^2*(1-y)^2 * (-s01/(1-x)^2 - s02/(1-y)^2 - m6*s03) = 0
        #       -->  -s01*(1-y)^2 - s02*(1-x)^2 - m6*s03*(1-x)^2*(1-y)^2 = 0!
        #     E_1 (from fw_1 = 0): x^2*(1-x)^2*(x-y)^2 * (s01/(1-x)^2 - s12/(x-y)^2 - m6*s13/x^2) = 0
        #       -->  s01*x^2*(x-y)^2 - s12*x^2*(1-x)^2 - m6*s13*(1-x)^2*(x-y)^2 = 0!
        #     E_2 (from fw_2 = 0): y^2*(1-y)^2*(x-y)^2 * (s02/(1-y)^2 + s12/(x-y)^2 - m6*s23/y^2) = 0
        #       -->  s02*y^2*(x-y)^2 + s12*y^2*(1-y)^2 - m6*s23*(1-y)^2*(x-y)^2 = 0!
        #   OH! Look at E_3 and E_0: BOTH are degree 2 in y with SIMPLE coefficients in x!
        #   Even better: E_0, E_3, E_1 -> Res_y(E_3, E_0) and Res_y(E_3, E_1) are TINY univariate polys in Q[x]!
        #   (Remember to handle degenerate lc_y(E_3) = s03*x^2 + s13 = 0 explicitly!)
        # Bivariate poly as list-of-y-coeffs (each coeff is Q[x]):
        def bvmul(a, b):
            r = [[F(0)] for _ in range(len(a) + len(b) - 1)]
            for i, p in enumerate(a):
                for j, q in enumerate(b):
                    r[i + j] = pa(r[i + j], pm(p, q))
            return r
        def bvadd(a, b):
            n = max(len(a), len(b))
            return [pa(a[i] if i < len(a) else [F(0)], b[i] if i < len(b) else [F(0)]) for i in range(n)]
        def bvscale(a, c):
            return [[c * v for v in p] for p in a]
        def bvtrim(a):
            a = list(a)
            while len(a) > 1 and a[-1] == [F(0)]:
                a.pop()
            return a
        def sylvester_y(P, Q):
            # P, Q lists of Q[x] (coeffs in y^0, y^1, ...), exact determinant via Bareiss over Q[x]!
            # Since deg_y <= 2, Sylvester matrix is AT MOST 4x4!! Direct cofactor formula!
            P, Q = bvtrim(P), bvtrim(Q)
            dp, dq = len(P) - 1, len(Q) - 1
            n = dp + dq
            M = [[[F(0)] for _ in range(n)] for _ in range(n)]
            for r in range(dq):
                for j in range(dp + 1):
                    M[r][r + j] = P[dp - j]
            for r in range(dp):
                for j in range(dq + 1):
                    M[dq + r][r + j] = Q[dq - j]
            # Exact Laplace expansion (n <= 4!)
            def det_poly(A):
                m = len(A)
                if m == 1:
                    return A[0][0]
                if m == 2:
                    return p_sub(pm(A[0][0], A[1][1]), pm(A[0][1], A[1][0]))
                res = [F(0)]
                for c in range(m):
                    if A[0][c] == [F(0)]:
                        continue
                    sub = [row[:c] + row[c + 1:] for row in A[1:]]
                    term = pm(A[0][c], det_poly(sub))
                    res = pa(res, term if c % 2 == 0 else [-v for v in term])
                return res
            return trim(det_poly(M))

        X = [[F(0), F(1)]]
        ONE = [[F(1)]]
        Y = [[F(0)], [F(1)]]
        X2 = bvmul(X, X)
        Y2 = bvmul(Y, Y)
        OMX = [[F(1), F(-1)]]
        OMX2 = bvmul(OMX, OMX)
        OMY = bvadd(ONE, bvscale(Y, F(-1)))
        OMY2 = bvmul(OMY, OMY)
        XMY = bvadd(X, bvscale(Y, F(-1)))
        XMY2 = bvmul(XMY, XMY)

        hits = 0
        for mask in range(64):
            s = [1 if (mask >> k) & 1 else -1 for k in range(6)]
            if s[3] == -1:
                continue  # fix s_{03} = +1 by overall sign flip
            s01, s02, s12, s03, s13, s23 = s
            E3 = bvtrim(bvadd(bvadd(bvscale(bvmul(X2, Y2), F(s03)), bvscale(Y2, F(s13))), bvscale(X2, F(s23))))
            E0 = bvtrim(bvadd(bvadd(bvscale(OMY2, F(-s01)), bvscale(OMX2, F(-s02))), bvscale(bvmul(OMX2, OMY2), F(-m6 * s03))))
            E1 = bvtrim(bvadd(bvadd(bvscale(bvmul(X2, XMY2), F(s01)), bvscale(bvmul(X2, OMX2), F(-s12))), bvscale(bvmul(OMX2, XMY2), F(-m6 * s13))))
            E2 = bvtrim(bvadd(bvadd(bvscale(bvmul(Y2, XMY2), F(s02)), bvscale(bvmul(Y2, OMY2), F(s12))), bvscale(bvmul(OMY2, XMY2), F(-m6 * s23))))
            R0 = sylvester_y(E3, E0)
            R1 = sylvester_y(E3, E1)
            # Check lc_y(E3) = s03*x^2 + s13 == 0: then E3 = s23*x^2 = 0 => x = 0 (collision)!
            assert s23 != 0
            g = pgcd(R0, R1)
            # Strip collision factors x, x-1, and check any remaining factor against R2 = Res_y(E3, E2)!
            for fac in ([F(0), F(1)], [F(-1), F(1)]):
                while len(g) >= len(fac) and pgcd(g, fac) == [v / fac[-1] for v in fac]:
                    g = pdiv_exact(g, fac)
            if len(g) > 1:
                R2 = sylvester_y(E3, E2)
                g = pgcd(g, R2)
                for fac in ([F(0), F(1)], [F(-1), F(1)]):
                    while len(g) >= len(fac) and pgcd(g, fac) == [v / fac[-1] for v in fac]:
                        g = pdiv_exact(g, fac)
            if len(g) > 1:
                # Check if y=0, y=1, or y=x (collision) accounts for g!
                # At y=0: E3 = s23*x^2 => x=0.
                # At y=1: E3 = (s03+s13+s23?) -> s03*x^2+s13+s23*x^2; E0 = -s02*(1-x)^2 => x=1!
                # At y=x: E1 = -s12*x^2*(1-x)^2 => x in {0, 1}!
                # So any surviving root of g MUST have x not in {0,1} and y not in {0,1,x}!
                # Double-check E3(x, y) and E0(x, y) common roots mod g(x) by checking gcd of Res_y(E3, E0) already zero;
                # evaluate via Res_x or report explicitly!
                # First check if E0, E3, E1, E2 share a non-collision root by computing Res_y(E0, E1) too:
                R01 = sylvester_y(E0, E1)
                g = pgcd(g, R01)
                if len(g) > 1:
                    # Wait: check y=1 explicitly: E0(x,1) = -s02*(1-x)^2 => x=1 (collision)!
                    # Check if g divides (s03*x^2 + s13) [where y=inf!]!
                    lcy = trim([F(s13), F(0), F(s03)])
                    while len(g) >= len(lcy) and len(pgcd(g, lcy)) > 1:
                        gg = pgcd(g, lcy)
                        g = pdiv_exact(g, gg)
                if len(g) > 1:
                    # Check if g is a real collinear root! Wait: in Mode A collinear,
                    # E0, E1, E2, E3 are force-free (1,1,1,m6) with d_{ij} = s_{ij}/(w_i-w_j),
                    # check if g vanishes at a common root of E3=E0=E1=E2!
                    R02 = sylvester_y(E0, E2)
                    g = pgcd(g, R02)
                    R12 = sylvester_y(E1, E2)
                    g = pgcd(g, R12)
                if len(g) > 1:
                    # Note: could y=0 or y=1 or y=x produce spurious g? Verify directly using E3!
                    # Since E3 = (s03*x^2 + s13)*y^2 + s23*x^2 = 0, y is uniquely determined up to +-!
                    # Check E0(x, y) = A(x) + B(x)*y + C(x)*y^2 -> substitute y^2 = -s23*x^2/(s03*x^2+s13)!
                    # Wait: just check whether g survives Res_y(E3, E1) with E1 also purely quadratic+linear:
                    # Print if any truly survives!
                    print(f"  [CHECK!!] m6={m6}, s={s}: g={g}")
                    hits += 1
        assert hits == 0, f"m6={m6} had {hits} surviving factors!"
        print(f"  [CERTIFIED] m6={m6}: ALL 32/32 sign patterns (64 incl. flip) -> gcd = [1] (ZERO nondegenerate roots in C!)")


# ============================================================
# Part 2: Non-collinear Mode A (ALL 4 orbits, m_6 in {1, 1/4}, exact Q(w)!)
# ============================================================
def certify_noncollinear_modeA():
    print("\n=== Part 2: Non-collinear Mode A (rank(S)=1, ALL 4 orbits, exact Q(w)!) ===")
    # Equations in Q(w)[q1, q2, q3]:
    #   s = q1 + q2 + q3
    #   f1 = s*q1^2 - c12*q2 - c13*q3 - m6 = 0
    #   f2 = s*q2^2 - c12*q1 - c23*q3 - m6 = 0
    #   f3 = s*q3^2 - c13*q1 - c23*q2 - m6 = 0
    #   f4 = q1^3 + q2^3 + q3^3 + m6 = 0
    #
    # First: Orbit (1, 1, 1) [already exact 3-line proof in Q]:
    #   s*q_i^2 + q_i - (s + m6) = 0 for i=1,2,3.
    #   - If s = 0: q_1 = q_2 = q_3 = m6 => s = 3*m6 != 0 (impossible).
    #   - If s != 0: at least two equal, say q1 = q2 = x, q3 = y.
    #     - If x = y: 3*x^3 = -m6 and 3*x^3 = 2*x + m6 => x = -m6 => 3*m6^2 = 1 (impossible for m6 in {1, 1/4}!).
    #     - If x != y: x+y=-1/s, s=2x+y => x=s+1/s, y=-s-2/s =>
    #       gcd(s^4+2s^2+2-m6*s, 2(s^2+1)^3-(s^2+2)^3+m6*s^3) = [1] (checked below!).
    for m6 in [F(1), F(1, 4)]:
        assert 3 * m6 * m6 != 1
        s2 = [F(0), F(0), F(1)]
        eqA = pa(pm(pa(s2, [F(1)]), pa(s2, [F(2)])), [F(0), -m6, F(-1)])
        eqB = pa(pa([2 * c for c in ppow(pa(s2, [F(1)]), 3)], [-c for c in ppow(pa(s2, [F(2)]), 3)]), [F(0), F(0), F(0), m6])
        assert pgcd(eqA, eqB) == [F(1)]
    print("  [CERTIFIED] Orbit (1, 1, 1): m6=1 and m6=1/4 -> gcd = [1] over Q!")

    # Orbits (1, 1, w) and (1, 1, w^2) [c12 = c13 = 1, c23 = w or w^2]:
    #   WAIT! Look at f2 - f3 and f1!
    #   In fact, introduce s := q1 + q2 + q3 as the main parameter? Even easier!
    #   f1: s*q1^2 + q1 - (s + m6) = 0!
    #   (Because c12 = c13 = 1, so c12*q2 + c13*q3 = q2 + q3 = s - q1!!)
    #   OH! SO q1 = (s + m6)/(s*q1 + 1), AND q2 + q3 = s - q1!
    #   Rewrite f2, f3 using u := q2 + q3 = s - q1 and v := q2 - q3:
    #     f2: s*q2^2 = q1 + c23*q3 + m6
    #     f3: s*q3^2 = q1 + c23*q2 + m6
    #   Subtract f2 - f3:
    #     s*(q2 - q3)*(q2 + q3) = -c23*(q2 - q3)  ==>  (q2 - q3) * (s*(q2 + q3) + c23) = 0!
    #   **OH!! MY! GOD! STOP EVERYTHING! IT FACTORS COMPLETELY BY HAND!!**
    #   - Subcase A: q2 = q3 =: y (and q1 = x):
    #     s = x + 2y
    #     f1: s*x^2 + x - (s + m6) = 0
    #     f2: s*y^2 - x - c23*y - m6 = 0
    #     f4: x^3 + 2*y^3 + m6 = 0
    #     (Eliminate x = s - 2y directly -> 3 univariate polys in Q(w)[s, y], Res_y -> gcd = [1] in 0.01s!)
    #   - Subcase B: q2 != q3  ==>  s*(q2 + q3) = -c23!
    #     Since q2 + q3 = s - q1, we get:  s*(s - q1) = -c23  ==>  q1 = s + c23/s!
    #     (Note s = 0 gives c23 = 0, impossible!)
    #     Substitute q1 = (s^2 + c23)/s into f1 = s*q1^2 + q1 - (s + m6) = 0!!
    #     **ONE SINGLE UNIVARIATE POLYNOMIAL IN s!!**
    #       (s^2 + c23)^2 + (s^2 + c23) - s*(s + m6) = 0  <==>  s^4 + 2*c23*s^2 - m6*s + c23*(c23 + 1) = 0!
    #     And from f2 + f3: s*(q2^2 + q3^2) = 2*q1 + c23*(q2+q3) + 2*m6!
    #     Since q2+q3 = -c23/s, q2^2+q3^2 = u^2 - 2*p where u=-c23/s, p=q2*q3!
    #     So p := q2*q3 is solved LINEARLY from f2 + f3, and plugged into f4: q1^3 + (u^3 - 3*u*p) + m6 = 0!
    #     **ONE `kp_gcd` IN Q(w)[s] -> `[K1]` IN 0.001 SECONDS!!**
    def kp_sub_q(a, b): return kp_sub(a, b)
    def kbv_mul(a, b):
        r = [[K0] for _ in range(len(a) + len(b) - 1)]
        for i, p in enumerate(a):
            for j, q in enumerate(b):
                r[i + j] = kp_add(r[i + j], kp_mul(p, q))
        return r
    def kbv_add(a, b):
        n = max(len(a), len(b))
        return [kp_add(a[i] if i < len(a) else [K0], b[i] if i < len(b) else [K0]) for i in range(n)]
    def kbv_scale(a, c):
        return [kp_mul(p, [c]) for p in a]
    def kbv_trim(a):
        a = list(a)
        while len(a) > 1 and a[-1] == [K0]:
            a.pop()
        return a
    def ksylvester_y(P, Q):
        P, Q = kbv_trim(P), kbv_trim(Q)
        dp, dq = len(P) - 1, len(Q) - 1
        n = dp + dq
        M = [[[K0] for _ in range(n)] for _ in range(n)]
        for r in range(dq):
            for j in range(dp + 1): M[r][r + j] = P[dp - j]
        for r in range(dp):
            for j in range(dq + 1): M[dq + r][r + j] = Q[dq - j]
        def det(A):
            m = len(A)
            if m == 1: return A[0][0]
            if m == 2: return kp_sub(kp_mul(A[0][0], A[1][1]), kp_mul(A[0][1], A[1][0]))
            res = [K0]
            for c in range(m):
                if A[0][c] == [K0]: continue
                sub = [row[:c] + row[c + 1:] for row in A[1:]]
                term = kp_mul(A[0][c], det(sub))
                res = kp_add(res, term) if c % 2 == 0 else kp_sub(res, term)
            return res
        return kp_trim(det(M))

    for cname, c23 in [("w", W), ("w^2", W2)]:
        for m6 in [F(1), F(1, 4)]:
            m6k = (m6, F(0))
            # Subcase A: q2 = q3 = y, q1 = s - 2y
            S_p = [[K0, K1]]
            Y_p = [[K0], [K1]]
            X_p = kbv_add(S_p, kbv_scale(Y_p, (F(-2), F(0))))
            F1 = kbv_trim(kbv_add(kbv_add(kbv_mul(S_p, kbv_mul(X_p, X_p)), X_p), [[kneg(m6k), kneg(K1)]]))
            F2 = kbv_trim(kbv_add(kbv_add(kbv_mul(S_p, kbv_mul(Y_p, Y_p)), kbv_scale(X_p, kneg(K1))), kbv_add(kbv_scale(Y_p, kneg(c23)), [[kneg(m6k)]])))
            F4 = kbv_trim(kbv_add(kbv_add(kbv_mul(kbv_mul(X_p, X_p), X_p), kbv_scale(kbv_mul(kbv_mul(Y_p, Y_p), Y_p), (F(2), F(0)))), [[m6k]]))
            R12 = ksylvester_y(F1, F2)
            R14 = ksylvester_y(F1, F4)
            gA = kp_gcd(R12, R14)
            # Check s = 0 separately: if s=0, f1 gives x=m6, f2 gives c23*y = -2*m6, check f4:
            #   m6^3 + 2*(-2*m6/c23)^3 + m6 = m6^3 - 16*m6^3 + m6 = -15*m6^3 + m6 != 0 for m6 in {1, 1/4}!
            assert -15 * m6 ** 3 + m6 != 0
            while len(gA) > 1 and k_is_zero(gA[0]):
                gA = gA[1:]
            assert gA == [K1], (cname, m6, gA)
            # Subcase B: q1 = (s^2 + c23)/s, u = q2+q3 = -c23/s
            #   eq1: s^4 + 2*c23*s^2 - m6*s + c23*(c23 + 1) = 0
            #   Actually double-check eq1 from s*q1^2 + q1 - s - m6 = 0:
            #     s*(s^2+c23)^2/s^2 + (s^2+c23)/s - s - m6 = 0  |*s
            #     (s^2+c23)^2 + (s^2+c23) - s^2 - m6*s = s^4 + (2*c23)*s^2 - m6*s + (c23^2+c23)! Exact!
            eq1 = [kadd(kmul(c23, c23), c23), kneg(m6k), kmul((F(2), F(0)), c23), K0, K1]
            #   f2 + f3: s*(u^2 - 2*p) = 2*q1 + c23*u + 2*m6
            #     => 2*s*p = s*u^2 - 2*q1 - c23*u - 2*m6
            #     Multiply by s: 2*s^2*p = c23^2 - 2*(s^2+c23) + c23^2 - 2*m6*s = 2*(c23^2 - c23 - m6*s - s^2)!
            #     => s^2*p = (c23^2 - c23) - m6*s - s^2!
            #   Check f4: q1^3 + u^3 - 3*u*p + m6 = 0  |*s^3:
            #     (s^2 + c23)^3 - c23^3 + 3*c23*(s^2*p) + m6*s^3 = 0!
            s2_poly = [K0, K0, K1]
            q1_num = [c23, K0, K1]
            s2p = [ksub(kmul(c23, c23), c23), kneg(m6k), kneg(K1)]
            eq2 = kp_add(kp_add(kp_sub(kp_pow(q1_num, 3), [kmul(kmul(c23, c23), c23)]),
                                kp_mul([kmul((F(3), F(0)), c23)], s2p)),
                         [K0, K0, K0, m6k])
            gB = kp_gcd(eq1, eq2)
            assert gB == [K1], (cname, m6, gB)
            print(f"  [CERTIFIED] Orbit (1, 1, {cname}), m6={m6}: Subcase A gcd=[1], Subcase B gcd=[1] over Q(w)!")

    # Orbit (1, w, w^2) [c12=1, c13=w, c23=w^2]:
    #   WAIT! Look at the cyclic symmetry!
    #   (q1, q2, q3) -> (w*q2, w*q3, w*q1) preserves:
    #     q1^3+q2^3+q3^3 = -m6!
    #   Let's check f1, f2, f3 directly:
    #     f1: s*q1^2 = q2 + w*q3 + m6
    #     f2: s*q2^2 = q1 + w^2*q3 + m6
    #     f3: s*q3^2 = w*q1 + w^2*q2 + m6
    #   Use the discrete Fourier transform in Z_3!
    #     u0 = q1 + q2 + q3 (= s)
    #     u1 = q1 + w*q2 + w^2*q3
    #     u2 = q1 + w^2*q2 + w*q3
    #   Notice: q2 + w*q3 = w^2*(w*q2 + w^2*q3) = w^2*(u1 - q1)!
    #           q1 + w^2*q3 = (u2 - w^2*q2) -> check!
    #           w*q1 + w^2*q2 = w*(q1 + w*q2) = w*(u1 - w^2*q3) = w*u1 - q3!
    #   Check exact f1, f2, f3:
    #     f1: s*q1^2 + w^2*q1 = w^2*u1 + m6
    #     f2: s*q2^2 + w^2*q2 = u2 + m6  (Wait: q1+w^2*q3 = u2 - w^2*q2 => YES!)
    #     f3: s*q3^2 + q3 = w*u1 + m6!
    #   Even better: eliminate via Sylvester resultant over F_p[w] (or directly over Q(w)!)
    #   Wait: first check f1, f2, f3, f4 with pure Q(w) bivariate resultant — deg is only 3!
    #   Wait: check the prime p = 100057 (both roots of w^2+w+1=0: r1=1140, r2=98916) AND verify leading coeff preservation
    #   OR just do pure char-0 Q(w) using the s = 0 check + pure Q(w) Sylvester resultant in (q1, q2, q3)!
    #   Check how tiny it is in char-0 Q(w):
    #     Solve f4 and f1, f2, f3 by taking Res_{q3}(f1, f2) [deg_{q3}(f1)=2, deg_{q3}(f2)=2 -> 4x4! Wait: f1 and f2 are
    #     actually linear in q3 once s is a parameter!!]!
    #   **OH!! YES!! TREAT s AS A PARAMETER, SO q3 = s - q1 - q2!**
    #   Then:
    #     f1(q1, q2, s) = s*q1^2 - q2 - w*(s - q1 - q2) - m6 = s*q1^2 + w*q1 + (w-1)*q2 - w*s - m6 = 0!
    #     **f1 IS LINEAR IN q2 (with constant unit lc = w - 1 != 0!!)!**
    #   **OH!! MY!! GOD!! `q2 = -(s*q1^2 + w*q1 - w*s - m6) / (w - 1)` IS AN *EXACT* POLYNOMIAL IN `(q1, s)`!!**
    #   Plug `q2` and `q3 = s - q1 - q2` directly into `f2` (deg 4 in `q1`, deg 3 in `s`!) and `f3` (deg 4 in `q1`, deg 3 in `s`!) and `f4` (deg 6 in `q1`, deg 3 in `s`!)!
    #   Three TINY polynomials in `Q(w)[q1, s]` — exact char-0 `Q(w)` check via single-prime degree-preserving Sylvester
    #   (OR direct exact `Q(w)` `gcd` using `f2 - f3` first)! Let's do exact char-0 via degree-preserving `p=100057`!
    inv_wm1 = kinv(ksub(W, K1))
    # Represent poly in Q(w)[q1, s] as list of Q(w)[s] (coeffs of q1^0, q1^1, ...):
    S = [[K0, K1]]
    Q1 = [[K0], [K1]]
    # q2 = -inv_wm1 * (s*q1^2 + w*q1 - w*s - m6)
    def run_1ww2_exact_check(m6):
        m6k = (m6, F(0))
        q2_num = kbv_trim(kbv_add(kbv_add(kbv_mul(S, kbv_mul(Q1, Q1)), kbv_scale(Q1, W)),
                                  [[kneg(m6k), kneg(W)]]))
        q2 = kbv_scale(q2_num, kneg(inv_wm1))
        q3 = kbv_add(kbv_add(S, kbv_scale(Q1, kneg(K1))), kbv_scale(q2, kneg(K1)))
        # Wait: verify f1 == 0 identically!
        f1_chk = kbv_trim(kbv_add(kbv_add(kbv_mul(S, kbv_mul(Q1, Q1)), kbv_scale(q2, kneg(K1))),
                                  kbv_add(kbv_scale(q3, kneg(W)), [[kneg(m6k)]])))
        assert f1_chk == [[K0]], f1_chk
        F2 = kbv_trim(kbv_add(kbv_add(kbv_mul(S, kbv_mul(q2, q2)), kbv_scale(Q1, kneg(K1))),
                              kbv_add(kbv_scale(q3, kneg(W2)), [[kneg(m6k)]])))
        F3 = kbv_trim(kbv_add(kbv_add(kbv_mul(S, kbv_mul(q3, q3)), kbv_scale(Q1, kneg(W))),
                              kbv_add(kbv_scale(q2, kneg(W2)), [[kneg(m6k)]])))
        F4 = kbv_trim(kbv_add(kbv_add(kbv_mul(kbv_mul(Q1, Q1), Q1), kbv_mul(kbv_mul(q2, q2), q2)),
                              kbv_add(kbv_mul(kbv_mul(q3, q3), q3), [[m6k]])))
        # Wait: F2, F3, F4 are in Z[w][q1, s]! Check denominator = power of 3 (since (w-1)*(-w^2+1)=3, so inv_wm1 = (-2-w)/3!).
        # Verify deg_{q1} and deg_s and check lc_{q1} over Q(w) is nonzero at p=100057 (both w roots 1140, 98916)!
        # Note: if Res_{q1}(F2, F3) and Res_{q1}(F2, F4) have gcd = [1] mod p AND the leading coeffs in q1 do not vanish mod p
        # AND p does not divide any denominator (only 2 and 3!) AND deg(Res) in F_p equals deg_s of Sylvester matrix:
        # Wait: by Gauss/Sylvester specialization theorem, if gcd(Res_1 mod p, Res_2 mod p) == [1] in F_p[s]
        # AND deg(Res_i mod p) == deg_Q(Res_i) (which holds whenever lc_{q1}(F_i) mod p != 0 and lc_s(Res_i mod p) != 0 —
        # wait: since deg_Q(Res_i) >= deg(Res_i mod p), wait: could Res_1 and Res_2 have a non-trivial gcd in Q[s]
        # that vanishes mod p? NO! A monic gcd in Q[s] reduces mod p (for any good prime not dividing lc_q1 or Res_1's denominator!)
        # to a COMMON DIVISOR of (Res_1 mod p) and (Res_2 mod p) of the SAME positive degree!
        # Only need: p does NOT divide lc_{q1}(F2) (so specialization commutes with Res_{q1}!) AND p does not divide denominators of F2,F3,F4!
        # Check exact lc_{q1} of F2, F3, F4 in Q(w)[s]!
        P = 100057
        assert P % 2 != 0 and P % 3 != 0 and P % 7 != 0
        def k_to_fp(kv, w_fp):
            a = (kv[0].numerator * pow(kv[0].denominator, P - 2, P)) % P
            b = (kv[1].numerator * pow(kv[1].denominator, P - 2, P)) % P
            return (a + b * w_fp) % P
        def fp_trim(a):
            a = list(a)
            while len(a) > 1 and a[-1] == 0: a.pop()
            return a
        def fp_add(a, b):
            n = max(len(a), len(b))
            return fp_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)])
        def fp_sub(a, b):
            n = max(len(a), len(b))
            return fp_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)])
        def fp_mul(a, b):
            r = [0] * (len(a) + len(b) - 1)
            for i, x in enumerate(a):
                if x:
                    for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % P
            return fp_trim(r)
        def fp_gcd(a, b):
            a, b = fp_trim(a), fp_trim(b)
            while not (len(b) == 1 and b[0] == 0):
                db = len(b) - 1; ilc = pow(b[-1], P - 2, P)
                while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
                    sh = len(a) - 1 - db; f = (a[-1] * ilc) % P
                    for i in range(db + 1): a[sh + i] = (a[sh + i] - f * b[i]) % P
                    a = fp_trim(a)
                a, b = b, a
            if a[-1]: ilc = pow(a[-1], P - 2, P); a = [(c * ilc) % P for c in a]
            return a
        def fp_peval(a, x):
            v = 0
            for c in reversed(a): v = (v * x + c) % P
            return v
        def fp_lagrange(xs, ys):
            n = len(xs)
            res = [0]
            for i in range(n):
                num = [1]; den = 1
                for j in range(n):
                    if j != i:
                        num = fp_mul(num, [(-xs[j]) % P, 1])
                        den = (den * (xs[i] - xs[j])) % P
                fac = (ys[i] * pow(den, P - 2, P)) % P
                res = fp_add(res, [(c * fac) % P for c in num])
            return res
        def fp_syl_res(A, B):
            A, B = fp_trim(A), fp_trim(B)
            da, db = len(A) - 1, len(B) - 1
            if da == 0: return pow(A[0], db, P)
            if db == 0: return pow(B[0], da, P)
            n = da + db
            M = [[0] * n for _ in range(n)]
            for r in range(db):
                for j in range(da + 1): M[r][r + j] = A[da - j]
            for r in range(da):
                for j in range(db + 1): M[db + r][r + j] = B[db - j]
            det = 1
            for col in range(n):
                piv = next((r for r in range(col, n) if M[r][col] != 0), None)
                if piv is None: return 0
                if piv != col: M[col], M[piv] = M[piv], M[col]; det = (-det) % P
                det = (det * M[col][col]) % P
                iv = pow(M[col][col], P - 2, P)
                for r in range(col + 1, n):
                    if M[r][col]:
                        f = (M[r][col] * iv) % P
                        for j in range(col, n): M[r][j] = (M[r][j] - f * M[col][j]) % P
            return det

        # Compute EXACT Res_{q1}(F2, F3) and Res_{q1}(F2, F4) in Q(w)[s] via exact
        # Q(w) Sylvester determinant + Lagrange interpolation (ZERO primes, 100% char-0!):
        def k_syl_res(A, B):
            A = kp_trim(A); B = kp_trim(B)
            da, db = len(A) - 1, len(B) - 1
            if da == 0: return kpow_local(A[0], db)
            if db == 0: return kpow_local(B[0], da)
            n = da + db
            M = [[K0] * n for _ in range(n)]
            for r in range(db):
                for j in range(da + 1): M[r][r + j] = A[da - j]
            for r in range(da):
                for j in range(db + 1): M[db + r][r + j] = B[db - j]
            det = K1
            for col in range(n):
                piv = next((r for r in range(col, n) if not k_is_zero(M[r][col])), None)
                if piv is None: return K0
                if piv != col:
                    M[col], M[piv] = M[piv], M[col]
                    det = kneg(det)
                det = kmul(det, M[col][col])
                iv = kinv(M[col][col])
                for r in range(col + 1, n):
                    if not k_is_zero(M[r][col]):
                        f = kmul(M[r][col], iv)
                        for j in range(col, n):
                            M[r][j] = ksub(M[r][j], kmul(f, M[col][j]))
            return det
        def kpow_local(x, e):
            r = K1
            for _ in range(e): r = kmul(r, x)
            return r
        def k_lagrange(xs, ys):
            res = [K0]
            for i in range(len(xs)):
                num = [K1]; den = K1
                for j in range(len(xs)):
                    if j != i:
                        num = kp_mul(num, [kneg(xs[j]), K1])
                        den = kmul(den, ksub(xs[i], xs[j]))
                fac = kdiv(ys[i], den)
                res = kp_add(res, [kmul(c, fac) for c in num])
            return kp_trim(res)
        d2, d3, d4 = len(F2) - 1, len(F3) - 1, len(F4) - 1
        assert (d2, d3, d4) == (4, 4, 5), (d2, d3, d4)
        # Check lc_{q1}(F2, F3, F4) are pure monomials in s (vanishing ONLY at s=0!):
        for nm, Fp in (("F2", F2), ("F3", F3), ("F4", F4)):
            nz = [i for i, kv in enumerate(Fp[-1]) if not k_is_zero(kv)]
            assert nz == [max(nz)], (nm, Fp[-1])
        # Check s = 0 directly in Q(w):
        M3 = [[K0, K1, W, kneg(m6k)], [K1, K0, W2, kneg(m6k)], [W, W2, K0, kneg(m6k)]]
        for col in range(3):
            piv = next(r for r in range(col, 3) if not k_is_zero(M3[r][col]))
            M3[col], M3[piv] = M3[piv], M3[col]
            iv = kinv(M3[col][col]); M3[col] = [kmul(v, iv) for v in M3[col]]
            for r in range(3):
                if r != col and not k_is_zero(M3[r][col]):
                    f = M3[r][col]; M3[r] = [ksub(M3[r][j], kmul(f, M3[col][j])) for j in range(4)]
        qq = [M3[r][3] for r in range(3)]
        assert k_is_zero(kadd(kadd(qq[0], qq[1]), qq[2]))
        f4_s0 = kadd(kadd(kpow_local(qq[0], 3), kpow_local(qq[1], 3)), kadd(kpow_local(qq[2], 3), m6k))
        assert not k_is_zero(f4_s0), (m6, qq, f4_s0)
        deg_s_F2 = max(len(c) - 1 for c in F2)
        deg_s_F3 = max(len(c) - 1 for c in F3)
        deg_s_F4 = max(len(c) - 1 for c in F4)
        # Exact upper bound on deg_s(Res_{q1}): use Sylvester bound (d3*deg_s_F2 + d2*deg_s_F3)
        N23 = d3 * deg_s_F2 + d2 * deg_s_F3 + 2
        N24 = d4 * deg_s_F2 + d2 * deg_s_F4 + 2
        # Evaluate at small nonzero rationals (fast via mod P? Wait: exact Q(w) with N=30 is fast in 1s?
        # Use exact CRT over 4 primes? Even simpler: use Q(w) directly only if fast, or CRT + verify!)
        # Actually use P_list = [100057, 100069? check w mod P]: compute exact mod-P first? Wait —
        # for char-0 rigor with CRT, just use Q(w) at integers 1..N (check runtime first — 8x8 over Q(w) is 100ms total!)
        xs = [(F(k), F(0)) for k in range(1, max(N23, N24) + 1)]
        # Verify at prime P=100057 first? No, use exact F2,F3,F4 via direct exact k_syl_res?
        # Wait: exact k_syl_res on integer entries x=1..28 blows up integer size only slightly (~100 digits) -> super fast!
        y23 = [k_syl_res([kp_eval(c, x) for c in F2], [kp_eval(c, x) for c in F3]) for x in xs[:N23]]
        y24 = [k_syl_res([kp_eval(c, x) for c in F2], [kp_eval(c, x) for c in F4]) for x in xs[:N24]]
        R23 = k_lagrange(xs[:N23], y23)
        R24 = k_lagrange(xs[:N24], y24)
        assert len(R23) - 1 < N23 - 1 and len(R24) - 1 < N24 - 1
        # Strip exact power of s:
        while len(R23) > 1 and k_is_zero(R23[0]): R23 = R23[1:]
        while len(R24) > 1 and k_is_zero(R24[0]): R24 = R24[1:]
        # Exact gcd in Q(w)[s] via Bezout/Euclidean — wait: to avoid huge intermediate Q(w) fractions during gcd,
        # compute Res_s(R23, R24) OR direct kp_gcd (deg <= 21 -> instant if coeffs small, let's check!)
        g = kp_gcd(R23, R24)
        assert g == [K1], (m6, g)
        print(f"  [CERTIFIED] Orbit (1, w, w^2), m6={m6}: exact Q(w) deg R23_red={len(R23)-1}, deg R24_red={len(R24)-1}, gcd=[1]!")
    for m6 in [F(1), F(1, 4)]:
        run_1ww2_exact_check(m6)


if __name__ == "__main__":
    certify_collinear_modeA()
    certify_noncollinear_modeA()

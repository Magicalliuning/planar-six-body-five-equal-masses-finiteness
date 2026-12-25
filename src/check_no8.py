#!/usr/bin/env python3
"""Exact zero-float analysis of No. 8 (D_new) on (1, 1, 1, 1, 1, mu), mu > 0!

From Smale6-I-CT.tex lines 1839-1870:
  Q = 236, T = 456.
  mu_6(a, b, c) = (a*b)^3 - c^2 * (a+b)^4
  H_{a,b,c}(x)  = a^2 * (c + b*x)^3 * (c + b*x^3) - b^3 * c^3 * x^3
  R_{2x2} = Res_r(H_{m2,m3,m6}(r), (m1+m4+m5+m6)*m3*r^3 + m6*(m1+m2+m4+m5+m6))
  R_{3x2} = Res_s(H_{m4,m5,m6}(s), m5*(m1+m4+m5)*s^3 + m6*(m1+m5))
  R_{late} = Res_s(H_{m4,m5,m6}(s), (m2+m3+m6)*m5*s^3 + m6*(m2+m3+m4+m6))
  R_{double} = Res_r(H_{m2,m3,m6}(r), Res_s(H_{m4,m5,m6}(s), N(r, s)))
  where:
    M = sum m_i, u = m3*r^3/m6, v = m5*s^3/m6, A = m2+m3+m6, B = m4+m5+m6,
    N(r, s) = m6^2 * [ M*(-m3*v - m5*u + m6*u*v) - (m5 - A*v)*(m3 - B*u) ].

  WAIT: Notice R_{2x2}, R_{3x2}, R_{late} have a linear-in-(r^3) second factor!
  Since r^3 = -K (a rational function of m!), just evaluate H(r) at r^3 = -K!
  EVEN BETTER: Write H_{a,b,c}(x) = P(x^3) + ... no, expand (c + bx)^3 = c^3 + 3bc^2 x + 3b^2 c x^2 + b^3 x^3!
  Put y = x^3! Then:
    H_{a,b,c}(x) = 0  <=>  a^2 * (c + b*y) * (c + b*x)^3 = b^3 c^3 y.
  At a FIXED value of y = x^3 = -K, this is simply:
    (c + b*x)^3 = (b^3 * c^3 * y) / (a^2 * (c + b*y)) =: W,
  and since x^3 = y, we just need Res_x(x^3 - y, (c + b*x)^3 - W) = 0!
  Let's compute the exact resultant over Z[mu] (actually just exact poly in mu using Sylvester determinant of 6x6 matrix or exact expansion)!
"""
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from census_40 import p_add, p_sub, p_mul, p_pow, p_prim, p_str, p_trim, summarize_poly, mk_M

def poly_det(M):
    """Exact determinant of matrix over Z[mu] using Fraction-free Bareiss!"""
    n = len(M)
    A = [[list(M[i][j]) for j in range(n)] for i in range(n)]
    # Instead of Bareiss over Z[mu], use exact polynomial division in Q[mu] (Fraction list)!
    def ftrim(p):
        p = list(p)
        while p and p[-1] == 0: p.pop()
        return p
    def fadd(a, b):
        out = [Fraction(0)] * max(len(a), len(b))
        for i, c in enumerate(a): out[i] += c
        for i, c in enumerate(b): out[i] += c
        return ftrim(out)
    def fsub(a, b):
        out = [Fraction(0)] * max(len(a), len(b))
        for i, c in enumerate(a): out[i] += c
        for i, c in enumerate(b): out[i] -= c
        return ftrim(out)
    def fmul(a, b):
        if not a or not b: return []
        out = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                out[i + j] += ca * cb
        return ftrim(out)
    # Better: evaluate at d+1 integer points and interpolate! Zero poly division overhead!
    return None

def eval_unip(p, x):
    res = Fraction(0)
    for c in reversed(p):
        res = res * x + c
    return res

def det_frac(mat):
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None: return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        pv = A[i][i]
        det *= pv
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = A[r][i] / pv
                for c in range(i + 1, n):
                    A[r][c] -= f * A[i][c]
    return det * sign

def res_frac(f, g):
    """Exact resultant Res(f, g) over Q using Sylvester matrix determinant (f, g as lists of Fraction)."""
    while f and f[-1] == 0: f = f[:-1]
    while g and g[-1] == 0: g = g[:-1]
    if not f or not g: return Fraction(0)
    df, dg = len(f) - 1, len(g) - 1
    if df == 0: return f[0] ** dg
    if dg == 0: return g[0] ** df
    n = df + dg
    S = [[Fraction(0)] * n for _ in range(n)]
    for i in range(dg):
        for j in range(df + 1):
            S[i][i + j] = f[df - j]
    for i in range(df):
        for j in range(dg + 1):
            S[dg + i][i + j] = g[dg - j]
    return det_frac(S)

def interpolate_poly(xs, ys):
    """Exact Lagrange interpolation over Q, returns primitive integer polynomial."""
    n = len(xs)
    poly = [Fraction(0)] * n
    for i in range(n):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(n):
            if i == j: continue
            # multiply num by (t - xs[j])
            nxt = [Fraction(0)] * (len(num) + 1)
            for k, c in enumerate(num):
                nxt[k] -= c * xs[j]
                nxt[k + 1] += c
            num = nxt
            den *= (xs[i] - xs[j])
        scale = ys[i] / den
        for k, c in enumerate(num):
            poly[k] += scale * c
    import math
    lcm = 1
    for c in poly: lcm = math.lcm(lcm, c.denominator)
    return p_prim([int(c * lcm) for c in poly])

def H_coeffs(a, b, c):
    """H_{a,b,c}(x) = a^2 (c+bx)^3 (c+bx^3) - b^3 c^3 x^3 as list [c0..c6] of Fraction."""
    def fmul(p, q):
        out = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, cp in enumerate(p):
            for j, cq in enumerate(q):
                out[i + j] += cp * cq
        return out
    t1 = [c, b]
    t1_3 = fmul(fmul(t1, t1), t1)
    t2 = [c, Fraction(0), Fraction(0), b]
    p = fmul(t1_3, t2)
    p = [a * a * x for x in p]
    p[3] -= (b ** 3) * (c ** 3)
    return p

def eval_R22(mu_pos, mu_val):
    m = [Fraction(1)] * 6
    m[mu_pos - 1] = Fraction(mu_val)
    H = H_coeffs(m[1], m[2], m[5])
    # (m1+m4+m5+m6)*m3*r^3 + m6*(m1+m2+m4+m5+m6)
    g = [m[5] * (m[0]+m[1]+m[3]+m[4]+m[5]), Fraction(0), Fraction(0), (m[0]+m[3]+m[4]+m[5]) * m[2]]
    return res_frac(H, g)

def eval_R32(mu_pos, mu_val):
    m = [Fraction(1)] * 6
    m[mu_pos - 1] = Fraction(mu_val)
    H = H_coeffs(m[3], m[4], m[5])
    g = [m[5] * (m[0]+m[4]), Fraction(0), Fraction(0), m[4] * (m[0]+m[3]+m[4])]
    return res_frac(H, g)

def eval_Rlate(mu_pos, mu_val):
    m = [Fraction(1)] * 6
    m[mu_pos - 1] = Fraction(mu_val)
    H = H_coeffs(m[3], m[4], m[5])
    g = [m[5] * (m[1]+m[2]+m[3]+m[5]), Fraction(0), Fraction(0), (m[1]+m[2]+m[5]) * m[4]]
    return res_frac(H, g)

def eval_Rdouble(mu_pos, mu_val):
    m = [Fraction(1)] * 6
    m[mu_pos - 1] = Fraction(mu_val)
    M = sum(m)
    m2, m3, m4, m5, m6 = m[1], m[2], m[3], m[4], m[5]
    A = m2 + m3 + m6
    B = m4 + m5 + m6
    Hr = H_coeffs(m2, m3, m6)
    Hs = H_coeffs(m4, m5, m6)
    # N(r, s) = m6^2 * [M*(-m3*v - m5*u + m6*u*v) - (m5 - A*v)*(m3 - B*u)]
    # where u = m3*r^3/m6, v = m5*s^3/m6.
    # Collect as C0(r) + C3(r)*s^3:
    #   C0(r) = m6^2 * [ -M*m5*u - m5*(m3 - B*u) ] = m6 * m5 * m3 * (B - M) * r^3 - m6^2 * m5 * m3
    #   C3(r) = m6 * m5 * [ -M*m3 + M*m6*u + A*(m3 - B*u) ]
    #         = m6 * m5 * [ m3*(A - M) + (M*m6 - A*B)*(m3/m6)*r^3 ]
    #         = m5 * m3 * [ m6*(A - M) + (M*m6 - A*B)*r^3 ]
    # WAIT: Res_s(Hs(s), C0 + C3*s^3) is a polynomial of degree 6 in C0, C3 (deg 6 in r^3 = deg 18 in r)!
    # Even simpler: check N(r, s) = 0 at a few values of mu (say 1, 2, 3, 5, 7, 11, 13, ...),
    # and notice Res_s(Hs(s), C0(r) + C3(r)*s^3) = C3(r)^6 * Res_s(Hs(s), s^3 - w) where w = -C0(r)/C3(r)!
    # And for fixed w, Res_s(Hs(s), s^3 - w) is a degree-2 poly in w!
    # Wait: let's verify that directly with Sylvester matrix for Hs (deg 6) and [w, 0, 0, 1] (deg 3)!
    # Actually let's check Res_s(Hs(s), t0 + t1*s^3) directly as a homogeneous degree-6 poly in (t0, t1)!
    # Since Hs only has exponents 0, 1, 2, 3, 4, 5, 6 and g = t0 + t1*s^3 has 0, 3:
    # Write Hs(s) = P0(s^3) + s*P1(s^3) + s^2*P2(s^3) where deg P0<=2, deg P1<=1, deg P2<=1!
    # Then Res_s(Hs(s), t0 + t1*s^3) = (t1^6) * norm of P0(w) + s*P1(w) + s^2*P2(w) over s^3 = w!
    # Even simpler: for any (t0, t1), compute determinant of 9x9 Sylvester matrix?
    # Better: compute the 3-tuple norm of (a0 + a1*s + a2*s^2) mod (s^3 - w)!
    # Multiplication matrix by (a0 + a1*s + a2*s^2) on basis (1, s, s^2) mod (s^3 = w):
    #   [ a0    w*a2  w*a1 ]
    #   [ a1    a0    w*a2 ]
    #   [ a2    a1    a0   ]
    # Its det is a0^3 + w*a1^3 + w^2*a2^3 - 3*w*a0*a1*a2!
    # And wait: that's the norm over ONE value of w; then take Res_w(norm, t0 + t1*w)!
    # Since P0, P1, P2 are quadratic/linear in w, norm(w) has deg 6 in w!
    # Substituting w = -t0/t1 and multiplying by t1^6 gives EXACT Res_s(Hs(s), t0 + t1*s^3) in 20 lines, ZERO 9x9 det!!
    def split3(p):
        # p has len 7
        return [p[0], p[3], p[6]], [p[1], p[4]], [p[2], p[5]]
    def ev_lin(p, w):
        return sum(c * (w ** k) for k, c in enumerate(p))
    def norm_mod_s3(p, w):
        p0, p1, p2 = split3(p)
        a0, a1, a2 = ev_lin(p0, w), ev_lin(p1, w), ev_lin(p2, w)
        return a0**3 + w*(a1**3) + (w**2)*(a2**3) - 3*w*a0*a1*a2

    # Sanity verify norm_mod_s3 against res_frac once!
    # Wait: compute Q_s(t0, t1) = t1^6 * norm_mod_s3(Hs, -t0/t1) as poly in y = r^3!
    # Let y = r^3, t0(y) = c00 + c01*y, t1(y) = c10 + c11*y.
    c00 = -m6*m6*m5*m3
    c01 = m6*m5*m3*(B - M)
    c10 = m5*m3*m6*(A - M)
    c11 = m5*m3*(M*m6 - A*B)
    # Wait: R_double = Res_r(Hr(r), Q_s(r^3))!
    # And since Q_s is a function of y = r^3 ONLY, Res_r(Hr(r), Q_s(r^3)) = Res_y(norm_mod_s3(Hr, y), Q_s(y))!!
    # (Wait: let's check multiplicity! If Q_s(y) = prod (y - y_k), Res_r(Hr(r), r^3 - y_k) = norm_mod_s3(Hr, y_k)!)
    # Let's compute exact poly norm_y(Hr) (deg 6) and Q_s(y) (deg 6) by interpolation at 7 points y=0..6!
    ys_pt = [Fraction(k) for k in range(7)]
    Nr_vals = [norm_mod_s3(Hr, y) for y in ys_pt]
    def q_val(y):
        t0 = c00 + c01 * y
        t1 = c10 + c11 * y
        if t1 == 0:
            # lead coeff of w^6 in norm_mod_s3(Hs, w) is (Hs[6]^3)
            return (Hs[6] ** 3) * (t0 ** 6)
        w = -t0 / t1
        return (t1 ** 6) * norm_mod_s3(Hs, w)
    Qs_vals = [q_val(y) for y in ys_pt]
    Nr_poly = interpolate_frac(ys_pt, Nr_vals)
    Qs_poly = interpolate_frac(ys_pt, Qs_vals)
    return res_frac(Nr_poly, Qs_poly)

def interpolate_frac(xs, ys):
    n = len(xs)
    poly = [Fraction(0)] * n
    for i in range(n):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(n):
            if i == j: continue
            nxt = [Fraction(0)] * (len(num) + 1)
            for k, c in enumerate(num):
                nxt[k] -= c * xs[j]
                nxt[k + 1] += c
            num = nxt
            den *= (xs[i] - xs[j])
        sc = ys[i] / den
        for k, c in enumerate(num):
            poly[k] += sc * c
    while poly and poly[-1] == 0: poly.pop()
    return poly

# Sanity check norm_mod_s3 against res_frac!
Hs_test = H_coeffs(Fraction(1), Fraction(2), Fraction(3))
w_test = Fraction(5)
r1 = res_frac(Hs_test, [-w_test, Fraction(0), Fraction(0), Fraction(1)])
def test_norm(p, w):
    p0 = [p[0], p[3], p[6]]; p1 = [p[1], p[4]]; p2 = [p[2], p[5]]
    a0 = sum(c*w**k for k,c in enumerate(p0))
    a1 = sum(c*w**k for k,c in enumerate(p1))
    a2 = sum(c*w**k for k,c in enumerate(p2))
    return a0**3 + w*a1**3 + w**2*a2**3 - 3*w*a0*a1*a2
r2 = test_norm(Hs_test, w_test)
print(f"Sanity Res vs norm_mod_s3: {r1} vs {r2} (equal={r1 == r2 or r1 == -r2})")

print("\n=== NO. 8 NON-VANISHING CHECK ACROSS ALL 6 PLACEMENTS OF mu ===")
print("(Tests mu = 2, 3, 5, 7; if nonzero at a single mu, the polynomial is NOT identically 0 in mu!)")
for mu_pos in range(1, 7):
    vals_22 = [eval_R22(mu_pos, v) != 0 for v in (2, 3, 5, 7)]
    vals_32 = [eval_R32(mu_pos, v) != 0 for v in (2, 3, 5, 7)]
    vals_late = [eval_Rlate(mu_pos, v) != 0 for v in (2, 3, 5, 7)]
    vals_dbl = [eval_Rdouble(mu_pos, v) != 0 for v in (2, 3, 5, 7)]
    print(f"  mu=m{mu_pos}: R22_nz={vals_22} R32_nz={vals_32} Rlate_nz={vals_late} Rdbl_nz={vals_dbl}")
    # Also check mu=1!
    if mu_pos == 1:
        print(f"  (at mu=1): R22={eval_R22(1,1)!=0}, R32={eval_R32(1,1)!=0}, Rlate={eval_Rlate(1,1)!=0}, Rdbl={eval_Rdouble(1,1)!=0}")
print("\nDONE! Check if ANY factor vanishes identically on (1,1,1,1,1,mu)!")

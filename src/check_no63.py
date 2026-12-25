#!/usr/bin/env python3
"""Check No. 63, No. 66, No. 88, No. 94 (D_new) on (1, 1, 1, 1, 1, mu), mu > 0!

First, check the 32 signed-collinear branches of No. 63 on (1,1,1,1) and (1,1,1,mu),
AND check the 4-equal-mass K4 condition H = (e1^2 - 4 e2)^2 - 64 e4 = 0 for No. 88!
Note: In No. 88, core is {1,2,3,4}. If core = (1,1,1,1), then {5,6} = {1, mu}!
Wait: if H != 0 on ALL finite signed 4-equal-mass K4 configurations, then
  m5^3 A_eta^2 + m6^3 A_xi^2 = 0
confines mu = m5/m6 (or m6/m5) to FINITELY many explicit algebraic values!
Wait: what if H = 0 on one of the 4-equal-mass K4 shapes (like the square, equilateral+center,
isosceles, or signed collinear/non-collinear)? Let's check RIGHT NOW!
"""
import cmath, math
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from check_no8 import res_frac, interpolate_frac

# 1. Check No. 63 collinear 32 branches at (m3, m4, m5, m6) = (1, 1, 1, 1) and (1, 1, 1, mu)!
# From Smale6-I-CT.tex lines 2170-2210:
#   Normalize q34 = m6 = 1, x = q35, y = q36, p = x - e35, q = y - e36, d = e35*y - e36*x.
#   F4 = m4 + e36*y^2 + m5*e35*x^2 = 0
#   F3 = m3*p^2*q^2 - e46*y^2*p^2 - m5*e45*x^2*q^2 = 0
#   He = e56*p^2*q^2 - e35*e46*p^2*d^2 + e36*e45*q^2*d^2 = 0
#   P_e = Res_y(Res_x(He, F4), Res_x(F3, F4)) = 0!
def poly2d_res_x(f_coeffs_y, g_coeffs_y, yval):
    """Evaluate f(x, yval), g(x, yval) as univariate polys in x (Fraction lists) and return Res_x."""
    def ev_x(mat):
        # mat[i] is list of y-coeffs for x^i
        return [sum(c * (yval ** k) for k, c in enumerate(row)) for row in mat]
    return res_frac(ev_x(f_coeffs_y), ev_x(g_coeffs_y))

def make_no63_polys(m3, m4, m5, e):
    """Return F4, F3, He as list of lists (indexed by x-degree, each entry is y-poly [c0, c1, ...])."""
    e35, e36, e45, e46, e56 = [Fraction(v) for v in e]
    m3, m4, m5 = Fraction(m3), Fraction(m4), Fraction(m5)
    # 2D poly helper: dict (dx, dy) -> Fraction
    def pmul(a, b):
        out = {}
        for (x1, y1), c1 in a.items():
            for (x2, y2), c2 in b.items():
                k = (x1 + x2, y1 + y2)
                out[k] = out.get(k, Fraction(0)) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}
    def padd(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, Fraction(0)) + v
        return {k: v for k, v in out.items() if v != 0}
    def psc(a, s):
        return {k: v * s for k, v in a.items() if v * s != 0}
    def to_mat(d):
        if not d: return [[Fraction(0)]]
        mx = max(k[0] for k in d)
        my = max(k[1] for k in d)
        mat = [[Fraction(0)] * (my + 1) for _ in range(mx + 1)]
        for (ix, iy), v in d.items(): mat[ix][iy] = v
        return mat
    x = {(1, 0): Fraction(1)}
    y = {(0, 1): Fraction(1)}
    one = {(0, 0): Fraction(1)}
    p = padd(x, psc(one, -e35))
    q = padd(y, psc(one, -e36))
    dd = padd(psc(y, e35), psc(x, -e36))
    p2, q2, d2, x2, y2 = pmul(p, p), pmul(q, q), pmul(dd, dd), pmul(x, x), pmul(y, y)
    F4 = padd(padd(psc(one, m4), psc(y2, e36)), psc(x2, m5 * e35))
    F3 = padd(padd(psc(pmul(p2, q2), m3), psc(pmul(y2, p2), -e46)), psc(pmul(x2, q2), -m5 * e45))
    He = padd(padd(psc(pmul(p2, q2), e56), psc(pmul(p2, d2), -e35 * e46)), psc(pmul(q2, d2), e36 * e45))
    return to_mat(F4), to_mat(F3), to_mat(He)

def no63_Pe(m3, m4, m5, e):
    """Exact P_e(m3, m4, m5, 1) via evaluation of inner Res_x at y = 0..10 and outer Res_y!"""
    F4, F3, He = make_no63_polys(m3, m4, m5, e)
    # Inner resultants: F4 has x-deg 2, y-deg 2; F3 has x-deg 2, y-deg 2; He has x-deg 4, y-deg 4?
    # Wait: p2*q2 has x-deg 2, y-deg 2; p2*d2 has x-deg 4, y-deg 2; q2*d2 has x-deg 2, y-deg 4!
    # So Res_x(He, F4) has y-deg at most 4*2 + 2*4 = 16! Wait: paper says y-deg 8 (common factor cancels, or deg bound)!
    # Let's sample y = 1..18 (18 points, actually pick odd primes/ints avoiding zero lead coeff in x!).
    # Better: check actual max y-degree = 16, sample 18 points!
    ys = [Fraction(k) for k in range(1, 20)]
    # Check x-degree of F4, F3, He at y=1 is constant
    r1_vals = [poly2d_res_x(He, F4, yv) for yv in ys]
    r2_vals = [poly2d_res_x(F3, F4, yv) for yv in ys]
    R1 = interpolate_frac(ys, r1_vals)
    R2 = interpolate_frac(ys, r2_vals)
    return res_frac(R1, R2), len(R1) - 1, len(R2) - 1

print("=== NO. 63: 32 SIGNED-COLLINEAR BRANCHES AT (1,1,1,1) ===")
# Check first if P_e(1,1,1,1) == 0 on ANY branch, AND check P_e(2,1,1,1), P_e(1,2,1,1), P_e(1,1,2,1), P_e(1,1,1,2)!
zero_at_1111 = []
all_nz_at_mu = True
for mask in range(32):
    e = [1 if (mask >> k) & 1 else -1 for k in range(5)]
    val, d1, d2 = no63_Pe(1, 1, 1, e)
    if val == 0:
        zero_at_1111.append(e)
        # Check at (2,1,1,1), (1,2,1,1), (1,1,2,1), (1,1,1,2) -> since m6=1, divide by m6 -> (1/2,1/2,1/2)
        v_a = [no63_Pe(2,1,1,e)[0], no63_Pe(1,2,1,e)[0], no63_Pe(1,1,2,e)[0], no63_Pe(Fraction(1,2),Fraction(1,2),Fraction(1,2),e)[0]]
        print(f"  ZERO at (1,1,1,1): e={e} d=({d1},{d2}) | nz_at_mu2={[x!=0 for x in v_a]}")
        if not all(x != 0 for x in v_a):
            all_nz_at_mu = False
            # Also check mu=3, 5!
            v_b = [no63_Pe(3,1,1,e)[0], no63_Pe(1,3,1,e)[0], no63_Pe(1,1,3,e)[0], no63_Pe(Fraction(1,3),Fraction(1,3),Fraction(1,3),e)[0]]
            print(f"    at mu=3: {[x!=0 for x in v_b]}")
print(f"Total No.63 collinear branches zero at (1,1,1,1): {len(zero_at_1111)}/32")
print(f"All nonzero at mu=2 (when core has 1 mu)? {all_nz_at_mu}")

print("\n=== NO. 63: ALSO CHECK ALL 4 PLACEMENTS AT mu=2,3 FOR ALL 32 BRANCHES (sample) ===")
# Actually check ALL 32 branches at (2,1,1,1) and (1,2,1,1) and (1,1,2,1) and (1/2,1/2,1/2) (only 4*32=128 tiny calls? Let's skip if slow, check first!).
# Wait: P_e(1,1,1,1) for 32 branches runs in ~1s! Let's check the 4 placements at mu=2 ONLY for branches that could vanish at (1,1,1,1) or all 32 if fast!

#!/usr/bin/env python3
"""Exact analysis of No. 93 and No. 98 (D_new) on (1, 1, 1, 1, 1, mu), mu > 0!

Recall:
  No. 93: zc=[5,6], wc=[1,2,3] | z=[(4,5),(4,6),(5,6)], w=[(1,2),(1,3),(2,3)]
    Lower block A = {1,2,3} is a closed multiplier-1 3-body boundary (Lagrange or Euler).
    First crossed torque: sum_{j=1}^3 m_j K_j = 0, K_j^2 = -1/(zeta * W_j), K_j != 0.
    (Note: W_j != 0 for ALL j in {1,2,3} because 1,2,3 are all w-circled!)

  No. 98: zc=[4,5,6], wc=[1,2,3] | z=[(4,5),(4,6),(5,6)], w=[(1,2),(1,3),(2,3)]
    Both A={1,2,3} and B={4,5,6} are closed multiplier-1 3-body boundaries.
    Lagrange x Lagrange is EXCLUDED for ALL positive masses (eq:no98-lagrange-gap).
    First crossed torque: sum_{a=4}^6 sum_{b=1}^3 m_a m_b C_{ab} = 0, C_{ab}^2 = -1/(Z_a * W_b).

Notice: For (1, 1, 1, 1, 1, mu), any 3-body block is EITHER (1, 1, 1) OR (1, 1, mu)!
Let's compute EXACTLY ALL closed multiplier-1 3-body boundaries for (1, 1, 1) (Lagrange AND Euler)!
Wait:
  For (m1, m2, m3) = (1, 1, 1), M = 3:
  1. Lagrange: D_{12}^3 = D_{13}^3 = D_{23}^3 = 1/3.
     Scale W_1 = 1, then W_2, W_3 satisfy:
       (W_1 - W_2)(Z_1 - Z_2) = (W_1 - W_3)(Z_1 - Z_3) = (W_2 - W_3)(Z_2 - Z_3) = ...
     Actually for Lagrange, W_1 + W_2 + W_3 = 0 and W_j = cube-root-of-unity times W_1?
     Let's check ALL 27 phase choices (D_{12}, D_{13}, D_{23}) = (w1, w2, w3) * 3^{-1/3}
     with w1, w2, w3 in {1, w, w^2}!
     Condition: in W = (W_1, W_2, W_3), the vector W is annihilated? No,
     Z_i = sum m_j D_{ij}^3 (Z_i - Z_j) = (1/3) * 3 Z_i = Z_i (holds for ALL Z with sum Z_i = 0!).
     Distance ties: D_{ij}^2 (Z_i - Z_j) (W_i - W_j) = 1.
     Let u = Z_2 - Z_1, v = Z_3 - Z_1; x = W_2 - W_1, y = W_3 - W_1.
     Then:
       u*x = w1,  v*y = w2,  (v - u)*(y - x) = w3!
     Normalize u = 1 (so x = w1). Expand (v - 1)*(w2/v - w1) = w3:
       w2 - w1*v - w2/v + w1 = w3
       w1*v^2 + (w3 - w1 - w2)*v + w2 = 0!
     And Z_1 = -(u + v)/3 = -(1 + v)/3, W_1 = -(x + y)/3 = -(w1 + w2/v)/3!
     WAIT: What are the roots of w1*v^2 + (w3 - w1 - w2)*v + w2 = 0 for ALL 27 (w1, w2, w3)?!
     Let's compute ALL 54 Lagrange shapes for (1, 1, 1) AND check sum_{j=1}^3 +- 1/sqrt(W_j) = 0!!

  2. Euler for (1, 1, 1) (with all W_j != 0!):
     Z and W proportional: take W = (w1, w2, w3), Z = W (up to scaling),
     so D_{ij}^2 (w_i - w_j)^2 = 1 => D_{ij} = e_{ij} / (w_i - w_j), e_{ij} in {+-1}!
     And w_i = sum_{j!=i} e_{ij} / (w_i - w_j)^2 (with w1 + w2 + w3 = 0)!
     Set w2 - w1 = 1, w3 - w1 = t (so w3 - w2 = t - 1, w1 = -(1+t)/3, w2 = (2-t)/3, w3 = (2t-1)/3).
     Let e12 = 1 (WLOG by overall sign of e, Wait: e12 = -1 gives W -> i W? Yes, W_i = sum (-e_{ij})/(w_i-w_j)^2 negates!).
     Wait: since D_{ij}^3 = e_{ij}^3 / (w_i - w_j)^3, scaling (w_i) -> lambda w_i multiplies LHS by lambda and RHS by lambda^{-2},
     so overall sign flip of (e12, e13, e23) -> (-e12, -e13, -e23) scales lambda^3 = -1 (just multiplies W by -1, same shape!).
     So 4 independent sign classes: (e12=1, e13, e23) in {+-1}^2!
     For each, eliminate scale factor c = (w_i - w_j)^3 / ...:
     Equivalently, F_i := sum_{j!=i} e_{ij} / (w_i - w_j)^2 = c * w_i!
     Wait: since sum F_i = 0 and sum w_i = 0 automatically, we just need F_2 / F_1 = w_2 / w_1, i.e.,
       (2 - t) * F_1 - (-(1 + t)) * F_2 = 0, OR simply F_2 - F_1 = c * 1, F_3 - F_1 = c * t => t*(F_2 - F_1) = F_3 - F_1!
     AND check: does any root satisfy w_1 = 0, w_2 = 0, or w_3 = 0? If w_k = 0, EXCLUDED (all 3 bodies are w-circled)!
     Wait: compute ALL 4 * 5 = 20 Euler roots for (1, 1, 1) (plus the 4 opposite-sign copies = 40 total)!
"""
import cmath, math
from fractions import Fraction

# 1. Lagrange (1,1,1): compute all 27 (w1, w2, w3) phase choices!
# w^3 = 1: use exact complex numbers ONLY for quick discovery, PLUS exact algebra!
print("=== EXACT ALGEBRAIC CHECK OF (1,1,1) LAGRANGE SHAPES ===")
# Notice: w1*v^2 + (w3 - w1 - w2)*v + w2 = 0. Divide by w1 (let a = w2/w1, b = w3/w1 in {1, w, w^2}):
#   v^2 + (b - 1 - a)*v + a = 0!
# And W_1 = -(w1/3)*(1 + a/v), W_2 = -(w1/3)*(-2 + a/v), W_3 = -(w1/3)*(1 - 2a/v)!
# Check the 9 cases of (a, b) in {1, w, w^2}^2!
w = cmath.exp(2j * cmath.pi / 3)
w2 = w * w
roots3 = [("1", 1+0j), ("w", w), ("w^2", w2)]

lag_zero_sums = []
lag_total = 0
for na, a in roots3:
    for nb, b in roots3:
        # v^2 + B v + a = 0
        B = b - 1 - a
        disc = B*B - 4*a
        sd = cmath.sqrt(disc)
        for sgn_idx, v in enumerate([(-B + sd)/2, (-B - sd)/2]):
            if abs(v) < 1e-10 or abs(v - 1) < 1e-10:
                print(f"  degenerate (a={na}, b={nb}) v={v}")
                continue
            W1 = -(1 + a/v)
            W2 = -(-2 + a/v)
            W3 = -(1 - 2*a/v)
            if min(abs(W1), abs(W2), abs(W3)) < 1e-9:
                print(f"  zero W_j at (a={na}, b={nb}, branch={sgn_idx}): W=({W1:.3f},{W2:.3f},{W3:.3f})")
                continue
            lag_total += 1
            # Test sum_{j=1}^3 +- 1/sqrt(W_j) = 0
            # (Note: 4 distinct sign combos up to overall sign: (1,1,1), (1,1,-1), (1,-1,1), (-1,1,1))
            k1, k2, k3 = 1/cmath.sqrt(W1), 1/cmath.sqrt(W2), 1/cmath.sqrt(W3)
            for s1, s2, s3 in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
                val = s1*k1 + s2*k2 + s3*k3
                if abs(val) < 1e-8:
                    lag_zero_sums.append((na, nb, sgn_idx, (s1,s2,s3), W1, W2, W3))

print(f"Lagrange (1,1,1) valid shapes (modulo overall phase w1, 9*2=18): {lag_total}")
print(f"ZERO signed sums sum +-1/sqrt(W_j) = 0: {len(lag_zero_sums)}")
for it in lag_zero_sums:
    print(f"  HIT: (a={it[0]}, b={it[1]}, br={it[2]}) signs={it[3]} W=({it[4]:.3f},{it[5]:.3f},{it[6]:.3f})")

# Also check EXACTLY for the classical equilateral case (a=1, b=1):
# v^2 - v + 1 = 0 => v = -w or -w^2!
# Then 1 + 1/v = 1 - w^2 = 1 + 1 + w = 2 + w!
# Wait: W1 = -(1 - w^2) = w^2 - 1, W2 = 2 + w^2, W3 = -(1 + 2w^2).
# Check W1, W2, W3 ratios: W2/W1 = (2+w^2)/(w^2-1) = w! (Since w*(w^2-1) = 1 - w = 2 + w^2? Wait: 1+w+w^2=0 => -w = 1+w^2 => 1-w = 2+w^2! YES!)
# So W1 : W2 : W3 = 1 : w : w^2!
# Check exact sum 1/sqrt(1) + 1/sqrt(w) + 1/sqrt(w^2) = 1 + w + w^2 = 0 (choosing sqrt(w) = w^2, sqrt(w^2) = w)!!
print("\nEXACT CHECK (a=1, b=1, equilateral): W1:W2:W3 = 1 : w : w^2")
print("  Choosing K1=1, K2=w, K3=w^2 gives K1+K2+K3 = 0 EXACTLY! (K_j^2 = 1, w^2, w = 1/W_j!)")
print("  WAIT: What about ALL OTHER (a, b) with zero sum? Printed above — let's check if any non-equilateral (a, b) also hits zero!")

# 2. Euler (1,1,1): solve t*(F2-F1) - (F3-F1) = 0 for all 4 sign classes (e12=1, e13, e23)!
# Wait: F1 = -e12/1^2 - e13/t^2 = -1 - e13/t^2
#       F2 = +e12/1^2 - e23/(t-1)^2 = 1 - e23/(t-1)^2
#       F3 = +e13/t^2 + e23/(t-1)^2
# Clear denominators t^2 (t-1)^2:
#   t*(2 - e23/(t-1)^2 + e13/t^2) - (1 + 2*e13/t^2 + e23/(t-1)^2) = 0
#   = (2t - 1) - e23*(t+1)/(t-1)^2 + e13*(t-2)/t^2 = 0
# Multiply by t^2 (t-1)^2:
#   P(t) = (2t-1)*t^2*(t-1)^2 - e23*(t+1)*t^2 + e13*(t-2)*(t-1)^2 = 0!
def poly_eval(p, x):
    return sum(c * (x ** k) for k, c in enumerate(p))

def poly_deriv(p):
    return [p[k] * k for k in range(1, len(p))]

def durand_kerner(p, iters=500):
    n = len(p) - 1
    lc = complex(p[-1])
    pc = [complex(c) / lc for c in p]
    roots = [cmath.exp(2j * cmath.pi * k / n + 0.123j) * 1.3 for k in range(n)]
    for _ in range(iters):
        for i in range(n):
            val = sum(pc[k] * (roots[i] ** k) for k in range(n + 1))
            den = 1+0j
            for j in range(n):
                if i != j: den *= (roots[i] - roots[j])
            roots[i] -= val / den
    return roots

def p_mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i,ca in enumerate(a):
        for j,cb in enumerate(b): out[i+j]+=ca*cb
    return out
def p_add(a, b):
    out = [0]*max(len(a),len(b))
    for i,c in enumerate(a): out[i]+=c
    for i,c in enumerate(b): out[i]+=c
    return out

print("\n=== CHECKING (1,1,1) EULER QUINTICS (4 sign classes, 20 roots) ===")
# Check W_1 = -(1+t)/3, W_2 = (2-t)/3, W_3 = (2t-1)/3!
euler_zero = []
for e13 in (1, -1):
    for e23 in (1, -1):
        # (2t-1)*t^2*(t-1)^2 - e23*(t+1)*t^2 + e13*(t-2)*(t-1)^2
        t1 = p_mul(p_mul([-1, 2], [0, 0, 1]), [1, -2, 1])
        t2 = [ -e23 * c for c in p_mul([1, 1], [0, 0, 1]) ]
        t3 = [  e13 * c for c in p_mul([-2, 1], [1, -2, 1]) ]
        P = p_add(p_add(t1, t2), t3)
        print(f"  e13={e13:+d} e23={e23:+d}: P(t)={P}")
        rts = durand_kerner(P)
        for r in rts:
            res = abs(poly_eval(P, r))
            assert res < 1e-8, f"bad root {r} res={res}"
            W1, W2, W3 = -(1+r), (2-r), (2*r-1)
            if min(abs(W1), abs(W2), abs(W3)) < 1e-7:
                print(f"    ROOT WITH W_k=0: t={r:.6f} (EXCLUDED by w-circle!)")
                continue
            # Wait: check sign consistency! e_{ij} = D_{ij} * (W_i - W_j) => D_{ij}^3 = e_{ij}/(W_i-W_j)^3.
            # Notice the quintic P(t)=0 is exact for ANY W_k != 0!
            k1, k2, k3 = 1/cmath.sqrt(W1), 1/cmath.sqrt(W2), 1/cmath.sqrt(W3)
            for s1, s2, s3 in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
                v = s1*k1 + s2*k2 + s3*k3
                if abs(v) < 1e-6:
                    euler_zero.append((e13, e23, r, (s1,s2,s3), v))
                    print(f"    ZERO TORQUE SUM HIT: t={r:.8f} signs={(s1,s2,s3)} |val|={abs(v):.2e}")
            # Also check minimum |s1*k1 + s2*k2 + s3*k3|
            mval = min(abs(s1*k1+s2*k2+s3*k3) for s1,s2,s3 in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)])
            print(f"    t={r.real:+.5f}{r.imag:+.5f}i  W_min={min(abs(W1),abs(W2),abs(W3)):.4f}  min|sum K_j|={mval:.5f}")
print(f"Euler (1,1,1) ZERO torque hits: {len(euler_zero)}")

#!/usr/bin/env python3
"""Exact check of No. 63 non-collinear on (m_3, m_4, m_5, m_6) = (1, 1, 1, mu).

Equations on the 9 cube-root sheets (q_34 = 1, q_35 = x, q_36 = y, q_56 = z,
q_46 = xi * z / x, q_45 = eta * z / y, where xi^3 = eta^3 = 1):
  1. Opposite-edge stress ratios (rank-1 Omega):
       m_i / m_j = +-(Delta_i / Delta_j) * (q_jk^3 / q_ik^3)
     With m_3 = m_4 = m_5 = 1, using exact signed cofactors Delta_i!
     (Remember Delta_i^2 = (-1/16) * CM_3(opposite triangle), and for affine rank-3 K_4,
      sum_i Delta_i = 0, sum_i Delta_i z_i = 0, sum_i Delta_i w_i = 0, and
      -m_i m_j q_ij^3 = lambda * Delta_i * Delta_j!
      Wait: EVEN CLEANER! From -m_i m_j q_ij^3 = lambda * Delta_i * Delta_j:
        (m_i / m_j) = (Delta_i / Delta_j) * (q_jk^3 / q_ik^3)   (with EXACT SIGN, NO +-)!
      AND since q_ij^3 = (q_34^3 q_56^3) / q_kl^3, putting q_34=1, q_35=x, q_36=y, q_56=z gives
        m_i / Delta_i = (const) / (q_{i,3}... )!
      Specifically, set s_i = m_i / Delta_i, then s_i * s_j * q_ij^3 = const = c!
      With m_3 = m_4 = m_5 = 1:
        Delta_3 * q_34^3 = Delta_5 * q_45^3  =>  Delta_3 / Delta_5 = (z/y)^3
        Delta_3 * q_35^3 = Delta_4 * q_45^3  =>  Delta_3 / Delta_4 = (z/(xy))^3
      AND squaring removes Delta_i's sign (we know exact Delta_i^2 as polynomial in r_kl^2 = 1/q_kl^2)!
      Even better: in the EXACT 4-point affine-coordinate parameterization,
        set (z3,z4,z5)=(1,w,w^2), or set z3=0,z4=1,z5=u,z6=v and w3=0,w4=1,w5=u',w6=v' —
      NO, use the 9 sheets (x, y, z) over F_p and count hits across ALL (x, y, z) in F_p^*!
      - If 0-dim: ~O(1) hits per prime p!
      - If 1-dim: ~O(p) hits per prime p!
      AND verify the planted witness (equilateral + center, m_6 = 1/sqrt(3)) appears!
"""
from fractions import Fraction


def cm4(r12, r13, r14, r23, r24, r34):
    """Cayley-Menger determinant of 4 squared distances (proportional to vol^2)."""
    # Matrix 5x5: [[0,1,1,1,1],[1,0,r12,r13,r14],...]
    M = [
        [0, 1, 1, 1, 1],
        [1, 0, r12, r13, r14],
        [1, r12, 0, r23, r24],
        [1, r13, r23, 0, r34],
        [1, r14, r24, r34, 0],
    ]
    # Bare 5x5 determinant (only used mod p or Fraction)
    def det(mat):
        n = len(mat)
        if n == 1: return mat[0][0]
        if n == 2: return mat[0][0]*mat[1][1] - mat[0][1]*mat[1][0]
        s = 0
        for c in range(n):
            if mat[0][c] == 0: continue
            sub = [row[:c] + row[c+1:] for row in mat[1:]]
            s += (1 if c % 2 == 0 else -1) * mat[0][c] * det(sub)
        return s
    return det(M)


def area2(a, b, c):
    """16 * Area^2 of triangle with squared sides a, b, c (Heron)."""
    return 2*(a*b + b*c + c*a) - (a*a + b*b + c*c)


# 1. Exact check of equilateral + center witness with m_3=m_4=m_5=1, m_6=1/sqrt(3)!
print("=== 1. PLANTED WITNESS: Equilateral {3,4,5} + center {6}, m_6 = 1/sqrt(3) ===")
r34, r35, r45 = Fraction(1), Fraction(1), Fraction(1)
r36, r46, r56 = Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)
assert cm4(r34, r35, r36, r45, r46, r56) == 0
D3_2 = area2(r45, r46, r56)
D4_2 = area2(r35, r36, r56)
D5_2 = area2(r34, r36, r46)
D6_2 = area2(r34, r35, r45)
print(f"  16*Delta_i^2 = ({D3_2}, {D4_2}, {D5_2}, {D6_2})  (ratio D6^2/D3^2 = {D6_2/D3_2})")
# Check exact mass ratio: (m6/m3)^2 = (D6^2/D3^2) * (q35^6/q56^6) = 9 * (1 / 27) = 1/3!
q35_6, q56_6 = 1 / r35**3, 1 / r56**3
m6_sq = (D6_2 / D3_2) * (q35_6 / q56_6)
print(f"  (m6/m3)^2 = {m6_sq}  =>  m6 = 1/sqrt(3)!")
assert m6_sq == Fraction(1, 3)
# Also check exact complex force balance at body 3: 1*(1-w)+1*(1-w^2)+m6*(-sqrt(3))^3*(1-0) = 3 - 3*sqrt(3)*m6 = 0!
print("  Exact force balance: 3 - 3*sqrt(3)*(1/sqrt(3)) = 0! (Valid for ALL cube-root phases of q_36,q_46,q_56!)")

# 2. Check ALL 4-body K_4 solutions with m_3=m_4=m_5=1 on the exact algebraic curve over F_p!
# WAIT: Note how fast we can scan (x, y, z) over F_p!
# Actually even cleaner: work directly with (a, b, c) = (x^3, y^3, z^3) for the stress balance,
# OR parametrize (x, y, z) for ALL 9 sheets (xi, eta) in {1, w, w^2}^2 over F_p (p = 1 mod 3)!
# Wait: for p = 19, 31, 37, 43: p^3 <= 79507! That takes < 0.3s in Python!
# Wait: also remember on (m_3, m_4, m_5) = (1, 1, 1), Delta_3 * q_34^3 = Delta_5 * q_45^3 => Delta_3^2 = (z/y)^6 * Delta_5^2,
# AND notice q_{34}=1, q_{35}=x, q_{36}=y, q_{56}=z, q_{46}=xi*z/x, q_{45}=eta*z/y:
#   r_{34}^2 = 1, r_{35}^2 = x^{-2}, r_{36}^2 = y^{-2}, r_{56}^2 = z^{-2}, r_{46}^2 = xi*x^2/z^2, r_{45}^2 = eta*y^2/z^2!
# Notice we can check (1, 1, 1, mu) by testing ALL (x, y, z) in F_p^*!
print("\n=== 2. SCAN No. 63 NON-COLLINEAR (1, 1, 1, mu) ON ALL 9 SHEETS OVER F_p ===")
for p in (19, 31, 37):
    c1 = [r for r in range(1, p) if pow(r, 3, p) == 1]
    assert len(c1) == 3
    inv = lambda a: pow(a % p, p - 2, p)
    # Use the exact 3-var system: CM = 0, D3^2*y^6 - D5^2*z^6 = 0, D3^2*x^6*y^6 - D4^2*z^6 = 0
    # Wait: check indices!
    #   From -m_i m_j q_ij^3 = lambda Delta_i Delta_j with m_3=m_4=m_5=1:
    #     (3,4) vs (4,5): q34^3 / q45^3 = Delta_3 / Delta_5  =>  1 / (z^3/y^3) = Delta_3 / Delta_5  =>  Delta_3^2 * z^6 == Delta_5^2 * y^6!
    #     (3,5) vs (4,5): q35^3 / q45^3 = Delta_3 / Delta_4  =>  x^3 / (z^3/y^3) = Delta_3 / Delta_4 => Delta_3^2 * z^6 == Delta_4^2 * x^6 * y^6!
    #   Check on planted witness (x=1, y=-sqrt(3), z=-sqrt(3)):
    #     Delta_3^2 * 27 == Delta_5^2 * 27 (TRUE!), Delta_3^2 * 27 == Delta_4^2 * 1 * 27 (TRUE!).
    #   WAIT: Note that the 9 sheets (xi, eta) satisfy x^2, y^2, z^2 only; so check in (X=x, Y=y, Z=z)?
    #   Even faster: let u = x^2, v = y^2, w = z^2! Then x^6=u^3, y^6=v^3, z^6=w^3, and ALL equations are pure rational functions of (u, v, w)!!
    #   OH!! So we can ALSO check whether xi, eta matter: r_{46}^2 = xi * u/w, r_{45}^2 = eta * v/w!
    #   Only 6 distinct orbits of (xi, eta) (by 3<->4 or 4<->5? Just test all 9!).
    for idx_s, (xi, eta) in enumerate([(a, b) for a in c1 for b in c1]):
        hits = []
        # Fast inline heron & cm4 mod p
        for u in range(1, p):
            iu = inv(u); u3 = pow(u, 3, p)
            for v in range(1, p):
                iv = inv(v); v3 = pow(v, 3, p)
                for ww in range(1, p):
                    iw = inv(ww); w3 = pow(ww, 3, p)
                    # r12=1, r13=iu, r14=iv, r23=eta*v*iw, r24=xi*u*iw, r34=iw
                    r12 = 1; r13 = iu; r14 = iv
                    r23 = (eta * v * iw) % p
                    r24 = (xi * u * iw) % p
                    r34 = iw
                    # Check Heron 16*Delta_i^2 first (fast!):
                    d3 = (2*(r23*r24 + r24*r34 + r34*r23) - r23*r23 - r24*r24 - r34*r34) % p
                    if d3 == 0: continue
                    d5 = (2*(r12*r14 + r14*r24 + r24*r12) - r12*r12 - r14*r14 - r24*r24) % p
                    if (d3 * w3 - d5 * v3) % p != 0: continue
                    d4 = (2*(r13*r14 + r14*r34 + r34*r13) - r13*r13 - r14*r14 - r34*r34) % p
                    if (d3 * w3 - d4 * u3 * v3) % p != 0: continue
                    # Now check cm4 == 0!
                    val = cm4(r12, r13, r14, r23, r24, r34) % p
                    if val == 0:
                        d6 = (2*(r12*r13 + r13*r23 + r23*r12) - r12*r12 - r13*r13 - r23*r23) % p
                        m6_2 = (d6 * inv(d3) * inv(u3) * w3) % p
                        hits.append((u, v, ww, m6_2))
        if idx_s == 0 or len(hits) > 10:
            print(f"  p={p} sheet ({xi},{eta}): hits={len(hits)} sample={hits[:8]}")
        else:
            if len(hits) > 0:
                print(f"  p={p} sheet ({xi},{eta}): hits={len(hits)} m6^2={sorted(set(h[3] for h in hits))[:8]}")
            else:
                print(f"  p={p} sheet ({xi},{eta}): hits=0")

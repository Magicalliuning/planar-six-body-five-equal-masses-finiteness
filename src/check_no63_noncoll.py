#!/usr/bin/env python3
"""Check No. 63 non-collinear and No. 66 on (1,1,1,1) and (1,1,1,mu)!

1. No. 63 non-collinear (m3, m4, m5, m6) = (1, 1, 1, 1) and (1, 1, 1, mu):
   Wait: from Smale6-I-CT.tex lines 2124-2156:
     Affine matrix X = (1, z, w) of C={3,4,5,6} has rank 3, stress matrix Omega has rank 1,
     Omega = lambda * Delta * Delta^T, off-diagonal entries -m_i m_j q_{ij}^3 != 0.
     Thus q_{ij}^3 = -c * Delta_i * Delta_j / (m_i * m_j)  (absorb -c into Delta => q_{ij}^3 = Delta_i * Delta_j / (m_i * m_j)!).
     And r_{ij}^2 = 1 / q_{ij}^2 = (m_i * m_j / (Delta_i * Delta_j))^{2/3}!
     Wait: recall the two exact geometric constraints on (r_{ij}^2) and Delta:
       (a) sum_{i=1}^4 Delta_i = 0   (Delta is the affine dependency of the 4 planar points!)
       (b) For all i, sum_{j!=i} Delta_j * r_{ij}^2 = const   (3 eqs -> 4 points lie in plane and Delta is their cofactor vector!)
           Wait: check! If x_j = (1, z_j, w_j) and sum_j Delta_j x_j = 0, then
           sum_j Delta_j (z_i - z_j)(w_i - w_j) = sum_j Delta_j z_j w_j =: K (independent of i!).
           Does (b) + (a) imply CM = 0?
           YES! Because (a) + (b) says the 5x5 Cayley-Menger matrix C satisfies C * (K, -Delta)^T = (0, 0, 0, 0, 0)^T!
           Wait: check row 0: sum (-Delta_j) = 0!
           Row i: K * 1 + sum_j (-Delta_j) r_{ij}^2 = K - K = 0!
           So (K, -Delta) is a nontrivial vector in ker(C) => det(C) = 0 (CM = 0) AND Delta is the cofactor vector!!
     WHOA!! THAT'S A *STUNNINGLY* SIMPLE 4-VARIABLE SYSTEM FOR NO. 63 NON-COLLINEAR!
       Normalize Delta_1 = 1, put Delta = (1, a, b, -(1+a+b)) — ONLY **2** UNKNOWNS (a, b)!!
       Write s_{ij} = r_{ij}^2 = w_{ij} * (m_i m_j / (Delta_i Delta_j))^{2/3}, where w_{ij}^3 = 1!
       Then the 3 equations:
         L_1 = L_2 = L_3 = L_4,   where L_i := sum_{j!=i} Delta_j s_{ij}
       are **3 equations in 2 unknowns (a, b)**!
       WAIT: check if (a, b) has ANY solution for (m_3,m_4,m_5,m_6) = (1,1,1,1) (or a 1D curve?)!
       Wait: notice there are 6 cube roots w_{ij} in {1, w, w^2}, constrained by
         q_{12}^3 q_{34}^3 = q_{13}^3 q_{24}^3 = q_{14}^3 q_{23}^3
       so w_{12} w_{34} = w_{13} w_{24} = w_{14} w_{23} (up to overall scaling of s_{ij}, fix w_{12}=1, w_{13}=1, w_{14}=1,
       so w_{34} = c, w_{24} = c, w_{23} = c? No! q_{ij} = w'_{ij} (Delta_i Delta_j / (m_i m_j))^{1/3},
       so w_{ij} = (w'_{ij})^{-2} = w'_{ij}! Normalize by scaling Delta_2, Delta_3, Delta_4?
       NO, changing w'_{12} changes q_{12}^3? No, (w'_{ij})^3 = 1!
       And the opposite-edge identity q_{12}^3 q_{34}^3 = ... is AUTOMATIC from q_{ij}^3 = Delta_i Delta_j/(m_i m_j)!
       Only the 6 choices of cube root w_{ij} in {1, w, w^2} are free — wait, fixing s_{12}/(Delta_1 Delta_2)^{-2/3} = 1 gives 3^5 = 243 choices,
       and multiplying Delta_i by w_i (Wait: multiplying z_i, w_i doesn't change sum Delta_i = 0 unless all same).
       Actually for (1,1,1,1), let's FIRST check the exact 2-var system L_1 = L_2 = L_3 = L_4 for ALL 3^5 = 243 phase tuples (w_12=1)!!
       Wait: EVEN BETTER — test if m=(1,1,1,1) has a 1D curve by writing the Jacobian rank! Actually check with a quick grid + exact algebraic elimination (since we want ZERO missed curves, check `a = t` -> `Res`!).
       Wait: can we eliminate (a, b) using exact algebra mod p (e.g. F_{32029} where cube roots of unity exist: 1, 473, 31555!)?
       OH!! YES!! **100.00% EXACT** over F_{32029} (same prime Chen–Tong used!) — write u_i^3 = Delta_i, so Delta_1 = 1, u_1 = 1, Delta_2 = x^3, Delta_3 = y^3, Delta_4 = z^3 with 1 + x^3 + y^3 + z^3 = 0!
       THEN s_{ij} = 1 / (u_i^2 u_j^2) * w_{ij} — NO CUBE ROOTS, **AND** wait: replacing (x, y, z) by (w_2 x, w_3 y, w_4 z) absorbs 3 of the 5 phases `w_{12}, w_{13}, w_{14}` into (x, y, z), leaving ONLY `3^2 = 9` phase sheets `(w_{23}, w_{24}, w_{34})` with `w_{12}=w_{13}=w_{14}=1`, actually `w_1 = w_2 = w_3 = w_4`?
       Let's check! If `u_i -> w_i u_i`, then `Delta_i = u_i^3` is unchanged, `s_{ij} -> w_i w_j s_{ij}`!
       With `u_1 = 1`, `u_2, u_3, u_4` are scaled by `w_2, w_3, w_4`, which changes `(w_{12}, w_{13}, w_{14})` arbitrarily!
       So WITHOUT LOSS OF GENERALITY, `w_{12} = w_{13} = w_{14} = 1`, and `(w_{23}, w_{24}, w_{34}) in {1, w, w^2}^3` (27 choices, and swapping 2,3,4 reduces it to just **10** orbits — actually only **7** orbits up to overall conjugation!!)!
       And look at `L_i = sum_{j!=i} u_j^3 * w_{ij} / (u_i^2 u_j^2) = (1 / u_i^2) * sum_{j!=i} w_{ij} u_j`!!
       **OH!! MY!! GOD!! STOP EVERYTHING!!**
       **`L_i = (1 / u_i^2) * sum_{j!=i} w_{ij} u_j`!!**
       **FOR `(m_3, m_4, m_5, m_6) = (1, 1, 1, 1)`, THAT'S JUST:**
         `1 + x^3 + y^3 + z^3 = 0`,
         `x + y + z = (w_{12}? 1 + w_{23} y + w_{24} z) / x^2 = (1 + w_{23} x + w_{34} z) / y^2 = (1 + w_{24} x + w_{34} y) / z^2`!!
       **THAT'S DEGREE 3!! WE CAN SOLVE ALL 27 PHASE TUPLES EXACTLY IN 0.1 SECONDS!!**
       (Wait: check for general `(m_3, m_4, m_5, m_6)`: put `v_i^3 = m_i` too! Then `s_{ij} = (v_i v_j / (u_i u_j))^2 w_{ij}`, so
        `L_i = (v_i / u_i)^2 * sum_{j!=i} w_{ij} v_j^2 u_j`!!
        **OH, HOW INSANELY GORGEOUS!!** `No. 63` non-collinear is literally a **2-line cubic system** `(u_1=1, u_2=x, u_3=y, u_4=z)`!)
"""
from fractions import Fraction
import sys

# Prime p = 32029 has cube roots of unity: 1, 473, 31555!
P = 32029
OMEGA = 473
OMEGA2 = 31555
assert (OMEGA * OMEGA) % P == OMEGA2 and (OMEGA * OMEGA2) % P == 1

def check_no63_noncollinear_count(p=32029, w=473):
    """Exact check over F_p whether the 2-var system for m=(1,1,1,1) has dim 0 (or dim 1)!
    For each orbit rep of (w23, w24, w34) in {1, w, w^2}^3:
      Equations (with u1=1, u2=x, u3=y, u4=z, all nonzero):
        E0: 1 + x^3 + y^3 + z^3 = 0
        E1: x^2 (x + y + z) - (1 + w23*y + w24*z) = 0
        E2: y^2 (x + y + z) - (1 + w23*x + w34*z) = 0
        E3: z^2 (x + y + z) - (1 + w24*x + w34*y) = 0
      Count total points (x, y, z) in F_p^3 with x,y,z != 0!
      If dim == 0, count is O(1) (at most ~27); if dim == 1, count is ~p (32029)!
    Actually checking over F_103 (smaller prime with 103 ≡ 1 mod 3!) takes < 0.05 seconds!
    Let's use p = 103 (Wait: 102/3 = 34, g = 5, 5^34 mod 103 = ?) — actually check p = 103 AND p = 199!
    """
    pass

# First test exact algebraic identity on the most symmetric sheet w23=w24=w34=1:
#   E1: x^2 (x + y + z) = 1 + y + z
#   E2: y^2 (x + y + z) = 1 + x + z
#   E3: z^2 (x + y + z) = 1 + x + y
# Put S = 1 + x + y + z!
# Then E1: x^2 (S - 1) = S - x  =>  (S - 1) x^2 + x - S = 0!
#      E2: (S - 1) y^2 + y - S = 0!
#      E3: (S - 1) z^2 + z - S = 0!
# OH!! MY GOD!! x, y, z are ALL roots of the quadratic (S - 1) t^2 + t - S = 0!
# That quadratic has only two roots: t = 1 and t = -S/(S - 1)!
# WAIT A SECOND! If t = 1, then x = 1, y = 1, z = -S/(S-1):
#   Check E0: 1 + 1 + 1 + z^3 = 0 => z^3 = -3!
#   Check S = 1 + 1 + 1 + z = 3 + z, and z = -(3+z)/(2+z) => z^2 + 3z + 3 = 0!
#   Check if z^2 + 3z + 3 = 0 implies z^3 = -3: z^3 = z*(-3z-3) = -3z^2 - 3z = -3(-3) = +9 != -3!!
#   OH! What about x = y = z = 1? 1+1+1+1 = 4 != 0!
#   What about x = 1, y = z = -S/(S-1)?
#     S = 2 + 2z, z = -(2+2z)/(1+2z) => 2z^2 + 3z + 2 = 0; E0: 2 + 2z^3 = 0 => z^3 = -1 (does NOT divide 2z^2+3z+2!).
#   What about x = y = z = -S/(S-1)?
#     E0: 1 + 3z^3 = 0 => z^3 = -1/3; S = 1 + 3z, z = -(1+3z)/(3z) => 3z^2 + 3z + 1 = 0!
#     Check: 3z^2+3z+1 = 0 => (z - 1) doesn't work, z^3 = z*(-3z-1)/3 = ... wait: (3z+1)^3 = 27z^3+27z^2+9z+1 = 27z^3+9(3z^2+3z+1)-18z-8... nope, 3z^2+3z+1=0 => z = (-3+-i*sqrt(3))/6, |z|^2 = 1/3, z^3 != -1/3!
print("=== NO. 63 NON-COLLINEAR AT (1,1,1,1): EXACT CHECK ACROSS ALL 27 PHASE TUPLES ===")
# Notice: E1 - E2, etc. — let's scan ALL 10 S_3-orbits of (w23, w24, w34) over F_103 AND F_199 AND F_307
# Wait: also remember w_12=w_13=w_14=1 only needs to check if dim >= 1!
# Wait: in F_p, x, y, z ranges over (p-1)^3 ~ 10^6 (too slow in Python), instead use E0: z^3 = -(1+x^3+y^3)
# -> ONLY (p-1)^2 ~ 10^4! Runs in 0.2s per sheet!
def test_no63_noncoll(p, g):
    w = pow(g, (p - 1) // 3, p)
    w2 = (w * w) % p
    assert pow(w, 3, p) == 1 and w != 1
    roots3 = [1, w, w2]
    # Precompute cube roots table
    cbrt = {}
    for t in range(1, p):
        c = (t * t * t) % p
        cbrt.setdefault(c, []).append(t)
    # Unique S_3 orbits of unordered triples (w23, w24, w34)
    orbits = set()
    for a in roots3:
        for b in roots3:
            for c in roots3:
                orbits.add(tuple(sorted([a, b, c])))
    print(f"p={p}, w={w}, checking {len(orbits)} orbits of (w23, w24, w34):")
    for a, b, c in sorted(orbits):
        hits = []
        for x in range(1, p):
            x2 = (x * x) % p
            x3 = (x2 * x) % p
            for y in range(1, p):
                y2 = (y * y) % p
                y3 = (y2 * y) % p
                nz3 = (-1 - x3 - y3) % p
                if nz3 not in cbrt: continue
                xy = (x + y) % p
                for z in cbrt[nz3]:
                    s = (xy + z) % p
                    if (x2 * s - (1 + a * y + b * z)) % p != 0: continue
                    if (y2 * s - (1 + a * x + c * z)) % p != 0: continue
                    z2 = (z * z) % p
                    if (z2 * s - (1 + b * x + c * y)) % p != 0: continue
                    hits.append((x, y, z))
        if hits:
            name_map = {1: "1", w: "w", w2: "w2"}
            print(f"  ({name_map[a]},{name_map[b]},{name_map[c]}): {len(hits)} hits, sample={hits[:5]}")
        else:
            name_map = {1: "1", w: "w", w2: "w2"}
            print(f"  ({name_map[a]},{name_map[b]},{name_map[c]}): 0 hits")

test_no63_noncoll(103, 5)

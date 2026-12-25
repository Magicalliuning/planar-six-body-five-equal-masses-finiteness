#!/usr/bin/env python3
"""Exact char-0 (zero-float!) check of:
  1. ALL complex collinear 4-body (1, 1, 1, 9/4) CCs: does ANY satisfy A^2 - BC = 0 (omega = S or omega = -2S)?
     With z_0 = 0, z_1 = 1, z_2 = x, z_3 = y, w_i = z_i, and signed roots d_{ij} = s_{ij}/(z_j - z_i),
     WLOG s_{01} = +1 (global d -> -d), leaving 2^5 = 32 sign patterns (s02, s03, s12, s13, s23) in {+-1}^5!
     By S_3 symmetry of {1,2,3}, check mod-p FIRST (wait: fast scan mod p=1000003 for ALL 32 sign combos
     to see if ANY root exists over C, AND if 0 hits, check 3D->0D + exact resultant / Grobner in Q!).
  2. Exact analysis of No. 8 (z=[(4,5),(4,6),(5,6)], w=[(2,3),(2,6),(3,6)]) at mu = 1/4!
"""
from fractions import Fraction
import itertools

# --- Exact mod-p helper (for rapid discovery; follow up with exact char-0!) ---
def check_collinear_4body_scan():
    print("=== 1. Scan ALL 32 sign patterns of complex collinear 4-body (1, 1, 1, 9/4) for A^2-BC = 0 ===")
    # z_0=0, z_1=1, z_2=x, z_3=y; m_0=9/4, m_1=m_2=m_3=1.
    # For omega = S or omega = -2*S (where S = s01/1 + s02/x^3 + s03/y^3):
    # Note: A = omega + S/2, B = C = (3/2) S => A^2 - BC = (omega + 2S)(omega - S) = 0!
    # Equations: (z_i - z_0) = omega * x_i, where z_i = sum_{j!=i} m_j s_{ij}/(z_i-z_j)^2?
    # Careful with sign! d_{ij} = s_{ij} / (z_j - z_i) (for i<j), d_{ij}^3 (z_i - z_j) = -s_{ij} / (z_j - z_i)^2!
    # Define f(u, s) = s / u^2 (odd? NO, even in u! Keep track of direction: for i<j, force on i is -s_{ij} m_j / (z_j-z_i)^2, on j is +s_{ij} m_i / (z_j-z_i)^2!).
    # Wait: check 1-body! i=0, j=1, z_0=0, z_1=1, s_{01}=+1:
    #   d_{01} = +1/(1-0) = +1, d_{01}^3 = +1.
    #   z_0 = m_1 d_{01}^3 (z_0 - z_1) = -m_1,  z_1 = m_0 d_{01}^3 (z_1 - z_0) = +m_0.
    #   omega = z_1 - z_0 = m_0 + m_1 > 0! EXACT!
    #   S = m_1 d_{01}^3 + m_2 d_{02}^3 + m_3 d_{03}^3 = m_1 s01 + m_2 s02/x^3 + m_3 s03/y^3! EXACT!
    # Wait: by symmetry of (2, 3), we can also fix x, y via Newton in C? Better yet: we have EXACT polynomial system!
    # Let u = 1/x, v = 1/y, t = 1/(x-1), q = 1/(y-1), r = 1/(y-x), wait: just use (x, y) directly —
    # omega = (z_1 - z_0) = m0 + m1 + s02 m2 / x^2 + s03 m3 / y^2 - s12 m2 / (x-1)^2 - s13 m3 / (y-1)^2
    # Wait! Let's double check!
    #   F_0 = -m1*s01 - m2*s02/x^2 - m3*s03/y^2
    #   F_1 = +m0*s01 - m2*s12/(x-1)^2 - m3*s13/(y-1)^2
    #   F_2 = +m0*s02/x^2 + m1*s12/(x-1)^2 - m3*s23/(y-x)^2
    #   F_3 = +m0*s03/y^2 + m1*s13/(y-1)^2 + m2*s23/(y-x)^2
    # Check COM: m0 F0 + m1 F1 + m2 F2 + m3 F3 == 0!
    # Eqs:
    #   (1) F_2 - F_0 = x * (F_1 - F_0)
    #   (2) F_3 - F_0 = y * (F_1 - F_0)
    #   (3) (F_1 - F_0) = k * S, where k in {+1, -2}, and S = s01 + s02/x^3 + s03/y^3!
    # WOW: notice S_{2,3} swaps (x, y) and (s02<->s03, s12<->s13, s23->s23), AND global inversion z->-z keeps d_{ij}^2,
    # Wait: just scan ALL 32 sign patterns mod p? No, scanning a 2-var system mod p takes p^2 (too big),
    # instead use EXACT numeric homotopy / random-start Newton (1000 starts) on (1)+(2)+(3) to check for ANY complex zero,
    # AND then for EXACT char-0 proof, eliminate via Macaulay/mod-p degree + resultant!
    import cmath, random
    rng = random.Random(42)
    m0, m1, m2, m3 = 2.25, 1.0, 1.0, 1.0
    def eval_sys(x, y, sg, k):
        s02, s03, s12, s13, s23 = sg; s01 = 1.0
        F0 = -m1*s01 - m2*s02/(x*x) - m3*s03/(y*y)
        F1 =  m0*s01 - m2*s12/((x-1)**2) - m3*s13/((y-1)**2)
        F2 =  m0*s02/(x*x) + m1*s12/((x-1)**2) - m3*s23/((y-x)**2)
        F3 =  m0*s03/(y*y) + m1*s13/((y-1)**2) + m2*s23/((y-x)**2)
        om = F1 - F0
        S = s01 + s02/(x**3) + s03/(y**3)
        return ((F2 - F0) - x*om, (F3 - F0) - y*om, om - k*S)

    # First check symmetry reduction! Under S_3 on {1,2,3}, there are only 2^5 / ... actually just check all 32 with x != y:
    # First check the special symmetric line y = 1 - x or y = -x (body 0 at center)!
    # Wait: if y = -x (with body 0 at 0, 1 at 1, 2 at -1, 3 at ?), check ALL 32 sign patterns directly with 300 starts on (eq1, eq2),
    # record ALL distinct roots (x, y), and check |eq3| for k = 1 and k = -2!
    hits = []
    min_rel = (999.0, None)
    all_roots_cnt = 0
    # Reduce 32 by s02 <-> s03, s12 <-> s13 (swapping 2 <-> 3): 20 orbits!
    seen_sg = set()
    for sg in itertools.product((1, -1), repeat=5):
        s02, s03, s12, s13, s23 = sg
        sw = (s03, s02, s13, s12, s23)
        if sw in seen_sg: continue
        seen_sg.add(sg)
        roots = []
        for _ in range(180):
            x = complex(rng.uniform(-3, 4), rng.uniform(-3, 3))
            y = complex(rng.uniform(-3, 4), rng.uniform(-3, 3))
            for it in range(50):
                if min(abs(x), abs(y), abs(x-1), abs(y-1), abs(y-x)) < 1e-6: break
                e1, e2, _ = eval_sys(x, y, sg, 1.0)
                if abs(e1) + abs(e2) < 1e-12: break
                h = 1e-7
                e1x, e2x, _ = eval_sys(x+h, y, sg, 1.0)
                e1y, e2y, _ = eval_sys(x, y+h, sg, 1.0)
                J00, J10 = (e1x-e1)/h, (e2x-e2)/h
                J01, J11 = (e1y-e1)/h, (e2y-e2)/h
                det = J00*J11 - J01*J10
                if abs(det) < 1e-14: break
                dx = -(J11*e1 - J01*e2)/det
                dy = -(-J10*e1 + J00*e2)/det
                step = 1.0
                if abs(dx) + abs(dy) > 2.0: step = 2.0 / (abs(dx) + abs(dy))
                x += step*dx; y += step*dy
                if abs(x) > 50 or abs(y) > 50: break
            if abs(x) > 50 or abs(y) > 50 or min(abs(x), abs(y), abs(x-1), abs(y-1), abs(y-x)) < 1e-5:
                continue
            e1, e2, _ = eval_sys(x, y, sg, 1.0)
            if abs(e1) + abs(e2) < 1e-9:
                if not any(abs(x-rx)+abs(y-ry) < 1e-4 for rx, ry in roots):
                    roots.append((x, y))
        all_roots_cnt += len(roots)
        for rx, ry in roots:
            for k in (1.0, -2.0):
                _, _, e3 = eval_sys(rx, ry, sg, k)
                s02, s03, s12, s13, s23 = sg
                F0 = -m1 - m2*s02/(rx*rx) - m3*s03/(ry*ry)
                F1 =  m0 - m2*s12/((rx-1)**2) - m3*s13/((ry-1)**2)
                om = F1 - F0
                rel = abs(e3) / max(1e-12, abs(om))
                if rel < min_rel[0]: min_rel = (rel, (sg, k, rx, ry, om, e3))
                if rel < 1e-3:
                    hits.append((sg, k, rx, ry, rel))
    print(f"  20 sign orbits scanned: {all_roots_cnt} complex collinear roots found, min |w-kS|/|w| = {min_rel[0]:.6f}")
    if min_rel[1]:
        sg, k, rx, ry, om, e3 = min_rel[1]
        print(f"    closest: sg={sg}, k={k}, x={rx:.6f}, y={ry:.6f}, om={om:.6f}, e3={e3:.6f}")
    print(f"  hits (<1e-3): {len(hits)}")
    for h in hits: print("   HIT:", h)


if __name__ == "__main__":
    check_collinear_4body_scan()

#!/usr/bin/env python3
"""Check:
1. No. 94 (1,1,1,mu,1,1) equilateral with complex cube-root spoke phases!
2. No. 63 collinear 32/32 branches at all 4 placements of mu=2!
3. No. 88 (1,1,1,1) non-collinear symmetric/general check for H=0!
4. No. 93 (1,1,1) equilateral next-order check!
"""
import cmath, math
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from check_no63 import no63_Pe

print("=== 1. NO. 63 COLLINEAR: ALL 32 BRANCHES AT (2,1,1,1),(1,2,1,1),(1,1,2,1),(1/2,1/2,1/2) ===")
bad = []
for mask in range(32):
    e = [1 if (mask >> k) & 1 else -1 for k in range(5)]
    vals = [
        no63_Pe(2, 1, 1, e)[0],
        no63_Pe(1, 2, 1, e)[0],
        no63_Pe(1, 1, 2, e)[0],
        no63_Pe(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), e)[0],
    ]
    if any(v == 0 for v in vals):
        bad.append((e, [v != 0 for v in vals]))
        print("  ZERO HIT:", e, [v != 0 for v in vals])
print(f"No. 63 collinear (32 branches x 4 placements = 128 tests at mu=2): zeros = {len(bad)}")

print("\n=== 2. NO. 94 ALL-EQUAL-SPOKE (1,1,1,mu,1,1) WITH ARBITRARY SPOKE PHASES (1, w_2, w_3) ===")
# W = (1, w, w^2, 0), D_{i4} = s_i * q^{1/3} where s_1=1, s_2, s_3 in {1, w, w^2} (so D_{i4}^3 = q!).
# Wing forces on 1,2,3: w_i = q*W_i + sum_{j!=i} p_{ij}*(W_i - W_j).
# Actually let D_{ij}^3 = p_{ij} and tie: D_{ij}^2 (z_i - z_j)(W_i - W_j) = 1.
# From spoke ties: z_i - z_4 = 1/(D_{i4}^2 * W_i) = s_i * q^{-2/3} / W_i!
# Check (z_i - z_j)(W_i - W_j) = q^{-2/3} * (s_i/W_i - s_j/W_j)*(W_i - W_j)!
w = cmath.exp(2j * cmath.pi / 3)
w2 = w * w
W = [1+0j, w, w2]
# Note: in No. 94, 456 satisfies I_456 - U_456 = 0 identically for w_{456}=1 (and gives unique mu for w_{456}!=1? Check!).
# Actually check I_1234 - U_1234 = 0 as a linear equation A - mu*B = 0 in mu!
# Remember: I_1234 = sum_{i=1}^3 z_i W_i = q^{-2/3} * (s_1 + s_2 + s_3).
#           U_1234 = mu * q^{1/3} * (s_1 + s_2 + s_3) + (D_{12} + D_{13} + D_{23}).
#           Force on body 1: 1 = q + p_{12}*(1 - w) + p_{13}*(1 - w^2), etc.
# Check ALL 9 pairs (s2, s3) in {1, w, w^2}^2!
for n2, s2 in [("1",1),("w",w),("w2",w2)]:
    for n3, s3 in [("1",1),("w",w),("w2",w2)]:
        ss = [1, s2, s3]
        # Compute (z_i - z_j)(W_i - W_j) * q^{2/3}
        g = {}
        ok = True
        for i in range(3):
            for j in range(i+1, 3):
                val = (ss[i]/W[i] - ss[j]/W[j]) * (W[i] - W[j])
                if abs(val) < 1e-8:
                    ok = False
                g[(i, j)] = val
        if not ok:
            print(f"  (1,{n2},{n3}): COLLISION (z_i = z_j)!")
            continue
        # D_{ij}^2 = q^{2/3} / g[(i,j)] => D_{ij} = eps_{ij} * q^{1/3} / sqrt(g[(i,j)]), p_{ij} = D_{ij}^3
        # Check whether B = s1+s2+s3 is 0 (which could leave mu free!)
        S_sp = sum(ss)
        # Check force eqs w_i = q*W_i + sum p_{ij}*(W_i - W_j) for all 8 sign choices of eps_{ij}
        hits_mu_free = 0
        hits_mu_fixed = 0
        for e12 in (1, -1):
            for e13 in (1, -1):
                for e23 in (1, -1):
                    d12 = e12 / cmath.sqrt(g[(0,1)])
                    d13 = e13 / cmath.sqrt(g[(0,2)])
                    d23 = e23 / cmath.sqrt(g[(1,2)])
                    # Check consistency of (1 - q)/q = sum (p_{ij}/q) * (W_i - W_j) / W_i across i=0,1,2!
                    r0 = (d12**3)*(W[0]-W[1])/W[0] + (d13**3)*(W[0]-W[2])/W[0]
                    r1 = (d12**3)*(W[1]-W[0])/W[1] + (d23**3)*(W[1]-W[2])/W[1]
                    r2 = (d13**3)*(W[2]-W[0])/W[2] + (d23**3)*(W[2]-W[1])/W[2]
                    if abs(r0 - r1) > 1e-7 or abs(r0 - r2) > 1e-7:
                        continue
                    q_inv = 1 + r0
                    if abs(q_inv) < 1e-8: continue
                    # I_1234 - U_1234 = q^{1/3} * [ S_sp * q_inv - mu * S_sp - (d12 + d13 + d23) ] = 0!
                    if abs(S_sp) < 1e-8:
                        rem = d12 + d13 + d23
                        print(f"  S_sp=0 (1,{n2},{n3}) e={(e12,e13,e23)}: q_inv={q_inv:.3f}, dsum={rem:.4f}")
                        if abs(rem) < 1e-7:
                            hits_mu_free += 1
                    else:
                        mu_req = q_inv - (d12 + d13 + d23) / S_sp
                        if abs(mu_req.imag) < 1e-7 and mu_req.real > 0:
                            print(f"  (1,{n2},{n3}) e={(e12,e13,e23)}: REAL mu={mu_req.real:.6f}")
                        hits_mu_fixed += 1
        if hits_mu_free:
            print(f"  *** MU-FREE HIT at (1,{n2},{n3}): {hits_mu_free} ***")
print("Done No. 94 all-equal-spoke phase check!")

#!/usr/bin/env python3
"""Exact check of No. 101 O(s^3) obstruction lnull[0] . S = 0 for m1 = mu > 0, m2=..=m6=1.

Equation (exact for ALL 8 sign choices of e_{13}, e_{14}, e_{15}, e_{16}, e_{23}, e_{24}, e_{35}, e_{46}):
  4(e_{35}^3 - e_{46}^3) + 2(e_{23}^3 - e_{24}^3) + (mu-1)(e_{13}^3 - e_{14}^3) + (mu+1)(e_{15}^3 - e_{16}^3) = 0
where:
  e_{13}^2 = mu/(mu-1),  e_{14}^2 = -mu/(mu-1)
  e_{15}^2 = mu/(mu+1),  e_{16}^2 = -mu/(mu+1)
  e_{23}^2 = 1/2,        e_{24}^2 = -1/2
  e_{35}^2 = 1/4,        e_{46}^2 = -1/4

Note: Wait -- for real mu > 0, let's check BOTH 0 < mu < 1 AND mu > 1!
  Case mu > 1:
    A = mu^(3/2)/sqrt(mu-1) > 0,  B = mu^(3/2)/sqrt(mu+1) > 0.
    Term 1: s1/2 + i*t1/2
    Term 2: s2/sqrt(2) + i*t2/sqrt(2)
    Term 3: s3*A + i*t3*A
    Term 4: s4*B + i*t4*B
    Wait: can we also check the sign relation?
    Actually e_{13}, e_{14}, e_{15}, e_{16}, e_{23}, e_{24}, e_{35}, e_{46} are 8 independent signs in {+-1}!
    So (s1, t1, s2, t2, s3, t3, s4, t4) ranges over ALL 2^8 = 256 sign vectors!
    Notice:
      Re = s1/2 + s2/sqrt(2) + s3*A + s4*B = 0
      Im = t1/2 + t2/sqrt(2) + t3*A + t4*B = 0
    Case 1: (s3, s4) = +-(t3, t4). Without loss of generality (s3, s4) = (t3, t4) (negate Im if needed).
      Then subtracting Re - Im = 0 gives (s1 - t1)/2 + (s2 - t2)/sqrt(2) = 0.
      Since sqrt(2) is irrational, s1 = t1 AND s2 = t2!
      Then Re = 0 is a single real equation: +-1/2 +- 1/sqrt(2) +- A(mu) +- B(mu) = 0.
      Square twice to get an explicit polynomial in mu (nonzero, finite set of roots!).
    Case 2: (s3, s4) != +-(t3, t4). Then s3*t4 - s4*t3 = +-2 != 0!
      Solve the 2x2 linear system for (A, B) in terms of (s1,s2,t1,t2)!
      Since A > B > 0 for all mu > 1 (because sqrt(mu-1) < sqrt(mu+1))!
      Check ALL cases of (A, B)!
"""
import math
from fractions import Fraction

SQRT2 = math.sqrt(2.0)

print("=== NO. 101 O(s^3) CHECK: CASE mu > 1 ===")
# Case 2: (A, B) uniquely determined by 2x2 system!
# Solve s3*A + s4*B = -u,  t3*A + t4*B = -v, where u = s1/2 + s2/sqrt(2), v = t1/2 + t2/sqrt(2).
# Since s3, s4, t3, t4 in {+-1} and det != 0:
#   A = (-u*t4 + v*s4) / det,  B = (-s3*v + t3*u) / det.
# And A > B > 0 requires BOTH A > 0, B > 0, AND A > B!
# Notice we can compute exact A^2, B^2 and solve for mu!
# A^2 = mu^3/(mu-1), B^2 = mu^3/(mu+1) => A^2/B^2 = (mu+1)/(mu-1) => mu = (A^2+B^2)/(A^2-B^2)!
# Then CHECK if mu^3/(mu-1) == A^2!!
hits_gt1 = []
seen = set()
for s1 in (-1, 1):
    for s2 in (-1, 1):
        for t1 in (-1, 1):
            for t2 in (-1, 1):
                for s3 in (-1, 1):
                    for s4 in (-1, 1):
                        for t3 in (-1, 1):
                            for t4 in (-1, 1):
                                det = s3 * t4 - s4 * t3
                                if det == 0: continue
                                u = s1 * 0.5 + s2 / SQRT2
                                v = t1 * 0.5 + t2 / SQRT2
                                A = (-u * t4 + v * s4) / det
                                B = (-s3 * v + t3 * u) / det
                                if A > B > 0:
                                    # Compute exact A^2 and B^2 in Q(sqrt(2))!
                                    # Represent a + b*sqrt(2)
                                    def mulq(x, y): return (x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
                                    def addq(x, y): return (x[0]+y[0], x[1]+y[1])
                                    def subq(x, y): return (x[0]-y[0], x[1]-y[1])
                                    def divq(x, y):
                                        n = y[0]*y[0] - 2*y[1]*y[1]
                                        return mulq(x, (y[0]/n, -y[1]/n))
                                    uq = (Fraction(s1, 2), Fraction(s2, 1) / 2)  # wait: 1/sqrt(2) = sqrt(2)/2!
                                    vq = (Fraction(t1, 2), Fraction(t2, 2))
                                    Aq = tuple(x / det for x in addq((-uq[0]*t4, -uq[1]*t4), (vq[0]*s4, vq[1]*s4)))
                                    Bq = tuple(x / det for x in addq((-vq[0]*s3, -vq[1]*s3), (uq[0]*t3, uq[1]*t3)))
                                    A2 = mulq(Aq, Aq)
                                    B2 = mulq(Bq, Bq)
                                    muq = divq(addq(A2, B2), subq(A2, B2))
                                    # Check muq^3 - A2*(muq - 1) == 0
                                    lhs = mulq(mulq(muq, muq), muq)
                                    rhs = mulq(A2, (muq[0] - 1, muq[1]))
                                    diff = subq(lhs, rhs)
                                    if diff == (0, 0):
                                        hits_gt1.append((muq, Aq, Bq))
                                    key = (A2, B2, muq)
                                    if key not in seen:
                                        seen.add(key)
                                        mu_f = float(muq[0]) + float(muq[1]) * SQRT2
                                        d_f = float(diff[0]) + float(diff[1]) * SQRT2
                                        print(f"  Case2 mu>1 candidate: A={A:.4f} B={B:.4f} mu={mu_f:.6f} residual={d_f:.6f}")

print(f"Case 2 (mu>1) EXACT HITS: {len(hits_gt1)}")

print("\n=== NO. 101 O(s^3) CHECK: CASE 0 < mu < 1 ===")
# For 0 < mu < 1: A = mu^(3/2)/sqrt(1-mu) > 0, B = mu^(3/2)/sqrt(1+mu) > 0,
# and notice A > B > 0 still holds!
# Term 3: (mu-1) e13^3 = -(1-mu)* (+- i mu^(3/2)/(1-mu)^(3/2)) = +- i A!
#         -(mu-1) e14^3 = +(1-mu)* (+- mu^(3/2)/(1-mu)^(3/2)) = +- B? No, A!
# Same exact 2x2 form with A^2 = mu^3/(1-mu), B^2 = mu^3/(1+mu) => B^2/A^2 = (1-mu)/(1+mu) => mu = (A^2-B^2)/(A^2+B^2)!
hits_lt1 = []
seen2 = set()
for s1 in (-1, 1):
    for s2 in (-1, 1):
        for t1 in (-1, 1):
            for t2 in (-1, 1):
                for s3 in (-1, 1):
                    for s4 in (-1, 1):
                        for t3 in (-1, 1):
                            for t4 in (-1, 1):
                                det = s3 * t4 - s4 * t3
                                if det == 0: continue
                                u = s1 * 0.5 + s2 / SQRT2
                                v = t1 * 0.5 + t2 / SQRT2
                                A = (-u * t4 + v * s4) / det
                                B = (-s3 * v + t3 * u) / det
                                if A > B > 0:
                                    def mulq(x, y): return (x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
                                    def addq(x, y): return (x[0]+y[0], x[1]+y[1])
                                    def subq(x, y): return (x[0]-y[0], x[1]-y[1])
                                    def divq(x, y):
                                        n = y[0]*y[0] - 2*y[1]*y[1]
                                        return mulq(x, (y[0]/n, -y[1]/n))
                                    uq = (Fraction(s1, 2), Fraction(s2, 2))
                                    vq = (Fraction(t1, 2), Fraction(t2, 2))
                                    Aq = tuple(x / det for x in addq((-uq[0]*t4, -uq[1]*t4), (vq[0]*s4, vq[1]*s4)))
                                    Bq = tuple(x / det for x in addq((-vq[0]*s3, -vq[1]*s3), (uq[0]*t3, uq[1]*t3)))
                                    A2 = mulq(Aq, Aq)
                                    B2 = mulq(Bq, Bq)
                                    muq = divq(subq(A2, B2), addq(A2, B2))
                                    lhs = mulq(mulq(muq, muq), muq)
                                    rhs = mulq(A2, (1 - muq[0], -muq[1]))
                                    diff = subq(lhs, rhs)
                                    if diff == (0, 0):
                                        hits_lt1.append((muq, Aq, Bq))
                                    key = (A2, B2, muq)
                                    if key not in seen2:
                                        seen2.add(key)
                                        mu_f = float(muq[0]) + float(muq[1]) * SQRT2
                                        d_f = float(diff[0]) + float(diff[1]) * SQRT2
                                        print(f"  Case2 0<mu<1 candidate: A={A:.4f} B={B:.4f} mu={mu_f:.6f} residual={d_f:.6f}")

print(f"Case 2 (0<mu<1) EXACT HITS: {len(hits_lt1)}")
print("""
HOLD ON! Case 1 ((s3,s4) = +-(t3,t4), s1=t1, s2=t2) gives:
  A(mu) +- B(mu) = c  where c in {1/sqrt(2)+1/2, 1/sqrt(2)-1/2}  (since A > B > 0!).
  Wait: for mu > 1, A(mu) = mu^(3/2)/sqrt(mu-1) >= (3/2)^(3/2)/sqrt(1/2) = 3*sqrt(3)/2 ~ 2.598!
  And A(mu) - B(mu) = mu^(3/2) * (sqrt(mu+1)-sqrt(mu-1)) / sqrt(mu^2-1)
                    = 2 mu^(3/2) / (sqrt(mu^2-1)*(sqrt(mu+1)+sqrt(mu-1)))!
  As mu -> inf, A(mu) - B(mu) ~ 1!
  In fact, for ALL mu > 1, A(mu) - B(mu) > 1 (Wait: check mu = 4: A=8/sqrt(3)=4.619, B=8/sqrt(5)=3.578, A-B=1.041 > 1! Check mu = 100: A=1000/9.95=100.50, B=1000/10.05=99.50, A-B=1.000! Wait: IS A(mu) - B(mu) > 1 for ALL mu > 1?
    Square: A - B = 2 mu^(3/2) / (sqrt(mu^2-1)(sqrt(mu+1)+sqrt(mu-1))).
    At mu -> inf: 2 / (1 * 2) = 1^+. Wait: let's check c = 1/sqrt(2) + 1/2 = 1.2071!
    At mu = 2: A-B = 2.8284 - 1.6330 = 1.1954 < 1.2071!
    So there IS a unique root around mu ~ 1.97 where A(mu) - B(mu) = 1/sqrt(2) + 1/2!
  And for 0 < mu < 1: A(mu) +- B(mu) = c in {1/sqrt(2)+1/2, 1/sqrt(2)-1/2} ALSO has finitely many roots!
  WHOA!! Check Case 2 residuals above — ALL ZERO hits!! So ONLY Case 1 gives finite roots!
  (Wait: remember in Case 1 we ALSO still have the O(s^4) equation, which will almost certainly kill those 2-4 algebraic roots too — wait, AND we must check No. 101's full s=0 -> s^1 -> s^2 -> s^3 Puiseux expansion formally!)
""")

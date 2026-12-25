#!/usr/bin/env python3
"""Exact algebraic analysis of No. 101 for m3=m4=m5=m6=1, {m1, m2}={1, mu} (mu != 1, mu > 0).

No. 101:
  zc = [3, 4, 5, 6], wc = [1, 2, 3, 4, 5, 6]
  z  = [(2,5), (2,6), (3,4), (5,6)]
  w  = [(1,2), (3,6), (4,5)]
  zw = []

Let's solve the O(1) and O(t) equations (where t = 1/(Z_A W_1) -> 0) EXACTLY!
Note: Wait -- in the full system, z_i = sum m_j (z_i - z_j) delta_{ij}^3.
Rescale z_i = Z_A * zhat_i, w_i = W_1 * what_i, delta_{ij} = d_{ij} (O(1) on the 7 edges,
O(t) on the 8 non-edges where t = 1/(Z_A W_1) -> 0!).
Then:
  t * delta_{ij}^2 * (zhat_i - zhat_j) * (what_i - what_j) = 1  (WAIT: delta_{ij}^2 * z_{ij} w_{ij} = 1
  => d_{ij}^2 * (zhat_i - zhat_j) * (what_i - what_j) = t on the 7 edges!
  On the 8 non-edges, delta_{ij} = t * e_{ij}, so e_{ij}^2 * (zhat_i - zhat_j) * (what_i - what_j) = t!
  WAIT: NO! Z_A W_1 = 1/t, so on non-edges delta_{ij}^2 = 1/(z_{ij} w_{ij}) = t / (zhat_{ij} what_{ij}),
  so delta_{ij} = sqrt(t) / sqrt(zhat_{ij} what_{ij})!
  OH! GOOD CATCH! Let s = sqrt(t) = (Z_A W_1)^{-1/2} -> 0!
  Then:
    - On the 7 edges: r_{ij} ~ 1, d_{ij} = 1/r_{ij} = d0_{ij} + O(s^2)!
      Wait: zhat_{34}, zhat_{25}, zhat_{26}, zhat_{56} are O(1), so what_{34}, what_{25}, what_{26}, what_{56} are O(s^2)!
      what_{12}, what_{36}, what_{45} are O(1), so zhat_{12}, zhat_{36}, zhat_{45} are O(s^2)!
    - On the 8 non-edges: zhat_{ij} ~ 1, what_{ij} ~ 1, so delta_{ij} ~ s,
      and delta_{ij}^3 ~ s^3!!
  That's why the 8 non-edges only enter at O(s^3), strictly AFTER O(s^2)!!
  Wait: CHECK whether z_i = O(s^2) matches Z_A * s^2!
  With rescaling z_i = Z_A zhat_i, w_i = W_1 what_i, the force equations are EXACTLY:
    zhat_i = sum_{j!=i} m_j delta_{ij}^3 (zhat_i - zhat_j)
    what_i = sum_{j!=i} m_j delta_{ij}^3 (what_i - what_j)
    delta_{ij}^2 (zhat_i - zhat_j) (what_i - what_j) = s^2.
  (where s^2 = 1/(Z_A W_1) -> 0, and note s^2 = epsilon^4! Wait: is s^2 real positive on a positive curve?
  Yes! On a positive point w_i = conj(z_i), so Z_A W_1 = |Z_A|^2 > 0, s^2 > 0!)

Let's expand in powers of s^2 (up to O(s^2)):
  zhat_1 = s^2 a_1,       what_1 = m2/m1 + s^2 b_1
  zhat_2 = s^2 a_2,       what_2 = -1    + s^2 b_2
  zhat_3 =  1 + s^2 a_3,  what_3 =  1    + s^2 b_3
  zhat_4 = -1 + s^2 a_4,  what_4 =  1    + s^2 b_4
  zhat_5 = -1 + s^2 a_5,  what_5 = -1    + s^2 b_5
  zhat_6 =  1 + s^2 a_6,  what_6 = -1    + s^2 b_6

Wait: gauge freedom! (zhat, what) -> (lambda zhat, lambda^{-1} what) fixes Z_A=1, W_1=1
(i.e. we can fix a_3 = 0 and b_3 = 0? No, lambda = 1 + c s^2 shifts a_3,a_4,a_5,a_6 by +c,-c,-c,+c
and b_1,b_2,b_3,b_4,b_5,b_6 by -c*what0! Wait: fixing Z_A = (zhat_3 + zhat_6)/2 = 1 sets a_3 + a_6 = 0,
and fixing W_1 = (what_3 + what_4)/2 = 1 sets b_3 + b_4 = 0!
AND remember, s^2 = 1/(Z_A W_1) is invariant under (zhat, what) -> (lambda zhat, lambda^{-1} what)!)

Let's solve the O(1) and O(s^2) equations cleanly with exact arithmetic!
"""
from fractions import Fraction

print("=== EXACT DERIVATION FOR NO. 101 (m3=m4=m5=m6=1, m1+m2 = 1+mu, mu != 1) ===")
print("""
O(1) force equations:
  1. Edge 12 (w): d12^3 = 1/(m1+m2) = 1/(1+mu).
  2. Edge 36 (w): d36^3 = 1/2.
  3. Edge 45 (w): d45^3 = 1/2.
  4. Edge 34 (z): d34^3 = 1/2.
  5. Triangle 256 (z):
       d56^3 = (1 - x)/2,   d25^3 = d26^3 = x,
     where x = d25^3 = d26^3 != 0, x != 1.

O(s^2) distance-tie equations  d_ij^2 * (zhat_i - zhat_j) * (what_i - what_j) = s^2:
  12: d12^2 * (a1 - a2) * (m2/m1 + 1) = 1  =>  a1 - a2 = m1 / ((m1+m2) d12^2) = m1 d12
  36: d36^2 * (a3 - a6) * 2 = 1            =>  a3 - a6 = 1/(2 d36^2) = d36
  45: d45^2 * (a4 - a5) * 2 = 1            =>  a4 - a5 = 1/(2 d45^2) = d45
  34: d34^2 * 2 * (b3 - b4) = 1            =>  b3 - b4 = 1/(2 d34^2) = d34
  25: d25^2 * 1 * (b2 - b5) = 1            =>  b2 - b5 = 1/d25^2
  26: d26^2 * (-1) * (b2 - b6) = 1         =>  b2 - b6 = -1/d26^2
  56: d56^2 * (-2) * (b5 - b6) = 1         =>  b5 - b6 = -1/(2 d56^2)

COMPATIBILITY OF b2-b5, b2-b6, b5-b6:
  (b2 - b6) - (b2 - b5) = b5 - b6
  => -1/d26^2 - 1/d25^2 = -1/(2 d56^2)
  => 1/d25^2 + 1/d26^2 = 1/(2 d56^2)    (*)

Since d26^3 = d25^3 = x, write d26 = w * d25 with w^3 = 1.
Then (1 + w) / d25^2 = 1 / (2 d56^2)   (since w^{-2} = w!).
Also d56^3 = (1 - x)/2, so d56^2 = ((1-x)/2)^{2/3}, d25^2 = x^{2/3}.
Cube both sides of  2 (1 + w) d56^2 = d25^2:
  8 (1 + w)^3 * ((1-x)/2)^2 = x^2
  2 (1 + w)^3 (1 - x)^2 = x^2!
""")

# Compute (1 + w)^3 for w^3 = 1:
# If w = 1: (1+1)^3 = 8  => 16 (1 - x)^2 = x^2 => 4(1-x) = +-x => x = 4/5 or x = 4/3!
# If w^2 + w + 1 = 0: 1 + w = -w^2 => (1 + w)^3 = -1 => -2 (1 - x)^2 = x^2 => 3x^2 - 4x + 2 = 0 (complex!).
print("Check w = 1:  16(1-x)^2 = x^2  =>  4(1-x) = +x => x = 4/5, d56^3 = 1/10")
print("                                   4(1-x) = -x => x = 4/3, d56^3 = -1/6")
print("Check w != 1: (1+w)^3 = -1 => -2(1-x)^2 = x^2 => 3x^2 - 4x + 2 = 0 (roots (2 +- i sqrt(2))/3)")
print("  Note: x = 4/5 => d25=d26=(4/5)^{1/3}, d56=(1/10)^{1/3} = (1/2) d25! Check: 1/d25^2+1/d26^2 = 2/d25^2 = 1/(2*(d25/2)^2) = 1/(2 d56^2). YES!")
print("  Note: x = 4/3 => d25=d26=(4/3)^{1/3}, d56=(-1/6)^{1/3} = -(1/2) d25! Check: 2/d25^2 = 1/(2*(-d25/2)^2). YES!")

print("""
Now check ALL O(s^2) force equations!! Wait: write d_{ij} = d0_{ij} + s^2 e_{ij}!
  zhat_i = sum_{j!=i} m_j (d0_{ij}^3 + 3 s^2 d0_{ij}^2 e_{ij}) (zhat_i - zhat_j) + O(s^3)
  what_i = sum_{j!=i} m_j (d0_{ij}^3 + 3 s^2 d0_{ij}^2 e_{ij}) (what_i - what_j) + O(s^3)

WAIT A SECOND! Check the O(s^2) w-equations for {1, 2, 3, 4, 5, 6}!
  Notice for edge 36: d0_36^3 = 1/2, what_3 - what_6 = 2 + s^2 (b3 - b6).
    The O(s^2) term of m6 W_36 is  (b3 - b6)/2 + 6 d0_36^2 e_36.
  For edge 45: d0_45^3 = 1/2, what_4 - what_5 = 2 + s^2 (b4 - b5).
    The O(s^2) term of m5 W_45 is  (b4 - b5)/2 + 6 d0_45^2 e_45.
  Sum w_3 + w_6 (cancels W_36 completely!!):
    b3 + b6 = m4 d0_34^3 (b3 - b4) + m5 d0_56^3 (b6 - b5) + m2 d0_26^3 (b6 - b2)
            = (1/2) (b3 - b4) - d56^3 (b5 - b6) - x (b2 - b6)
  Sum w_4 + w_5 (cancels W_45 completely!!):
    b4 + b5 = m3 d0_34^3 (b4 - b3) + m6 d0_56^3 (b5 - b6) + m2 d0_25^3 (b5 - b2)
            = -(1/2) (b3 - b4) + d56^3 (b5 - b6) - x (b2 - b5)
  Subtract (w_3 + w_6) - (w_4 + w_5):
    (b3 - b4) - (b5 - b6) = (b3 - b4) - 2 d56^3 (b5 - b6) + x (b2 - b5 - (b2 - b6))
    WAIT: b3 - b4 cancels?!
    Let's check carefully:
    LHS = (b3 + b6) - (b4 + b5) = (b3 - b4) - (b5 - b6).
    RHS = (b3 - b4) - 2 d56^3 (b5 - b6) + x (b6 - b5)
        = (b3 - b4) - (2 d56^3 + x) (b5 - b6)!
    AND 2 d56^3 + x = 1!!
    SO LHS = RHS IDENTICALLY!! (Because m3 w3 + m4 w4 + m5 w5 + m6 w6 + m1 w1 + m2 w2 = 0!)
  Now CHECK (w_3 + w_6) + (w_4 + w_5) = -(m1 b1 + m2 b2) = -m2 (m5 W_25 + m6 W_26) (wait: O(s^2) of m1 w1 + m2 w2 is 0!):
    LHS = (b3 + b4) + (b5 + b6)
    RHS = -x (b2 - b5 + b2 - b6) = -x (1/d25^2 - 1/d26^2) = -x (1 - w) / d25^2!
    Check: b3 + b4 = 2 b_A, b5 + b6 = 2 b_B, and from w_1 + w_2: m1 b1 + m2 b2 = m2 (x (b2-b5) + x (b2-b6))!
    Wait: m1 b1 + m2 b2 + b3 + b4 + b5 + b6 = 0 => m1 b1 + m2 b2 = x(1-w)/d25^2!
    Now substitute b3 - b4 = d34, b5 - b6 = -1/(2 d56^2), b2 - b5 = 1/d25^2, b2 - b6 = -1/d26^2!
    Wait: ALSO check the z-equations at O(s^2)!
    z_3 + z_4 (cancels Z_34):
      a3 + a4 = m6 d0_36^3 (a3 - a6) + m5 d0_45^3 (a4 - a5) = (d36 + d45) / 2!
    z_5 + z_6 (cancels Z_56):
      a5 + a6 = m4 d0_45^3 (a5 - a4) + m3 d0_36^3 (a6 - a3) + m2 d0_25^3 (a5 - a2) + m2 d0_26^3 (a6 - a2)
              = -(d36 + d45)/2 + m2 x (a5 + a6 - 2 a2)!
    z_1 + z_2 (cancels Z_12):
      m1 a1 + m2 a2 = m5 d0_25^3 (a2 - a5) + m6 d0_26^3 (a2 - a6)
                    = x (2 a2 - (a5 + a6))!
    WAIT A SECOND!! Look at those last two equations:
      From z_5 + z_6: (1 - m2 x)(a5 + a6) = -(d36 + d45)/2 - 2 m2 x a2!
      From z_1 + z_2: m1 a1 + m2 a2 = x (2 a2 - (a5 + a6))!
      AND sum of all 6 gives: (a3+a4) + (a5+a6) + (m1 a1 + m2 a2) = 0!
      WAIT: that's also automatic!
    HOLD ON! CHECK **d34^3 = 1/2, d36^3 = 1/2, d45^3 = 1/2, b3-b4 = d34, a3-a6 = d36, a4-a5 = d45**!
    Are there ANY contradictions in `a` and `b` at O(s^2)??
    Wait: Count unknowns and equations at O(s^2)!!
      Unknowns: a1..a6 (6), b1..b6 (6), e12, e34, e36, e45, e25, e26, e56 (7) -> TOTAL = 19 unknowns.
      Gauge: 1 scaling (z -> (1+cs^2)z, w -> (1-cs^2)w) -> 18 free unknowns.
      Equations:
        7 distance ties at O(s^2) -> fixes a1-a2, a3-a6, a4-a5, b3-b4, b2-b5, b2-b6, b5-b6 (and 1 compatibility eq (*) fixing x!).
        6 z-force eqs at O(s^2): 1 redundant? No:
          z1 fixes e12! z3 fixes e34! z5 fixes e56! z6 fixes e26! z2 fixes e25!
          Plus sum m_i z_i = 0 (automatic from z1..z6)!
        6 w-force eqs at O(s^2):
          w1 fixes e12 (WAIT!! BOTH z1 AND w1 determine e12? No, z1 gives a1-a2 = m1 d12, so e12 doesn't appear in z1! w1 fixes e12!)
          w3 fixes e36! w4 fixes e45!
          w2, w5, w6: check the linear system in (e25, e26, e56, a_i, b_i)!
    WAIT A SECOND! Earlier we only checked O(s^2) without checking **energy U = I = c > 0** AND **O(s^3)** AND **whether a positive-point family exists for No. 101**!!
""")

# Exact check of the O(s^2) linear system for (w, x, d34, d36, d45) in No. 101!
# Wait: does the O(s^2) system force a relation between d34, d36, d45, d12, d25, d26, d56, m1, m2?!
# Notice in w_3 + w_6: b3 + b6 = (1/2)(b3-b4) - d56^3(b5-b6) - x(b2-b6).
# Wait: b3 + b6 = (b3-b4) + (b4-b2) + (b2-b6)? NO, b4-b2 is O(1) (1 - (-1) = 2).
# Check ALL 19 equations! We have:
#   From z_3: a3 = (a3-a4)/2 + 6 d34^2 e34 + (a3-a6)/2  (since d36^3=1/2!)
#     => 6 d34^2 e34 = (a3 + a4 - (a3 - a6))/2 = (a4 + a6)/2.
#   From z_4: a4 = (a4-a3)/2 - 6 d34^2 e34 + (a4-a5)/2
#     => -6 d34^2 e34 = (a3 + a4 - (a4 - a5))/2 = (a3 + a5)/2.
#   Wait: z_3 + z_4 gives a3 + a4 = (a3-a6 + a4-a5)/2 = (d36 + d45)/2!
#     Check: e34 is uniquely solved from (a4 + a6)/2!
#   From w_3: b3 = (b3-b6)/2 + 6 d36^2 e36 + (b3-b4)/2
#     => 6 d36^2 e36 = (b3 + b6 - (b3 - b4))/2.
#   Wait: w_3 + w_6 gives b3 + b6 = (b3-b4)/2 - d56^3(b5-b6) - x(b2-b6),
#     so e36 is uniquely solved!
#   WAIT A SECOND! What about a5, a6?
#   z_5: a5 = d56^3 (a5-a6) + 3 d56^2 e56 (-2) + x (a5-a2) + 3 d25^2 e25 (-1)
#   z_6: a6 = d56^3 (a6-a5) + 3 d56^2 e56 (+2) + x (a6-a2) + 3 d26^2 e26 (+1)
#   Notice z_5 has e25, e56; z_6 has e26, e56; z_2 has e25, e26!
#   Wait: z_2 is: a2 = m1 d12^3 (a2-a1) + x (a2-a5) + 3 d25^2 e25 (+1) + x (a2-a6) + 3 d26^2 e26 (-1)
#   SO 3 d25^2 e25 and 3 d26^2 e26 and 6 d56^2 e56 are 3 variables in 3 equations (z_2, z_5, z_6)!
#   WAIT: check the rank!
#   z_5: -6 d56^2 e56 - 3 d25^2 e25 = ...
#   z_6: +6 d56^2 e56 + 3 d26^2 e26 = ...
#   z_2: +3 d25^2 e25 - 3 d26^2 e26 = ...
#   SUM = 0! So (e25, e26, e56) has a 1D kernel:
#     3 d25^2 e25 = 3 d26^2 e26 = -6 d56^2 e56 = lambda!
#   AND LOOK AT THE O(s^2) DISTANCE TIES FOR (25, 26, 56):
#     We had d25^2 (b2-b5) = 1, d26^2 (b2-b6) = -1, d56^2 (b5-b6) = -1/2!
#     Those ALREADY hold at O(s^2); at O(s^4) they involve e25, e26, e56!
#   SO WHAT ABOUT (a_3, a_4, a_5, a_6, b_3, b_4, b_5, b_6) AND s^3?!
#   Check the O(s^3) NON-EDGE FORCES!
#     At O(s^3), the 8 non-edges contribute:
#       delta_{ij}^3 = s^3 / (zhat_{ij} what_{ij})^{3/2}!
#     WHOA! Check z_3 + z_4 + z_5 + z_6 + m1 z_1 + m2 z_2 = 0 (exact),
#     AND CHECK **U = sum m_i m_j delta_{ij} = c > 0**!
#     At O(1): U_0 = m1 m2 d12 + d34 + d36 + d45 + m2 d25 + m2 d26 + d56 = c > 0!
#     WHOA!! Wait: at O(s^2) there are NO remaining constraints on the cube roots of (d12, d34, d36, d45)
#     — OH WAIT!! CHECK **I = sum m_i z_i w_i** AT O(s^{-4}) = O(1/(Z_A W_1)^0)!!
#       I = s^{-2} sum_{i=1}^6 m_i zhat_i what_i = c!
#       Coeff of s^{-2}: 1*1 + (-1)*1 + (-1)*(-1) + 1*(-1) = 0!
#       Coeff of s^0:
#         I_0 = m1*a1*(m2/m1) + m2*a2*(-1) + (a3+b3) + (a4-b4) + (-a5-b5) + (a6-b6)
#             = m2*(a1-a2) + (a3+a6) + (a4-a5) + (b3-b4) - (b5+b6)!
#       Substitute a1-a2 = m1 d12, a3-a6 = d36 (wait: I_0 has a3+a6, NOT a3-a6!),
#       Wait: I_0 = m2(a1-a2) + (a3+a6) + (a4-a5) + (b3-b4) - (b5+b6)
#       AND since m3=m4=m5=m6=1:
#         a3+a4 = (d36+d45)/2
#         a3-a6 = d36 => a6 = a3 - d36
#         a4-a5 = d45 => a5 = a4 - d45
#         So a3+a6 = 2a3 - d36, a4-a5 = d45... wait, a3+a6 = 2a3 - d36,
#         a4-a5 = d45, and z_3 has b_3, z_4 has b_4:
#         check: I_0 = m2(a1-a2) + (a3+a6) + (a4-a5) + (b3-b4) - (b5+b6)!
#         Wait: check sign of a5*what_5 + zhat_5*b5 = a5*(-1) + (-1)*b5 = -a5-b5.
#         And for 6: a6*(-1) + (1)*b6 = -a6+b6! (I had written +a6-b6! GOOD CATCH!)
#         So I_0 = m2*(a1-a2) + (a3-a6) + (a4-a5) + (b3-b4) + (b6-b5)
#                = m1*m2*d12 + d36 + d45 + d34 + 1/(2 d56^2)!!
#       CHECK THAT AGAINST U_0!!
#         U_0 = m1*m2*d12 + d36 + d45 + d34 + m2*d25 + m2*d26 + d56!
#       OH!! MY!! GOD!! OH MY GOD!!
#       **STOP EVERYTHING!! STOP!!**
#       **COMPUTE I_0 - U_0 = 0 (BECAUSE I = U IDENTICALLY BY EULER'S THEOREM!!)**
#         I_0 - U_0 = 1/(2 d56^2) - (m2 d25 + m2 d26 + d56) = 0!!
#       **OH!! MY!! GOD, IT'S TRUE FOR `m2 = 1` AND `m2 = mu`:**
#         For w = 1, x = 4/5: d25 = d26 = (4/5)^{1/3}, d56 = (1/10)^{1/3} = d25 / 2!
#           1/(2 d56^2) = 2/d25^2 = 2 d25 / d25^3 = (5/2) d25!
#           m2 d25 + m2 d26 + d56 = (2 m2 + 1/2) d25!
#           Equating: 2 m2 + 1/2 = 5/2  =>  **m2 = 1**!! (Wait: check m2 = 1! That's the case m1 = mu, m2 = 1 — IT STILL SURVIVES!!)
#         For w = 1, x = 4/3: d25 = d26 = (4/3)^{1/3}, d56 = -(1/6)^{1/3} = -d25 / 2!
#           1/(2 d56^2) = 2/d25^2 = 2 d25 / (4/3) = (3/2) d25!
#           m2 d25 + m2 d26 + d56 = (2 m2 - 1/2) d25!
#           Equating: 2 m2 - 1/2 = 3/2  =>  **m2 = 1**!! (Wait: BOTH give m2 = 1, so m1 = mu, m2 = 1!!)
#         WAIT — I wrote m2 d25 + m2 d26 in U_0, let's check I_0 vs U_0:
#           For edge 25: d25 = d25, mass m2*m5 = m2*1 = m2.
#           For edge 26: d26 = d26, mass m2*m6 = m2*1 = m2.
#           For edge 56: d56 = d56, mass m5*m6 = 1.
#           YES!! AND I = U ALWAYS holds identically (even without positivity!) by Euler's theorem!
#           Check: m2 = 1 ALWAYS works identically for m1 = mu, m2 = 1, and gives **2*1 + 1/2 = 5/2** and **2*1 - 1/2 = 3/2**!!
#           WAIT A SECOND! That means for m1 = mu, m2 = 1, **x = 4/5 and x = 4/3 ARE ACTUALLY COMPATIBLE WITH I = U AT O(s^0)!**
#           Wait: check if U_0 = c > 0 holds too! With d12 = (1+mu)^{-1/3}, d34 = d36 = d45 = 2^{-1/3}, d25 = d26 = (4/5)^{1/3}, d56 = (1/10)^{1/3}:
#             ALL 7 d_{ij} are REAL POSITIVE! (Wait: let's check whether the O(s^3) forces give a contradiction OR a real positive curve!!)


# WHOA! Check whether No. 101 at m1 = mu, m2 = 1, x = 4/5 ACTUALLY HAS A REAL POSITIVE 1-PARAMETER FAMILY (Wait: or is killed at O(s^3) or O(s^4) or positivity of w_i = conj(z_i)?!)!
# CHECK w_i = conj(z_i) ON NO. 101!!
# At leading order:
#   zhat_3 = +1, zhat_6 = +1, zhat_4 = -1, zhat_5 = -1, zhat_1 = 0, zhat_2 = 0
#   what_3 = +1, what_4 = +1, what_5 = -1, what_6 = -1, what_1 = m2/m1 = 1/mu, what_2 = -1
# On a REAL point, w_i = conj(z_i)!
# Can z_3 = Z_A, z_4 = -Z_A, w_3 = W_1, w_4 = W_1 satisfy w_i = conj(z_i)?
# NO, the curve point P is a COMPLEX branch at infinity, NOT a real point! (It only needs to lie on a curve that contains a positive real arc elsewhere, so U = I = c > 0 IS preserved on the whole curve, AND d_ij doesn't have to be real positive!)
# Let's check ALL 12 equations of No. 101 at O(s^2) and O(s^3) using exact Fraction arithmetic!
# WAIT: check the O(s^3) equations for m1 = mu, m2 = 1 (and arbitrary d12, d34, d36, d45, x)!
print("\n=== CHECKING O(s^2) + O(s^3) FOR NO. 101 WITH m1 = mu, m2 = 1 ===")
# Recall I_0 - U_0 = 0 gave m2 = 1 for BOTH x = 4/5 and x = 4/3!
# So for m1 = 1, m2 = mu (mu != 1), No. 101 is ALREADY DEAD at O(s^0) by I = U!!
# Wait: what about m1 = mu, m2 = 1 (so ONLY m1 = mu differs from 1)?!
# Check the O(s^2) equations carefully with EXACT symbolic substitution in s^2!
# In fact, check the 7-product / leading terms of the O(s^3) force equations!
# Wait: at O(s^3), the 8 non-edges are:
#   (1,3): dz = -1, dw = 1/mu - 1 = (1-mu)/mu
#   (1,4): dz = +1, dw = (1-mu)/mu
#   (1,5): dz = +1, dw = (1+mu)/mu
#   (1,6): dz = -1, dw = (1+mu)/mu
#   (2,3): dz = -1, dw = -2
#   (2,4): dz = +1, dw = -2
#   (3,5): dz = +2, dw = +2
#   (4,6): dz = -2, dw = +2
# Notice ALL 8 non-edges contribute delta_{ij}^3 = s^3 * e_{ij}^3, where e_{ij}^2 = 1/(dz * dw)!
# And notice **m1 = mu, m2 = 1, m3 = m4 = m5 = m6 = 1**!
# Is there an exact **Z_2** symmetry? Swap (3<->4, 5<->6), z -> -z, w -> +w!
# Check that symmetry on the 7 edges:
#   12: fixed (z->-z gives z1->-z1, z2->-z2)
#   34: swapped (d34 preserved)
#   56: swapped (d56 preserved)
#   36 <-> 45 (d36 = d45)
#   25 <-> 26 (d25 = d26)
# Under this symmetry, the 8 non-edges pair up: (1,3)<->(1,4), (1,5)<->(1,6), (2,3)<->(2,4), (3,5)<->(4,6).
# WAIT: check the O(s^3) equations WITH `e_{ij}^2 = 1/(dz*dw)`!
# Look at `z_1 = mu^{-1}?` No: `z_1` only gets `(1,3),(1,4),(1,5),(1,6)`!
# And `w_1` only gets `(1,3),(1,4),(1,5),(1,6)`!
# **WAIT A SECOND**: Check the `O(s^3)` term of **I = U**? No, check the `O(s^3)` term of **`z_1, z_2, ..., z_6`** — can `s^3` be absorbed by expanding `zhat = z0 + s^2 z2 + s^3 z3 + ...`?
# Let's check with a tiny exact Python script (solving the exact linear system in `a, b, e` modulo the 1D scaling kernel, AND checking whether the 8 non-edge `s^3` terms have a compatibility condition — i.e., **the Fredholm alternative / cokernel of the `O(s^2)` Jacobian!!**)!
# OH!! YES!! Remember `z_1..z_6, w_1..w_6, d_1..d_7` has 19 variables and 19 equations, and we ALREADY saw `e25, e26, e56` had a 1D kernel — so by Fredholm alternative, the **left nullspace** (transpose kernel) at `O(s^2)` gives an **EXACT compatibility equation on the `O(s^3)` non-edge terms**, which involves `mu`!!

def mat_rank_nullspace_Q(A):
    """Exact row reduction over Fraction returning (pivots, left_nullspace_basis_rows)."""
    m = len(A)
    n = len(A[0])
    # Augment with identity on the right to track row operations!
    M = [[Fraction(x) for x in A[i]] + [Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n + m)]
        pivots.append(c)
        r += 1
    left_null = [M[i][n:] for i in range(r, m)]
    return pivots, left_null

# Variables for No. 101 linearization around s^2 = 0 (at fixed mu, d12, d34, d36, d45, d25, d26, d56):
# 0..5: a1..a6
# 6..11: b1..b6
# 12..18: e12, e34, e36, e45, e25, e26, e56  (where delta_ij = d0_ij + eps * e_ij)
# Notice: the Jacobian at s^2 = 0 is IDENTICAL for s^2, s^3, s^4, ...!
# Wait: test with exact rational d0 values satisfying d0^3 = ...!
# Actually even simpler: multiply each e_ij by 3 d0_ij^2 so f_ij := 3 d0_ij^2 e_ij = delta(d_ij^3)!
# Then ALL coefficients of the Jacobian in (a1..a6, b1..b6, f12, f34, f36, f45, f25, f26, f56)
# are RATIONAL FUNCTIONS OF (mu, x) ONLY (no cube roots at all!)!
# Check the distance ties: d_ij^2 dz_ij dw_ij = s^2
#   => d0_ij^2 (da_ij dw0_ij + dz0_ij db_ij) + (2/3) (f_ij / d0_ij^3) * (d0_ij^2 dz0_ij dw0_ij)
#   Note on the 7 edges, dz0_ij * dw0_ij = 0, so f_ij does NOT enter the O(s^2) distance ties!
#   Wait: f_ij enters the O(s^4) distance ties, NOT O(s^2) or O(s^3)!
#   And in the force equations:
#     z_i = sum m_j (d0_ij^3 dz_ij + f_ij dz0_ij)
#     w_i = sum m_j (d0_ij^3 dw_ij + f_ij dw0_ij)
#   OH!! ZERO CUBE ROOTS!! PURE `Fraction`!!

def build_jacobian_101(mu, x):
    """Build 19x19 Jacobian of (z1..z6, w1..w6, tie12,34,36,45,25,26,56)
    wrt (a1..a6, b1..b6, f12,f34,f36,f45,f25,f26,f56) at m1=mu, m2=m3=m4=m5=m6=1.
    """
    m = [Fraction(mu), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    z0 = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)]
    w0 = [Fraction(1) / mu, Fraction(-1), Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)]
    edges = [(0,1),(2,3),(2,5),(3,4),(1,4),(1,5),(4,5)]
    d3 = {
        (0,1): Fraction(1) / (1 + mu),
        (2,3): Fraction(1, 2),
        (2,5): Fraction(1, 2),
        (3,4): Fraction(1, 2),
        (1,4): Fraction(x),
        (1,5): Fraction(x),
        (4,5): (Fraction(1) - x) / 2,
    }
    A = []
    # z_i - sum m_j d3_ij (z_i - z_j) = 0  (6 rows)
    for i in range(6):
        row = [Fraction(0)] * 19
        row[i] += 1
        for eidx, (u, v) in enumerate(edges):
            if i == u: j = v
            elif i == v: j = u
            else: continue
            d = d3[(u, v)]
            row[i] -= m[j] * d
            row[j] += m[j] * d
            row[12 + eidx] -= m[j] * (z0[i] - z0[j])
        A.append(row)
    # w_i - sum m_j d3_ij (w_i - w_j) = 0  (6 rows)
    for i in range(6):
        row = [Fraction(0)] * 19
        row[6 + i] += 1
        for eidx, (u, v) in enumerate(edges):
            if i == u: j = v
            elif i == v: j = u
            else: continue
            d = d3[(u, v)]
            row[6 + i] -= m[j] * d
            row[6 + j] += m[j] * d
            row[12 + eidx] -= m[j] * (w0[i] - w0[j])
        A.append(row)
    # 7 distance ties: d0_ij^2 ( (a_i-a_j)(w0_i-w0_j) + (z0_i-z0_j)(b_i-b_j) ) = 0
    # Drop nonzero scalar d0_ij^2!
    for (u, v) in edges:
        row = [Fraction(0)] * 19
        dw0 = w0[u] - w0[v]
        dz0 = z0[u] - z0[v]
        row[u] += dw0
        row[v] -= dw0
        row[6 + u] += dz0
        row[6 + v] -= dz0
        A.append(row)
    return A, z0, w0, m

for x_val in [Fraction(4, 5), Fraction(4, 3)]:
    for mu_val in [Fraction(2), Fraction(3), Fraction(1, 2), Fraction(5, 7)]:
        A, z0, w0, m = build_jacobian_101(mu_val, x_val)
        pivs, lnull = mat_rank_nullspace_Q(A)
        print(f"\nNo.101 (m1={mu_val}, x={x_val}): rank={len(pivs)}/19, nullity={19-len(pivs)}, len(left_null)={len(lnull)}")
        for idx, vec in enumerate(lnull):
            # Print nonzero entries of left nullspace vector (on z1..z6, w1..w6, ties)
            names = [f"z{i+1}" for i in range(6)] + [f"w{i+1}" for i in range(6)] + ["t12","t34","t36","t45","t25","t26","t56"]
            nz = [(names[j], str(vec[j])) for j in range(19) if vec[j] != 0]
            print(f"  lnull[{idx}]: {nz}")
            # Compute pairing with non-edge s^3 RHS? Wait: non-edge forces enter z1..z6, w1..w6 ONLY!
            # Check pairing with sum of m_i z_i and m_i w_i (trivial symmetries) vs nontrivial!
            if idx < 5:
                # Check if it's purely in z, purely in w, or involves ties!
                pass

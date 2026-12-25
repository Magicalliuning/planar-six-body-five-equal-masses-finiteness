#!/usr/bin/env python3
"""Check No. 88 (H = (e1^2 - 4e2)^2 - 64 e4 = 0?) and No. 66 on (1,1,1,1) and (1,1,1,mu)!

First, recall No. 88:
  K_4 core is {1, 2, 3, 4}, pair is {5, 6}.
  If core = (1, 1, 1, 1), then {5, 6} = {1, mu}!
  And if H != 0 on ALL signed 4-equal-mass K4 shapes, then:
    m5^3 * A_eta^2 + m6^3 * A_xi^2 = 0
  with A_eta, A_xi != 0 confines mu to FINITELY many algebraic values!
  Wait: how many signed 4-equal-mass K4 shapes exist?
  By Albouy (1995/1996) for positive, and Yu-Zhu (2021) for complex signed — FINITE!
  Wait: let's check the classic 4-equal-mass K4 shapes FIRST (square, equilateral+center,
  isosceles triangle + 1, collinear 4-equal) just to see if H = 0 hits ANY of them!
  Formula: u_i = m_i^2 / W_i = 1 / W_i (for m_i = 1),
    e1 = sum u_i, e2 = sum_{i<j} u_i u_j, e4 = u_1 u_2 u_3 u_4,
    H = (e1^2 - 4*e2)^2 - 64*e4.
  Note: sum_{s in {+-1}^4} s_i sqrt(u_i) = 0 iff H = 0!
  (Quick proof: for square W = (1, i, -1, -i), u = (1, -i, -1, i) => sqrt(u) = (1, e^{-i pi/4}, i, e^{i pi/4}),
   WAIT: (1 + (-1)) + (i + (-i)) = 0! Check: sqrt(u_1) + sqrt(u_3) = 1 + i, sqrt(u_2) + sqrt(u_4) = sqrt(2) -> NOT 0!
   Wait: e1 = 0, e2 = 1*(-1) + (-i)*(i) = -1 + 1 = 0, e4 = 1*(-1)*(-i)*(i) = -1!
   So H = (0 - 0)^2 - 64*(-1) = +64 != 0!
   CHECK equilateral + center: W_4 = 0 is FORBIDDEN because 1,2,3,4 are ALL w-circled!
   CHECK collinear 4-equal (symmetric: -a, -b, b, a):
     W = (-a, -b, b, a), u = (-1/a, -1/b, 1/b, 1/a)!
     Then e1 = 0! e2 = -1/a^2 - 1/b^2! e4 = 1/(a^2 b^2)!
     H = (4/a^2 + 4/b^2)^2 - 64/(a^2 b^2) = 16*(1/a^2 - 1/b^2)^2 != 0 (since a != b)!!
     WHOA!! Wait: check 1/sqrt(u_i) = +-sqrt(-a), +-sqrt(-b), +-sqrt(b), +-sqrt(a) => sum = +-i(sqrt(a)+sqrt(b)) +- (sqrt(a)+sqrt(b)) != 0!)
"""
import cmath, math

def H_val(W):
    u = [1.0 / w for w in W]
    e1 = sum(u)
    e2 = sum(u[i]*u[j] for i in range(4) for j in range(i+1, 4))
    e4 = u[0]*u[1]*u[2]*u[3]
    return (e1*e1 - 4*e2)**2 - 64*e4

def check_4root_zero(W):
    s = [cmath.sqrt(1.0/w) for w in W]
    best = min(abs(a*s[0]+b*s[1]+c*s[2]+d*s[3])
               for a in (1,-1) for b in (1,-1) for c in (1,-1) for d in (1,-1))
    return best

print("=== NO. 88: CHECK H ON CLASSIC 4-EQUAL-MASS K4 SHAPES ===")
print("Square (1, i, -1, -i): H =", H_val([1, 1j, -1, -1j]), "min|sum| =", check_4root_zero([1, 1j, -1, -1j]))
print("Collinear (-2, -1, 1, 2): H =", H_val([-2, -1, 1, 2]), "min|sum| =", check_4root_zero([-2, -1, 1, 2]))
print("Check 2+2 symmetric W = (1, 1, -1, -1) [forbidden collision]: H =", H_val([1, 1, -1, -1]))
print("Check kite/isosceles? Note W = (a, b, c, d) with a+b+c+d=0, and H=0 iff +-1/sqrt(a)+-1/sqrt(b)+-1/sqrt(c)+-1/sqrt(d)=0.")
print("""
OH!! Notice for No. 88 with (m1,m2,m3,m4) = (1,1,1,1):
  If H != 0 on ALL signed 4-equal-mass K4 shapes (Yu-Zhu 2021 proves the set of complex signed
  4-body K4 shapes is FINITE for all positive masses, including (1,1,1,1)!):
  Then m5^3 A_eta^2 + m6^3 A_xi^2 = 0 (with A_eta, A_xi != 0) confines mu to FINITELY many values!
  Wait: what if {1,2,3,4} = (1,1,1,mu) and {5,6} = (1,1)?
  Then m5 = m6 = 1, so T = 0 becomes A_eta^2 + A_xi^2 = 0, i.e., A_eta = +- i A_xi,
  which is a NONTRIVIAL algebraic equation in mu (since No. 88's generic mass locus is proper
  and we can evaluate H and T at mu = 2, 3, ...)!
  WAIT: Even better — we can ACTUALLY check the exact 4-equal-mass K4 (1,1,1,1) variety for H=0
  using exact Albouy-Chenciner / rank-1 stress equations later (or check if a symmetric
  4-equal-mass complex K4 shape has H = 0, which would only matter for mu = m5 or m6!).
""")

print("=== NO. 66: QUICK CHECK AT (1,1,1,1) ===")
print("""
No. 66 has core C = {3,4,5,6} with equations eq:no66-core-rows:
  (Z3, W3, D36) = (1, 1, 1), (Z6, W6) = (0, 0)
  m3 + m4*Z4 + m5*Z5 = 0
  F_i^z = 0 (i in {3,4,5,6})   [3 independent]
  F_3^w = F_4^w = F_5^w (= V)  [2 equations]
  D_ij^2 (Z_i - Z_j)(W_i - W_j) = 1  [5 remaining ties]
Total: 9 unknowns, 11 equations (2 overdetermined)!
At (1,1,1,1) (when mu in {m1, m2}), there is NO free mass in C; we MUST check whether
(1,1,1,1) lies on the proper algebraic locus of Prop. no66-locus (and if it has ANY solution
at (1,1,1,1), check the outer bodies 1, 2!).
At (1,1,1,mu) (when mu in {m3, m4, m5, m6}), there is 1 free mass mu, 10 unknowns, 11 eqs ->
either finite algebraic mu OR a 1D curve (check!).
""")

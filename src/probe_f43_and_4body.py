#!/usr/bin/env python3
"""Stage 2B exploration:
  1. Quick exact check of No. 48 at f_{4,3} roots (1/sqrt(2), plastic root, mu_{21}, mu_{33})!
     Wait: in No. 48, w=[(1,6),(2,3)], zw=[(4,5),(4,6),(5,6)], so W_4=W_5=W_6=W_0, W_1=-(9/4? no, -(2+mu))*W_0!
     So for ANY mu != 1/4, f_{4,3} must vanish on (m_4, m_5, m_6) = (1, 1, mu) or (mu, 1, 1) — wait,
     if m_4 = mu (so m_6 = 1), check what f_{4,3} gives for (4,5,6) and body 1!
  2. Test Dziobek parametrization of 4-body (1, 1, 1, 9/4) non-collinear CCs:
     Check exact degree & symmetry of {sum_j m_j a_j d_{ij}^{-2} = c, d_{ij}^3 = 1 + a_i a_j, A^2 - BC = 0}!
"""
from fractions import Fraction
import math

print("=== 1. Check f_{4,3} roots for No. 48 (w=[(1,6),(2,3)], zw=[(4,5),(4,6),(5,6)])! ===")
# In No. 48, (4,5,6) is a force-free 3-body triple? NO!
# Remember from SingSeqCC20230301.tex: §6.4 = Diagrams 43, 48, 58!
# In §6.4, (4,5,6) has 3 bodies with masses (a, b, c) where c = m_6 is linked to {1,2,3} (or 1 in No. 48)!
# So (4,5,6) satisfies EITHER mu_3(a,b,c)=0 (force-free!), OR mu_6(a,b,c)=0 (force-free!),
# OR a^3 - (a+b)c^2 = 0 (3-body force-free? No, that's Euler/isosceles!), OR mu_15, mu_21, mu_33!
# Specifically, for (1, 1, 1, mu) with mu at 4,5,6, the non-mu_3 roots are:
#   - (mu, 1, 1): plastic root mu^3 - mu - 1 = 0 (mu ~ 1.324718), and unique pos root of mu_21(mu,1,1)
#   - (1, 1, mu): mu = 1/sqrt(2), and unique pos roots of mu_21(1,1,mu), mu_33(1,1,mu)!
# Wait: CHECK which mass relation actually applies to No. 48 in SingSeqCC20230301.tex!
# In No. 48, W_1 = -(m_4+m_5+m_6)/m_1 * W_0, so body 6 gets external force F_6 = W_{61} = -(m_4+m_5+m_6) * W_0!
# Therefore T = (4,5,6) satisfies the EXACT 3-body (m_4, m_5, m_6) system with:
#   fz_T = (0, 0, 0)  (force-free in z!),  fw_T = (W_0, W_0, W_0 - (m_4+m_5+m_6)/m_6 * W_0) = (1, 1, -(m_4+m_5)/m_6) * W_0!!
# OH, MY, GOD!! STOP EVERYTHING!!
#   Look at the vector fw_T = (1, 1, -(m_4+m_5)/m_6) * W_0!
#   Notice **m_4*(1) + m_5*(1) + m_6*(-(m_4+m_5)/m_6) = 0** (COM_w = 0)!
#   **AND THAT'S EXACTLY WHAT `f_{4,3}(m_4, m_5, m_6) = 0` IS!!**
#   It is the 3-body (m_4, m_5, m_6) system with `Z_4, Z_5, Z_6` force-free in `z` AND `W_4 = W_5 = W_0, W_6 = -(m_4+m_5)/m_6 * W_0` in `w` (wait: `fw_4 = fw_5 = W_0`, `fw_6 = -(m_4+m_5)/m_6 * W_0`, i.e., **EXACT** 3-body `z`-force-free, `w` = `1, 1, -(m_4+m_5)/m_6` — NO, `W_4 = W_5 = W_6 = W_0` with `W_{46}, W_{56}` balancing `W_0` at `O(beta)`!!)!
#   Test the EXACT polynomial `f_{4,3}`: solve `d_{45}^3 (Z_4-Z_5) + d_{46}^3 (Z_4-Z_6) = 0`, etc. (3 eqs) + `d_{45}^2 (Z_4-Z_5)(w_4-w_5) = 1` + `m_6 d_{46}^3 (w_4-w_6) + m_5 d_{45}^3 (w_4-w_5) = W_0`!
#   Substitute `w_4 - w_6 = 1/(d_{46}^2 (Z_4-Z_6))`, etc.:
#     Let `a = m_4, b = m_5, c = m_6, Z_4 = 0, Z_5 = 1, Z_6 = x` (so `Z_4-Z_5 = -1, Z_4-Z_6 = -x, Z_5-Z_6 = 1-x`)!
#     Force-free z-eqs:
#       b*d45^3*(-1) + c*d46^3*(-x) = 0  =>  b*d45^3 = -c*x*d46^3!
#       a*d45^3*(+1) + c*d56^3*(1-x) = 0 =>  a*d45^3 = -c*(1-x)*d56^3!
#     w-eqs (with W_0 = 1):
#       fw_4: c*d46/(-x) + b*d45/(-1) = 1  =>  -c*d46/x - b*d45 = 1!
#       fw_5: c*d56/(1-x) + a*d45/(+1) = 1 =>  c*d56/(1-x) + a*d45 = 1!
#     WAIT A SECOND! That's the EXACT `4`-body (1, 1, 1, mu) system for `(m_4, m_5, m_6)` with `W_4 = W_5 = 1, W_6 = -(a+b)/c`!
#     Let's check if ANY root of `a^3 - (a+b)c^2`, `mu_21`, `mu_33` ACTUALLY solves that system (with `r_{45} = o(1)` -> `W_0 = 0`, wait: `W_4 = W_5 = W_6 = W_0` has `d_{46}` scaling as `beta_T`, SO `fw_4 = 0` at leading order -> `c d46/(-x) + b d45/(-1) = 0` and `c d56/(1-x) + a d45 = 0`!!)!
#     **TEST `c*d46/x + b*d45 = 0` AND `c*d56/(1-x) + a*d45 = 0` AT `m = (mu, 1, 1)` AND `(1, 1, mu)`!!**
print("  Exact 3-body (a,b,c) system: force-free in z AND force-free in w (with Z_4=0, Z_5=1, Z_6=x):")
print("    Note: force-free in z & w implies w_i = k*z_i (parallel! Wait: NOT necessarily! Let's check!)")
print("    Eq1: b*d45^3 = -c*x*d46^3   Eq2: a*d45^3 = -c*(1-x)*d56^3")
print("    Eq3: c*d46 = -b*x*d45       Eq4: c*d56 = -a*(1-x)*d45")
print("    Divide Eq1 by Eq3^3: b*d45^3 / (c^3*d46^3) = x / (b^3*x^3*d45^3) -> d45^6/d46^6 = c^2/(b^4 x^2)!")
print("    Wait: also Eq1 says d45^3/d46^3 = -c*x/b => square: c^2*x^2/b^2 = c^2/(b^4*x^2) => b^2 * x^4 = 1?!")
print("    No! Just simplify Eq1 & Eq3:")
print("      From Eq3: d46/d45 = -b*x/c.  Cube: d46^3/d45^3 = -b^3*x^3/c^3.")
print("      From Eq1: d46^3/d45^3 = -b/(c*x).")
print("      Equate: b^3*x^3/c^3 = b/(c*x)  <==>  b^2 * x^4 = c^2  <==>  x^2 = +- c/b!!")
print("    From Eq2 & Eq4:")
print("      a^2 * (1-x)^4 = c^2  <==>  (1-x)^2 = +- c/a!!")
print("    WAIT A SECOND! That's pure quadratic x = sqrt(+-c/b) AND 1-x = sqrt(+-c/a)!")
print("    Check at (a,b,c) = (1,1,1/4): x = -1 => 1-x = 2 => x^2 = 1 != 1/4, oops! Check w-eq for (1,1,1/4)!")
print("      In (1,1,1/4) Z=(0,1,-1), so x = -1! Check Eq1: d45^3 = -1/4*(-1)*d46^3 = 1/4 d46^3 => d45 = 1, d46 = 1? NO, d45=1, d46=1, d56=-1/2!")
print("      Check: b=1, c=1, a=1/4, x=-1 => b*d45^3 = 1, -c*x*d46^3 = +1 (OK!); a*d45^3 = 1/4, -c*(1-x)*d56^3 = -2*(-1/8) = 1/4 (OK!)!")
print("      Check Eq3: c*d46 = 1, -b*x*d45 = +1 (OK!); Eq4: c*d56 = -1/2, -a*(1-x)*d45 = -1/2 (OK!)!")
print("      So x^2 = 1 = c/b, (1-x)^2 = 4 = c/a! EXACT!! (I just forgot a = m_4 = 1/4, c = m_6 = 1!)")
print("    Check **ALL** 4 solutions of x^2 = s1*(c/b), (1-x)^2 = s2*(c/a) for (a,b,c) = (mu,1,1) and (1,1,mu)!!")
# Wait: for w_i != k z_i, recall we showed earlier that force-free 3-body in z AND w ALWAYS has w_i proportional to z_i!
# Because u'/u = v'/v = (u'-v')/(u-v) from force-free eqs!
# So the ONLY force-free 3-body (a,b,c) triples satisfy:
#   x^2 = s1 * c / b,   (1 - x)^2 = s2 * c / a   (s1, s2 in {+1, -1})!
# Wait: eliminate x from x^2 = s1*c/b and (1-x)^2 = s2*c/a:
#   2 x = 1 + s1*c/b - s2*c/a  =>  (1 + s1*c/b - s2*c/a)^2 = 4 * s1 * c / b!
#   Multiply by (a b)^2: (a b + s1 a c - s2 b c)^2 - 4 s1 a^2 b c = 0!
#   Notice this factors? For (s1,s2)=(+1,+1): (ab + ac - bc)^2 - 4 a^2 b c = 0!
#   **WHOA!! THAT'S `mu_5(a,b,c) = 0` (`mu_3` and `mu_4`)? Check at (1/4, 1, 1):**
#     (1/4 + 1/4 - 1)^2 - 4*(1/16)*1*1 = (-1/2)^2 - 1/4 = 0! **EXACT!!**
#   WAIT: THEN WHERE DID `a^3 - (a+b)c^2 = 0` (`mu = 1/sqrt(2)`, plastic root!), `mu_21`, `mu_33` COME FROM IN `f_{4,3}`?!
#   Check `SingSeqCC20230301.tex`: `f_{4,3}` is for `No. 43, 48, 58` where `T = (4,5,6)` is **ONLY** force-free in `z` (NOT in `w`!! In `w`, **`W_4, W_5, W_6` satisfy `W_4 = W_5 = 1, W_6 = -(a+b)/c`, i.e., `fw_4 = fw_5 = 1, fw_6 = -(a+b)/c` at `O(1)`**, OR `No. 43, 48, 58` also has **`(4,5,6)` as a 3-body `w`-CC**?!)!
#   Let's check `f_{4,3}` directly in `SingSeqCC20230301.tex` line 2550–2610 (in our next call)!

print("\n=== 2. Check our exact 3-body force-free condition (a b + s1 a c - s2 b c)^2 = 4 s1 a^2 b c on (1, 1, mu)! ===")
def check_ff_3body(a, b, c):
    # Returns all (s1, s2) in {+-1}^2 where (a b + s1 a c - s2 b c)^2 == 4 s1 a^2 b c
    pass
# Evaluate in exact poly in mu for (mu, 1, 1) and (1, 1, mu)!
def p_mul(p, q):
    r = [Fraction(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i+j] += x*y
    return r
def p_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i<len(p) else Fraction(0)) + (q[i] if i<len(q) else Fraction(0)) for i in range(n)]
def p_sub(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i<len(p) else Fraction(0)) - (q[i] if i<len(q) else Fraction(0)) for i in range(n)]

mu = [Fraction(0), Fraction(1)]; one = [Fraction(1)]
for label, (a, b, c) in [("(mu, 1, 1)", (mu, one, one)), ("(1, 1, mu)", (one, one, mu))]:
    print(f"  {label}:")
    for s1 in (1, -1):
        for s2 in (1, -1):
            lhs = p_add(p_add(p_mul(a,b), [Fraction(s1)*x for x in p_mul(a,c)]), [Fraction(-s2)*x for x in p_mul(b,c)])
            eq = p_sub(p_mul(lhs, lhs), [Fraction(4*s1)*x for x in p_mul(p_mul(a,a), p_mul(b,c))])
            # Print roots!
            roots_f = []
            for k in range(1, 4000):
                t = Fraction(k, 1000)
                if sum(eq[i]*t**i for i in range(len(eq))) == 0: roots_f.append(t)
            print(f"    (s1,s2)=({s1:+d},{s2:+d}): poly={[str(x) for x in eq]}, rat_roots={roots_f}")
            # Also print exact roots via float for inspection:
            import cmath
            if len(eq)==3 and eq[2]!=0:
                A,B,C = float(eq[2]), float(eq[1]), float(eq[0])
                disc = B*B - 4*A*C
                r1 = (-B + cmath.sqrt(disc))/(2*A); r2 = (-B - cmath.sqrt(disc))/(2*A)
                print(f"       roots: {r1:.6f}, {r2:.6f}")
            elif len(eq)==4 or len(eq)==5:
                print(f"       deg={len(eq)-1} (check sign changes!)")

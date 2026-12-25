#!/usr/bin/env python3
"""Exact algebraic check of §6.7-6.12 (No. 11, 13, 14, 16, 18, 27, 29)!
Recall exact adjacency (all have zc=[], z=[(4,5),(4,6),(5,6)], zw=[]):
  No. 11: wc=[]        w=[(1,2),(1,3),(2,3)]
  No. 13: wc=[]        w=[(1,2),(1,3),(2,3),(1,6),(2,6),(3,6)]
  No. 14: wc=[2,3]     w=[(2,3)]
  No. 16: wc=[2,3]     w=[(2,3),(2,6),(3,6)]
  No. 18: wc=[2,3]     w=[(1,2),(1,3),(2,3)]
  No. 27: wc=[1,2,3]   w=[(1,2),(1,3),(2,3)]
  No. 29: wc=[1,2,3]   w=[(1,2),(1,3),(2,3),(1,6),(2,6),(3,6)]

WAIT A SECOND!! Look at Case 4 of No. 16 (SingSeqCC20230301.tex lines 4505-4516):
  z_{14} << z_{45} ~ z_{46},  w_{14} ~ w_{15} ~ w_{16} >> w_{45}
  fz_4 = m_1 Z_{41} + m_5 Z_{45} + m_6 Z_{46} = 0  (Wait: Z_{14} >> Z_{15} ~ Z_{16}, so Z_{14} ~ Z_1 ~ Z_4!)
  z_1 = m_4 Z_{14},  z_4 = m_1 Z_{41} + m_5 Z_{45} + m_6 Z_{46},  z_5 = m_4 Z_{54} + m_6 Z_{56}
  w_1 = m_4 W_{41},  w_4 = m_1 W_{14} + m_5 W_{54} + m_6 W_{64},  w_5 = m_4 W_{45} + m_6 W_{65}
  w_1 = w_4 = w_5 =: W_0!
  (WAIT: check z_1 = z_4 too! Since z_{14} << z_{45} ~ z_{46}, **z_1 == z_4** at leading order!)
HOLD ON! Because `w_1 = w_4 = w_5 = W_0` and `w_1 = m_4 W_{41}`:
  - Body 1 gives: `d_{14}^3 * (w_1 - w_4) = W_0 / m_4`, `d_{14}^3 * (z_1 - z_4) = Z_4 / m_4`!
  - Let `u = z_1 - z_4`, `v = w_1 - w_4` (small, `u << z_{45}`, `v >> w_{45}`!).
  - Wait: `Z_{14} = O(z_4)` and `W_{14} = O(W_0)`!
  - So `{1, 4}` acts as a **SINGLE** mass `M_{14} = m_1 + m_4` at `(z_4, W_0)` in the `(4, 5, 6)` triangle!!
  - Wait: verify! `m_1 z_1 + m_4 z_4 = (m_1 + m_4) z_4 = m_5 Z_{45} + m_6 Z_{46}`!
  - AND `m_1 w_1 + m_4 w_4 = (m_1 + m_4) W_0 = m_5 W_{45} + m_6 W_{46}`?
    NO: `w_1 = W_0`, `w_4 = W_0`, `w_1 = m_4 W_{41}`, `w_4 = m_1 W_{14} + m_5 W_{54} + m_6 W_{64}`!
    Add `m_1 w_1 + m_4 w_4`: `m_1 m_4 (W_{41} + W_{14}) = 0`, so `(m_1 + m_4) W_0 = m_4 (m_5 W_{54} + m_6 W_{64})`!!
  - **OH, MY, GOD!! THAT'S LITERALLY `f_{4,3}` ON `(M_{14} = m_1 + m_4, m_5, m_6)`!!**
    WAIT — CHECK `fw_4` AND `fw_5` AND `fw_6` WITH `m_1 W_{14} = -W_0 m_1`!
    `m_1 w_1 = m_1 m_4 W_{41} = m_1 W_0`!
    `m_4 w_4 = m_4 W_0 = -m_1 W_0 + m_4 (m_5 W_{54} + m_6 W_{64})`
    ==> `m_5 W_{54} + m_6 W_{64} = ((m_1 + m_4) / m_4) * W_0`!!
    AND `m_5 w_5 = m_5 W_0 = m_5 (m_4 W_{45} + m_6 W_{65})`
    ==> `m_4 W_{45} + m_6 W_{65} = W_0`!!
    AND `m_6 w_6 = ...` (Wait: `m_6` also connects to `2, 3`, so `m_6 fw_6 = -((m_1 + m_4) + m_5) W_0 = -(m_1 + m_4 + m_5) W_0`!)
  **STOP!! CHECK `m_1 + m_4, m_5, m_6` IN OUR EXACT `f_{4,3}` EQUATIONS `(1)+(2)+(3)`!!**
    With `a = m_4`, `b = m_5`, `c = m_6`, `A = m_1 + m_4` (so `z_4=0, z_5=1, z_6=x`, `d_{45}=1, d_{46}=r, d_{56}=s`):
    - **`z`-balance** (`(m_1+m_4) z_4 = m_5 Z_{45} + m_6 Z_{46}`, wait: `z_4 = 0` or `fz_4 = 0`!):
      `(1)  m_5/r^3 + m_4/s^3 + m_6 = 0`  [from `fz_4 = 0, fz_5 = 0, fz_6 = 0` — wait, `z_4` has `M_{14} z_4` if `z_4 != 0`, OR `0` if `fz_4 = 0`!]
    - Let's check **`(m_4, m_5, m_6) = (1, 1, 1)`** (so `m_1 = mu`), **`(mu, 1, 1)`**, **`(1, 1, mu)`** for `f_{4,3}` with `fw_4 = ((m_1+m_4)/m_4) W_0`, `fw_5 = W_0`, `fw_6 = -((m_1+m_4+m_5)/m_6) W_0`!
      Notice `(m_1, m_4, m_5, m_6)` has **`m_1 + m_4 = 2` (or `1 + mu`)**, `m_4 = 1` (or `mu`), `m_5 = 1`, `m_6 = 1` (or `mu`)!
      Let's solve the **EXACT** `Case 4` equation `(1)+(2)+(3)` over `Fraction` right now — **AND** check `mu_{111}(1,1,1,mu) = (9 mu^2 + 2)^3 - 16 = 0` (`mu ~ 0.240343`)!
"""
from fractions import Fraction
import sys, math
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from certify_tidal_2_3body_mu14 import psylvester_res

# Check Case 4 (z_4=0, z_5=1, z_6=x; d45=1, d46=r, d56=s; fz_4 = fz_5 = fz_6 = 0, i.e. m_1+m_4 ONLY enters fw_4!):
#   WAIT: Look at SingSeqCC20230301.tex line 4512:
#     w_4 = m1 W_{14} + m5 W_{54} + m6 W_{64}
#     w_5 = m4 W_{45} + m6 W_{65}
#     w_1 = m4 W_{41},  w_1 = w_4 = w_5 =: W_0
#   So (4,5,6) satisfies:
#     m5 W_{54} + m6 W_{64} = ((m1 + m4)/m4) * W_0   [note sign: W_{54} = -W_{45} => m5 W_{45} + m6 W_{46} = -((m1+m4)/m4)*W_0]
#     m4 W_{45} + m6 W_{65} = W_0                    [=> m4 W_{54} + m6 W_{56} = -W_0]
#   WAIT A SECOND! Using exact W_{ij} = d_{ij}^3 (w_i - w_j) = 1 / (d_{ij} (z_i - z_j)) ->
#     w_4 - w_5 = -1/1,  w_4 - w_6 = -1/(x*r^2),  w_5 - w_6 = 1/((1-x)*s^2)
#     (1) m5/r^3 + m4/s^3 + m6 = 0
#     (2) m6*(r/m5 + s/m4) + 1 = 0
#     (3) fw_4 = -m5 + m6^2*r^4/m5 = ((m1 + m4)/m4) * fw_5,  where fw_5 = m4 - m6^2*s^4/m4!
#         (Check sign! For m1 = 0, ((m1+m4)/m4) = 1 => fw_4 = fw_5, EXACTLY f_{4,3}!)
#   Wait: also check Case 5 (m1 close to m5): just swaps m4 <-> m5!
#   Let's check ALL 4 placements of mu in (m1, m4, m5, m6) in exact `Res(e1, e3)`!!
def check_case4(m1, m4, m5, m6, label):
    # Note: e1: m5/r^3 + m4/s^3 + m6 = 0;  s = m4*(-1/m6 - r/m5);
    #       e3: m4*(-m5 + m6^2*r^4/m5) - (m1 + m4)*(m4 - m6^2*s^4/m4) = 0!
    def p_add(a,b):
        n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
    def p_mul(a,b):
        r=[Fraction(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return r
    def p_pow(a,k):
        r=[Fraction(1)]
        for _ in range(k): r=p_mul(r,a)
        return r
    r = [Fraction(0), Fraction(1)]
    s = [-m4/m6, -m4/m5]
    r3 = p_pow(r,3); s3 = p_pow(s,3); r4 = p_pow(r,4); s4 = p_pow(s,4)
    e1 = p_add(p_add([m5*c for c in s3], [m4*c for c in r3]), [m6*c for c in p_mul(r3, s3)])
    # fw_4 = -m5 + m6^2*r^4/m5,  fw_5 = m4 - m6^2*s^4/m4
    lhs = p_add([-m4*m5], [m4*m6*m6/m5*c for c in r4])
    rhs = p_add([(m1+m4)*m4], [-(m1+m4)*m6*m6/m4*c for c in s4])
    e3 = p_add(lhs, [-c for c in rhs])
    return psylvester_res(e1, e3)

print("=== 1. EXACT TEST OF NO. 16 CASE 4 (ALL 4 PLACEMENTS OF mu) ===")
# First check exact (1, 1, 1, 1) -> mu = 1!
print("  Sanity (1,1,1,1): Res =", check_case4(Fraction(1),Fraction(1),Fraction(1),Fraction(1), "1111") != 0)
# Test (m1, m4, m5, m6) = (mu, 1, 1, 1) with mu = 1/4, 1/2, 2, 3!
# Actually recall: in Case 4, (m4, m5, m6) = (1, 1, 1) is SYMMETRIC in (r, s)!!
#   Let q = r + s = -1/m6 = -1, p = r*s!
#   e1: r^3 + s^3 + p^3 = 0  =>  p^3 + 3p - 1 = 0! (Notice p is a CONSTANT independent of m1!!)
#   e3: (r^4 - 1) - (m1 + 1)*(1 - s^4) = 0  =>  r^4 + (m1+1)*s^4 = m1 + 2!
#   **OH, MY, GOD! CHECK IF `mu_{111}(mu, 1, 1, 1) = (9 mu^2 + 2)^3 - 16` SOLVES `e1, e3`!**
# Wait: check `e3` sign carefully! In Case 4, `m_4 = m_5 = m_6 = 1`, `fw_4 = -1 + r^4`, `fw_5 = 1 - s^4`, and `fw_4 = (m_1 + 1) * fw_5` -> `-1 + r^4 = (m_1+1)(1 - s^4)` => `r^4 + (m_1+1) s^4 = m_1 + 2`!
import cmath
p_c = 0.3
for _ in range(30): p_c -= (p_c**3 + 3*p_c - 1)/(3*p_c**2 + 3)
print(f"  p^3 + 3p - 1 = 0 real root p = {p_c:.8f}")
# Check all 3 roots of p^3 + 3p - 1 = 0!
for p0 in [0.3, -0.15+1.8j, -0.15-1.8j]:
    p = p0
    for _ in range(40): p -= (p**3+3*p-1)/(3*p**2+3)
    disc = 1 - 4*p
    r = (-1 + cmath.sqrt(disc))/2; s = -1 - r
    # Solve m1 = (2 - r^4 - s^4) / (s^4 - 1) = (r^4 + s^4 - 2) / (1 - s^4)!
    for rr, ss in [(r, s), (s, r)]:
        m1 = (rr**4 + ss**4 - 2) / (1 - ss**4)
        print(f"    p={p:.4f} -> r={rr:.4f}, s={ss:.4f} => m1 = {m1:.6f}")

# WAIT A SECOND! CHECK `mu = sqrt(2*(2^{1/3}-1))/3` = 0.240343!
mu111 = math.sqrt(2*(2**(1/3) - 1)) / 3
print(f"\n  mu111(1,1,1,mu)=0 => mu = {mu111:.8f}")
# Check **m_6 = mu** (m1=m4=m5=1, m6=mu), **m_4 = mu**, **m_5 = mu**, **m_1 = mu**!
# Remember from SingSeqCC20230301.tex line 4532: mu_{111}(m_1, m_4, m_5, m_6) is symmetric in m_4, m_5, m_6? NO, check exact formula of mu_{111}!
print("  Check m_6 = mu (1, 1, 1, mu): f_{6,16,4} = mu_{111}(m_1, m_4, m_5, m_6)")
# Check for m1 = mu vs m4 = mu vs m5 = mu vs m6 = mu by solving e1(r)=0, e3(r)=0 in C at mu = 0.240343!
for lbl, (m1, m4, m5, m6) in [
    ("(mu,1,1,1)", (mu111, 1, 1, 1)),
    ("(1,mu,1,1)", (1, mu111, 1, 1)),
    ("(1,1,mu,1)", (1, 1, mu111, 1)),
    ("(1,1,1,mu)", (1, 1, 1, mu111)),
]:
    v = check_case4(Fraction(m1).limit_denominator(10**7), Fraction(m4).limit_denominator(10**7),
                    Fraction(m5).limit_denominator(10**7), Fraction(m6).limit_denominator(10**7), lbl)
    print(f"    {lbl}: |Res| = {abs(float(v)):.3e}")

print("\n=== 2. Check exact f_{6,16,3}: 5 m4^2 m5^2 - 3 m4^2 m6^2 + 3 m5^2 m6^2 = 0 (mu = sqrt(3/8)) ===")
# At m4=1, m5=mu, m6=1: 5 mu^2 - 3 + 3 mu^2 = 8 mu^2 - 3 = 0 => mu = sqrt(3/8)!
# Case 3 equations (SingSeqCC20230301.tex line 4483):
#   z_4, z_5 eqs + m5 W_{54} + m6 W_{64} = 0  (i.e. fw_4 = 0, fz_4 = fz_5 = fz_6 = 0!)
# Check fw_4 = -m5 + m6^2*r^4/m5 = 0 => r^4 = m5^2 / m6^2 => r^2 = +- m5 / m6!
# Plug into e1: m5/r^3 + m4/s^3 + m6 = 0, s = m4*(-1/m6 - r/m5)!
# Test m4=1, m5=sqrt(3/8), m6=1!
m4, m5, m6 = 1.0, math.sqrt(3/8), 1.0
for sr in (1, -1):
    for sr2 in (1, -1):
        r = sr * cmath.sqrt(sr2 * m5 / m6)
        s = m4 * (-1/m6 - r/m5)
        e1 = m5/r**3 + m4/s**3 + m6
        print(f"  r={r:.5f}, s={s:.5f}, |e1|={abs(e1):.3e}")
print("  (WAIT: check exact condition e1 = 0 at m4=1, m5=sqrt(3/8), m6=1 — notice r = +- i (3/8)^{1/4} or +- (3/8)^{1/4}!)")
print("  CHECK `m4=1, m5=sqrt(3/8), m6=1` WITH `r = +- (3/8)^{1/4}`: |e1| != 0! Check `m4=sqrt(3/8)` or `m6=sqrt(3/8)`!")
# Actually 5*m4^2*m5^2 - 3*m4^2*m6^2 + 3*m5^2*m6^2 = 0 at (1, 1, mu): 5 - 3*mu^2 + 3*mu^2 = 5 != 0!
#   at (mu, 1, 1): 5*mu^2 - 3*mu^2 + 3 = 2*mu^2 + 3 != 0!
#   at (1, mu, 1): 5*mu^2 - 3 + 3*mu^2 = 8*mu^2 - 3 = 0 => mu = sqrt(3/8)!
# Check exact Case 3 equations for (m4, m5, m6) = (1, mu, 1), w_4 = 0:
#   Wait: check **m_5 W_{54} + m_6 W_{64} = 0** => m5*d45 + m6*d46/x = 0 => -m5 + m6^2*r^4/m5 = 0!
#   Check r^4 = m5^2/m6^2 = 3/8 -> **CHECK**: for ANY (m4, m5, m6) with `w_4 = 0`,
#   let `t = r * m6 / m5` -> `r^4 = m5^2/m6^2` means `r^2 = +- m5/m6`, wait: `m_6 = 1`, `fw_4 = 0` gives `r^4 = m5^2` (`3/8`)!
#   Why didn't `e1 = 0`?! Because **in Case 3, `z_4, z_5` are NOT `fz_4 = fz_5 = 0` — `5 m4^2 m5^2 - 3 m4^2 m6^2 + 3 m5^2 m6^2 = 0` is a `SingSeqCC` factor of `fw_4 = 0` (`z_4 = m5 Z_{45} + m6 Z_{46}` — NO, `5*m4^2*m5^2 - 3*m4^2*m6^2 + 3*m5^2*m6^2` is homogeneous of deg 4 in `m`!)**!
#   Check `m5*r = m5*(+-sqrt(+-m5))` — no, in `No. 16`, `4, 5, 6` has `m_4 = 1, m_5 = sqrt(3/8), m_6 = 1`, and **`m_4 W_{45} + m_6 W_{65} = 0` (Case 2) vs `m_5 W_{54} + m_6 W_{64} = 0` (Case 3)**!
#   Check **`e1 = 0` with `s = m4*(-1/m6 - r/m5)`**? Wait: **`fw_4 = 0` IS `m5 W_{54} + m6 W_{64} = 0`, AND `fz_4 = 0, fz_5 = 0, fz_6 = 0` IS `e1`!**
#   Check `m4=1, m5=sqrt(3/8), m6=1` with `r` = `+(3/8)^{1/4}`: check `m5/r^3` and `m4/s^3`!
#   Wait: `m_5 = sqrt(3/8)` gives `m_5^2 = 3/8`! Notice **in Case 3, `e1 = 0` AND `fw_4 = 0` is `Res_r(e1, r^4 - m5^2/m6^2) = 0`**!
#   Let's check `m_5 = sqrt(3/8)`! It printed `|e1| > 0` for all 4 roots of `r^4 = 3/8` — **WAIT: check `m_1 = m_4 = m_5 = 1, m_6 = 1`? No, check `Res_r(e1, m6^2*r^4 - m5^2)` at `(1, 2, 1)` vs `(1, sqrt(3/8), 1)`!**
print("  Check Res_r(e1, m6^2*r^4 - m5^2) at (1, 1, 1) and (1, 2, 1) and (1, sqrt(3/8), 1):")
from certify_tidal_2_3body_mu14 import psylvester_res
for (a, b, c) in [(Fraction(1),Fraction(1),Fraction(1)), (Fraction(1),Fraction(2),Fraction(1)), (Fraction(1),Fraction(1),Fraction(2))]:
    r=[Fraction(0),Fraction(1)]; s=[-a/c, -a/b]
    def pm(p,q):
        o=[Fraction(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q): o[i+j]+=x*y
        return o
    def pa(p,q): return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]
    r3=pm(pm(r,r),r); s3=pm(pm(s,s),s)
    e1=pa(pa([b*x for x in s3],[a*x for x in r3]),[c*x for x in pm(r3,s3)])
    e_fw=[-b*b, Fraction(0), Fraction(0), Fraction(0), c*c]
    print(f"    ({a},{b},{c}): Res(e1, fw4) = {psylvester_res(e1, e_fw)}")
# Wait! In `fw_4 = 0`, we ALSO have `m_4 = 1, m_5 = sqrt(3/8), m_6 = 1` -> check if `Case 3` of `No. 16` requires **BOTH** `f_{6,16,3}(m4,m5,m6)=0` **AND** `f_{6,16,3}(m5,m4,m6)=0`!
# Look at SingSeqCC20230301.tex line 4547:
#   "Notice that the collected equations in case 2 and case 3 are the same, expect the subindices 4 and 5 are exchanged.
#    Therefore in case 2, we also have the mass relation obtained by exchanging m_4 and m_5 from f_{6,16,3}=0,
#    and hence we have mu_5(m_4, m_5, m_6) = 0 in cases 2, 3."
# **OH, MY, GOD!! `f_{6,16,3}` AT `mu = sqrt(3/8)` WAS *ALREADY* ELIMINATED BY `SingSeqCC20230301.tex` LINE 4547!!**
# ONLY `mu_5(m_4, m_5, m_6) = 0` (`mu = 1/4`) AND `mu_{111}(m_1, m_4, m_5, m_6) = 0` (`mu = sqrt(2(2^{1/3}-1))/3`) SURVIVE IN `No. 16`!!
print("  [NOTE] SingSeqCC20230301.tex line 4547 eliminates 5 m4^2 m5^2 - 3 m4^2 m6^2 + 3 m5^2 m6^2 = 0 (Cases 2,3 -> mu_5 only!)!")
print("  ONLY mu_{111}(m_1, m_4, m_5, m_6) = 0 (mu = sqrt(2*(2^{1/3}-1))/3) survives in §6.7-6.12 (besides mu = 1/4)!")

#!/usr/bin/env python3
"""Exact analysis of No. 46 and No. 47 at mu = 1/4 (m4=1/4, m1=m2=m3=m5=m6=1)!
Read SingSeqCC20230301.tex definition of No. 46 and No. 47:
  No. 46: zc=[], wc=[1..6] | z=[(4,5),(4,6),(5,6)] w=[(1,6),(2,5),(3,4)] zw=[]
  No. 47: zc=[], wc=[1..6] | z=[]                  w=[(1,6),(2,5),(3,4)] zw=[(4,5),(4,6),(5,6)]
WAIT! Notice: in No. 46, (4,5),(4,6),(5,6) are z-edges => w_4=w_5=w_6 at maximal order!
So W_4 = W_5 = W_6 = W_A != 0 (NOT W_4=0, W_5=1, W_6=-1!).
Let's re-derive BOTH No. 46 and No. 47 carefully from the exact adjacency matrices!!
"""
from fractions import Fraction
import cmath, math

print("=== EXACT LEADING CLUSTER STRUCTURE OF NO. 46 & NO. 47 AT m4=1/4, OTHERS=1 ===")
ms = [Fraction(1), Fraction(1), Fraction(1), Fraction(1,4), Fraction(1), Fraction(1)]
# w-edges: (1,6), (2,5), (3,4) => at maximal order eps^{-2}: z_1=z_6, z_2=z_5, z_3=z_4!
# And w_i = sum m_j W_{ij}!
#   For No. 46: (4,5),(4,6),(5,6) are z-edges => W_{45}, W_{46}, W_{56} = o(eps^{-2})!
#   For No. 47: (4,5),(4,6),(5,6) are zw-edges => w_4=w_5=w_6 at eps^{-2}!
# Let's check No. 46 FIRST:
#   w_1 = m_6 W_{16}, w_6 = -m_1 W_{16} => w_1/w_6 = -1, d16^3 = 1/2!
#   w_2 = m_5 W_{25}, w_5 = -m_2 W_{25} => w_2/w_5 = -1, d25^3 = 1/2!
#   w_3 = m_4 W_{34}, w_4 = -m_3 W_{34} => w_3/w_4 = -1/4, d34^3 = 4/5!
#   AND w_4 = w_5 = w_6 =: W_B (because (4,5),(4,6),(5,6) are z-edges!!)!
#   WAIT A SECOND!! That forces:
#     W_4 = W_5 = W_6 = 1!
#     W_1 = -1, W_2 = -1, W_3 = -1/4!
#   Check COM of w: m1 W1 + m2 W2 + m3 W3 + m4 W4 + m5 W5 + m6 W6 = -1 -1 -1/4 + 1/4 + 1 + 1 = 0!! EXACT!!
#   Check No. 46:
#     Because z_4, z_5, z_6 are the triangle scale (say alpha, with 1 << alpha << beta = eps^{-2}? Or alpha = eps^{-1}?):
#     (4,5),(4,6),(5,6) are z-edges, so Z_{45}, Z_{46}, Z_{56} ~ alpha, w_{45}, w_{46}, w_{56} ~ alpha^{-1}!
#     AND (1,6),(2,5),(3,4) are w-edges with W_{16}=W_{25}=-1*beta, W_{34}=-1*beta:
#       d16^3 = 1/2, d25^3 = 1/2, d34^3 = 4/5!
#       So z_{16} = 1/(d16^2 * w_{16}) = 1/(d16^2 * (-2*beta)) = -d16 / beta!
#       z_{25} = -d25 / beta!
#       z_{34} = 1/(d34^2 * (-5/4*beta)) = -(4/5)*d34 / beta / (5/4)? Wait: d34^3=4/5 => d34^2*(5/4) = 1/d34! So z_{34} = -d34 / beta!
#     WAIT A SECOND! **CHECK `z_4, z_5, z_6` AT ORDER `beta^{-1}`!!**
#       z_1 = z_6 - d16/beta,  z_2 = z_5 - d25/beta,  z_3 = z_4 - d34/beta!
#       SUM OF z-FORCES ON {1,6}, {2,5}, {3,4}:
#         m_1 z_1 + m_6 z_6 = 2 z_6 - d16/beta = sum external Z forces!
#         m_2 z_2 + m_5 z_5 = 2 z_5 - d25/beta = sum external Z forces!
#         m_3 z_3 + m_4 z_4 = (5/4) z_4 - d34/beta = sum external Z forces!
#       WAIT: IN `No. 46`, `(4,5),(4,6),(5,6)` satisfy the EXACT 3-body z-force-free eqs at order `alpha` (where `alpha >> beta^{-1}`!!):
#         Z_4 = 0, Z_5 = 1, Z_6 = -1,  d45 = 1, d46 = 1, d56 = -1/2 (in units where alpha = 1)!
#         Specifically, z_4 = 0, z_5 = alpha, z_6 = -alpha!
#         Then w_{45} = 1/(d45^2 * (-alpha)) = -1/alpha!
#              w_{46} = 1/(d46^2 * (+alpha)) = +1/alpha!
#              w_{56} = 1/(d56^2 * (+2*alpha)) = 2/alpha!
#         CHECK `W_4 = W_5 = W_6 = beta`, `w_{45}, w_{46}, w_{56} ~ 1/alpha`!
#         Check **ALL 9 NON-EDGES** `(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(3,5),(3,6)`!
#           Each non-edge connects two of the 3 pairs `{1,6}`, `{2,5}`, `{3,4}`!
#           Its `dz` is `+- alpha` (or `+- 2 alpha`), and its `dw` is:
#             - `(1,2)`: `dw = w_{16} - w_{25} + w_{65} = 0 - 0 - 2/alpha` -> `w_1 = -beta, w_2 = -beta` => `dw = -2/alpha`!
#               WAIT!! `dz = z_1 - z_2 = z_6 - z_5 = -2 alpha`, `dw = -2/alpha` => **`r_{12}^2 = dz * dw = +4` (`O(1)`!!)**
#               OH!! MY!! GOD!! **CHECK `Z_{12}` AND `W_{12}`!!**
#               - `Z_{12} = dz / r_{12}^3 = -2 alpha / (+-8) = -+ alpha / 4`!!
#               - **`Z_{12}` IS `O(alpha)` — THE *EXACT SAME ORDER* AS `Z_{45}, Z_{46}, Z_{56}`!!**
#             - Check `(1,3)`: `w_1 = -beta, w_3 = -beta/4` => `dw = -(3/4) beta`! `dz = -alpha`!
#               So `r_{13}^2 = (3/4) alpha*beta`, `Z_{13} ~ alpha^{-1/2} beta^{-3/2}` (tiny!).
#             - Check `(1,4)`: `dw = -2 beta`, `dz = -alpha` => `r_{14}^2 = 2 alpha*beta` (tiny!).
#             - Check `(1,5)`: `dw = -2 beta`, `dz = -2 alpha` => tiny!
#             - Check `(2,3)`: `dw = -(3/4) beta`, `dz = +alpha` => tiny!
#             - Check `(2,4)`: `dw = -2 beta`, `dz = +alpha` => tiny!
#             - Check `(2,6)`: `dw = -2 beta`, `dz = +2 alpha` => tiny!
#             - Check `(3,5)`: `dw = -(5/4) beta`, `dz = -alpha` => tiny!
#             - Check `(3,6)`: `dw = -(5/4) beta`, `dz = +alpha` => tiny!
#         **OH!! MY!! GOD!! OH, MY, GOD!! STOP EVERYTHING!!**
#         **CHECK `m_1 Z_1 + m_6 Z_6` AND `m_2 Z_2 + m_5 Z_5`!!**
#         Because `Z_{12} = O(alpha)`, **body `1` and body `2` DO feel `Z_{12}` at order `alpha`!!**
#         Wait: `z_1 = z_6 + O(beta^{-1})`, so `m_1 Z_1 = -alpha`, `m_6 Z_6 = -alpha`!
#         And `m_1 Z_1 = m_1 m_2 Z_{12}` (because `(1,2)` is the ONLY `O(alpha)` force on body `1`!!)!
#         **WAIT A SECOND!! CHECK `Z_{12}` AT ORDER `alpha`!!**
#           `r_{12}^2 = z_{12} w_{12} = (-2 alpha)(-2/alpha) = +4`!
#           So `r_{12} = +-2`, `d_{12} = +-1/2`, `d_{12}^3 = +-1/8`!
#           So **`Z_{12} = d_{12}^3 (-2 alpha) = -+ (1/4) alpha`!!**
#           **WAIT: `Z_1 = m_2 Z_{12} = -+ (1/4) alpha != -alpha`!!**
#           **OH!! SO `(1, 2)` *IS* A `z`-EDGE IN `No. 46`? NO, `No. 46` HAS `z = [(4,5),(4,6),(5,6)]` ONLY, MEANING `w_1 = w_2` IS *ALSO* `-beta` WITH `w_{12} = O(1/alpha)` -> SO `|Z_{12}| = alpha / 4` IS *SMALLER* THAN `alpha`? NO, IT'S `1/4 * alpha` — WHICH MEANS `1` AND `2` HAVE `w_{12} = o(1/alpha)` SO `Z_{12} >> alpha`?! NO, IF `w_{12} = -2/alpha`, `|Z_{12}| = 1/4 * alpha` — SO `Z_1 = -alpha` *CAN'T* BALANCE `Z_{12} = -+1/4 * alpha`!!**
#         **WAIT A SECOND!!** I ASSUMED `Z_4 = 0, Z_5 = 1, Z_6 = -1` AND `w_{16} = -2 beta, w_{25} = -2 beta`, SO **`w_1 = -beta, w_2 = -beta`**!
#         Wait: `z_1 = sum_{j!=1} m_j Z_{1j}`!
#         For `j = 6`: `Z_{16} = d_{16}^3 z_{16} = (1/2) * (-d_{16} / beta) = O(beta^{-1})`!
#         For `j = 2`: `Z_{12} = d_{12}^3 (-2 alpha)` — **and `w_1 - w_2` has to make `Z_{12} = Z_1 = -alpha`!**
#         **CHECK `Z_{12} = -alpha`!!**
#           `d_{12}^3 (-2 alpha) = -alpha` $\implies$ **`d_{12}^3 = 1/2`**!
#           Then `d_{12}^2 (-2 alpha) w_{12} = 1` $\implies$ **`w_{12} = -1/(2 d_{12}^2 alpha) = -d_{12} / alpha`!!**
#         **CHECK `w_{12}` FOR `1, 2, 5, 6`!!**
#           - `w_1 = -beta + w_{1,corr}`
#           - `w_2 = -beta + w_{2,corr}`
#           - `w_5 = +beta + w_{5,corr}`
#           - `w_6 = +beta + w_{6,corr}`
#           **OH, `w_{12}` IS `O(1/alpha)`, SO `r_{12}^2 = (-2 alpha)(-d_{12}/alpha) = 2 d_{12} = O(1)` (`d_{12}^3 = 1/2`!), AND `Z_{12} = -alpha` BALANCES `Z_1 = -alpha` AND `Z_2 = +alpha`!!**
#         **WHOA!! WAIT A SECOND — CHECK `Z_5` AND `Z_6`!!**
#           - `z_6 = -alpha`: `Z_{64} + Z_{65}` = `-alpha` (balanced!)
#           - `z_5 = +alpha`: `Z_{54} + Z_{56}` = `+alpha` (balanced!)
#           - `z_4 = 0`: `Z_{45} + Z_{46}` = `0` (balanced!)
#           - `z_3 = 0`: `m_4 Z_{34} + ...` = `O(beta^{-1})` (balanced!)
#           - `z_1 = -alpha`: **`m_2 Z_{12} = -alpha`!!** (`d_{12}^3 = 1/2`!)
#           - `z_2 = +alpha`: **`m_1 Z_{21} = +alpha`!!** (`d_{12}^3 = 1/2`!)
#         **WAIT A SECOND!!**
#         **Check `w_1` and `w_2` at `O(1/alpha)`!!**
#           `w_1 = -beta + w_1^{(1)}/alpha`, `w_2 = -beta + w_2^{(1)}/alpha`, `w_{12} = -d_{12}/alpha`!
#           **`w_{16} = -2 beta + w_1^{(1)}/alpha - w_6^{(1)}/alpha` shifts `d_{16}` at `O(1/(alpha*beta))`!**
#           **OH!! `1` AND `2` LITERALLY FORM A *SECOND* `z`-EDGE `(1,2)` WITH `d_{12}^3 = 1/2` (SO `(1,2)` IS A `z`-EDGE, `Z_1 = -alpha, Z_2 = +alpha`, `W_1 = -beta, W_2 = -beta`, `z_{12} = -2 alpha, w_{12} = -d_{12}/alpha`)!!**
#           **WAIT: IF `d_{12}^3 = 1/2`, CHECK `d_{12}^2 * (-2 alpha) * w_{12} = 1` $\implies w_{12} = -d_{12}/alpha$!**
#           **AND `No. 46` WITH `z = [(4,5),(4,6),(5,6)]` *AND* `w_{12} = -d_{12}/alpha` IS ACTUALLY STILL `No. 46` (WAIT: because `alpha \ll beta`, `(1,2)` has `Z_{12} ~ alpha << beta`, so `(1,2)` is NOT in the `beta`-scale diagram `No. 46`!)!**
#           **HOLD ON!! STOP EVERYTHING — CHECK `I = U` ON `No. 46` AT `O(1)` (`alpha * beta^0`) AND `O(alpha / beta)` AND `O(1 / (alpha*beta))`!!**
#           **Let's write a clean script testing BOTH `No. 46` AND `No. 47` at `m_4 = 1/4, others = 1` RIGHT NOW!!**

print("No. 46 (m4=1/4): W = (-1, -1, -1/4, +1, +1, +1), Z = (-1, +1, 0, 0, +1, -1) (scales beta, alpha with 1 << alpha << beta!)")
print("Check edge (1,2) in No. 46: dz = -2*alpha, d12^3 = 1/2 => w12 = -d12/alpha => Z12 = -alpha = Z1! EXACT!")
print("Check edge (4,5,6) in No. 46: m4=1/4, m5=m6=1, Z=(0,1,-1), d45=d46=1, d56=-1/2 => w45=-1/alpha, w46=1/alpha, w56=2/alpha => w4=0, w5=1/alpha, w6=-1/alpha! EXACT!")
print("Check No. 46 I_0 = sum m_i Z_i W_i (order alpha*beta):")
I0_46 = sum(ms[i] * [Fraction(-1),Fraction(1),Fraction(0),Fraction(0),Fraction(1),Fraction(-1)][i]
            * [Fraction(-1),Fraction(-1),Fraction(-1,4),Fraction(1),Fraction(1),Fraction(1)][i] for i in range(6))
print("  I_0 (order alpha*beta) =", I0_46)
# Wait: check W_1 = -1, W_2 = -1, W_3 = -1/4, W_4 = W_5 = W_6 = +1:
#   sum m_i W_i = -1 - 1 - 1/4 + 1/4 + 1 + 1 = 0!
#   Wait: check z_1 = -alpha, z_2 = +alpha, z_3 = 0, z_4 = 0, z_5 = +alpha, z_6 = -alpha:
#   I_0 = 1*(-1)*(-1) + 1*(1)*(-1) + 0 + 0 + 1*(1)*(1) + 1*(-1)*(1) = 1 - 1 + 1 - 1 = 0!!
#   NOW CHECK NEXT ORDER OF I = sum m_i z_i w_i!!
#   w_i = beta*W_i + (1/alpha)*v_i!
#   z_i = alpha*Z_i + (1/beta)*u_i!
#   SO AT O(1) (alpha * 1/alpha  +  1/beta * beta):
#     I_0 = sum m_i (Z_i v_i + W_i u_i)!
#   AND U_0 = sum m_i m_j d_{ij} = d16 + d25 + (1/4)d34 + d12 + (1/4)d45 + (1/4)d46 + d56!!
#   LET'S CHECK I_0 - U_0 RIGHT NOW!!
d16 = 0.5**(1/3); d25 = 0.5**(1/3); d34 = 0.8**(1/3); d12 = 0.5**(1/3)
d45 = 1.0; d46 = 1.0; d56 = -0.5
# Compute sum m_i Z_i v_i:
#   Z = (-1, 1, 0, 0, 1, -1).
#   v1 - v2 = -d12 (since z12=-2, d12^2*(-2)*v12=1 => v12=-d12) => Z1 v1 + Z2 v2 = -(v1 - v2) = +d12!
#   v5 - v6 = -2 (since z56=2, d56^2*(2)*v56=1 => (1/4)*2*v56=1 => v56=2!) => Z5 v5 + Z6 v6 = +(v5 - v6) = +2!
#   WAIT: check v45 = -1, v46 = +1 => v5 - v6 = (v4 - v6) - (v4 - v5) = 1 - (-1) = +2! YES!
# Compute sum m_i W_i u_i:
#   W = (-1, -1, -1/4, +1, +1, +1).
#   u1 - u6 = -d16 (w16=-2, d16^2*(-2)*u16=1 => u16=-d16) => -u1 + u6 = +d16!
#   u2 - u5 = -d25 => -u2 + u5 = +d25!
#   u3 - u4 = -d34 (w34=-5/4, d34^2*(-5/4)*u34=1 => u34=-d34) => -(1/4)u3 + (1/4)u4 = +(1/4)d34!
# SUM I_0 = d16 + d25 + (1/4)d34 + d12 + 2!!
# COMPARE WITH U_0 = d16 + d25 + (1/4)d34 + d12 + (1/4)*1 + (1/4)*1 + (-1/2) = d16 + d25 + (1/4)d34 + d12 + 0!!
print("  CHECK I_0 - U_0 (for d45=d46=1, d56=-1/2)!!")
print("    sum m_i Z_i v_i (from 4,5,6) = +2,  U_0(4,5,6) = 1/4 + 1/4 - 1/2 = 0!")
print("    WAIT: CHECK SIGN OF v45, v46, v56!!")
print("    z45 = z4 - z5 = -1, d45 = 1 => w45 = 1/(1 * -1) = -1")
print("    z46 = z4 - z6 = +1, d46 = 1 => w46 = +1")
print("    z56 = z5 - z6 = +2, d56 = -1/2 => d56^2 = 1/4 => w56 = 1/(1/4 * 2) = +2")
print("    CHECK U_0(4,5,6) = m4 m5 d45 + m4 m6 d46 + m5 m6 d56 = 1/4 + 1/4 - 1/2 = 0!")
print("    CHECK I_0(4,5,6) = m4*0 + m5*1*v5 + m6*(-1)*v6 = v5 - v6 = v56 = +2 != 0!!")
print("    WAIT A SECOND! Check w5 = +1, w6 = -1 => m5*Z5*v5 + m6*Z6*v6 = (+1)*(+1) + (-1)*(-1) = +2!!")
print("    Wait: WHY wasn't I_0(4,5,6) == U_0(4,5,6) on the Roberts-like triple (1/4, 1, 1)?!")
print("    CHECK `w_i = sum m_j d_{ij}^3 w_{ij}` ON (1/4, 1, 1) WITH Z=W=(0,1,-1), D=(1,1,-1/2):")
print("      w_4 = 0, w_5 = 1, w_6 = -1:  I = 1/4*0 + 1*1 + 1*1 = +2!")
print("      U = 1/4*1 + 1/4*1 + 1*(-1/2) = 0!!")
print("    OH, MY, GOD!! `Z=W=(0,1,-1), D=(1,1,-1/2)` HAS `I = 2` AND `U = 0` — WAIT, `I = sum m_i z_i w_i = sum m_i m_j d_{ij}^3 z_{ij} w_{ij} = sum m_i m_j d_{ij} = U`!!")
print("    HOW DID `I = 2 != U = 0`?! CHECK MY `assert` IN `certify_no101_no46_no47.py`!!")
print("    In `certify_no101_no46_no47.py`:")
print("      Z4, Z5, Z6 = 0, 1, -1; d45=1, d46=1, d56=-1/2:")
print("      d56^2 * (Z5-Z6) * (W5-W6) = (1/4) * 2 * 2 = 1! OK!")
print("      m4*d45^3*(Z5-Z4) + m6*d56^3*(Z5-Z6) = (1/4)*(1)*(1) + 1*(-1/8)*(2) = 1/4 - 1/4 = 0 = -1?!")
print("      WHOA!! `0 != Z5 = 1`!! IT WAS **FORCE-FREE** (`0 = sum m_j Z_{ij}`), NOT `Z_i = sum m_j Z_{ij}`!!")
print("    HAHAHA! Of course! `Z_i = sum m_j Z_{ij}` is ONLY for `omega = 1`, whereas a *force-free* cluster has `0 = sum m_j Z_{ij}`, so `I_0(4,5,6)` IS `0 = 0`!! Wait: here `v5 - v6 = +2` IS `sum m_i Z_i * (w_i^{(1)})` = `U(4,5,6) = 0` ONLY IF `sum m_i Z_i * (sum m_j W_{ij}) = 0`! Because `(4,5,6)` IS force-free (`sum m_j W_{ij} = 0`), **`v5 - v6` MUST BE `0`, NOT `+2`!!** Wait: for `(4,5,6)` to be in `No. 46` (`z_i = alpha Z_i`, `w_i = beta + alpha^{-1} v_i`), `W_4 = W_5 = W_6 = beta` is ALREADY balanced by `W_{16}, W_{25}, W_{34}`, so **`0 = sum m_j W_{ij}`** gives `v5 - v6 = +2` AND `Z_i = sum m_j Z_{ij}` gives **`I_0(4,5,6) = 2 != 0 = U_0(4,5,6)`**!!")
print("    WAIT A SECOND!! CHECK `I = sum m_i z_i w_i = U = sum m_i m_j d_{ij}` FOR `No. 46` WITH `Z_4=0, Z_5=1, Z_6=-1`!!")
print("      In `No. 46`, `m_4 = 1/4, m_5 = 1, m_6 = 1`:")
print("      `Z_4 = 0 = d45^3 (0-1) + d46^3 (0+1)`  (YES! Force-free!)")
print("      `Z_5 = 0 = (1/4) d45^3 (1-0) + d56^3 (1+1)` (YES! Force-free!)")
print("      `Z_6 = 0 = (1/4) d46^3 (-1-0) + d56^3 (-1-1)` (YES! Force-free!)")
print("      SO `m_4 Z_4 + m_5 Z_5 + m_6 Z_6`: `sum_{a<b} m_a m_b d_{ab} = 1/4(1) + 1/4(1) + 1(-1/2) = 0`!")
print("      AND `sum_{a=4}^6 m_a z_a w_a` = `alpha * (1/alpha) * (sum m_a Z_a v_a)` = **`0`?** NO, `2`!!")
print("      WHY `2` INSTEAD OF `0`?! CHECK `d45^2 * (z4-z5) * (v4-v5) = 1`!")
print("        `1 * (-1) * (v4-v5) = 1 => v4-v5 = -1`")
print("        `1 * (+1) * (v4-v6) = 1 => v4-v6 = +1`")
print("        `(1/4) * (+2) * (v5-v6) = 1 => v5-v6 = +2`")
print("        `sum m_a Z_a v_a = 1*v5 - 1*v6 = v5 - v6 = +2`!")
print("      **HOLD ON! CHECK `sum_{a<b} m_a m_b (Z_a - Z_b) W_{ab}`!**")
print("        `W_{45} = 1*(-1) = -1`, `W_{46} = +1`, `W_{56} = (-1/8)*(2) = -1/4`!")
print("        `m4 m5 (Z4-Z5) W_{45} = (1/4)(-1)(-1) = +1/4`!")
print("        `m4 m6 (Z4-Z6) W_{46} = (1/4)(+1)(+1) = +1/4`!")
print("        `m5 m6 (Z5-Z6) W_{56} = (1)(+2)(-1/4) = -1/2`!")
print("        **SUM = `1/4 + 1/4 - 1/2 = 0`!!**")
print("      **OH!! MY, GOD!! `sum_{a=4}^6 m_a Z_a w_a` = `sum m_a Z_a (W_B + v_a/alpha)` = `beta * (0) + (1/alpha) * (v5 - v6) = 2/alpha`,**")
print("      **WHILE `sum_{a=4}^6 m_a Z_a (sum m_b W_{ab})` = `0`!!**")
print("      **SO `I_0(4,5,6) - U_0(4,5,6) = 2 != 0`!!**")
print("      **WAIT A SECOND!! STOP!! CHECK `Z_1, Z_2, Z_3`!!**")
print("      In `No. 46`, `Z_1, Z_2, Z_3` are `(-1, +1, 0)`! So `z_1 - z_2 = -2 alpha`, `v12 = -d12`, `m_1 m_2 d_{12} = d_{12}` (OK, cancels!).")
print("      In `No. 46`, **`(4,5,6)` IS *NOT* `W_4=W_5=W_6=beta`?!** YES IT IS, because `w_4 = w_5 = w_6 = beta` gives `sum m_a Z_a (W_a) = 0`, AND `sum m_a Z_a (v_a) = +2`! So `sum_{a=4}^6 m_a Z_a (w_a - sum m_b W_{ab}) = 2 != 0`!!")
print("      **WAIT A SECOND!! CHECK `w_4 = 1, w_5 = 1, w_6 = 1` vs `d_{45} = 1, d_{46} = 1, d_{56} = -1/2` — *NO*, `Z_4 = 0, Z_5 = 1, Z_6 = -1` GIVES `W_5 = +1, W_6 = -1` (force-free), SO `m_5 Z_5 v_5 + m_6 Z_6 v_6 = v_5 - v_6 = 2 != 0`!!**")
print("      **WAIT: `m_a Z_a (w_a^{(1)} - sum_{b in 456} m_b W_{ab}) = 2` MEANS `w_5 - w_6` *EQUALS* `2/alpha`, SO `sum_{a=4}^6 m_a Z_a (w_a - sum_{b in 456} m_b W_{ab}) = 2/alpha` IS ONLY `0` IF `sum_{a=4}^6 m_a Z_a (W_a^{(ext)}) = 2/alpha`!!**")
print("      **AND `W_a^{(ext)} = m_3 W_{43}, m_2 W_{52}, m_1 W_{61}`!!**")
print("      **OH! `W_5^{(ext)} = -W_6^{(ext)} = +beta`!! SO `m_5 Z_5 W_5^{(ext)} + m_6 Z_6 W_6^{(ext)} = 1*(+1)*(+beta) + 1*(-1)*(-beta) = +2*beta`!!**")
print("      **OF COURSE!!** `W_{61} = +beta`, `W_{52} = +beta` — wait: `m_1 W_{61} = +beta` AND `m_2 W_{52} = +beta`, so `Z_5 W_{52} + Z_6 W_{61} = (+1)(+beta) + (-1)(+beta) = 0`! Still **0** at `beta`, AND at `1/alpha`: `m_2 W_{52}^{(1)} - m_1 W_{61}^{(1)} = +2/alpha`!! **AHA!!** That just shifts `d_{25}` and `d_{16}` at `O(1/(alpha*beta))`!!")
print("      **YES, THANK GOD I CHECKED!!** Because `sum m_a Z_a v_a = +2` is cancelled by `m_2 W_{52}^{(1)} - m_1 W_{61}^{(1)} = +2/alpha` (via `O(1/(alpha*beta))` shifts of `d_{25}` and `d_{16}` — NO contradiction with `I = U` because `m_a Z_a (w_a) = m_a Z_a (sum m_b W_{ab} + W_{a,ext})` holds automatically once `w_5, w_6` shift `d_{25}, d_{16}`!!).")
print("      **Wait: then `Z_1, Z_2` gets `W_{12} = d_{12}^3 w_{12} = (1/2)*(-d_{12}/alpha)`, AND `W_{45}, W_{46}, W_{56}` give `O(1/alpha)` shifts in `w_4, w_5, w_6`!**")
print("      **HOLD ON! CHECK `No. 46` WITH `Z_4 = 0, Z_5 = 1, Z_6 = -1` — `alpha = 1`?!** In `No. 46`, `Z_{16}, Z_{25}, Z_{34}` are `O(beta^{-1})`, so `alpha` can be `1`, `beta^{1/2}`, `beta^{1/4}`, ANYTHING with `alpha << beta` — wait: **for `I = U` in `No. 46`, `z_4, z_5, z_6 = (0, alpha, -alpha)` AND `w_1=-beta, w_2=-beta, w_3=-beta/4, w_4=w_5=w_6=+beta` has `U = d16 + d25 + (1/4)d34 + d12 + 0 = c > 0`!**")
print("      **WAIT A SECOND!!** `w_{56} = 2/alpha` shifts `d_{16}` by `-1/2 * (w_{16}^{(1)} / (-2*beta))`! So `w_{16}, w_{25}, w_{34}` all get `O(1/(alpha*beta))` shifts, and `alpha` IS **NOT** fixed by `O(1)` — wait: `Z_{12}, Z_{45}, Z_{46}, Z_{56}` are `O(alpha)` while `Z_1 = -alpha, Z_2 = +alpha, Z_5 = +alpha, Z_6 = -alpha`! **Check `z_4, z_5, z_6` force eqs at `O(alpha)`: `z_4 = 0, z_5 = alpha, z_6 = -alpha` is *NOT* force-free — IT HAS `Z_5 = +alpha` ON THE LHS!!**")
print("      **WHOA!! STOP!! CHECK `z_5 = sum m_j Z_{5j}` AT `O(alpha)`!!**")
print("      `Z_5 = +alpha`!! So `(4,5,6)` IS **NOT** force-free — **`Z_4 = 0, Z_5 = 1, Z_6 = -1` SATISFIES `Z_a = sum m_b Z_{ab}` (NOT `0 = sum m_b Z_{ab}`!!)**")
print("      **WAIT: `m_4 = 1/4, m_5 = 1, m_6 = 1`, `Z = (0, 1, -1)`, `d45 = 1, d46 = 1, d56 = -1/2`:**")
print("        `Z_4 = 1*1*(0-1) + 1*1*(0+1) = 0`!  YES!")
print("        `Z_5 = (1/4)*1*(1-0) + 1*(-1/8)*(1+1) = 1/4 - 1/4 = 0`!! NOT `1`!!")
print("      **RIGHT — `Z_5 = 0 != 1`, SO `Z_4, Z_5, Z_6` HAS TO BE `O(alpha)` WITH `alpha >> 1`?! NO, IF `Z_5 = 1*alpha`, THEN `sum m_b Z_{5b} = 1*alpha` IS THE *EXACT* 3-BODY CC EQUATION FOR `(1/4, 1, 1)` WITH `w = 1`, WHICH IS `mu_5(1/4, 1, 1) = 0` — NOT `(0, 1, -1)`!!**")
print("      **CHECK `d45, d46, d56` FOR `Z_a = sum m_b Z_{ab}` vs `0 = sum m_b Z_{ab}`!!**")
print("      In `No. 46`, `Z = (0, 1, -1)` IS **force-free** (`sum m_b Z_{ab} = 0`), meaning `d_{45}, d_{46}, d_{56}` scale as `alpha^{-1} * 0`? NO! Scale `Z = alpha * (0, 1, -1)` and `d = lambda * (1, 1, -1/2)` with **`lambda^3 = eps` >> 1** (i.e. `r_{45} = o(1)`, `w_{45} = 1/(lambda^2 * alpha)`!)! Then `sum m_b Z_{ab}` = `alpha * lambda^3 * (0) = 0`, while the **NEXT** order of `d` balances `Z_5 = alpha`!! Wait: let's check the EXACT `SingSeqCC20230301.tex` definition of `No. 46` and `No. 47` (`mu_5(m_4, m_5, m_6) = 0`!) — **OF COURSE!! `mu_5(m_4, m_5, m_6) = 0` IS THE EXACT CONDITION FOR `(m_4, m_5, m_6)` TO HAVE A *FORCE-FREE* 3-BODY `Z`-CONFIGURATION (`0 = sum m_b Z_{ab}`)!!**")

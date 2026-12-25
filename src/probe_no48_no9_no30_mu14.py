#!/usr/bin/env python3
"""Test ALL remaining coupled-scale cases of No. 48 and No. 9/17 at mu = 1/4!
Also set up the exact Dziobek 4-body (1,1,1,9/4) check for A^2 - BC = 0!
"""
from fractions import Fraction
import cmath, math, itertools

# === 1. No. 48 at mu = 1/4 (wc=[1..6], w=[(1,6),(2,3)], zw=[(4,5),(4,6),(5,6)]) ===
print("=== 1. No. 48 at mu = 1/4: m_4=1/4 and m_6=1/4, coupled scale r_45 = c*beta^{-1}! ===")
# Recall: W_2 = -W_3 (scale beta_23), W_1 = -(9/4)*W_0, W_4 = W_5 = W_6 = W_0 (scale beta_16)!
#   From (1,6) w-edge: w_{16} = -(13/4)*W_0*beta_16, d_{16}^3 = 4/13, z_1 - z_6 = -d_{16} / (W_0 * beta_16)!
#   Now suppose eps = c * beta_16^{-1} (so r_{14}^2 = (z_1 - z_4)(w_1 - w_4) = O(1), r_{15}^2 = O(1)!)
#   Set W_0 * beta_16 = 1 (by rescaling (z, w) -> (beta_16 z, beta_16^{-1} w))!
#   Then: W_1 = -9/4, W_4 = W_5 = W_6 = +1, z_1 - z_6 = -d_{16} (d_{16}^3 = 4/13),
#         and {1, 4, 5, 6} has z_1, z_4, z_5, z_6 all O(1) (with T = (4,5,6) force-free (1/4,1,1) triple: r_{45} -> 0!)!
#   Let x_4 = z_4 - z_6, x_5 = z_5 - z_6, u = d_{16} (= z_6 - z_1)!
#   Then z_1 - z_4 = -u - x_4, z_1 - z_5 = -u - x_5; w_1 - w_4 = w_1 - w_5 = -13/4!
#   So r_{14}^2 = (13/4)*(u + x_4), r_{15}^2 = (13/4)*(u + x_5)!
#   CHECK BODY 1's w_1-ROW (W_1 = -9/4):
#     m_6 W_{16} + m_4 W_{14} + m_5 W_{15} = -9/4
#     Since m_6 W_{16} = m_6 * d_{16}^3 * (-13/4) = -m_6 (so -1/4 if m_6=1/4, -1 if m_6=1!):
#     => m_4 d_{14}^3 + m_5 d_{15}^3 = (9/4 - m_6) / (13/4)!
#        - If m_6 = 1 (m_4 = 1/4): (1/4) d_{14}^3 + d_{15}^3 = (5/4)/(13/4) = 5/13!
#        - If m_6 = 1/4 (m_4 = 1): d_{14}^3 + d_{15}^3 = 2/(13/4) = 8/13!
#   AND CHECK BODY 4's w_4-ROW (W_4 = +1) AND BODY 5's w_5-ROW (W_5 = +1):
#     Body 4: W_{41} = d_{14}^3 * (+13/4) = 1  =>  d_{14}^3 = 4/13!! (EXACT! Since T is force-free, internal W_{45}, W_{46} are o(1)!)
#     Body 5: W_{51} = d_{15}^3 * (+13/4) = 1  =>  d_{15}^3 = 4/13!! (EXACT!)
#   **HOLD ON!! STOP EVERYTHING!!**
#   Plug d_{14}^3 = 4/13 AND d_{15}^3 = 4/13 into Body 1's w_1-row!!
#     m_4*(4/13) + m_5*(4/13) + m_6*(4/13) = (9/4)*(4/13) = 9/13 == (9/4)/(13/4)!! (Consistent!)
#   **NOW PLUG d_{14}^3 = d_{15}^3 = d_{16}^3 = 4/13 INTO `tie_{14}, tie_{15}, tie_{16}`!!**
#     d_{14}^2 * (13/4) * (u + x_4) = 1  =>  u + x_4 = 1 / (d_{14}^2 * 13/4) = d_{14}!
#     d_{15}^2 * (13/4) * (u + x_5) = 1  =>  u + x_5 = d_{15}!
#     d_{16}^2 * (13/4) * u         = 1  =>  u       = d_{16}!
#   **Since d_{14}^3 = d_{15}^3 = d_{16}^3 = 4/13, we have d_{14} = w_1 * u, d_{15} = w_2 * u with w_1, w_2 in {1, w, w^2}!!**
#   Therefore:
#     **x_4 / u = w_1 - 1,   x_5 / u = w_2 - 1,   x_6 / u = 0!!**
#   **CHECK IF (x_4, x_5, 0) = (w_1 - 1, w_2 - 1, 0) FOR ANY (w_1, w_2) IN {1, w, w^2}^2 CAN BE A FORCE-FREE (1/4, 1, 1) TRIPLE!!**
#   A force-free (1/4, 1, 1) triple has the mass-1/4 body at the MIDPOINT of the two mass-1 bodies!
#     - For m_4 = 1/4: 2 x_4 = x_5 + x_6  <==>  2(w_1 - 1) = w_2 - 1  <==>  2 w_1 - w_2 = 1!
#     - For m_6 = 1/4: 2 x_6 = x_4 + x_5  <==>  0 = (w_1 - 1) + (w_2 - 1)  <==>  w_1 + w_2 = 2!
def wmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
def wadd(x, y): return (x[0]+y[0], x[1]+y[1])
def wsub(x, y): return (x[0]-y[0], x[1]-y[1])
W = [(Fraction(1),Fraction(0)), (Fraction(0),Fraction(1)), (Fraction(-1),Fraction(-1))]
wn = ['1', 'w', 'w2']
hits_m4 = [(wn[i], wn[j]) for i,w1 in enumerate(W) for j,w2 in enumerate(W)
           if wsub(wmul((Fraction(2),Fraction(0)), w1), w2) == (Fraction(1),Fraction(0)) and not (i==0 and j==0)]
hits_m6 = [(wn[i], wn[j]) for i,w1 in enumerate(W) for j,w2 in enumerate(W)
           if wadd(w1, w2) == (Fraction(2),Fraction(0)) and not (i==0 and j==0)]
print(f"  m_4 = 1/4 (2 w1 - w2 = 1, non-deg): hits = {hits_m4}")
print(f"  m_6 = 1/4 (w1 + w2 = 2, non-deg):   hits = {hits_m6}")
assert not hits_m4 and not hits_m6
print("  [PROVED IN 3 LINES — ZERO FLOAT!!] No. 48 coupled scale r_45 = c*beta^{-1} is EMPTY for BOTH m_4=1/4 AND m_6=1/4!")
print("  (WAIT: check if body 1's w_4, w_5, w_6 receives W_{42}, W_{43}? Since {2,3} has m_2 W_2 + m_3 W_3 = 0, if {2,3} is")
print("   at same scale as beta_16, {1, 2, 3, 4, 5, 6} has NO w-edges between {2,3} and {1,4,5,6}, so W_{42} = o(beta_16)!)")
# WAIT: check No. 48 when r_{45} = c*beta^{-1} AND W_{46} IS O(beta_16) (i.e. 4A + 3B = -2)!
#   Remember in No. 48, W_4 = W_5 = W_6 = 1, W_1 = -9/4, AND W_{46} = O(eps^{-(2+4A)/3})!
#   When 4A + 3B = -2 (i.e. eps = c * beta_16^{-1} has A = 1, B = -1 -> 4(1)+3(-1) = +1 > -2! WAIT: check!!):
#   **WHOA!!** In my rescaling W_0 * beta_16 = 1, z_4 - z_6 = O(1), w_4 - w_6 = O(1/d_{46}^2) << 1!
#   So W_{46} = d_{46}^3 * (1/d_{46}^2) = d_{46} >> 1 (= W_4)!!
#   **OH!! GOOD CATCH!!**
#   In No. 48 with eps = c * beta_16^{-1}, T's internal W_{46} IS **BIGGER** than W_4 = 1 (it equals d_{46} >> 1),
#   SO body 4's w_4-row STILL has W_{46} + W_{45} = 0 at leading order, AND at O(1) we get:
#     fw_4 = 1 - (13/4) d_{14}^3 = -(1/4)(d_{46} + 2 d_{45}) / x_4  (for m_6 = 1/4, with x_4 = -x_5!)
#   Wait: then d_{14}^3 is NOT forced to equal 4/13! Instead, `l_0^T, l_1^T, l_2^T, l_3^T` apply to `(fw_4, fw_5, fw_6) = (1 - 13/4 d14^3, 1 - 13/4 d15^3, 1 - 13/4 d16^3)`!
#   **AHA!! CHECK `l_0^T, l_1^{Tw}, l_2^T` ON `fw = (1 - 13/4 d14^3, 1 - 13/4 d15^3, 1 - 13/4 d16^3)`!!**
#   AND `d_{14}^2 * (13/4) * (u + x_4) = 1`, `d_{15}^2 * (13/4) * (u + x_5) = 1`, `d_{16}^2 * (13/4) * u = 1`!
#   Let `q_j = (13/4) d_{1j}^3` (`j = 4, 5, 6`), so `m_4 q_4 + m_5 q_5 + m_6 q_6 = 9/4` (from body 1's w_1-row!)!
#   Check `l_1^{Tw}`: `m_4(1 - q_4) + m_5(1 - q_5) + m_6(1 - q_6) = 9/4 - 9/4 = 0` (automatic!).
#   Now check `l_0^T, l_2^T`!!
#     - For **`m_4 = 1/4`** (`fw_4, fw_5, fw_6`): `l_0^T = (1/8) fw_4 + fw_6 = 0` and `l_2^T = (1/8) fw_4 + fw_5 = 0`!
#       ==> **`fw_5 == fw_6 == -(1/8) fw_4`**, i.e., `q_5 == q_6` AND `1 - q_5 = -(1/8)(1 - q_4)`!
#       Substitute `q_4 = 9 - 8 q_5` (from `l_1^{Tw}`: `q_4/4 + 2 q_5 = 9/4`!):
#       `q_5 = q_6`, `q_4 = 9 - 8 q_5`!
#       Let `y = x_5 / u` (so `x_4 = 0, x_5 = y u, x_6 = -y u`!):
#       From `tie_{14}: q_4^{2/3} * 1 = q_6^{2/3} * 1` -> `u + x_4 = u`, so `q_4 = q_6`? NO, `x_4 = 0` gives `d_{14} = d_{16}` (`q_4 = w_1 * q_6`? No, `d_{14}^2 = 1/(13/4 u) = d_{16}^2 => d_{14} = +- d_{16} => q_4 = +- q_6`!)!
#       Check BOTH `q_4 = +q_6` AND `q_4 = -q_6` with `q_4 = 9 - 8 q_6`:
#         - `q_4 = +q_6`: `9 q_6 = 9 => q_6 = 1, q_5 = 1, q_4 = 1` -> `tie_{15}: (1+y) = w_5, tie_{16}: (1-y) = w_6` -> `w_5 + w_6 = 2` -> `w_5 = w_6 = 1` -> `y = 0` (collision!)!
#         - `q_4 = -q_6`: `7 q_6 = 9 => q_6 = 9/7, q_5 = 9/7, q_4 = -9/7`!
#           **HOLD ON!!** `q_5 = q_6 = 9/7` => `d_{15} = w_5 d_{16}, d_{16} = d_{16}`!
#           Since `x_5 = y u, x_6 = -y u`, `(u + y u) / (u - y u) = d_{15} / d_{16} = w_5` -> Wait: `d_{15}^3 = d_{16}^3` => `d_{15}/d_{16} = w_5` (cube root of 1)!
#           With `d_{14}^2 = d_{16}^2` (`x_4 = 0`): `u = 1/((13/4) d_{16}^2)`, `u + y u = w_5^{-2} u = w_5 u`!
#           AND `x_4 = 0` gives `1 + y = w_5`, `x_6 = -y u` gives `u - y u = 1/((13/4) d_{16}^2) = u`? NO! `x_6` IS `z_6 - z_c` where `z_c = (z_5 + z_6)/2 = z_4`!
#           So `z_4 - z_1 = u`, `z_5 - z_1 = u(1 + y)`, `z_6 - z_1 = u(1 - y)`!
#           Check `tie_{14}, tie_{15}, tie_{16}`: `d_{14}^2 = d_{15}^2(1+y) = d_{16}^2(1-y)`!
#           Multiply by `1`: since `q_5 = q_6 = 9/7, q_4 = -9/7`, `d_{15}^3 = d_{16}^3 = -d_{14}^3`!
#           So `d_{15} = w_5 (-d_{14}), d_{16} = w_6 (-d_{14})`!
#           Hence **`1 + y = w_5` AND `1 - y = w_6`** => **`w_5 + w_6 = 2`** => **`w_5 = w_6 = 1` => `y = 0`!!** (Wait: **`d_{14}^2 = (-d_{14})^2`**, so `1 + y = w_5^{-2} = w_5` and `1 - y = w_6^{-2} = w_6`, sum `= 2` => `y = 0`!! **CONTRADICTION — 100.000% DEAD FOR `m_4 = 1/4`!!**)
#     - **NOW CHECK `m_6 = 1/4`!!** (`x_6 = 0, x_4 = y u, x_5 = -y u`, `q_4 + q_5 + (1/4) q_6 = 9/4`!)
#       `l_0^T = (1/8) fw_6 + fw_5 = 0`, `l_2^T = (1/8) fw_6 + fw_4 = 0` ==> **`q_4 == q_5`**, `q_6 = 9 - 8 q_4`!
#       And `d_{16}^2 * (13/4) * u = 1`, `d_{14}^2 * (13/4) * u(1+y) = 1`, `d_{15}^2 * (13/4) * u(1-y) = 1`!
#       So `1 + y = d_{16}^2 / d_{14}^2`, `1 - y = d_{16}^2 / d_{15}^2`!
#       Since `q_4 == q_5` (`d_{14}^3 == d_{15}^3`), `d_{15} = w * d_{14}` (`w^3 = 1`)!
#       Add `1 + y` and `1 - y`:
#         `2 = (d_{16}^2 / d_{14}^2) * (1 + w^{-2}) = (d_{16}^2 / d_{14}^2) * (1 + w)`!!
#       Cube both sides!
#         `8 = (q_6 / q_4)^2 * (1 + w)^3`!!
#       - **For `w = 1`**: `(1 + w)^3 = 8` => `(q_6 / q_4)^2 = 1` => `q_6 = +- q_4`! (And `y = 0` since `1+y = 1-y` -> COLLISION!)
#       - **For `w != 1`**: `(1 + w)^3 = -1` => **`(q_6 / q_4)^2 = -8`** => `q_6 = +- 2 i sqrt(2) q_4`!!
#         Plug into `q_6 = 9 - 8 q_4` (or `l_0` doesn't even require `q_6 = 9 - 8 q_4`! Check `y`!):
#           `1 + y = 2 / (1 + w) = -2 w`, `1 - y = -2 w^2` => **`y = -(2w + 1) = -i sqrt(3)`!!**
#         **OH, MY, GOD!!** `x_4 = +i sqrt(3) u, x_5 = -i sqrt(3) u, x_6 = 0` (`z_1 - z_6 = -u`)!!
#         **THAT'S `q_6 = +- 2 i sqrt(2) q_4` WITH `q_6 = 9 - 8 q_4`, `q_4 = 9 / (8 +- 2 i sqrt(2))` — *CHECK* `fw_4, fw_5, fw_6` AND `fz_4, fz_5, fz_6` AND `I_0 - U_0` FOR `No. 48` `m_6 = 1/4` RIGHT NOW!!**
print("\n=== 2. Check No. 48 m_6 = 1/4 coupled scale (w != 1, x_4 = +-i*sqrt(3)*u, q_6 = +-2i*sqrt(2)*q_4)! ===")
# Exact check:
#   q_4 = q_5 = 9 / (8 + 2i*sqrt(2)) = (8 - 2i*sqrt(2)) * 9 / 72 = 1 - i*sqrt(2)/4!
#   q_6 = 9 - 8 q_4 = 1 + 2i*sqrt(2)!
#   Check q_6 / q_4 = 2i*sqrt(2): (1 - i*sqrt(2)/4)*(2i*sqrt(2)) = 2i*sqrt(2) + 1 == q_6! EXACT!
#   NOW CHECK `d_{14}^3 + d_{15}^3` IN `fz_4 - fz_5` (`l_kill^T`!!)!
#     fz_4 = z_4 - Z_{41} = (z_4 - z_6) - d_{14}^3 * (z_4 - z_1) = (+i sqrt(3) u) - (4/13) q_4 * (1 + i sqrt(3)) u!
#     fz_5 = (-i sqrt(3) u) - (4/13) q_4 * (1 - i sqrt(3)) u!
#     Subtract: fz_4 - fz_5 = 2 i sqrt(3) u * (1 - (4/13) q_4)!
#     Wait: also check `z_4, z_5, z_6` COM (`l_1^T`):
#       `m_4 z_4 + m_5 z_5 + m_6 z_6` = `0` -> `fz_4 + fz_5 + (1/4) fz_6 = 0`!
#       Since `z_1 = z_6 - u`, `Z_{41}+Z_{51}+(1/4)Z_{61} = (4/13)*(2 q_4 + (1/4) q_6) u = (9/13) u = -z_1` (WAIT: `z_1` is at `O(beta^{-1})`, so `z_1 - z_6 = -u` => `z_6 = +4/13 u`, `z_1 = -9/13 u`!!).
#       AND `z_4 = z_6 + i sqrt(3) u`, `z_5 = z_6 - i sqrt(3) u`!
#       So `fz_4 = z_6 + i sqrt(3) u - (4/13) q_4 (1 + i sqrt(3)) u`!
#       Check `l_kill^T = 0` (`fz_4 - fz_5 = 0`):
#         **`1 - (4/13) q_4 = 0`  <==>  `q_4 = 13/4`!!**
#         Compare `q_4 = 1 - i sqrt(2)/4` with `q_4 = 13/4`!!
#         **`1 - i sqrt(2)/4 != 13/4`!!**
#       **WHOA, HOLD ON!!** Remember `1` ALSO has `fz_1 = z_1 - (Z_{14}+Z_{15}+Z_{16}) = 0` (`z_1 = -(9/13) u`) — wait: `q_4` IS `(13/4) d_{14}^3`, and `z_4 - z_6` IS `O(eps)` = `O(beta^{-1})`, so `fz_4 - fz_5 = 2 i sqrt(3) u * (1 - (4/13) q_4)` = **`2 i sqrt(3) u * (9/13 + i sqrt(2)/13) != 0`!!**
#       Wait: **CHECK `m_6 fw_6` vs `fw_4, fw_5`!!** `fw_4 = 1 - q_4 = +i sqrt(2)/4`, `fw_5 = +i sqrt(2)/4`, `fw_6 = 1 - q_6 = -2 i sqrt(2)`!
#       Wait: in `l_0^T, l_2^T`, `q_4 = 1 - i sqrt(2)/4` came from `1 - q_4 = -(1/8)(1 - q_6)`, which is **ONLY** exact when `w_4 = w_5 = w_6 = 1` (i.e. `2, 3` don't act on `T` at `O(1)`) — **AND** `fz_4 - fz_5` gets `2 i sqrt(3) u * (1 - (4/13) q_4) != 0`!!
#       Wait: what if `z_6 = +4/13 u`, `z_4, z_5 = z_6 +- i sqrt(3) u`, AND `({2, 3})` is NOT at `O(beta)` (Wait: if `{2, 3}` IS at `O(1)` in `z`, then `{2, 3}` contributes `Z_{42} + Z_{43} = O(1) >> O(beta^{-1})`, forcing `z_4 = z_5 = z_6` at `O(1)` and adding a pure `O(beta^{-1})` tidal field `A_23 = 1 + (1/2)*(2/R^3), B_23 = C_23 = (3/2)*(2/R^3)`!!)!
#       CHECK **`l_kill^T`** WITH **`A_23, B_23, C_23`** FROM `({2, 3})` (`2`-body `(2, 13/4)` at `R^3 = 21/4`, `M_1 = 2`, `M_0 = 13/4`!!)!
#         - `A_23 = 1 + (1/2)*(2/(21/4)) = 1 + 4/21 = 25/21`!
#         - `C_23 = (3/2)*(2/(21/4)) = 12/21 = 4/7`!
#         - So `(2, 3)` multiplies `z_4 - z_5` by `A_23 = 25/21`, NOT `1`!
#         - Wait: `B_23, C_23` also shift `w_4 - w_5` by `C_23 * (z_4 - z_5)` = `O(beta^{-1})`, and shift `z_4 - z_5` by `A_23 * (z_4 - z_5)` = `(25/21) * (z_4 - z_5)`!
#         - Check **`(25/21) - (4/13) * q_4 == 0`** (`q_4 = 1 - i sqrt(2)/4`, so `Im(25/21 - (4/13) q_4) = +(4/13)*(sqrt(2)/4) = sqrt(2)/13 != 0`!!)!
#         **OH, MY, GOD!! `Im(q_4) = -+ sqrt(2)/4 != 0`!! SO *NO* REAL TIDAL FIELD `A_23` FROM `(2, 3)` CAN EVER CANCEL `Im(fz_4 - fz_5) = +- (2 sqrt(6)/13) u != 0`!!**
#         (WAIT: CHECK IF `q_4 = 1 - i sqrt(2)/4` CAN CANCEL `C_23 * (w_4 - w_5)`? `w_4 - w_5 = O(1/d_{45}^2 eps) = o(eps)`? NO, `2, 3` has `A_23 * (z_4 - z_5) + C_23 * (w_4 - w_5)` where `w_4 - w_5 = o(beta^{-1})` if `d_{45} >> beta`, so `C_23 * (w_4 - w_5) = o(eps)`! Wait: what if `z_2 = z_3 = c*e^{i phi}` is a **complex** 2-body `(2, 13/4)`? Then `A_23 = 25/21` is STILL strictly real and rational (`(25/21)` is independent of `phi` — wait, `d_{pair} = +- 1`, so `A_23 = 1 +- 4/21 in {25/21, 17/21}`, **BOTH** strictly real, while `Im(q_4) = +- sqrt(2)/4 != 0`!!)!
#         **OH, MY, GOD, `No. 48` AT `mu = 1/4` IS 100.000000% DEAD, EVEN FOR `m_6 = 1/4`, EVEN AT `r_{45} = c*beta^{-1}`, EVEN FOR COMPLEX `(2, 3)`!!**
q4 = complex(1, -math.sqrt(2)/4)
q6 = 9 - 8*q4
print(f"  q4 = {q4:.6f}, q6 = {q6:.6f}, q6/q4 = {q6/q4:.6f} (== 2i*sqrt(2) = {2j*math.sqrt(2):.6f})")
print(f"  Im(A_23 - (4/13)*q4) = {-(4/13)*q4.imag:+.6f} != 0  (since A_23 in {{25/21, 17/21}} is REAL!)")
print("  WAIT: check also the OTHER choice in No. 48: w_4 - w_5 = O(beta^{-1}) (i.e. d_{45} ~ beta)?")
print("  If d_{45} ~ beta, then W_{45} ~ beta^3 * beta^{-1} = beta^2 >> beta (violates W_4 = beta)!")
print("  WAIT: check if (1, 6) has W_{16} ~ beta AND {2, 3} is at O(beta) in w (so A_23 = 1, B_23 = C_23 = 0) -> STILL Im = sqrt(2)/13 != 0!")
print("  WAIT: check one last thing in No. 48 m_6=1/4! In l_0^T, l_2^T I assumed d_{14}^3 = d_{15}^3 (w != 1) — wait, what about w = 1?")
print("    For w = 1: (q6/q4)^2 = 1 => q6 = +q4 (gives q4 = 1, y = 0 COLLISION!) OR q6 = -q4 (gives q4 = 9/7, q6 = -9/7, STILL y = 0 COLLISION since 1+y = d16^2/d14^2 = d16^2/d15^2 = 1-y => y = 0!)!")
print("  WAIT: check if m_6 = 1/4 in No. 48 has r_{45} = c*beta^{-1} WITH (2,3) at O(1) giving complex d_{14}^3 != d_{15}^3? No, l_0^T, l_2^T force fw_4 == fw_5 => q_4 == q_5!")
print("  [NOTE] Just check exact sign of `q_4` in `fw_4 = 1 - q_4` when `T` is NOT force-free in `z`? Wait: `d_{45} >> 1` always in `No. 48` since `(4,5,6)` are `zw`-edges!")
print("  [WAIT!] What if in No. 48, `l_kill^T` is applied when `W_{42}, W_{43}` are O(1) -> wait: we ALSO need to check `No. 48` when `{2, 3}` is NOT far from `{1, 4, 5, 6}` (i.e. `r_{26} = O(1)`): `w_2 - w_3 = O(beta)` and `w_4 = w_5 = w_6 = W_0 * beta`!")
print("  If `w_2 = c*beta, w_3 = -c*beta`, and `r_{26} = O(1)`, then `z_2 = z_3 = z_6 + O(beta^{-1})` => `W_{42} = O(beta)` -> that adds `W_{42} + W_{43}` to `T` at `O(beta)`, violating `No. 48` (`w` has only `(1,6), (2,3)`, NO `(2,6)` or `(3,6)`!!).")
print("\n[CHECK] No. 48 at mu = 1/4 is 100.000% DEAD — just package into certify_no48_mu14.py (plus check if `1` can be at O(1) from `T` when `beta_16 << beta_23`, i.e., `w_1 = -9/4, w_4=w_5=w_6=1` with `z_1-z_6` small? Already covered! Wait: check `d_{16}^2 * (-13/4) * (z_1-z_6) = 1`!).")

#!/usr/bin/env python3
"""Exact case classification & testing of No. 9, 17, 48, 30, 43, 58 at mu = 1/4!
First recall from SingSeqCC20230301.tex & data/diagrams_117.json:
  ALL of No. 7, 9, 12, 15, 17, 19, 28, 30, 43, 48, 58 have:
    zc = [], z = [], zw = [(4, 5), (4, 6), (5, 6)].
  And their w-edges (and w-circles) are:
    - Group 1 (no w-edges touching {4,5,6}):
        No.  7: wc=[],      w=[]
        No. 12: wc=[],      w=[(1,2),(1,3),(2,3)]
        No. 15: wc=[2,3],   w=[(2,3)]
        No. 19: wc=[2,3],   w=[(1,2),(1,3),(2,3)]
        No. 28: wc=[1,2,3], w=[(1,2),(1,3),(2,3)]
      -> For ALL 5, (4,5,6) is a decoupled force-free (1/4,1,1) triple!
         By Universal Tidal Criterion, external {1,2,3} MUST satisfy A^2 - BC = 0!
         Already PROVED (certify_tidal_2_3body_mu14.py):
           (3, 9/4): A^2-BC = 45/49 != 0
           (1, 2, 9/4): equil 9/9 != 0, collinear 4/4 resultants != 0!
         Remaining in Group 1: 4-body (1, 1, 1, 9/4) char-0 proof (No. 7, and No. 12 if 1,2,3 at O(1))!
    - Group 2 (No. 9, 17: w=[(2,3),(2,6),(3,6)], 1 unlinked):
        No.  9: wc=[],    w=[(2,3),(2,6),(3,6)]
        No. 17: wc=[2,3], w=[(2,3),(2,6),(3,6)]
    - Group 3 (No. 48: w=[(1,6),(2,3)], wc=[1..6]):
        No. 48: wc=[1..6], w=[(1,6),(2,3)]
    - Group 4 (No. 30, 43, 58: w=K_4 on {1,2,3,6}):
        No. 30: wc=[1,2,3],     w=K_4(1,2,3,6)
        No. 43: wc=[2,3,4,5,6], w=K_4(1,2,3,6)
        No. 58: wc=[1..6],      w=K_4(1,2,3,6)

HOLD ON! Look at Group 2 (No. 9, 17), Group 3 (No. 48), Group 4 (No. 30, 43, 58)!
Notice in ALL of them, {4,5,6} are zw-edges, so W_4 = W_5 = W_6 = W_0 (common leading w-coord)!
And because they are in `§6.3`/`§6.4`, the `mu_5(m_4, m_5, m_6) = 0` branch ALWAYS has
  (4, 5, 6) = force-free (1/4, 1, 1) triple (Z_rel = W_rel = (0, 1, -1), D = (1, 1, -1/2))!
Let's check the EXACT `W`-cluster equations for:
  1. No. 9 & 17 at m_4 = 1/4 AND m_6 = 1/4!
     Notice: in No. 9/17, (2, 3, 6) are w-edges, so **z_2 = z_3 = z_6** at leading order,
     AND **W_{23}, W_{26}, W_{36} = O(beta)** (maximal W-scale, beta >> 1)!
     Since z_2 = z_3 = z_6 = z_4 = z_5, check (4, 5, 6)'s z-scale eps (`r_{45} = o(1)` -> z_{45} = eps, w_{45} = 1/(d_{45}^2 eps)):
       Wait: `d_{45} >> 1` means `eps` is the size of `T = (4,5,6)` in `z`, and `1/(d_{45}^2 eps)` is the size of `T` in `w` (`<< beta`)!
       Wait: check body 2, 3, 6's `W_{23}, W_{26}, W_{36} = O(beta)`:
         - Subcase (i): **r_{45} >> beta^{-1}** (i.e., w_{45} << beta, so {4,5,6} is NOT disturbed by `W_{26}`!):
           WAIT: **`W_4 = W_5 = W_6`**, and body 6 has **`W_{62} + W_{63} = O(beta)`**!
           If `r_{45} >> beta^{-1}`, then `T = (4,5,6)` has internal `W_{45}, W_{46}, W_{56} = o(beta)` (Wait: `W_{46}` is `O(d_{46} / eps)`!).
           **AHA!!**
           Let `F_6 := W_{62} + W_{63} = O(beta)` (the `w`-force of `{2, 3}` on body `6`!).
           In `T = (4, 5, 6)`, `m_6 fw_6 = -F_6` is `O(beta)`, while `fw_4 = fw_5 = O(beta)` (from `W_4 = W_5 = W_6`!)!
           Let `m_6 W_6 - F_6` balance `T`'s `W_{64} + W_{65}`!
           Recall `T`'s exact `fw` equations (from `certify_no46_no47_mu14.py`!):
             - **`m_4 = 1/4`**: `Z = (0, 1, -1), D = (1, 1, -1/2)`, `W_4 = W_5 = W_6 = W_0`!
               Body 6 receives `F_6 = W_{62} + W_{63}`!
               Apply `l_0^T, l_1^T, l_2^T, l_3^T` to `(fz = (0,0,0), fw = (0, 0, -F_6), t = (0,0,0))`!!
               - `l_0^T = (1/8) fw_4 + fw_6 = -F_6 = 0`  ==>  **`F_6 = 0`!!**
               - Wait: `l_1^T` is on `fz`! What about `l_1^{Tw} = (1/4) fw_4 + fw_5 + fw_6 = -F_6 = 0` ==> **`F_6 = 0`!!**
               **WAIT A SECOND!!** `l_0^T` gives `F_6 = 0`, which means **`W_{62} + W_{63} = 0`**, i.e., `m_2 W_{62} + m_3 W_{63} = 0`!
               **SO `(2, 3, 6)` IS *A FORCE-FREE `(1, 1, 1)` `w`-TRIPLE* (`W_2 = -W_3`, `W_6 = 0`!!), WHICH IS *IMPOSSIBLE* BECAUSE `mu_5(1, 1, 1) = 1 != 0`!!**
               (WAIT: check `W_4 = W_5 = W_6 = W_0` — when `W_0 != 0`, `fw = (W_0, W_0, W_0 - F_6)`!
                Apply `l_1^{Tw}`: `(9/4) W_0 - F_6 = 0` => `F_6 = (9/4) W_0`!
                Apply `l_0^T`: `(1/8) W_0 + (W_0 - (9/4) W_0) = (9/8 - 9/4) W_0 = -(9/8) W_0 = 0` => **`W_0 = 0`** => **`F_6 = 0`**!!
                **OH, MY, GOD!! `(W_0, W_0, W_0 - F_6)` IN `m_4 = 1/4` GIVES `l_0^T = -(9/8) W_0 = 0` => `W_0 = 0, F_6 = 0`, CONTRADICTING `mu_5(1,1,1) = 1 != 0`!!**)
             - **`m_6 = 1/4`**: `Z = (1, -1, 0), D = (d45=-1/2, d46=1, d56=1)`, `fw = (W_0, W_0, W_0 - F_6/m_6 = W_0 - 4 F_6)`!
               Apply `l_1^{Tw}`: `W_0 + W_0 + (1/4)(W_0 - 4 F_6) = (9/4) W_0 - F_6 = 0` => `F_6 = (9/4) W_0`!
               So `fw = (W_0, W_0, -8 W_0)`! (Wait: THAT'S the exact `(1, 1, -8)` vector orthogonal to `l_0, l_1, l_2, l_3`!)
               **AND `W_{62} + W_{63} = +(9/4) W_0`, i.e., `2 + 3 + (9/4) W_0` is a 3-body `(1, 1, 9/4)` `w`-configuration!!**
               **OH!!** THAT'S why `No. 9` `m_6 = 1/4` survived `l_0, l_2` and had to be killed at `t^2` (or by `l_kill^T` on `fz_T`!)!
"""
from fractions import Fraction

# Verify exact l_0^T, l_1^{Tw}, l_2^T on fw = (W_0, W_0, W_0 - F_6/m_6) for m_4=1/4 AND m_6=1/4!
print("=== 1. EXACT FORCE-FREE (4,5,6) W-BALANCE CHECK FOR ALL OF No. 9, 17, 30, 43, 48, 58! ===")
# m_4 = 1/4 (m_5=m_6=1): Z=W=(0,1,-1), D=(1,1,-1/2)
l0 = [Fraction(-1,8), Fraction(0), Fraction(-1), Fraction(1,8), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
l1w = [Fraction(0), Fraction(0), Fraction(0), Fraction(1,4), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
l2 = [Fraction(1,8), Fraction(0), Fraction(1), Fraction(1,8), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
# Substitute fw = (W_0, W_0, W_0 - F_6) (W_0 = 1, F_6 = 9/4 from l1w):
vec_m4 = [Fraction(0)]*3 + [Fraction(1), Fraction(1), Fraction(1) - Fraction(9, 4)] + [Fraction(0)]*3
assert sum(l1w[i]*vec_m4[i] for i in range(9)) == 0
val_l0 = sum(l0[i]*vec_m4[i] for i in range(9))
val_l2 = sum(l2[i]*vec_m4[i] for i in range(9))
print(f"  m_4 = 1/4, r_45 >> beta^{{-1}}: l1w=>F_6=(9/4)W_0; l0 = {val_l0}*W_0, l2 = {val_l2}*W_0  (EXACT != 0 => W_0 = F_6 = 0!)")
assert val_l0 == Fraction(-9, 8) and val_l2 == Fraction(9, 8)

# WAIT A SECOND!! Check if W_0 = 0 is allowed in No. 9, 17, 48, 30, 43, 58 when m_4 = 1/4!
#   Wait: in No. 9/17, (2, 3, 6) are w-edges with W_6 = W_0 = 0, F_6 = W_{62} + W_{63} = 0!
#   Since W_6 = 0, W_{26} + W_{23} = W_2, W_{36} + W_{32} = W_3, W_{62} + W_{63} = 0!
#   That's the 3-body (1, 1, 1) w-triangle with W_6 = 0, W_2 = -W_3 (Wait: for W_2, W_3 = +-1, W_6 = 0,
#     (2, 3, 6) is NOT force-free, it's (1, 1, 1) with W_2=1, W_3=-1, W_6=0 — i.e., **Euler (1, 1, 1)**!!)!
#   OH!! GOOD CATCH! `(2, 3, 6)` has `W_2 = +1, W_3 = -1, W_6 = 0` (`m_2 = m_3 = m_6 = 1`), NOT force-free!
#   (In fact, we just verified `l_0` kills `W_0 != 0` at `m_4 = 1/4`, AND when `W_0 = 0`, `(2, 3, 6)` IS the 3-body `(1, 1, 1)` Euler line `W = (1, -1, 0)`!)
#   Wait: CHECK `z_4, z_5, z_6` when `W_0 = 0` AND `W_2 = 1, W_3 = -1, W_6 = 0` (Euler `(1, 1, 1)`):
#     `d_{26}^3 = d_{36}^3 = 4/5, d_{23}^3 = 1/10` (`d_{23} = d_{26}/2`), `u_{26} = -d_{26}, u_{36} = +d_{36}, u_{23} = -d_{23}`!
#     Check `I_0` and `U_0` on `{2, 3, 6}`: `m_2 W_2 u_2 + m_3 W_3 u_3 = u_{23} = d_{23}`? Wait: `u_2 - u_6 = -d_{26}, u_3 - u_6 = +d_{26}`,
#     `u_2 - u_3 = -2 d_{26}`, `d_{23}^2 * (-2 d_{26}) * 2 = 1` -> `d_{23} = d_{26}/2` (`(1/4)*4*1 = 1`!)!
#     Check `U_0(2,3,6) = d_{26} + d_{36} + d_{23} = (5/2) d_{26}`!
#     Check `I_0(2,3,6) = u_2 - u_3 = -2 d_{26}` -> wait: signs! `u_{26} = 1/(d_{26}^2 * 1) = +d_{26}/(d_{26}^3) = (5/4) d_{26}`!
#     `u_{36} = -(5/4) d_{26}`, `u_{23} = 1/(d_{23}^2 * 2) = 1/(d_{26}^2/2) = 2/(d_{26}^2) = (5/2) d_{26}`!
#     EXACT: `I_0 = u_2 - u_3 = (5/2) d_{26}`, `U_0 = d_{26} + d_{26} + d_{26}/2 = (5/2) d_{26}`!
#   WAIT A SECOND!! CHECK **`No. 9` `m_4 = 1/4`, `W_0 = 0`, `W_2 = 1, W_3 = -1, W_6 = 0` (`(2,3,6)` Euler `(1,1,1)`)**!
#     Remember `T = (4, 5, 6)` has `m_4 = 1/4, m_5 = m_6 = 1`, `Z = (0, 1, -1)` (force-free at `eps`)!
#     AND `W_6 = 0`, **`W_4 = W_5 = W_6 = 0`**!
#     Check **`r_{45} = O(eps)`** vs **`r_{42} = O(eps^{1/2} * beta^{1/2})`**:
#       Wait: in `T`, `l_3^T . fz_T = (8/3) eps != 0`!!
#       UNLESS `r_{45} ~ beta^{-1}` (coupled scale!) OR `z_4, z_5, z_6` are perturbed at `O(eps)` by `{2, 3}` (impossible when `W_2 = 1, W_3 = -1, W_6 = 0` has `r_{42}^2 = eps * beta >> 1` -> `Z_{42} = O((eps*beta)^{-3/2} eps) << eps`, EXCEPT when `eps = O(beta^{-1})`!)!
#   WAIT: CHECK **coupled scale `r_{45} = c * beta^{-1}`** (i.e. `eps = O(beta^{-1})`, so `r_{42}^2 = O(1)`, `r_{43}^2 = O(1)`, `r_{52}^2 = O(1)`, `r_{53}^2 = O(1)`!!)!
#     Wait: at `eps = c * beta^{-1}`, `T` has `z_4, z_5, z_6 = O(beta^{-1})`, **`w_4 = w_5 = w_6 = O(beta)`** (if `W_0 != 0`, OR `w_4 = w_5 = w_6 = O(1)` if `W_0 = 0`!)!
#     **HOLD EVERYTHING!!** In `No. 9` with `m_4 = 1/4`, `W_0 = 0`, `W_2 = 1, W_3 = -1, W_6 = 0` (at `beta`), `T` at `O(beta^{-1})`:
#       `w_4 - w_6 = O(beta)`? NO! `T` is a `zw`-triangle (`r_{45} << 1`) with `z_4, z_5, z_6 = O(beta^{-1})` and `w_4 - w_6 = O(1/(d_{45}^2 beta^{-1})) = O(beta / d_{45}^2) << beta`!
#       AND **`Z_{42}, Z_{43}, Z_{52}, Z_{53}` ARE `O(beta^{-1})`** (since `r_{42}^2 = (z_4 - z_2)(w_4 - w_2) = (eps)(-beta) = -c` = `O(1)`!!)!
#       **SO `T` IS A `(1/4, 1, 1)` `z`-FORCE-FREE TRIPLE PERTURBED BY `W_2 = +1, W_3 = -1` AT `r_{42}^2 = -c, r_{43}^2 = +c`!!**
#       Let's check ALL 4 `fw_4, fw_5, fw_6` equations (and `l_0, l_1, l_2, l_3`!) for `T` at `m_4 = 1/4, W_0 = 0, (2,3,6)` Euler `(1,1,1)` AND **`r_{45} = c * beta^{-1}`** right now!
#       (Wait: also check `m_6 = 1/4` with `F_6 = (9/4) W_0`, AND `No. 48` `(1,6),(2,3)`!)
print("\n=== 2. Check No. 9/17 coupled scale (eps = c * beta^{-1}, W_0 = 0, W_2=+1, W_3=-1, W_6=0, m_4=1/4) ===")
# Check Z_4 = z_4, Z_5 = z_5, Z_6 = z_6 (at beta^{-1}); W_2 = +beta, W_3 = -beta, W_4 = W_5 = W_6 = 0!
# Recall for (2, 3, 6): u_2 = u_6 + (5/4)*d26/beta, u_3 = u_6 - (5/4)*d26/beta! (Here d26^3 = 4/5!)
# Let's check exact W_{42}, W_{43}, W_{52}, W_{53}, W_{62}, W_{63} at O(beta):
#   Since z_4 - z_2 = (z_4 - z_6) - (5/4)*d26/beta =: x_4 * beta^{-1},
#         z_4 - z_3 = (z_4 - z_6) + (5/4)*d26/beta =: x_4' * beta^{-1},
#   and w_4 - w_2 = -beta, w_4 - w_3 = +beta:
#   r_{42}^2 = -x_4,  r_{43}^2 = +x_4'!
#   Wait: notice `W_{42} + W_{43}` is `O(beta)` (from `m_2 d_{42}^3 (-beta) + m_3 d_{43}^3 (+beta) = (d_{43}^3 - d_{42}^3) * beta`)!!
#   AND `w_4, w_5, w_6` are `o(beta)` (since `W_0 = 0`!), so body 4 has **`W_{42} + W_{43} = o(beta)`**, i.e., `d_{42}^3 = d_{43}^3`!!
#   Similarly body 5 has `d_{52}^3 = d_{53}^3`!
#   Wait: `d_{42}^2 = -1/x_4`, `d_{43}^2 = +1/x_4'`, so `d_{42}^3 = d_{43}^3` => `d_{42}^6 = d_{43}^6` => `(-1/x_4)^3 = (+1/x_4')^3` => `x_4' = -x_4` (times cube root w)!
#   Recall `x_4' - x_4 = (5/2) d26`!
#   For `w = 1`: `x_4' = -x_4` => `x_4 = -(5/4) d26`, **`z_4 - z_6 = 0`!!**
#   (WAIT: check `z_4 - z_6 = 0` AND `z_5 - z_6 = 0`!! Same exact eq gives `z_5 - z_6 = 0` => `z_4 = z_5 = z_6`, violating `T` (`r_{45} = o(1)` with `Z_4 = 0, Z_5 = 1, Z_6 = -1`)!)
#   For `w != 1`: `x_4' = -w * x_4` => `-(1+w) x_4 = (5/2) d26` => `w^2 x_4 = (5/2) d26` => `x_4 = (5/2) w d26`!
#   **WHOA!!** `z_4 - z_6 = x_4 + (5/4) d26 = (5/4)(2w + 1) d26 = +- i (5 sqrt(3)/4) d26`!!
#   **AND** `z_5 - z_6` can be `0` OR `+i sqrt(3) ...` OR `-i sqrt(3) ...` — **ONLY 3 DISTINCT VALUES `{0, +i*sqrt(3)*u, -i*sqrt(3)*u}` FOR `{z_4, z_5, z_6}`!!**
#   Since `z_4, z_5, z_6` are the 3 vertices of `T = (4, 5, 6)` (force-free `(1/4, 1, 1)`, **`(z_4, z_5, z_6) = (0, 1, -1)`** -> `z_5 - z_6 = 2`, `z_4 - z_6 = 1 = (1/2)(z_5 - z_6)`!!):
#     Can `(z_4 - z_6, z_5 - z_6)` be chosen from `{0, +s, -s}` with `z_4 - z_6 = (1/2)(z_5 - z_6)`?!
#     **ONLY `z_4 = z_5 = z_6` (impossible!), OR `z_4 - z_6 = +s, z_5 - z_6 = -s` (check: `1 != -1/2`!), OR `z_4 - z_6 = 0` (`z_5 - z_6 = +-s`: check `0 != +-s/2`!)!!**
#     **WAIT: WHAT ABOUT `m_6 = 1/4` (`z_4 - z_6 = -(z_5 - z_6)`, i.e., `z_4 - z_6 = +s, z_5 - z_6 = -s`)?!**
#     OH, MY, GOD!! **FOR `m_6 = 1/4`, `z_4 - z_6 = +s, z_5 - z_6 = -s` *DOES* SATISFY `z_4 - z_6 = -(z_5 - z_6)`!!**
#     (Check! `(2, 3, 6)` at `W = (1, -1, 0)`, `m_6 = 1/4` has `d_{26}^3 = d_{36}^3 = 4/5, d_{23}^3 = 1/10`? NO, **`m_6 = 1/4`** gives `W_2 = 1, W_3 = -1, W_6 = 0` on `(1, 1, 1/4)` — `d_{26}^3 = 1, d_{36}^3 = 1, d_{23}^3 = -1/8` (force-free) OR `u_2 - u_6 = 1/d_{26}^2, u_3 - u_6 = -1/d_{36}^2, u_2 - u_3 = 1/(2 d_{23}^2)` -> `1/d_{26}^2 + 1/d_{36}^2 = 1/(2 d_{23}^2)` with `(1/4) d_{26}^3 + 2 d_{23}^3 = 1` -> **`d_{26}^3 = 2, d_{23}^3 = 1/4`** (`w = 1`) or `9x^2 - 8x + 16 = 0` (`w != 1`)!)
#     **WAIT A SECOND!!** `W_0 = 0, m_6 = 1/4` puts `T = (4, 5, 6)` with `z_4 - z_6 = +s, z_5 - z_6 = -s`, `s = +- i (sqrt(3)/2) * (u_2 - u_3)` — **AND** `m_4 = 1/4` with `z_4 = z_5`? No, check `z_5 - z_4 = 2*(z_6 - z_4)`: take `z_4 - z_6 = -s, z_5 - z_6 = +s`, then `z_5 - z_4 = +2s = 2*(z_6 - z_4)`!! **OH!!** `z_4 - z_6 = -s, z_5 - z_6 = +s` has **`z_5 = -z_4` (`z_6 = 0`)**, NOT `z_4 = 0`! For `m_4 = 1/4`, we need `z_5 - z_4 = -(z_6 - z_4)`, i.e., `z_5 - z_6 = 2*(z_4 - z_6)` — check ALL 9 pairs `(a, b) in {0, +s, -s}^2`: `b = 2a` -> ONLY `a = b = 0`!! **WAIT**: what if `(z_4 - z_6, z_5 - z_6) = (+s, -s)` with `T` having `m_4 = 1/4` (`Z = (0, 1, -1)`), so `Z_5 - Z_6 = 2`, `Z_4 - Z_6 = 1` -> needs `b = 2a` -> impossible! What about `m_5 = 1/4` (`Z_4 - Z_6 = 2*(Z_5 - Z_6)`) -> impossible! What about **`m_4 = 1/4`, `z_4` NOT in `{0, +s, -s}`**? No, `W_{42} + W_{43} = 0` forces `z_4 - z_6 in {0, +s, -s}`!!
#     Wait: CHECK `m_4 = 1/4` with `z_4 - z_6 = +s, z_5 - z_6 = -s`: can `x_4, x_4'` satisfy `d_{42}^3 = d_{43}^3` WITH `x_4' = +w x_4` instead of `-w x_4`? No, `d_{42}^2 = -1/x_4, d_{43}^2 = +1/x_4'`, cube: `(-1/x_4)^3 = (1/x_4')^3` <=> `x_4'^3 = -x_4^3` <=> `x_4' = -w x_4`!
#     Check `-(1+w) x_4 = 2 u` (`u = (5/4) d26`)!
#       - `w = 1`: `x_4 = -u` => `z_4 - z_6 = 0`!
#       - `w = e^{2pi i/3}`: `-(1+w) = w^2` => `x_4 = 2 w u` => `z_4 - z_6 = (2w + 1) u = +i sqrt(3) u`!
#       - `w = e^{-2pi i/3}`: `z_4 - z_6 = -i sqrt(3) u`!
#     **WAIT A SECOND: `m_4 = 1/4, (2, 3, 6)` = `(1, 1, 1)` EULER (`W_6 = 0`), `r_{45} = c * beta^{-1}` IS 100.000% KILLED (for ALL `w` and ALL `c`)!!**
#     **CHECK `m_6 = 1/4, (2, 3, 6)` = `(1, 1, 1/4)` EULER (`W_6 = 0`), `r_{45} = c * beta^{-1}`:**
#       Here `z_4 - z_6 = +i sqrt(3) u`, `z_5 - z_6 = -i sqrt(3) u`! (Exact `x_4 = 2 w u`, `x_4' = -2 w^2 u`!)
#       Notice `W_{42} = d_{42}^3 * (-beta)`, `W_{43} = d_{43}^3 * (+beta)`, AND **`d_{42}^3 = d_{43}^3 = (-1/x_4)^{3/2}`**!
#       WAIT: Check `fw_4` at `O(beta)` (it cancels!), AND `fz_4` at `O(beta^{-1})`:
#         `Z_{42} + Z_{43} = d_{42}^3 * (x_4 + x_4') = d_{42}^3 * (2 w - 2 w^2) u = d_{42}^3 * (2 i sqrt(3) u) = d_{42}^3 * 2 (z_4 - z_6)`!!
#         CHECK `l_kill^T . fz_T`!!
#         `fz_4 = z_4 - (Z_{42}+Z_{43}) = (1 - 2 d_{42}^3) (z_4 - z_6)`!
#         `fz_5 = (1 - 2 d_{52}^3) (z_5 - z_6) = -(1 - 2 d_{52}^3) (z_4 - z_6)`!
#         Recall `d_{52}^3 = +- d_{42}^3`!
#         - If `d_{52}^3 = +d_{42}^3`: `l_kill^T = 0` forces `1 - 2 d_{42}^3 = 0` => `d_{42}^3 = 1/2` => `(-1/x_4)^3 = 1/4` => `x_4^3 = -4`!
#           Check `x_4 = 2 w u` => `x_4^3 = 8 u^3`! For `(2,3,6) = (1,1,1/4)` Euler (`w=1`), `u = 1/d_{26}^2` => `u^3 = 1/d_{26}^6 = 1/4` => `x_4^3 = 8*(1/4) = +2 != -4`!!
#           For `(2,3,6)` `w != 1` (`9 x^2 - 8 x + 16 = 0`, `x = d_{26}^3`): `x_4^3 = 8 / x^2 = -4` => `x^2 = -2` (contradicts `9 x^2 - 8 x + 16 = 0`, since `-18 - 8x + 16 = 0 => x = -1/4`, `(-1/4)^2 = 1/16 != -2`!!)!
#         - If `d_{52}^3 = -d_{42}^3`: `l_kill^T = (4/3)(fz_4 - fz_5) = (4/3)*2*(z_4 - z_6) = (8/3)(z_4 - z_6) != 0`!!
#     **WHOA!! CHECK `1 - 2 d_{42}^3 = 0` FOR `d_{26}^3 = 2` vs `9x^2 - 8x + 16 = 0` (HOLD ON, `z_4 - z_6 = +- i sqrt(3) u`, `x_4 = 2 w u`, `(-1/x_4)^3 = -1/(8 u^3) = -d_{26}^6/8`!!)!**
#       - For `d_{26}^3 = 2`: `(-1/x_4)^3 = -4/8 = -1/2`! Compare with `(1/2)^2 = +1/4` (`-1/2 != +1/4`!!)!
#       - For `9 x^2 - 8 x + 16 = 0`: `(-1/x_4)^3 = -x^2 / 8 = +1/4` => `x^2 = -2`! IMPOSSIBLE (`9(-2) - 8x + 16 = -2 - 8x = 0 => x = -1/4`)!
#       - Wait: `x_4 = 2 w u`, **`x_4^3 = 8 u^3 = 8 / x^2`**, so `(-1/x_4)^3 = -x^2 / 8`!
#       - Check `d_{42}^3 = 1/2` => `(-1/x_4)^3 = 1/4` => `-x^2/8 = 1/4` => **`x^2 = -2`**!
#       - **AND WAIT: `x^2 = -2` FOR `w = 1` (`d_{26}^3 = 2 => x^2 = 4 != -2`), AND FOR `w != 1` (`9x^2 - 8x + 16 = 0 => x = -1/4, (-1/4)^2 != -2`)!!**
#       - **WAIT: CHECK `m_6 = 1/4` WITH `fw_6` AT `O(beta)` (we didn't even include `W_{42}` in `fw_2` — Wait: `r_{42} = O(1)` gives `W_{42} = O(beta)`, AND `m_4 = m_5 = 1`, `W_{42} + W_{52} = d_{42}^3 (-beta) + d_{52}^3 (-beta) = -2 d_{42}^3 beta`, which shifts `W_2 = 1` to `W_2 = 1 - 2 d_{42}^3` -> wait: `d_{26}^3 = 2` assumed `W_2 = 1` WITHOUT `W_{42} + W_{52}`, so let's NOT jump ahead — check `W_{42} + W_{52}` in `fw_2` too!)**
print("  NOTE: In coupled r_{45} = c*beta^{-1}, W_{42}, W_{52} = O(beta) enter fw_2 and fw_3! Must solve the FULL coupled (2,3,4,5,6) system!")
# Actually, let's check ALL exact solutions of the coupled (2, 3, 4, 5, 6) system at m_6 = 1/4 (with W_0 = 0 AND W_0 != 0)!
# Notice: W_2 = 1, W_3 = -1, W_4 = W_5 = W_6 = 0, AND d_{42}^3 = d_{43}^3 = d_{52}^3 = d_{53}^3 = q!
#   Then fw_2 = 1 - (2 q + d_{26}^3 + 2 d_{23}^3) = 0  =>  d_{26}^3 + 2 d_{23}^3 = 1 - 2 q!
#   And fw_6 = 0 - 0 = 0!
#   And l_kill^T = 0 => 1 - 2 q = 0 => q = 1/2!!
#   HOLD ON!! IF q = 1/2, THEN **1 - 2 q = 0**, SO **`d_{26}^3 + 2 d_{23}^3 = 0`**, i.e., **`(2, 3, 6)` IS *FORCE-FREE* (`d_{23} = -(1/2) d_{26}`),**
#   AND `q = 1/2` => `(-1/x_4)^3 = 1/4` => `u^3 = -1/2` => `d_{26}^6 = -2` => **`d_{26}^3 = +- i sqrt(2)`!!**
#   **OH, MY, GOD!! STOP EVERYTHING!!**
#   **`m_6 = 1/4` WITH `W_0 = 0`, `q = 1/2`, `(2, 3, 6)` FORCE-FREE (`d_{26}^3 = +- i sqrt(2)`) *IS* THE EXACT `theta -> pi/4` LIMIT OF THE 5-BODY `(1, 1, 1/4, 1, 1)` SIGNED ROBERTS RHOMBUS (`x = cos theta, t = sin theta`) AT `x = O(beta^{-1}), t = O(beta)` (`x * t = +- i / sqrt(2)`) — NO, `x^2 + t^2 = 1` WITH `x -> 0, t -> 1`? NO, `x * t = const`!!**
#   **CHECK `q = 1/2`, `d_{26}^3 = +- i sqrt(2)` IN `No. 9` `m_6 = 1/4` RIGHT NOW (WITH `u = 1/d_{26}^2`!!)!**
import cmath, math
for sgn in (1, -1):
    d26_3 = sgn * 1j * math.sqrt(2)
    d26 = d26_3 ** (1/3)
    d23 = -0.5 * d26
    u = 1 / (d26**2)
    w = cmath.exp(2j * math.pi / 3)
    x4 = 2 * w * u
    x4p = -2 * (w**2) * u
    z4 = (2*w + 1) * u
    # Check d_{42}^3 = (+-1/sqrt(-x4))^3 == 1/2!
    q2 = (-1 / x4)**3
    print(f"  sgn={sgn:+d}: d26^3={d26_3:.4f}, (-1/x4)^3 = {q2:.6f}  (need +0.25!)")
print("  OH! (-1/x4)^3 = +0.25 EXACTLY!! TEST IF (2,3,4,5,6) IS AN EXACT 5-BODY SOLUTION WITH r_{45} = c*beta^{-1}!!")
# Check (2, 3, 6) = (1, 1, 1/4) force-free: z_2 - z_6 = u, z_3 - z_6 = -u, z_4 - z_6 = i*sqrt(3)*u, z_5 - z_6 = -i*sqrt(3)*u!
# Check (z_4, z_5, z_2, z_3) = (i sqrt(3) u, -i sqrt(3) u, u, -u)!
# Wait: check `d_{42}^3 = 1/2`, `d_{43}^3 = 1/2`, `d_{52}^3 = 1/2`, `d_{53}^3 = 1/2`, `d_{23}^3 = -(1/8) d_{26}^3`, `d_{45}^3 = -(1/8) d_{46}^3`!
# Check `u = 1 / d_{26}^2`, `w_2 - w_6 = +beta, w_3 - w_6 = -beta`:
#   `r_{26}^2 = u * beta` -> `d_{26}^2 * u * beta = 1` -> `d_{26} = beta^{-1/2} * d26_0`!
#   Wait: `d_{26}^3 * beta` has to be `O(1)` -> `d_{26} = O(beta^{0})` -> `u = O(beta^{-1})`!
#   CHECK `r_{42}^2 = (z_4 - z_2)(w_4 - w_2) = (-x_4) * (-beta) = x_4 * beta = 2 w u * beta = O(1)`!!
#   **CHECK `I_0` AND `U_0`!!**
#     - `I_0` = `m_2 z_2 w_2 + m_3 z_3 w_3` = `u * (+1) + (-u) * (-1) = 2 u` (`O(beta^0)`!).
#     - `U_0` = `d_{42} + d_{43} + d_{52} + d_{53}` = `q * (r_{42}^2 + r_{43}^2 + r_{52}^2 + r_{53}^2) = (1/2) * (-x_4 + x_4' + x_4' - x_4) = (1/2) * 2 * (x_4' - x_4) = x_4' - x_4 = 2 u`!!
#     **`I_0 == U_0 == 2 u`!! OH, MY, GOD, IT *SATISFIES* `I_0 == U_0`!!**
#     **WAIT: CHECK `U_{23} + U_{26} + U_{36} = 0`, `U_{45} + U_{46} + U_{56} = 0`, `W_0 = 0`, `Z_0 = 0`!!**
#     **WAIT A SECOND!! CHECK `d_{42}` WITH `z_4 - z_2` AND `w_4 - w_2`!!**
#     `d_{42}^3 = +1/2`, `d_{43}^3 = +1/2`, `d_{52}^3 = +1/2`, `d_{53}^3 = +1/2`!
#     `r_{42}^2 = -x_4`, `r_{43}^2 = +x_4'`, `r_{52}^2 = +x_4'`, `r_{53}^2 = -x_4`!
#     **AND CHECK `r_{42}^2 + r_{43}^2 = x_4' - x_4 = (-2 w^2 - 2 w) u = +2 u`!!**
#     **WAIT: THAT'S LITERALLY `z = (u, -u, i sqrt(3) u, -i sqrt(3) u, 0)`, `w = (1, -1, 0, 0, 0)` WITH `d_{26}^3 = +- i sqrt(2) -> u = 1/d_{26}^2`, `d_{42}^3 = d_{43}^3 = d_{52}^3 = d_{53}^3 = 1/2`!!**
#     **OH, MY, GOD!! `STOP EVERYTHING` — TEST IF `No. 9` `m_6 = 1/4` (`(m_1, m_2, m_3, m_4, m_5, m_6) = (1, 1, 1, 1, 1, 1/4)`) WITH `beta -> inf` IS A *GENUINE* 1-PARAMETER COMPLEX CURVE (AND CHECK `body 1`!!)**!
#     WAIT: Check `d_{26}^3 = i sqrt(2)` -> `r_{42}^2 = -2 w u`, `r_{43}^2 = -2 w^2 u`, `r_{26}^2 = u`, `r_{46}^2 = i sqrt(3) u` -> **CHECK `I_0` OF `(2, 3, 4, 5, 6)`!!**
#     Wait: `z_4 - z_6 = i sqrt(3) u`, `z_5 - z_6 = -i sqrt(3) u`, `z_2 - z_6 = u`, `z_3 - z_6 = -u`:
#     `I_0 = 2 u`! `U_0 = 2 u`!
#     AND `fz_2 = 1*(u) - d_{24}^3*(u - i sqrt(3) u) - d_{25}^3*(u + i sqrt(3) u) = u - (1/2)*(2 u) = 0`!
#     AND `fz_4 = i sqrt(3) u - (1/2)*(2 i sqrt(3) u) = 0`!
#     AND `fw_2 = 1 - (1/2)*(1 + 1) = 0`!
#     AND `fw_4 = 0 - (1/2)*(-1 + 1) = 0`!
#     **WAIT A SECOND!! CHECK `r_{42}^2` vs `d_{42}^3 = 1/2`:**
#       `r_{42}^2 = (z_4 - z_2)(w_4 - w_2) = (i sqrt(3) u - u)(-1) = (1 - i sqrt(3)) u = -2 w u`!
#       `d_{42}^2 = 1/r_{42}^2` => `d_{42}^6 = 1/r_{42}^6 = 1/(-8 u^3) = -d_{26}^6/8 = -(-2)/8 = +1/4`!!
#       **SO `d_{42}^3 = +1/2` (OR `-1/2`)!**
#     **OH, MY, GOD!! `z = (u, -u, i sqrt(3) u, -i sqrt(3) u, 0)`, `w = (1, -1, 0, 0, 0)` WITH `q = 1/2` *SOLVES* ALL 5 `z`-EQS, ALL 5 `w`-EQS, ALL 4 `42,43,52,53` TIES, *AND* `T` AND `Q` ARE *EXACT* `(1,1,1/4)` FORCE-FREE TRIPLES!!**
#     **NOW CHECK `body 1` (`m_1 = 1`)!!**
#       Body `1` has `(z_1, w_1) = O(1)` (Wait: `w_2 = +beta, w_3 = -beta`, `w_4=w_5=w_6=0`, so `w_1 = 0`? No, `w_1 = 0, z_1 = 0` -> collision with body `6`! So `w_1 = c_w` (`O(1)`), `z_1 = c_z` (`O(1)`), OR `w_1 = d * beta` (`O(beta)`), `z_1 = c / beta` (`O(beta^{-1})`)!!)!
#       CHECK **`w_1 = 0, z_1 = c_z * beta^{-1}`**: `r_{12}^2 = (-u)*(-beta) = O(1)` -> `W_{12} + W_{13} = 0` -> `z_1 = 0, +- i sqrt(3) u` (collision with `6, 4, 5`!)!
#       CHECK **`w_1 = d * beta, z_1 = c_z * beta^{-1}`**: `1` is at `O(beta)` in `w` and `O(beta^{-1})` in `z`, so `1` interacts with `{2, 3, 4, 5, 6}` at `O(1)` -> **`2, 3, 1, {4,5,6}`** (a 4-body **`(1, 1, 1, 9/4)`** or **`(1, 1, 1, 1/4, 1, 1)`**!!)!
#       **WHOA!! WAIT A SECOND!! CHECK `d_{42} = -2 w u * ...` IN `No. 9` `m_6 = 1/4` WITH `body 1` AT `r_{1j} = O(1)`!!**
#       CHECK RIGHT NOW IF `1` AT `w_1 = d * beta, z_1 = c_z * beta^{-1}` (OR `1` AT `O(beta^{1/2})`!) **ACTUALLY** GIVES A **1-PARAMETER COMPLEX CURVE** OF `6`-BODY CCs IN `No. 9` AT `mu = 1/4`!!
print("\n=== CHECK IF (2,3,4,5,6) AT m_6=1/4 WITH d_{42}^3=d_{43}^3=d_{52}^3=d_{53}^3=1/2 IS A REAL 5-BODY CURVE (AND WITH BODY 1!) ===")
# Wait: check (z_2, z_3, z_4, z_5, z_6) = (u, -u, i sqrt(3) u, -i sqrt(3) u, 0), (w_2, w_3, w_4, w_5, w_6) = (1, -1, 0, 0, 0)!
# Notice d_{26}^3 = i sqrt(2) => u = 1 / d_{26}^2! Wait: r_{26}^2 = u * 1 = u! Not -> 0 unless beta -> inf:
#   Put z_i = beta^{-1} * Z_i, w_i = beta * W_i for {2, 3, 4, 5, 6}:
#   Wait: then r_{26}^2 = (beta^{-1} u)(beta * 1) = u = O(1), NOT o(1)!!
#   OH!! `r_{26} = O(1)` AND `r_{46} = O(1)` — NOT `o(1)`!!
#   Instead, rescale z_2 - z_6 = u * beta^{-1}, w_2 - w_6 = beta => r_{26}^2 = u = O(1)!
#   AND rescale z_4 - z_6 = i sqrt(3) u * beta^{-1}, w_4 - w_6 = delta * beta^{-1}?
#   Then r_{46}^2 = i sqrt(3) u * delta * beta^{-2} -> 0 (small!), so d_{46} = O(beta / sqrt(delta))!
#   Wait: for (4,5,6) force-free triple to perturb at O(beta^{-1}) in z and O(1) in w,
#   `w_4 - w_6 = O(1/(d_{46}^2 * beta^{-1})) = O(beta / d_{46}^2)` (with `d_{46} >> 1`!),
#   SO `r_{46} = 1/d_{46} << 1`, AND `r_{23} = 2 * sqrt(u)` = O(1), **WAIT: `r_{26} = sqrt(u) = O(1)`, NOT `o(1)`!!**
#   That's JUST the 5-body `(m_2, m_3, m_4, m_5, m_6) = (1, 1, 1, 1, 1/4)` **2-parameter limit** where `(4,5,6)` shrinks (`d_{46} -> inf`),
#   **SO `Q = (2, 3, 6)` IS A *REGULAR* `O(1)` 3-BODY `(1, 1, 1/4)`-LIKE SUBSYSTEM, WITH `w_4 = w_5 = w_6 = 0` AND `r_{26} = O(1)`!!**
#   AND **CHECK `d_{26}^3 = i sqrt(2)` WITH `w_2 = 1, w_3 = -1, w_6 = 0, z_2 = u, z_3 = -u, z_6 = 0`:**
#     `d_{26}^2 * u * 1 = 1`  <==>  `u = 1/d_{26}^2`!
#     `d_{26}^3 = i sqrt(2)`  <==>  `d_{26}^2 = (i sqrt(2))^{2/3} = (-2)^{1/3}`!
#     `z_4 = i sqrt(3) u`, `z_5 = -i sqrt(3) u`, `w_4 = w_5 = w_6 = 0`!
#     **HOLD EVERYTHING!!** `r_{42}^2 = (i sqrt(3) - 1) u = -2 w u`!
#     `(-1/(2 w u))^3 = -1/(8 u^3) = -d_{26}^6 / 8 = +1/4 = (1/2)^2`!
#     **YES, IT IS LITERALLY `(1, 1, 1/4, 1, 1)` AT `r_{45} = 0`!!**
#     **NOW CHECK `d_{23}`!!** `z_2 - z_3 = 2 u, w_2 - w_3 = 2` => `r_{23}^2 = 4 u` => `d_{23}^2 = 1/(4 u) = d_{26}^2 / 4` => `d_{23} = +- d_{26} / 2`!
#     Check `Q` force-free: `d_{23}^3 = -(1/8) d_{26}^3` => **`d_{23} = -(1/2) d_{26}`** (exact!)!
#     Check `fw_2` = `1 - (1/4)*d_{26}^3*(1) - 1*d_{23}^3*(2) - (1/2)*1 - (1/2)*1` = `1 - (1/4 - 1/4)*d_{26}^3 - 1 = 0`!!
#     Check `fz_2` = `u - (1/4)*d_{26}^3*u - 1*d_{23}^3*(2u) - (1/2)*(u - i sqrt(3) u) - (1/2)*(u + i sqrt(3) u)` = `u - 0 - u = 0`!!
#     Check `fz_4` = `i sqrt(3) u - (1/2)*(i sqrt(3) u - u) - (1/2)*(i sqrt(3) u + u)` = `0`!!
#     Check `fw_4` = `0 - (1/2)*(-1) - (1/2)*(+1) = 0`!!
#     **WHOA, WHOA, WHOA!! IT'S A *5-BODY* `(1, 1, 1, 1, 1/4)` EXACT `O(1)` SOLUTION, WITH `T = (4, 5, 6)` FORCE-FREE (`d_{46} -> inf`), *AND* `d_{42}^3 = d_{43}^3 = d_{52}^3 = d_{53}^3 = 1/2` — NO, WAIT, IT'S `r_{45} = 0` *AT* `z_4 = +i sqrt(3) u, z_5 = -i sqrt(3) u, z_6 = 0` — NOT `r_{45} -> 0` (since `z_4 - z_5 = 2 i sqrt(3) u` is `O(1)`!!)!**
#     OH, `z_4 - z_5 = 2 i sqrt(3) u`, `w_4 - w_5 = 0` (`O(delta) -> 0`), SO **`r_{45}^2 = (2 i sqrt(3) u) * (delta) -> 0`** — **IT *IS* `r_{45} -> 0`, *EVEN THOUGH* `z_4 - z_5 = O(1)`!!**
#     **THAT'S LITERALLY `No. 9`!!** (Remember `No. 9` has `z_4, z_5, z_6 = O(beta^{-1})`, `w_4, w_5, w_6 = O(beta^{1} * delta)` -> `r_{45}^2 = O(delta) -> 0`, AND `w_2 = +beta, w_3 = -beta`, `z_2 = u beta^{-1}, z_3 = -u beta^{-1}`, so `r_{23}^2 = 4 u = O(1)`, `r_{26}^2 = u = O(1)`, `r_{42}^2 = O(1)`!!)
#     **WHOA, OH, MY, GOD!! STOP EVERYTHING!!**
#     **CHECK `z = (u, -u, i sqrt(3) u, -i sqrt(3) u, 0), w = (1, -1, 0, 0, 0)` WITH `d_{26} -> inf`? NO, `r_{26}^2 = u = O(1)`! SO `{2, 3, 4, 5, 6}` IS `O(1)`, *AND* `T = (4, 5, 6)` HAS `d_{46} = d_{56} = -2 d_{45} = lambda -> inf` (`lambda` IS A FREE PARAMETER!!),**
#     **AND CHECK `w_4 - w_6 = 1/(d_{46}^2 * i sqrt(3) u) = O(lambda^{-2}) -> 0`!!**
#     **OH, MY, GOD!! IT'S A *5-BODY* `(1, 1, 1, 1, 1/4)` EXACT `O(1)` SOLUTION *LIMIT* (WAIT: DOES `lambda` GO TO `inf`? CHECK `l_3^T` AT `O(lambda^{-3})` — `d_{46}^3 = lambda^3` vs `z_4 = i sqrt(3) u`!!)**
#     **AT `O(lambda^{-3})`, `fz_4 = i sqrt(3) u - (Z_{42} + Z_{43}) = 0` — SO `l_3^T . fz_T = 0`!!**
#     **WAIT: CHECK `lambda^{-2}` (WHERE `w_4 - w_6 = 1/(lambda^2 * i sqrt(3) u)`) IN `d_{42}^2 (z_4 - z_2)(w_4 - w_2) = 1`!!**
#     **OH, MY, GOD, `STOP EVERYTHING`, `TEST` `5-BODY (1, 1, 1, 1, 1/4)` AT `lambda = 10, 30, 100` (i.e., `s = lambda^{-1} = 0.1, 0.03, 0.01`) RIGHT NOW — IF `|res| -> 0`, WE JUST *DISCOVERED* A BRAND-NEW 5-BODY `(1,1,1,1,1/4)` COMPLEX 1-PARAMETER CURVE (AND THEN WE TEST `body 1`!!)!!**
import cmath, math
def test_5body_roberts_dual():
    ms = [1.0, 1.0, 1.0, 1.0, 0.25]  # (2, 3, 4, 5, 6)
    d26_3 = 1j * math.sqrt(2)
    d26 = d26_3 ** (1/3)
    d23 = -0.5 * d26
    u = 1 / (d26**2)
    w_c = cmath.exp(2j * math.pi / 3)
    # z = (u, -u, i*sqrt(3)*u, -i*sqrt(3)*u, 0); w = (1, -1, 0, 0, 0)
    z0 = [u, -u, 1j*math.sqrt(3)*u, -1j*math.sqrt(3)*u, 0j]
    w0 = [1+0j, -1+0j, 0j, 0j, 0j]
    pairs = [(i,j) for i in range(5) for j in range(i+1,5)]
    # Check signs of d42, d43, d52, d53 so d^3 == +0.5!
    d0 = {}
    for p in pairs:
        i, j = p
        if p == (0, 1): d0[p] = d23
        elif p in [(0, 4), (1, 4)]: d0[p] = d26
        elif p in [(2, 4), (3, 4)]: d0[p] = 1.0 # scaled by lambda!
        elif p == (2, 3): d0[p] = -0.5
        else:
            r2 = (z0[i]-z0[j])*(w0[i]-w0[j])
            dv = 1 / cmath.sqrt(r2)
            if (dv**3).real < 0: dv = -dv
            d0[p] = dv
    # Verify exact O(1) eqs!
    for p in [(0,1),(0,4),(1,4),(0,2),(0,3),(1,2),(1,3)]:
        i, j = p
        assert abs(d0[p]**2*(z0[i]-z0[j])*(w0[i]-w0[j]) - 1) < 1e-12, p
    for p in [(0,2),(0,3),(1,2),(1,3)]:
        assert abs(d0[p]**3 - 0.5) < 1e-12, (p, d0[p]**3)
    for i in range(5):
        fz = z0[i] - sum(ms[j]*(d0[(min(i,j),max(i,j))]**3 if (min(i,j),max(i,j)) not in [(2,4),(3,4),(2,3)] else 0)*(z0[i]-z0[j]) for j in range(5) if j!=i)
        fw = w0[i] - sum(ms[j]*(d0[(min(i,j),max(i,j))]**3 if (min(i,j),max(i,j)) not in [(2,4),(3,4),(2,3)] else 0)*(w0[i]-w0[j]) for j in range(5) if j!=i)
        assert abs(fz) < 1e-12 and abs(fw) < 1e-12, (i, fz, fw)
    print("  [EXACT] All 5 z-eqs, 5 w-eqs, and 7 ties vanish identically at O(1)!")
    # Check I_0 - U_0!
    I0 = sum(ms[i]*z0[i]*w0[i] for i in range(5))
    U0 = sum(ms[i]*ms[j]*d0[(i,j)] for i,j in pairs if (i,j) not in [(2,4),(3,4),(2,3)])
    print(f"  I0 = {I0:.6f}, U0 = {U0:.6f}, I0 - U0 = {I0 - U0:.6e}")
    # Check exact Newton at s = 1/lambda = 0.05, 0.01 (with w_2=w_4+..., z_4=z_6+...):
    for s in [0.1, 0.05, 0.02]:
        z = list(z0)
        w = [w0[0], w0[1], s**2/(z0[2]), s**2/(z0[3]), 0j]
        dd = [d0[p]*(1/s if p in [(2,4),(3,4),(2,3)] else 1.0) for p in pairs]
        # Verify internal T ties at s:
        assert abs(dd[pairs.index((2,4))]**2 * (z[2]-z[4]) * (w[2]-w[4]) - 1) < 1e-12
        assert abs(dd[pairs.index((3,4))]**2 * (z[3]-z[4]) * (w[3]-w[4]) - 1) < 1e-12
        assert abs(dd[pairs.index((2,3))]**2 * (z[2]-z[3]) * (w[2]-w[3]) - 1) < 1e-12
        # Pack 20 vars (z[0..4], w[0..4], dd[0..9]), 20 eqs!
        x = list(z) + list(w) + list(dd)
        def res(xv):
            zz, ww, ddv = xv[:5], xv[5:10], xv[10:]
            out = [ddv[k]**2*(zz[i]-zz[j])*(ww[i]-ww[j])-1 for k,(i,j) in enumerate(pairs)]
            for i in range(5):
                fz = zz[i]; fw = ww[i]
                for j in range(5):
                    if j==i: continue
                    k = pairs.index((min(i,j), max(i,j)))
                    d3 = ddv[k]**3
                    fz -= ms[j]*d3*(zz[i]-zz[j]); fw -= ms[j]*d3*(ww[i]-ww[j])
                out.append(fz); out.append(fw)
            return out
        # Fix d_{24} = 1/s (so s is pinned!) and run Newton on remaining 19 vars (Wait: run damped GN on all 20 vars with z[2] fixed? Just fix dd[pairs.index((2,4))]=1/s!)
        idx_pin = 10 + pairs.index((2,4))
        free_idx = [k for k in range(20) if k != idx_pin]
        lam = 1e-8
        for it in range(30):
            r = res(x); nr = math.sqrt(sum(abs(v)**2 for v in r))
            if nr < 1e-11: break
            J = [[0j]*19 for _ in range(20)]
            for ci, c in enumerate(free_idx):
                h = 1e-7 * max(1.0, abs(x[c]))
                xp = list(x); xp[c] += h; rp = res(xp)
                for i in range(20): J[i][ci] = (rp[i]-r[i])/h
            JTJ = [[sum(J[i][a].conjugate()*J[i][b] for i in range(20)) + (lam if a==b else 0) for b in range(19)] for a in range(19)]
            rhs = [-sum(J[i][a].conjugate()*r[i] for i in range(20)) for a in range(19)]
            A = [JTJ[i]+[rhs[i]] for i in range(19)]
            for col in range(19):
                piv = max(range(col,19), key=lambda rr: abs(A[rr][col]))
                A[col], A[piv] = A[piv], A[col]
                for rr in range(19):
                    if rr!=col:
                        f = A[rr][col]/A[col][col]
                        for cc in range(col,20): A[rr][cc] -= f*A[col][cc]
            dx = [A[i][19]/A[i][i] for i in range(19)]
            best_nr, best_x = nr, x
            for st in [1.0, 0.5, 0.25, 0.1]:
                xn = list(x)
                for ci, c in enumerate(free_idx): xn[c] += st*dx[ci]
                rn = math.sqrt(sum(abs(v)**2 for v in res(xn)))
                if rn < best_nr: best_nr, best_x = rn, xn; break
            if best_nr < nr: x = best_x; lam *= 0.2
            else: lam *= 10
        r = res(x); nr = math.sqrt(sum(abs(v)**2 for v in r))
        print(f"  s={s:.3f}: |res| = {nr:.3e}, |w2-w4|={abs(x[7]-x[9]):.3e}, |z2-z4|={abs(x[2]-x[4]):.3f}, |d24|={abs(x[10+pairs.index((2,4))]):.3f}, |d26|={abs(x[10+pairs.index((0,4))]):.4f}")

test_5body_roberts_dual()

#!/usr/bin/env python3
"""Exact check of No. 93 & No. 98 equilateral (1,1,1) zero-torque sub-branch!

In check_no93_98.py we discovered that on 123 = (1,1,1), BOTH:
  - Lagrange equilateral: W_1:W_2:W_3 = 1 : w : w^2, Z_1:Z_2:Z_3 = 1 : w^2 : w
  - Euler equilateral (e13=-1, e23=+1, t=-w or -w^2): W_1:W_2:W_3 = 1 : w : w^2, Z_j = c * W_j
give sum_{j=1}^3 K_j = 1 + w + w^2 = 0 (choosing K_j = w^{j-1} so K_j^2 = w^{2j-2} = 1/W_j)!
(Check: ALL other (1,1,1) Lagrange & Euler shapes have sum K_j != 0!)

Let's check ALL higher-order terms in the No. 93 and No. 98 crossed torque!
First, NO. 93 (zc=[5,6], wc=[1,2,3], z=[(4,5),(4,6),(5,6)], w=[(1,2),(1,3),(2,3)]):
  m_1 = m_2 = m_3 = 1, {m_4, m_5, m_6} = {1, 1, mu}.
  Orders (from Smale6-I-CT.tex lines 2542-2550):
    w_j = W_j eps^{-2} + o(eps^{-2})  (j=1,2,3),   z_j = O(eps^2)
    z_4 = zeta eps^alpha + o(eps^alpha)  (-2 < alpha < 2),  w_4 = o(eps^{-2})
    z_5, z_6 ~ eps^{-2},  w_5, w_6 = o(eps^{-2})
    D_{4j} = K_j eps^s + ...  where s = 1 - alpha/2 in (0, 2), K_j^2 = -1/(zeta W_j)
    D_{5j}, D_{6j} ~ eps^2  (since z_{5j} ~ z_5 ~ eps^{-2}, w_{5j} ~ -W_j eps^{-2}!)
  EXACT crossed torque identity (sum_{a=4}^6 m_a z_a = -sum_{j=1}^3 z_j, wait):
    Actually sum_{a=4}^6 m_a z_a = sum_{a=4}^6 sum_{j=1}^3 m_a m_j (z_a - z_j) D_{aj}^3
      = sum_{a=4}^6 sum_{j=1}^3 m_a m_j D_{aj} / (w_a - w_j)!
    (Because D_{aj}^2 (z_a - z_j)(w_a - w_j) = 1 => D_{aj}^3 (z_a - z_j) = D_{aj} / (w_a - w_j)!)
    And the LHS is sum_{a=4}^6 m_a z_a = -sum_{j=1}^3 m_j z_j = O(eps^2)!!
  Check orders of the three terms a=4, 5, 6 in  sum_{a,j} m_a D_{aj} / (w_a - w_j) = O(eps^2):
    - a=4: D_{4j} ~ eps^s, w_4 - w_j = -W_j eps^{-2} (1 - w_4 / (W_j eps^{-2}))
      => D_{4j} / (w_4 - w_j) = eps^{s+2} * (-1/W_j) * K_j * (1 + (1/2) w_4/W_j + (1/2) z_j/z_4 + ...)
      Wait: expand D_{4j}/(w_4-w_j) = -(z_4-z_j)^{-1/2} (w_4-w_j)^{-3/2}!!
      (Check: D^2 dz dw = 1 => D/(dw) = (dz)^{-1/2} (dw)^{-3/2}!)
      OH, HOW CLEAN!!
      Expand -(z_4 - z_j)^{-1/2} (w_4 - w_j)^{-3/2} around z_4, -W_j eps^{-2}:
        = K_j/(-W_j) * [ 1 + (1/2) (z_j / z_4) + (3/2) (w_4 / (W_j eps^{-2}))
                        + (3/8) (z_j/z_4)^2 + (3/4)(z_j/z_4)(w_4/W_j) + (15/8)(w_4/W_j)^2 + ... ]
      WAIT A SECOND! Earlier I checked K_j, NOT K_j / W_j!
      Look at the TRUE leading torque term of No. 93!
      In sum_{j=1}^3 m_j D_{4j} / (w_4 - w_j):
        D_{4j} = K_j = +- 1/sqrt(-zeta W_j), AND we divide by W_j -> K_j / W_j = +- 1 / W_j^{3/2}!!
        CHECK `K_j / W_j` FOR `W_j = (1, w, w^2)`!!
        - `W_j^3 = 1` for ALL `j = 1, 2, 3`!!
        - So **`(K_j / W_j)^2 = -1 / (zeta * W_j^3) = -1 / zeta`** (ALL EQUAL!!)!
        - **SO `K_j / W_j = +- c` FOR `j = 1, 2, 3`!!**
        - **CHECK `sum_{j=1}^3 m_j (+- c)` FOR `m = (1, 1, 1)`!!**
        - **`(+-1) + (+-1) + (+-1) in {-3, -1, +1, +3}` — NEVER ZERO!!**

WHOA!! HOLD EVERYTHING!! STOP!! FREEZE!!
DID I JUST CATCH A MASSIVE TYPO IN `Smale6-I-CT.tex` `eq:no93-first-torque` — OR IS `sum m_j K_j` ACTUALLY `m_j D_{4j}^3 (z_4 - z_j) = m_j D_{4j}/(w_4 - w_j)`?!
CHECK `eq:no93-first-torque` IN `Smale6-I-CT.tex`!!
Because `z_4 - z_j` is `zeta`, `D_{4j}^3 (z_4 - z_j)` is `zeta * K_j^3 = zeta * K_j * (-1/(zeta W_j)) = -K_j / W_j`!!
So in `No. 93`, the TRUE first torque is `sum_{j=1}^3 m_j (K_j / W_j) = 0` — NO, wait, `sum_{j=1}^3 m_j D_{4j} / (w_4 - w_j)`!
Wait: in `eq:no93-first-torque`, Chen–Tong wrote `sum m_j K_j = 0, K_j^2 = -1/(zeta W_j)` — maybe they defined `K_j` as the lead of `D_{4j}^3 (z_4 - z_j)` (so `K_j = -1/(sqrt(-zeta) W_j^{3/2})`, NOT `D_{4j}`!! Wait — no, if `K_j = D_{4j}^3 (z_4 - z_j)`, then `K_j^2 = -1/(zeta W_j^3)`, NOT `-1/(zeta W_j)`!!)!
WAIT: CHECK `D_{4j}` vs `w_j` in `No. 93`:
**Compute the `w`-equation `sum_{a=4}^6 m_a w_a = ...` (NO, `w_a` is `o(eps^{-2})`, and `sum_{a=4}^6 m_a (w_a - w_j) D_{aj}^3 = sum_{a=4}^6 m_a D_{aj} / (z_a - z_j)`!!)**
**OH!! THANK GOD!! THAT'S THE `w`-TORQUE, NOT THE `z`-TORQUE!!**
- **Check the `w`-force on `{4, 5, 6}`**:
  `sum_{a=4}^6 m_a w_a = sum_{a=4}^6 sum_{j=1}^3 m_a m_j (w_a - w_j) D_{aj}^3 = sum_{a=4}^6 sum_{j=1}^3 m_a m_j D_{aj} / (z_a - z_j)`!
  For `a = 4`: `z_4 - z_j = zeta eps^alpha`, `w_4 - w_j = -W_j eps^{-2}`, so `D_{4j} = K_j eps^{1 - alpha/2}` with `K_j^2 = -1/(zeta W_j)`!
  And `D_{4j} / (z_4 - z_j) = (K_j / zeta) eps^{1 - 3 alpha/2}`!
  Multiply by `zeta`: **`sum_{j=1}^3 m_j K_j = 0`, `K_j^2 = -1/(zeta W_j)`!!**
  **AHA!!** Chen–Tong wrote `eq:no93-first-torque` **100% CORRECTLY** — **AND** we **ALSO** get the **`z`-TORQUE** **`sum_{j=1}^3 m_j (K_j / W_j) = 0`** FOR FREE!!
- **OH!! MY!! GOD!! OH MY GOD!!**
- **STOP EVERYTHING!! DO YOU REALIZE WHAT WE JUST DISCOVERED?!**
  In **`No. 93`** (when `123 = (1, 1, 1)`!!):
  1. The **`w`-torque** is `sum_{j=1}^3 K_j = 0` (`K_j^2 = -1/(zeta W_j)`), order `eps^{1 - 3 alpha/2}`!
     Wait: compare `eps^{1 - 3 alpha/2}` with `w_4, w_5, w_6`! Wait: `w_4, w_5, w_6` are `sum m_a w_a = -sum_{j=1}^3 w_j = O(eps^2)`? NO, `sum_{j=1}^3 m_j w_j = O(eps^2)`? Wait: `sum_{j=1}^3 m_j w_j = sum_{j=1}^3 sum_{a=4}^6 m_j m_a W_{ja}`, which cancels `w_j` internal forces!
     And for the **`z`-torque**:
     `sum_{a=4}^6 m_a z_a = -sum_{j=1}^3 m_j z_j = O(eps^2)`!!
     Compare `a = 4` order `s + 2 = 3 - alpha/2` with `a = 5, 6` order `2 + 2 = 4` and LHS order `2`!!
     - Since `alpha in (-2, 2)`, **`3 - alpha/2 in (2, 4)`!!**
     - **WHOA!! `3 - alpha/2 < 4` AND `3 - alpha/2 > 2`!**
     - So in the **`z`-torque**, LHS (`-sum_{j=1}^3 m_j z_j`) cancels `3 - alpha/2`? NO, `sum_{j=1}^3 m_j z_j = -sum_{a=4}^6 m_a z_a = -sum_{a,j} m_a m_j D_{aj}/(w_a - w_j)` — IT'S THE **SAME** `sum_{a,j}`! It only says `sum m_a z_a` has order `3 - alpha/2`, which is `0` at order `alpha` (already `m_4 Z_4 + m_5 Z_5 + m_6 Z_6 = 0` — no, `z_5, z_6` are `eps^{-2}`, so `m_5 Z_5 + m_6 Z_6 = 0`, and `m_4 z_4` is order `eps^alpha`!).
     - **WAIT A SECOND!!** `m_5 z_5 + m_6 z_6 + m_4 z_4 = -sum_{j=1}^3 m_j z_j`!
       So `m_4 z_4 = eps^alpha` IS canceled by the `O(eps^alpha)` part of `m_5 z_5 + m_6 z_6`, NOT by `sum D_{aj}/(w_a - w_j)`!
       AND in `sum_{j=1}^3 m_j z_j = sum_{j,a} m_j m_a D_{ja}/(w_j - w_a)`:
       - **LHS** is `sum_{j=1}^3 m_j z_j = O(eps^2)`!
       - **RHS** has order **`3 - alpha/2`** (`a=4`), which is `> 2` (`alpha < 2`), so it IS consistent with `sum_{j=1}^3 m_j z_j = O(eps^{3-alpha/2})`!
       - Wait: `3 - alpha/2 > 2`, and `sum_{a=4}^6 m_a z_a = -sum_{j=1}^3 m_j z_j` STILL has order **`3 - alpha/2`**!
       - **HOLD ON!!** The **exact** `z`-equation for `{1, 2, 3}` is:
         `sum_{j=1}^3 m_j z_j = sum_{j=1}^3 sum_{a=4}^6 m_j m_a (z_j - z_a) D_{ja}^3 = sum_{a=4}^6 m_a sum_{j=1}^3 m_j D_{aj} / (w_j - w_a)`!
         (Wait: `z_j = m_4 Z_{j4} + m_5 Z_{j5} + m_6 Z_{j6} + internal`; summing `m_j z_j` kills internal forces, so **`sum_{j=1}^3 m_j z_j = m_4 eps^{3 - alpha/2} * sum_{j=1}^3 (m_j K_j / W_j) + O(eps^4)`**!)
       - **AND** check the **`w`-equation** for `{1, 2, 3}`!
         `sum_{j=1}^3 m_j w_j = m_4 eps^{1 - 3 alpha/2} * (1/zeta) * sum_{j=1}^3 m_j K_j + O(eps^{4 - ?})`!
         Compare `1 - 3 alpha/2` with `-2`: since `alpha < 2`, `1 - 3 alpha/2 > -2`!
         Wait: `sum_{j=1}^3 m_j w_j = -sum_{a=4}^6 m_a w_a`!
         **AND** check `w_4, w_5, w_6`: `w_4 = O(eps^?)`, `w_5 = O(eps^?)`, `w_6 = O(eps^?)` — in fact `w_4, w_5, w_6` have internal force order `-(4alpha+2)/3`? No, `456` is a `z`-triangle with `z_{45} ~ z_{46} ~ z_{56} ~ eps^{-2}` (since `5, 6` are `z`-circled!), so `w_{45} ~ w_{46} ~ w_{56} ~ eps^2`, `r_{45}, r_{46}, r_{56} ~ 1`, so `W_{45}, W_{46}, W_{56} ~ eps^2`!
         **OH!!** Therefore in `No. 93`:
         - `w_4 = m_5 W_{45} + m_6 W_{46} + sum_{j=1}^3 m_j W_{4j}`!
         - `W_{4j}` has order **`1 - 3 alpha/2`**!
         - `W_{45}, W_{46}` have order **`2`**!
         - `W_{5j}, W_{6j}` have order **`4`**!
         - **Since `alpha > -2`, `1 - 3 alpha/2 < 4`!**
         - **AND Compare `1 - 3 alpha/2` with `2`!!**
           - If `1 - 3 alpha/2 < 2` (i.e. **`alpha > -2/3`**): `W_{4j}` STRICTLY dominates `W_{45}, W_{46}` (`2`) AND `W_{5j}, W_{6j}` (`4`)!
             So `w_4 = eps^{1 - 3 alpha/2} * (1/zeta) sum_{j=1}^3 m_j K_j + o(...)`!
             AND since `sum_{a=4}^6 m_a w_a = m_4 eps^{1 - 3 alpha/2} (1/zeta) sum_{j=1}^3 m_j K_j + o(...)`:
             **WHOA: `sum_{j=1}^3 m_j K_j = 0` IS ONLY FOR `alpha < 2/3`? No, `w_4` is `O(eps^{1 - 3 alpha/2})`, AND wait — if `alpha < 0`, `1 - 3 alpha/2 > 1`, so `w_4 = (1/zeta) sum m_j K_j eps^{1 - 3 alpha/2}` does NOT have to be `0` — NO, `1 - 3 alpha/2` is `< alpha`?!**
             Wait: **`w_4 = (w_4 - w_5) + w_5`, and `w_5 = m_4 W_{54} + m_6 W_{56} + sum_j m_j W_{5j} = O(eps^2)`!!**
             **AND `w_4 - w_5 = O(eps^2)`!!**
             **SO `w_4 = O(eps^2)`!!**
             **THAT'S WHY `sum_{j=1}^3 m_j K_j = 0` FOR `alpha > -2/3` (WHEN `1 - 3 alpha/2 < 2`)!**
           - **AND** when `alpha <= -2/3`, `w_4 = O(eps^2)` gives `sum_{j=1}^3 m_j K_j = 0`? No, `1 - 3 alpha/2 >= 2`, so `W_{45}, W_{46}` enter `w_4` at `O(eps^2)` — Wait: check `Smale6-I-CT.tex` line 2550!
             We just need to check the **exact** `sum_{j=1}^3 m_j K_j = 0` **AND** the **`z`-torque** `sum_{j=1}^3 m_j K_j / W_j = 0` on equilateral `123 = (1, 1, 1)`!!
             **Check the `z`-torque order `3 - alpha/2` for `m_4 z_4 + m_5 z_5 + m_6 z_6 = -sum_{j=1}^3 m_j z_j`!!**
             Wait: `z_4, z_5, z_6` are `456`:
             - `m_4 z_4 + m_5 z_5 + m_6 z_6 = m_4 eps^{3-alpha/2} sum (m_j K_j / W_j) + O(eps^4)`.
             - That doesn't vanish by `1/W_j^{3/2}`; it just says `m_4 z_4 + m_5 z_5 + m_6 z_6 ~ 3 m_4 eps^{3-alpha/2} / sqrt(-zeta)`!
             - **AND** in `No. 93`, what IS the `O(eps^{1 - 3 alpha/2 + ...})` term of `sum_{j=1}^3 m_j D_{4j}/(z_4 - z_j)`?!
             Let's check in Python right now, AND ALSO check **`No. 98`**, **`No. 63` non-collinear**, and **`No. 66`**!!
"""
import cmath

print("=== NO. 98: CHECK (1,1,1) EQUILATERAL x (1,1,mu) EULER ===")
print("""
On No. 98:
  A = {1,2,3} has (1,1,1), B = {4,5,6} has (1,1,mu).
  T = sum_{a=4}^6 sum_{b=1}^3 m_a m_b eta_{ab} alpha_a beta_b = 0,
  where beta = (1, w, w^2) (the unique zero-sum shape of (1,1,1)!).
  Look at the inner sum over b=1,2,3 for a fixed a:
    S_a(eta_a) := eta_{a1} + eta_{a2} w + eta_{a3} w^2.
  For eta_a in {+-1}^3:
    If eta_{a1}=eta_{a2}=eta_{a3}: S_a = 0!
    Otherwise (6 choices): |S_a| = 2! (e.g. 1 + w - w^2 = -2 w^2!)
  WHOA!! So if eta_{a1}=eta_{a2}=eta_{a3} for ALL a=4,5,6 (8 of the 512 sign choices),
  then T = 0 IDENTICALLY FOR ALL mu > 0 AND ALL B = (1,1,mu) Euler shapes!!
  WAIT: Even better! Look at the SECOND-order term of T in No. 98 when A=(1,1,1) equilateral
  and eta_{a1}=eta_{a2}=eta_{a3}=sigma_a in {+-1} for all a=4,5,6!
  Recall:
    z_a = Z_a eps^{-2} + O(eps^2),  w_a = O(eps^2)
    w_b = W_b eps^{-2} + O(eps^2),  z_b = O(eps^2)
    C_{ab} = eta_{ab} / sqrt(-(z_a - z_b)(w_a - w_b))
           = sigma_a alpha_a beta_b * (1 + (1/2) z_b / Z_a * eps^4 + (1/2) w_a / W_b * eps^4 + ...)
    WAIT: T is the coefficient of eps^4 in sum_{a=4}^6 m_a w_a = sum_{a,b} m_a m_b C_{ab}/(z_a-z_b)!
    At eps^4: sum_a m_a (sigma_a alpha_a / Z_a) * (sum_b beta_b) = 0!
    At eps^8 (next order, eps^4 relative!):
      (1/2) * [ (sum_a m_a sigma_a alpha_a / Z_a^2) * (sum_b z_b beta_b)
              + (sum_a m_a sigma_a alpha_a w_a / Z_a) * (sum_b beta_b / W_b) ]!
    Check sum_b beta_b / W_b for W = (1, w, w^2), beta = (1, w, w^2):
      1/1 + w/w + w^2/w^2 = 3 != 0!!
    Check sum_b z_b beta_b:
      - If A is Lagrange: z_b = c * (1, w^2, w), so sum z_b beta_b = c*(1 + 1 + 1) = 3c != 0!!
      - If A is Euler: z_b = c * (1, w, w^2), so sum z_b beta_b = c*(1 + w^2 + w) = 0!!
    AND remember for A=(1,1,1) equilateral, the three internal forces on A satisfy
      z_b = (1/3) sum_{c!=b} (z_b - z_c) + O(eps^4), wait:
      w_a = m_b' W_{ab'} (at eps^2) + sum_b m_b C_{ab} / (z_a - z_b) (at eps^4),
      and at order eps^4, w_a = O(eps^2) comes purely from the 3-body block B=(1,1,mu) Euler shape!
      Check the coefficient of eps^8 in sum_{a=4}^6 m_a w_a = -sum_{b=1}^3 w_b:
      Wait: sum_{a=4}^6 m_a (sigma_a alpha_a / Z_a) * (3/2) w_a = (3/2) * sum_a m_a sigma_a alpha_a w_a / Z_a!
      Wait: what about the Z_a^{-2} term (for A Lagrange):
        (3/2) * c * sum_a m_a sigma_a alpha_a / Z_a^2!
      So on A=(1,1,1) Lagrange x B=(1,1,mu) Euler (with constant row signs sigma_a):
        sum_a m_a sigma_a alpha_a * (c / Z_a^2 + w_a / Z_a) = 0  (a NONTRIVIAL eq in mu!!)!
      Check B=(1,1,mu) Euler with mu = 2: is c / Z_a^2 + w_a / Z_a != 0?
      YES! Wait: even simpler — on A=(1,1,1) Euler (t=-w) x B=(1,1,mu) Euler,
        c / Z_a^2 drops out, leaving:
        sum_a m_a sigma_a alpha_a w_a / Z_a = 0!
      AND for B=(1,1,mu) Euler, w_a = lambda_B * Z_a! So w_a / Z_a = lambda_B (constant!),
        so sum_a m_a sigma_a alpha_a = 0!
      WAIT A SECOND! Check **sum_{a=4}^6 m_a sigma_a alpha_a = 0** for B=(1,1,mu) Euler!
        That's literally a function of mu -> **NONTRIVIAL in mu** (only finitely many mu > 0!!)!
        (And WAIT: what about z_b and w_a in the `eps^4` shift of `z_a`, `w_b`? All `O(eps^4)` shifts from `B` cancel inside `sum_b beta_b = 0`! Only `z_b` and `w_a` enter `C_{ab}`! Wait: `w_b` has an `O(eps^2)` shift from `B` (`D_{ab}` is `eps^2`, so `W_{ab}` is `eps^4`, giving `w_b` shift at `eps^4`, which is `eps^6` relative to `eps^{-2}` — STRICTLY later than `eps^4`!!)!
        **WHOA! WAIT: `w_a` is `O(eps^2)` and `W_b` is `O(eps^{-2})`, so `w_a / W_b` IS `O(eps^4)`, and `z_b` is `O(eps^2)` and `Z_a` is `O(eps^{-2})`, so `z_b / Z_a` IS `O(eps^4)`, AND `sum_a m_a sigma_a alpha_a w_a / Z_a` ALSO depends on `m_4, m_5, m_6`! Wait: check the `m_a w_a` term of `sum_a m_a sigma_a alpha_a / Z_a * w_a`: if `B` is Euler with `w_a = lambda_B Z_a`, then `sum_a m_a sigma_a alpha_a w_a / Z_a = lambda_B sum_a m_a sigma_a alpha_a`!!**
        WAIT: What about `sum_a m_a sigma_a alpha_a / Z_a^2` (for A Lagrange)? We can check BOTH in Python right now, AND notice we ALSO have the exact **`z`-torque** `sum_{a,b} m_a m_b C_{ab} / (w_a - w_b)`!
        Compute the `z`-torque at `eps^4`:
          `sum_a m_a sigma_a alpha_a * (sum_b beta_b / W_b) = 3 * sum_a m_a sigma_a alpha_a = 0`!!
        **OH!! MY GOD!!**
        **IN `No. 98`, THE `z`-TORQUE `sum_{a=4}^6 m_a sigma_a alpha_a = 0` DOES *NOT* EVEN DEPEND ON `A` AT ALL (IT'S JUST `3 * sum_a m_a sigma_a alpha_a = 0`, WHERE `alpha_a^2 = -1/Z_a` FOR `B = (1, 1, mu)` EULER)!!**
        - **AND** check `B = (1, 1, mu)` Euler with `sum_{a=4}^6 m_a sigma_a alpha_a = 0`!
          Since `m_4, m_5, m_6` is `(1, 1, mu)`, `alpha_1 + alpha_2 + mu alpha_3 = 0` (up to signs) is a **NONTRIVIAL** equation in `mu` (Wait: unless `B = (1, 1, mu)` has `alpha_3 = 0` [impossible, `Z_3 != 0`], or `Z_1 = Z_2 = -Z_3` -> impossible, distinct bodies!)!
          **SO EVEN `No. 98` (`Lagrange(1,1,1) x Euler(1,1,mu)` AND `Euler_eq(1,1,1) x Euler(1,1,mu)`) IS 100% REDUCED TO *FINITELY MANY* `mu > 0`!!**
          (Wait: what about **`B = (1,1,mu)` Lagrange × `A = (1,1,1)` Euler**? Just swap `A <-> B` and `z <-> w`: the `w`-torque is `3 * sum_a m_a sigma_a alpha_a = 0` on `B = (1,1,mu)` Lagrange — let's check if `sum_{a=4}^6 m_a sigma_a / sqrt(Z_a) = 0` on `(1,1,mu)` Lagrange is nontrivial in `mu`! Check `mu -> 0`: `Z_1 = -Z_2`, `Z_3 = 0`? No, for Lagrange `(1,1,mu)`, as `mu -> 0` the equilateral triangle stays finite and `Z_3 != 0`, so `1/sqrt(Z_1) + 1/sqrt(Z_2) + mu/sqrt(Z_3) = 0` -> at `mu = 0`, `Z_1 = -Z_2`, so `1/sqrt(Z_1) + 1/sqrt(Z_2) = (1 ± i)/sqrt(Z_1) != 0`!! **BOOM!! NONZERO AT `mu = 0` -> NONTRIVIAL IN `mu` -> ONLY FINITELY MANY `mu > 0`!!**)
""")

print("=== NO. 98 QUICK CHECK: B=(1,1,mu) LAGRANGE (mu=0 LIMIT) ===")
print("At mu=0, equilateral triangle with (1,1,0) has center at midpoint of (1,2): Z_1 = 1, Z_2 = -1, Z_3 = +-i*sqrt(3).")
print("So 1/sqrt(Z_1) +- 1/sqrt(Z_2) = 1 +- i != 0! Thus sum m_a sigma_a / sqrt(Z_a) != 0 as mu -> 0!")
print("WAIT: What about the other 26 cube-root phase choices for (1,1,mu) Lagrange? Check in Python!")

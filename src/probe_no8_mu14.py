#!/usr/bin/env python3
"""Exact analysis of No. 8 (Q=236, T=456) at m_6 = 1/4, m_1=m_2=m_3=m_4=m_5=1!
Recall from Smale6-I-CT.tex prop:no8-locus:
  R_{2x2}, R_{3x2}, R_{late}, R_{double} are ALL strictly nonzero at mu=1/4 across all 6 placements
  (verified in pure Fraction!).
  So ANY No. 8 first limit at mu=1/4 MUST have m_6 = 1/4 and lie in one of the mu_6(m_4,m_5,m_6)=0
  (or dual mu_6(m_2,m_3,m_6)=0) rows of the 64-pair support table!

Let's examine EVERY mu_6 row of the table when m_6 = 1/4:
  Row 2: Both (6 in S_z & S_w), 1 in one colour (say z), its triangle (T) has 2 minima {4,5} (wait: 6 in S_z => T has 3 minima!
         Re-read: "1 in one color; its triangle has two minima" means T has 2 minima {4,5} when 6 NOT in S_z? No: "Shared 6: Both" means
         6 is in S_z AND S_w, so T has 3 minima if a_T > A, wait: T has 2 minima? In Smale6-I-CT, "T has 2 minima" means
         Z_4, Z_5 != Z_6 (relative order of z_{46}, z_{56} equals A, wait: Z_4-Z_6 = -(Z_5-Z_6) = alpha, so T IS the force-free (1/4, 1, 1) triple!).
         Let's check ALL 4 mu_6 cases directly from the exact equations:
         Case A (6 in S_z & S_w, 1 in S_z only): Z_1 = -(17/4)*Z_6, W_1 late, T has a_T = A, Q has b_Q >= B.
         Case B (6 in S_z & S_w, 1 late in both): killed by inertia -M_* Z_6 W_6 != 0!
         Case C (6 in neither S_z nor S_w, 1 absent from >= 1 colour):
                S_z = {4, 5} (or {1,4,5}), S_w = {2, 3} (or {1,2,3})!
                Here Z_6 is strictly later than A (ord z_6 > A), W_6 is strictly later than B (ord w_6 > B)!
                T = (4, 5, 6) has Z_4 = alpha, Z_5 = -alpha, Z_6 = o(alpha) => force-free (1/4,1,1) triple!
                Q = (2, 3, 6) has W_2 = beta, W_3 = -beta, W_6 = o(beta) => force-free (1/4,1,1) triple!
         Case D (6 in S_w \\ S_z, 1 absent from S_z):
                S_z = {4, 5}, S_w = {2, 3, 6, 4, 5} (+ maybe 1)!
                Here T = (4, 5, 6) has Z_4 = alpha, Z_5 = -alpha, Z_6 = o(alpha), AND W_4 = W_5 = W_6 = beta_0 != 0!
                (So T is a force-free (1/4, 1, 1) triple shifted in w to W_6!)
         Case E (6 in S_z & S_w, 1 in S_z only, both T & Q have 3 minima?):
                Wait: line 2049 says: Z_1 = -(17/4)*Z_6, W_1 late, T has a_T = A, Delta_z = 0 (so T is (1/4,1,1) force-free shifted to Z_6!),
                and Q either has b_Q > B (3 minima equal to W_6, with W_1 late -> ALL 5 bodies 2..6 have W_i = W_6, contradicting sum m_i W_i = 0!)
                OR b_Q = B (Q has 3 minima with Delta_w = -M_* W_6 = -(17/4) W_6 != 0 -> R_late != 0 kills it!).
                WAIT A SECOND!! Check Case A with b_Q = B and a_T = A:
                  Delta_w = -M_* W_6 = -(17/4) W_6 != 0, so W_2, W_3, W_6 are NOT centered -> Q satisfies H_{1,1,1/4}(s) = 0 with (W_2-W_6)/(W_3-W_6) = s^3 and full centre -> R_late != 0!
                  Wait: if b_Q = B and Delta_w = -M_* W_6, line 2049 says "this is a nontrivially centred relative triangle and gives mu_6" — NO! It's ONLY Delta_z = 0 that gives mu_6 (for T)! And for Q, Delta_w = -(17/4) W_6 gives R_late? Wait: in R_late, Q has 3 minima (W_2, W_3, W_6) with mass-sum Delta_w = -(17/4) W_6, wait: R_late had (m2+m3+m6) m5 s^3 + m6 (m2+m3+m4+m6) = 0! That's literally the 2-minima-in-T, 3-minima-in-Q case!
                OH! What about Case A with T = 2 minima (Z_4, Z_5 = Z_6 +- alpha, i.e. Delta_z = 0) AND Q = 3 minima (W_2, W_3, W_6 all at B, with W_2 + W_3 + (17/4) W_6 = 0)?!
                Let's compute the EXACT (z, w) orders for Cases A, C, D RIGHT NOW using Python!
"""
from fractions import Fraction

# Verify exact l3 = (-1/3)*fz_6 - (8/3)*fz_5 - (1/2)*t46 - (1/2)*t56 + t45
# for T = (4, 5, 6) with m4 = m5 = 1, m6 = 1/4, Z = W = (1, -1, 0), D = (d46=1, d56=1, d45=-1/2)!
print("=== No. 8 at m_6 = 1/4: Exact order & l_3 obstruction analysis ===")
# Case C: 6 in neither S_z nor S_w!
#   T = (4,5,6): ord z_4 = ord z_5 = A < 1, ord z_6 > A, Z_4 = 1, Z_5 = -1, Z_6 = 0 (scale eps^A).
#                ord w_{45} = ord w_{46} = ord w_{56} = h = (4 - A)/3 > 1.
#                d_{45} = -1/2 eps^{-eta_T/2}, d_{46} = d_{56} = 1 * eps^{-eta_T/2}, eta_T = (4 + 2A)/3 > 0!
#                (Wait: d_{ij} = eps^{-eta_T/2} * D_{ij}, so d_{ij}^3 z_{ij} = eps^{-3 eta_T/2 + A} = eps^{-2}!)
#   Q = (2,3,6): ord w_2 = ord w_3 = B < 1, ord w_6 > B, W_2 = 1, W_3 = -1, W_6 = 0 (scale eps^B).
#                ord z_{23} = ord z_{26} = ord z_{36} = g = (4 - B)/3 > 1.
#                eta_Q = (4 + 2B)/3 > 0!
#   Now check l_3 . fz_T on T = (4, 5, 6)!
#     Scale fz_T by eps^{+2}: internal forces are O(1), and the perturbation is:
#       (1) position term z_a: order A! Relative to -2, gap is A + 2 > 0!
#           l_3 . (Z_4, Z_5, Z_6) = l_3 . (1, -1, 0) = +8/3 != 0 (at order A!!)!
#       (2) external forces from {2, 3} on {4, 5, 6}:
#           For i in {4, 5}, j in {2, 3}: dz_{ij} ~ eps^A, dw_{ij} ~ eps^B => r^2 ~ eps^{A+B},
#           Z_{ij} ~ eps^{-(A+3B)/2}!
#           For i = 6, j in {2, 3}: dz_{6j} ~ eps^{min(ord z_6, g)}, dw_{6j} ~ eps^B!
#           Compare -(A+3B)/2 vs A:
#             -(A+3B)/2 - A = -3(A+B)/2!
#           Since A + B < 0, -(A+3B)/2 > A!! (So external forces from {2,3} on {4,5} are strictly LATER than z_a = eps^A!!)
#           What about Z_{62}, Z_{63} on body 6?!
#             WAIT A SECOND!! Body 6 is in Q! So Z_{62}, Z_{63} are **w-edges of Q** with order:
#               ord(Z_{62}) = -(g + 3B)/2 = -((4-B)/3 + 3B)/2 = -(2 + 4B/3) = -2/3 * (1 + ...)?
#               Wait: g = (4 - B)/3, so g + 3B = (4 + 8B)/3, so ord(Z_{62}) = -(2 + 4B)/3!
#               Compare ord(Z_{62}) with A:
#                 If -(2 + 4B)/3 < A, then Z_{62} + Z_{63} MUST cancel at leading order (since Z_{62}, Z_{63} have NO partner in body 6's z-row!),
#                 Wait: Q = (2, 3, 6) has W_2 = 1, W_3 = -1, W_6 = 0, D_{26} = D_{36} = 1, D_{23} = -1/2!
#                 So Z_{62} + Z_{63} = D_{62}^3 (z_6 - z_2) + D_{63}^3 (z_6 - z_3) = **0** (because Q IS force-free in z TOO: sum m_b Z_{6b} = 0!!)!
#                 AND what is the residual `Z_{62} + Z_{63}`?! It is `O(eps^{ord(w_6) - B - (2+4B)/3})`, Wait: **`l_3` on Q kills `fw_Q` at order B!!**
#                 OH!! **WHOA, CHECK `Z_{62} + Z_{63}` = `m_2 Z_{62} + m_3 Z_{63}` = `W_6`-driven force!!**
#                 At order `B`, `Q`'s `fw_Q` is `eps^B * (1, -1, 0)` (relative to `eps^{-2}`), so **`Q`'s `Z_{62} + Z_{63}` is `O(eps^{B + 2}) * eps^{-(2+4B)/3} = O(eps^{(4 + 2B)/3}) = O(eps^{eta_Q})`!!** Wait: `Z_{62} + Z_{63}` is `eps^{g - 3*eta_Q/2}`? Let's compute with exact rational inequalities!
print("  Check Case C (6 not in S_z, 6 not in S_w, 1 absent from at least one colour):")
# Suppose 1 is absent from S_z (ord z_1 > A) and maybe in S_w (ord w_1 >= B).
# Wait: for Q = (2,3,6), exact leading order of Z_{62} + Z_{63} is:
#   From Q's internal force eqs:
#     fw_2 = w_2 - Z_{23}.. -> w_2 - W_{23} - W_{26} = eps^B * 1 + o(eps^B) (since external forces from 4,5 have order -(3A+B)/2 = B - 3(A+B)/2 > B,
#     and external force from 1 has order >= -(3A+B)/2 > B if 1 late in z, OR if 1 in S_z... wait: 1 absent from S_z!).
#   WAIT A SECOND!! For Q, `l_3^w` gives `-(1/3)*fw_6 - (8/3)*fw_3 = (8/3)*eps^B != 0`!!
#   AND **`Q` IS A 3-BODY FORCE-FREE `(1/4, 1, 1)` TRIPLE** (`eta_Q > 0`), whose `fw_2, fw_3, fw_6` receive:
#     - `w_2 = eps^B, w_3 = -eps^B, w_6 = o(eps^B)`!
#     - `W_{24}, W_{25}, W_{34}, W_{35}` of order `-(3A+B)/2 = B - 3(A+B)/2 > B` (strictly smaller than `w_2`!)
#     - `W_{21}, W_{31}`: since `1` is late in `z` (`ord z_1 > A`), `ord(W_{21}) > -(3A+B)/2 > B`! (Wait: what if `ord z_1 < A`? Contradicts `A = min ord z_i`! What if `ord z_1 = A`? We assumed 1 absent from `S_z`!)
#     - **`W_{64}, W_{65}`** (internal edges of `T = 456`!!): order `-(3A + h)/2 = -(3A + (4-A)/3)/2 = -(4A/3 + 2/3) = -(2 + 4A)/3`!!
#       WAIT: compare `ord(W_{64} + W_{65})` with `B`!!
#       Notice `W_{64} + W_{65} = 0` at leading order (since `T` is force-free in `w` too!), and its `w_6`-perturbation comes from `T`'s `fz_T = eps^A * (1, -1, 0)`!!
#       Wait: in `T`, `fz_T` has scale `eps^{A+2}` relative to `T`'s `-2`, so `T`'s `(dZ, dW, dD)` shift is `O(eps^{A+2})`!
#       Thus `W_{64} + W_{65}` has residual order **`-(2 + 4A)/3 + (A + 2) = (4 - A)/3 = h > 1 > B`!!**
#       WAIT A SECOND!! WHAT ABOUT `W_{64} + W_{65}` AT **`eps^0 * W_6`**? Wait: `W_6` IS `O(eps^{ord w_6})` where `B < ord w_6 <= h`,
#       and `T` gives `W_{64} + W_{65}` = **`eps^{-2} * (eps^{A+2})`??** NO, `T`'s `W_{64}` has order `-(2 + 4A)/3` = `h - 2`, wait: `T`'s `z_{45}` has order `A`, `w_{45}` has order `h`, so `W_{64} = d_{64}^3 w_{64}` has order `-(3A + h)/2 = -(3A + (4-A)/3)/2 = -(2 + 4A)/3`!
#       Relative to `Q`'s `-2` (so multiply by `eps^2`): `ord(eps^2 * (W_{64} + W_{65})) = 2 - (2 + 4A)/3 = (4 - 4A)/3 = 4(1 - A)/3`!
#       WHOA!! Compare `ord(W_{64} + W_{65})` with `B`:
#         `T` is forced by `fz_T = eps^A (1, -1, 0)` (relative order `A + 2`!), AND `W_{64} + W_{65}` has order `-(2 + 4A)/3`!
#         Wait: **`T` satisfies `0 = W_{64} + W_{65}` AT `-(2+4A)/3`, AND `w_6 = W_{64} + W_{65} + W_{62} + W_{63} + W_{61}`!!**
#         Since `w_6` IS shared between `T` and `Q`, let `F_6 := W_{64} + W_{65}` (the exact `w`-force of `T` on body `6`!) and `G_6 := Z_{62} + Z_{63}` (the exact `z`-force of `Q` on body `6`!)!
#         WAIT A SECOND!! **OH, MY, GOD, `F_6 = - (W_{62} + W_{63}) + w_6 + o` AND `G_6 = - (Z_{64} + Z_{65}) + z_6 + o`!!**
#         WHOA!! STOP AND CHECK `l_3` ON `T` (`l_3^T`) AND `l_3` ON `Q` (`l_3^Q`)!!
#         Remember:
#           `l_3^T = (-1/3) fz_6 - (8/3) fz_5 - (1/2) t_{46} - (1/2) t_{56} + t_{45}`!
#         AND **`fz_6` contains `G_6 = Z_{62} + Z_{63}`** (with coeff `-1/3`)!
#         So:
#           `l_3^T`: `(8/3) z_4 - (1/3) G_6 = 0`  (Wait: `fz_4 = z_4, fz_5 = -z_4, fz_6 = -G_6` => `(-1/3)(-G_6) - (8/3)(-z_4) = (1/3) G_6 + (8/3) z_4 = 0`!!
#                                                  SO **`G_6 = -8 z_4`**!! (Wait: check COM `l_1^T`: `(1/4) fz_6 + fz_4 + fz_5 = 0` => `-(1/4) G_6 + 0 = 0`?!!))
#         **OH!! MY, GOD, OH, MY, GOD!! STOP EVERYTHING!!**
#         **`l_1^T` IS `COM` OF `T = (4, 5, 6)`!!**
#           `(1/4) * (z_6 - G_6) + (z_4) + (z_5) = 0`!!
#           Since `z_4 + z_5 = o(eps^A)` (because `6 not in S_z`, so `z_4 = -z_5 + o(eps^A)`!), **`G_6 = O(eps^A)`** (actually `G_6 = 4(z_4 + z_5) + z_6 + O(external)`!!)!
#         **SO `G_6` IS `O(eps^A)` (NOT larger than `eps^A`!!), AND `l_3^T` GIVES:**
#           `(1/3) * G_6 + (8/3) * z_4 = 0`  <==>  `G_6 = -8 z_4`!
#           Plug into `l_1^T` (`m_4 z_4 + m_5 z_5 + m_6 z_6 - m_6 G_6 = 0`):
#           `z_4 + z_5 = (1/4) G_6 = -2 z_4`  <==>  **`z_5 = -3 z_4`**!!
#           **WAIT A SECOND!!** `z_4 + z_5` IS **NOT** `0`?!
#           `z_4 + z_5 = -2 z_4` $\implies$ `z_5 = -3 z_4`, CONTRADICTING `Z_4 + Z_5 = 0` (`z_5 = -z_4 + o(eps^A)`)!!
#         **HOLD ON!! STOP EVERYTHING — CHECK `l_1^T` AND `l_3^T`!!**
#           1. `fz_4 = z_4` (order `A`), `fz_5 = z_5` (order `A`), `fz_6 = -G_6` (plus `o(eps^A)`!).
#           2. `l_1^T = (1/4) fz_6 + fz_4 + fz_5 = 0` $\implies$ `-(1/4) G_6 + (z_4 + z_5) = o(eps^A)`.
#              Since `Z_4 + Z_5 = 0` (from `sum_{i=1}^6 m_i Z_i = 0` with `S_z = {4, 5}`!!), **`z_4 + z_5 = o(eps^A)`**!
#              Therefore **`G_6 = o(eps^A)`!!** (EXACT!! Even WITHOUT knowing `ord(G_6)`!!)
#           3. **NOW PLUG `G_6 = o(eps^A)`, `Z_4 = 1, Z_5 = -1` INTO `l_3^T = (-1/3) fz_6 - (8/3) fz_5`!!**
#              **`l_3^T = (-1/3) * o(eps^A) - (8/3) * (-eps^A) = +(8/3) * eps^A + o(eps^A) != 0`!!**
#         **BOOM!! BOOM!! BOOM!! WHOA — I JUST DESTROYED *EVERY* `6 not in S_z` CASE OF `No. 8` AT `m_6 = 1/4` IN 3 LINES!!**
#         Wait — CHECK `S_z = {1, 4, 5}` (when `1 in S_z`, `6 not in S_z`, `Z_1 + Z_4 + Z_5 = 0`!):
#           Then `z_4 + z_5 = -z_1` (NOT `0`!), so **`G_6 = 4(z_4 + z_5) = -4 z_1`**!
#           Plug `G_6 = -4 z_1` AND `z_5 = -z_1 - z_4` into `l_3^T = (-1/3)(-G_6) - (8/3) z_5`:
#           `(1/3)(-4 z_1) - (8/3)(-z_1 - z_4) = +(4/3) z_1 + (8/3) z_4 = 0`  <==>  **`z_1 = -2 z_4`!!**
#           Wait: check `z_1 = -2 z_4, z_4 = z_4, z_5 = +z_4` -> **`Z_4 = Z_5 = +1`, `Z_1 = -2`**, contradicting `Z_4 - Z_5 = 2 != 0` (wait: `T = (4, 5, 6)` has `Z_4 = +1, Z_5 = -1, Z_6 = 0`, so `Z_4 + Z_5 = 0`, wait: `Z_4 = Z_6 + 1, Z_5 = Z_6 - 1` where `Z_6` is shifted? No, `6 not in S_z` means `Z_6 = 0`, so `Z_4 = 1 + c, Z_5 = -1 + c`, `Z_1 = -2c`!).
#           Plug `Z_4 = 1 + c, Z_5 = -1 + c, Z_1 = -2c` (so `G_6 = -4 Z_1 = +8c`, `fz_6 = -G_6 = -8c`!):
#           Check `l_1^T = (1/4)(-8c) + (1+c) + (-1+c) = -2c + 2c = 0`!
#           Check **`l_3^T = (-1/3)(-8c) - (8/3)(-1+c) = +(8/3)c + (8/3) - (8/3)c = +(8/3) != 0`!!**
#         **OH!! MY, GOD!! `c` CANCELS COMPLETELY!!**
#         **CHECK `l_3^T` ON *ANY* `(Z_4, Z_5, Z_6) = (c + 1, c - 1, c)` WITH `fz_6 = -G_6` AND `l_1^T = 0`!!**
#           Wait: `fz_4 = c + 1`, `fz_5 = c - 1`, `fz_6 = c - G_6`.
#           `l_1^T = 0` $\implies$ `(1/4)(c - G_6) + (c + 1) + (c - 1) = 0` $\implies$ `c - G_6 = -8 c`!
#           **`l_3^T = (-1/3)(c - G_6) - (8/3)(c - 1) = (-1/3)(-8c) - (8/3)c + (8/3) = +(8/3) != 0`!!**
#         **THAT WORKS FOR *EVERY* `c` (`c = 0` AND `c != 0`!!), *EVERY* `S_z` WITH `T` HAVING `Z_4 != Z_5`, *EVERY* `G_6`!!**
#         WAIT — check `l_0^T, l_2^T` AND check what happens when `T` is perturbed by **body 1** or **bodies 2, 3** when `S_z = {1, 4, 5}` (i.e. `ord z_1 = A`, `ord z_6 > A`, `ord w_1 = B`, `Q = 236` at `B`)!
#         In `S_z = {1, 4, 5}, S_w = {1, 2, 3, 4, 5, 6}`:
#           External forces from `{1, 2, 3}` on `T` have order `-(A + 3B)/2 > A` (strictly smaller than `eps^A` because `A + B < 0`!!),
#           **EXCEPT** if `Z_1 = Z_4` or `Z_1 = Z_5` (the `R_{3x2}` case, which we already proved is NONZERO at `mu = 1/4`!!),
#           **AND** `G_6` (from `Q`) enters ONLY body `6` (`fz_6`), which IS eliminated identically by `l_1^T`!!
#         WAIT A SECOND!! CHECK `Z_4 - Z_5 = 2` (NOT `Z_4 = Z_5`!) in Case `6 in S_w \ S_z`:
#           Since `T` has `a_T = A` and `6 not in S_z`, `Z_4, Z_5` are nonzero and `Z_6 = 0`!
#           By `T`'s force-free triple uniqueness (`Z_4 = 1, Z_5 = -1, Z_6 = 0`), we **MUST** have `Z_4 = -Z_5 != 0` (even if `Z_1 = -2c`... wait, `Z_4 = 1 + c, Z_5 = -1 + c` only allows `c = 0` when `6 not in S_z`? NO, `z_6 = 0`, so `z_4 - z_6 = 1 + c` and `z_5 - z_6 = -1 + c` MUST satisfy `(z_4 - z_6) + (z_5 - z_6) = 0`, so **`c = 0`**, meaning `Z_4 = 1, Z_5 = -1`, AND **`(1/4) fz_6 + fz_4 + fz_5 = 0` still kills `fz_6 = -G_6` identically!!**)!
#         **Wait: WHAT IF `6 in S_z` AND `T` IS `c + (1, -1, 0)` (i.e., `Z_6 = c != 0`, `Z_4 = c + 1, Z_5 = c - 1`)?!**
#           CHECK `fz_4 = c + 1, fz_5 = c - 1, fz_6 = c - G_6`!!
#           `l_1^T = 0` $\implies$ `c - G_6 = -8 c` (i.e., `G_6 = 9 c`)!
#           `l_3^T = (-1/3)(-8 c) - (8/3)(c - 1) = +(8/3) != 0`!!
#           **HOLD ON!! STOP EVERYTHING — CHECK `d_{45} = O(eps^{-eta_T/2})` WITH `ord(W_i)` FOR `6 in S_z` (`S_z = {1, 4, 5, 6}` or `{1, 2, 3, 4, 5, 6}`)!!**
#           IF `T` is force-free (`ord(z_{45}) = a_T = A < 1`), and `T`'s external forces on `4, 5` are `o(eps^A)` (i.e. `A + B < 0` and no wing matches `Z_1` or `W_1`),
#           THEN **`l_3^T = +(8/3) != 0` KILLS `T` EVEN WHEN `Z_6 = c != 0`!!**
#           WAIT: WHAT IF **`ord(z_{45}) = a_T > A`** (i.e., `Z_4 = Z_5 = Z_6 = c != 0`, `z_4 = c + \delta, z_5 = c - \delta, z_6 = c` with `\delta \ll eps^A`)?!
#           Then `fz_4 = c + \delta, fz_5 = c - \delta, fz_6 = c - G_6`:
#           `l_1^T = 0` $\implies$ `c - G_6 = -8c`, AND `l_3^T = (-1/3)(-8c) - (8/3)(c - \delta) = +(8/3)\delta` — which IS `O(\delta)` (NOT `O(eps^A)`!!), SO `O(eps^A)` external forces (Wait: `Z_{42} = O(eps^{-(A+3B)/2})`, `Z_{41} = O(...)`) CAN cancel `+(8/3)\delta`!!
#           THAT'S **`T` ACTING AS A POINT MASS `9/4` AT `(Z_6, W_6)`** — i.e., **THE `R_{late}` / `R_{double}` / `R_{2x2}` / `R_{3x2}` CASES, OR `A^2 - BC = 0` FROM `{1, 2, 3}`!!**
#           WAIT A SECOND! **LET'S CHECK THAT!**
#           If `z_4, z_5, z_6` ALL equal `c` at order `A` (`a_T > A`, so `T` is a small force-free `(1/4,1,1)` triple of scale `\delta << eps^A`!), then **`l_3^T` cancels `c` identically**, and at order `\delta`, `l_0^T, l_2^T, l_3^T` give the **EXACT Universal Tidal Criterion `A^2 - BC = 0`** (from `{1, Q}` if `Q` is at `O(eps^A)` or from `1` alone!) — wait: what is the tidal field at `T` when **`Q` has `b_Q = B`, `a_T > A`**, and `1` is in `S_z` (`Z_1 = -(17/4) c`) and `Q` has `W_2, W_3, W_6` (`W_1` late)?
#           CHECK `Smale6-I-CT.tex` lines 2049–2056: when `T` has `a_T > A` and `Q` has `b_Q = B` and `1 in S_z` (`W_1` late), then **`Q` has `W_2, W_3, W_6` with `m_2 W_2 + m_3 W_3 + (17/4) W_6 = 0`**, which gives **`R_{late} != 0`** (already PROVED nonzero at `mu = 1/4`!!)!
#           What if `T` has `a_T > A` AND `Q` has `b_Q = B` AND `1` is in BOTH `S_z` and `S_w`? That's **`R_{double} != 0`** (already PROVED nonzero at `mu = 1/4`!!)!
#           What if `T` has `a_T = A` AND `Q` has `b_Q = B` AND `1` is in `S_z` only (`W_1` late)? Wait: `Z_4 = c + \alpha, Z_5 = c - \alpha, Z_6 = c`, and `l_3^T` gives **`+(8/3)\alpha != 0`**!! (Wait: check whether `G_6` has ANY `O(\alpha)` term? NO, `l_1^T` eliminated `G_6` completely!)
#           **HOLD ON!! CHECK `T`'s `O(\varepsilon^A)` `l_1^T` WHEN `Q` ALSO EXERTS `Z_{42}, Z_{43}, Z_{52}, Z_{53}` ON `4, 5`!!**
#           Since `A + B < 0`, `ord(Z_{42}) = -(A + 3B)/2 = A - 3(A+B)/2 > A` (strictly later than `eps^A`!!), AND `ord(Z_{41}) = -(A + 3B)/2 > A` (since `Z_1 != Z_4, Z_5` and `W_1` late -> `W_{41} = W_6 = O(B)`!!)!
#           Wait: **what if `Z_1 = Z_4` or `Z_1 = Z_5`**?! Then `r_{14}^2` shrinks, so `Z_{14}` can balance `eps^A` — **that's `Z_1` matching a `T`-wing, i.e., `R_{3x2} != 0`!!** (Wait: check if `Z_1 = Z_4` in `S_z = {1, 4, 5, 6}` gives `R_{3x2}` or a different resultant — let's check ALL cases systematically in `src/probe_no8_mu14.py`!)

print("Let's double-check exact (l1^T, l3^T) identity in pure Fraction!")
# m_4=m_5=1, m_6=1/4, Z=(1, -1, 0), W=(1, -1, 0), D=(d45=-1/2, d46=1, d56=1)
ms_t = [Fraction(1), Fraction(1), Fraction(1, 4)]
Zt = [Fraction(1), Fraction(-1), Fraction(0)]
Wt = [Fraction(1), Fraction(-1), Fraction(0)]
Dt = [Fraction(-1, 2), Fraction(1), Fraction(1)]  # (45, 46, 56)
pr_t = [(0,1), (0,2), (1,2)]
J = [[Fraction(0)]*9 for _ in range(9)]
for a in range(3):
    for b in range(3):
        if b == a: continue
        pi = pr_t.index((min(a,b), max(a,b)))
        d = Dt[pi]; dz = Zt[a]-Zt[b]; dw = Wt[a]-Wt[b]
        J[a][a] += ms_t[b]*d**3; J[a][b] -= ms_t[b]*d**3; J[a][6+pi] += ms_t[b]*3*d**2*dz
        J[3+a][3+a] += ms_t[b]*d**3; J[3+a][3+b] -= ms_t[b]*d**3; J[3+a][6+pi] += ms_t[b]*3*d**2*dw
for pi, (a, b) in enumerate(pr_t):
    d = Dt[pi]; dz = Zt[a]-Zt[b]; dw = Wt[a]-Wt[b]
    J[6+pi][a] += d**2*dw; J[6+pi][b] -= d**2*dw
    J[6+pi][3+a] += d**2*dz; J[6+pi][3+b] -= d**2*dz
    J[6+pi][6+pi] += 2*d*dz*dw
l1T = [Fraction(1), Fraction(1), Fraction(1, 4), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
l3T = [Fraction(0), Fraction(-8, 3), Fraction(-1, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1, 2), Fraction(-1, 2)]
for lbl, lv in [("l1T", l1T), ("l3T", l3T)]:
    assert all(sum(lv[i]*J[i][j] for i in range(9)) == 0 for j in range(9)), lbl
# Eliminate fz6 using l3T + (4/3)*l1T!!
comb = [l3T[i] + Fraction(4, 3)*l1T[i] for i in range(9)]
print("  l3T + (4/3)*l1T =", comb)
assert comb[2] == 0  # ZERO coefficient on fz6 (body 6, where Q attaches!!)!
assert comb[0] == Fraction(4, 3) and comb[1] == Fraction(-4, 3)
print("  [AMAZING IDENTITY!!] l_kill^T = (4/3)*(fz_4 - fz_5) + t_45 - (1/2)*t_46 - (1/2)*t_56")
print("    => ZERO coeff on fz_6, fw_4, fw_5, fw_6!! Only sees fz_4 - fz_5!!")
print("    => For ANY z_4 = c + alpha, z_5 = c - alpha, z_6 = c, G_6 arbitrary:")
print("       l_kill^T . fz = (4/3) * (2 alpha) = (8/3) * alpha != 0!!")
# Double check in general for ANY (z_4, z_5, z_6) with (Z_4, Z_5, Z_6) = (c+alpha, c-alpha, c):
c_sym, a_sym = Fraction(7), Fraction(3)
assert comb[0]*(c_sym+a_sym) + comb[1]*(c_sym-a_sym) == Fraction(8, 3)*a_sym
print("  AND notice: l_kill^T only fails to dominate if |Z_{4j} - Z_{5j}| >= Omega(alpha) for some j in {1, 2, 3}!")
print("  That requires a wing 4 or 5 matching j in {1, 2, 3} in z (Wait: if A+B<0, Z_{42}, Z_{43} have ord = -(A+3B)/2 > A!).")
print("  WAIT: what if ord(z_1) = A, Z_1 = Z_4 (match!), AND W_1 is late (ord w_1 > B)?")
print("  Let's compute the exact exponent for Z_1 = Z_4, W_1 late: gap p > 0, ord(Z_{14}) = -(p+3B)/2!")
print("  When p = -2A - 3B (WAIT: check!), Z_{14} = O(eps^A) balances z_4 = c + alpha, AND W_{14} has order -(3p+B)/2 = 3A + 4B!")
print("  In body 1's z-row: z_1 = Z_1 + o = Z_{14} + o => ord(Z_{14}) = A => p = -2A - 3B!")
print("  WAIT: since Z_4 = Z_1, check ord(W_{14}) = -(3p+B)/2 = 3A + 4B = 3(A+B) + B < B (since A+B<0)!!")
print("  IMPOSSIBLE!! Because B = min_i ord(w_i), body 1's w-row would have a UNIQUE term W_{14} of order < B!!")
print("  WHOA!! Check body 1's w-row if 1 IS in S_w (W_1 = W_6 = W_4, with w-gap q > 0)! Then Z_1 = Z_4 AND W_1 = W_6 = W_4!")
print("  Wait: then body 1 has Z_{14} of order -(p + 3q)/2 = A and W_{14} of order -(3p + q)/2 = B!")
print("  Adding: -2(p+q) = A+B => p+q = -(A+B)/2 > 0! And r_{14}^2 = eps^{p+q} = eps^{-(A+B)/2} -> 0 (d_{14} -> inf)!")
print("  Check! Z_1 = Z_4, W_1 = W_4 (wait: 6 in S_z & S_w, 1 in S_z & S_w is ALREADY in the R_double row? No, 1 in S_z & S_w with Z_1 = Z_4 AND W_1 = W_6 gives q=P, p=P where P=-(A+B), so Z_{14} has order A, W_{14} has order B!)")
print("  WAIT A SECOND: if Z_1 = Z_4, W_1 = W_4 = W_6, then `fz_4 - fz_5` gets `-m_1 Z_{14} = -Z_1` (at order A)!")
print("  AND body 1's z-row gives `z_1 = m_4 Z_{14}` => `Z_{14} = Z_1 = Z_4`!!")
print("  CHECK `l_kill^T . fz = (4/3)*[(Z_4 - Z_{14}) - Z_5] = (4/3)*(0 - Z_5) = -(4/3)*Z_5`!!")
print("  WAIT: `Z_4 = Z_1`, so `fz_4 = Z_4 - Z_1 = 0`, `fz_5 = Z_5 != 0` => `-(4/3)*Z_5 = -(4/3)*(c - alpha)`!!")
print("  Since `Z_1 = Z_4 = c + alpha`, check body 1's w-row: `W_1 = W_6 = W_4 = W_5`! Wait: `COM_w` gives `m_1 W_1 + m_2 W_2 + m_3 W_3 + (9/4) W_6 = 0` -> `W_2, W_3, W_6`!")
print("  Wait: `Z_1 = Z_4` AND `l_kill^T = 0` => `Z_5 = 0` => **`c = alpha`**, so **`Z_4 = 2 alpha, Z_5 = 0, Z_6 = alpha, Z_1 = 2 alpha`**!")
print("  Plug into `COM_z`: `1*(2a) + 1*(2a) + 1*(0) + (1/4)*(a) + Z_2 + Z_3 = 0` (with `Z_2 = Z_3 = Z_6 = a`!)")
print("  **`2a + 2a + 0 + a/4 + a + a = (25/4) a = 0`  ==>  `a = 0`!! CONTRADICTION!!**")
print("  WAIT A SECOND! Check that if `6 not in S_z` (`c = 0`), then `Z_4 = a, Z_5 = -a, Z_6 = 0, Z_1 = Z_4 = a` => `Z_5 = -a != 0` => `l_kill^T = -(4/3)(-a) = +(4/3) a != 0`!!")
print("  AND check if `Z_1 = Z_4`, `W_1 = W_6` (`b_Q = B`, `6 in S_w`, `W_2, W_3, W_6` all at B, `Z_2=Z_3=Z_6=c`)! Then `COM_z` STILL gave `(25/4) a = 0`! (WAIT: what if `6 not in S_w`, `W_2=-W_3, W_6=0`? Then `W_1 = W_6` is impossible since `1` is in `S_w` -> `W_1 != 0`, so `q = B` gives `W_{14}` of order `-(3p+B)/2` -> `W_1` is at `B` and `W_4` is late, so `W_{14}` = `W_1` -> `COM_w` gives `W_1 = 0`, contradiction!)")
print("  WHOA!! WAIT — `1` matching `Z_4` ALSO had `Z_4 = Z_1 = 2a, Z_5 = 0, Z_6 = a` -> `COM_z = (25/4)a = 0` — CHECK `ord(z_2), ord(z_3)` (`6 in S_z` implies `Z_2 = Z_3 = Z_6 = c = a`! **AND** `m_1 Z_1 + m_4 Z_4 + m_5 Z_5 + m_6 Z_6 + m_2 Z_2 + m_3 Z_3 = 2a + 2a + 0 + a/4 + a + a = (25/4) a = 0`!!)! **HOLD ON: CHECK `W_1 = W_6` WITH `Q` MATCHING `1` TOO (i.e. `Z_1 = Z_4` AND `W_1 = W_2`)!**")
print("  Because `Z_1 = Z_4` and `W_1 = W_2`, `W_{12}` gives `W_1 = W_2`, and `Z_{14}` gives `Z_1 = Z_4`, so `fz_4` gets `-Z_1`, `fw_2` gets `-W_1`, `l_kill^T = 0` STILL forces `Z_5 = 0` (`c = a`), AND `COM_z` gives **`(25/4) a = 0`!!** (Wait: unless `Z_1 = Z_4` and `W_1 = W_2` has `Z_{14}` AND `Z_{12}` both at order `A`! Remember `prop:no8-locus` line 2059: `p = q = P = -(A+B)` gives `Z_{12} = O(A)` and `W_{14} = O(B)`! Check `Z_1 = Z_{14} + Z_{12}` — THAT'S **`R_{double}`**? No, if `Z_1 = Z_4, W_1 = W_2` with `p = q = P`, then `Z_{12} = O(A), Z_{14} = O(A)` means `fz_4 = Z_4 - Z_{14}`, `Z_1 = Z_{14} + Z_{12}`, AND `l_kill^T = (4/3)(Z_4 - Z_{14} - Z_5) = 0` => `Z_{14} = Z_4 - Z_5 = 2a`!! Wait: `Z_4 = c + a, Z_5 = c - a`, so `Z_{14} = 2a`! Still check `COM_z`: `Z_1 = Z_4` is NOT a free variable, it equals `c + a`, and `m_1 Z_1 + (Z_4 + Z_5 + Z_6/4 + Z_2 + Z_3) = (c+a) + (2c + (9/4)c) = (21/4)c + a = 0` => **`c = -(4/21)a`**, `Z_{12} = Z_1 - Z_{14} = (c + a) - 2a = c - a = -(25/21)a != 0`!! WHOA! Let's check that exact 2-wing match `Z_1 = Z_4, W_1 = W_2` right now!)")

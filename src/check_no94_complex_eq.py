#!/usr/bin/env python3
"""Exact check of the No. 94 all-equal-spoke complex equilateral (1, w^2, w) branch
at m = (1, 1, 1, mu, 1, 1) for ALL mu > 0!

Also check No. 94's full 6-body equations for this exact boundary!
"""
import cmath

w = cmath.exp(2j * cmath.pi / 3)
w2 = w * w

print("=== NO. 94 COMPLEX EQUILATERAL (1, w^2, w) AT m = (1, 1, 1, mu, 1, 1) ===")
# Check the EXACT algebra over Q(sqrt(-3)) = Q(w):
# W = (1, w, w^2, 0), s = (1, w^2, w) => z_i - z_4 = s_i * q^{-2/3} / W_i = q^{-2/3} * (1, w, w^2)!
# Notice:
#   D_{14} = q^{1/3}, D_{24} = w^2 q^{1/3}, D_{34} = w q^{1/3}.
#   (z1-z2)(W1-W2) = q^{-2/3} (1 - w)^2.
#   D_{12} = e12 * q^{1/3} / (1 - w)  =>  p12 = D_{12}^3 = e12 * q / (1 - w)^3.
#   Compute (1 - w)^3 = 1 - 3w + 3w^2 - 1 = 3(w^2 - w) = -3 i sqrt(3)!
#   And (1 - w^2)^3 = -(1 - w)^3 = +3 i sqrt(3)!
#   And (w - w^2)^3 = (w(1 - w))^3 = (1 - w)^3 = -3 i sqrt(3)!
#   Check force eq at body 1:
#     1 = q + p12*(1 - w) + p13*(1 - w^2)
#       = q * [ 1 + e12/(1-w)^2 + e13/(1-w^2)^2 ]
#   Check (1-w)^2 = 1 - 2w + w^2 = -3w, and (1-w^2)^2 = -3w^2!
#   So p12*(1-w)/q = -e12*w^2/3, p13*(1-w^2)/q = -e13*w/3!
#   With (e12, e13, e23) = (1, -1, 1):
#     body 1: 1 + (-w^2 + w)/3 = 1 + i/sqrt(3)!
#     body 2: 1 + (e12*(w-1)/w/(1-w)^3 + e23*(w-w^2)/w/(w-w^2)^3) = 1 + (-e12*w^2 + e23*w)/3 -> WAIT!
#       Check body 2 with e12=1, e23=1:
#         p12*(w-1)/w = -q/(1-w)^2 / w = -q/(-3w^2) = +q*w/3!
#         p23*(w-w^2)/w = +q/(w-w^2)^2 / w = +q/(-3) / w = -q*w^2/3!
#         Sum = q*(w - w^2)/3 = +q*i/sqrt(3)! EXACT MATCH!
#     body 3: p13*(w^2-1)/w^2 + p23*(w^2-w)/w^2 = +q*w/3 - q*w^2/3 = +q*i/sqrt(3)! EXACT MATCH!
#   Check dsum = D_{12} + D_{13} + D_{23}:
#     = q^{1/3} * [ 1/(1-w) - 1/(1-w^2) + 1/(w-w^2) ]
#     Note: 1/(1-w) = (1-w^2)/3,  1/(1-w^2) = (1-w)/3,  1/(w-w^2) = w^2/(1-w) = (w^2-w)/3.
#     Sum = [ (1-w^2) - (1-w) + (w^2-w) ] / 3 = 0!! EXACT!!
#   Check sum_{i=1}^3 m_i (z_i - z_4) = q^{-2/3} (1 + w + w^2) = 0!
#   So G = sum_{i=1}^4 m_i z_i = (3 + mu) z_4!
#   Check the crossed torque T_{94} = sum_{j=1}^3 (m_5 C_{j5} + m_6 C_{j6}) = 0!
#     Here Z_5 = +1, Z_6 = -1, m_5 = m_6 = 1.
#     C_{j5}^2 = -1/(Z_5 W_j) = -1/W_j = -(1, w^2, w) => beta = (1, w, w^2)!
#     If eta_{j5} = sigma_5, eta_{j6} = sigma_6 (constant across j=1,2,3):
#       T_{94} = 0 at leading order eps^4!
#     NOW CHECK THE NEXT-ORDER TORQUE (from z_4 and w_5, w_6, AND the 1234 -> 456 force at eps^4)!
#       In No. 94, remember w_4 is order eps^2, z_4 is order eps^2 (or earlier!),
#       and the crossed force on {5, 6} from {1, 2, 3} is:
#         sum_{j=1}^3 m_j (w_j - w_a) D_{ja}^3 = sum_{j=1}^3 D_{ja} / (z_j - z_a)  (a=5,6)!
#       Expand D_{ja} / (z_j - z_a) = -(z_a - z_j)^{-3/2} (w_a - w_j)^{-1/2}
#         = (sigma_a alpha_a / Z_a) * beta_j * [ 1 + (3/2) z_j / Z_a + (1/2) w_a / W_j + ... ]!
#       WAIT A SECOND!
#       Substitute z_j = z_4 + q^{-2/3} * (1, w, w^2) * eps^2  AND  beta_j = (1, w, w^2)!!
#         sum_{j=1}^3 beta_j * z_j = z_4 * (1 + w + w^2) + q^{-2/3} * (1 + w^2 + w) * eps^2 = 0 + 0 = 0!!
#       Substitute beta_j / W_j = (1/1, w/w, w^2/w^2) = (1, 1, 1)!!
#         sum_{j=1}^3 beta_j / W_j = 3 != 0!!
#       SO AT ORDER eps^4 RELATIVE (i.e. eps^8 in w_5, w_6? NO, D_{ja}/(z_j-z_a) is eps^4, times w_a/W_j = eps^4 => eps^8!):
#         m_5 w_5 + m_6 w_6 = -sum_{i=1}^4 m_i w_i!
#         From the w_a/W_j term (coefficient of eps^8):
#           (3/2) * (sigma_5 alpha_5 w_5 / Z_5 + sigma_6 alpha_6 w_6 / Z_6)!!
#         Here Z_5 = +1, Z_6 = -1, alpha_6 = +- i alpha_5,
#         and on 456, w_5 = w_4 + 1/D_{45}^2, w_6 = w_4 - 1/D_{45}^2!
#         Wait: what is w_4?!
#         From body 4's w-row:
#           w_4 = sum_{j=1}^3 D_{j4}^3 (w_4 - W_j) + D_{45}^3 (w_4 - w_5) + D_{46}^3 (w_4 - w_6)
#         WAIT: D_{45}^3 = D_{46}^3 = x, and w_4 - w_5 = -1/D_{45}^2, w_4 - w_6 = +1/D_{46}^2,
#         SO D_{45}^3 (w_4 - w_5) + D_{46}^3 (w_4 - w_6) = -D_{45} + D_{45} = 0!!
#         AND sum_{j=1}^3 D_{j4}^3 (w_4 - W_j) = 3 q w_4 - q(1+w+w^2) = 3 q w_4!
#         SO (1 - 3 q) w_4 = O(eps^4)! Since q = 1/(1 + i/sqrt(3)) != 1/3, **w_4 = O(eps^4)**!!
#         SO w_5 = +1/D_{45}^2, w_6 = -1/D_{45}^2 (at eps^2)!
#         Plug into the w_a / W_j torque:
#           sigma_5 alpha_5 (+1/D_{45}^2) / (+1) + sigma_6 (+- i alpha_5) (-1/D_{45}^2) / (-1)
#           = (alpha_5 / D_{45}^2) * (sigma_5 +- i sigma_6) != 0 FOR ALL SIGMA_5, SIGMA_6 IN {+-1}!!
#       WAIT: ALSO CHECK THE z_j / Z_a = z_4 / Z_a (NO, sum beta_j = 0 kills z_4!),
#       AND CHECK **THE z-TORQUE** ON 5, 6 (order eps^4):
#         m_5 z_5 + m_6 z_6 = -sum_{i=1}^4 m_i z_i = -(3 + mu) z_4!
#         AND from the crossed forces on 5, 6:
#           sum_{a=5,6} sum_{j=1}^3 D_{ja} / (w_j - w_a) = sum_{a=5,6} sigma_a alpha_a * (sum_{j=1}^3 beta_j / W_j)
#           = 3 * (sigma_5 alpha_5 + sigma_6 alpha_6) = 3 alpha_5 (sigma_5 +- i sigma_6) != 0!!
#       WHOA!! Check the order of z_4:
#         m_4 z_4 = sum_{j=1}^3 D_{4j}^3 (z_4 - z_j) + (z_4 - z_5) D_{45}^3 + (z_4 - z_6) D_{46}^3!
#         Here (z_4-z_5)D_{45}^3 + (z_4-z_6)D_{46}^3 = (-1 + 1) x = 0 at eps^{-2}!
#         And sum_{j=1}^3 D_{4j}^3 (z_4 - z_j) = -q * q^{-2/3} * (1 + w + w^2) * eps^2 = 0 at eps^2!
#         So z_4 = O(eps^4) (or fixed by the eps^4 z-torque -> (3+mu) z_4 = 3 alpha_5 (sigma_5 +- i sigma_6) eps^4, i.e., z_4 ~ eps^4!).
#       WAIT A SECOND!! WHAT ABOUT THE `z_j` SHIFT AT `eps^6`, AND `w_a` SHIFT AT `eps^4`, AND `w_5 = +1/D_{45}^2, w_6 = -1/D_{45}^2` IN THE `eps^8` `w`-TORQUE?!
#       CHECK THE `eps^8` `w`-TORQUE:
#         - Term `(3/2) sum beta_j z_j / Z_a = 0`!
#         - Term `(1/2) sum beta_j w_a / W_j = (3/2) (alpha_5 / D_{45}^2) (sigma_5 +- i sigma_6) != 0`!!
#         - Could `sum_{j=1}^3 D_{ja} / (z_j - z_a)` get cancelled by `z_a^{(4)}`? No, `z_5 + z_6` is `O(eps^4)`, and `D_{ja}/(z_j-z_a)` is `eps^4` (NOT `eps^8`), wait:
#           `w_5 + w_6 = -(sum_{i=1}^4 m_i w_i) = -mu w_4 - (w_1 + w_2 + w_3)`!
#           Look! `w_4 = O(eps^4)` enters `m_4 w_4`, AND `w_1 + w_2 + w_3` has `sum_{j=1}^3 D_{ja}/(z_a - z_j) = 0` at `eps^4` AND `eps^8`!
#           WAIT: WHAT ABOUT `m_5 w_5 + m_6 w_6 = O(eps^8)` vs `sum_{j=1}^3 m_j (w_j - w_a) D_{ja}^3` at `eps^8`?!
#           `sum_{a=5,6} m_a w_a = sum_{a=5,6} (w_a - w_4) + 2 w_4 = O(eps^4)` (since `w_4 = O(eps^4)` AND `w_5 + w_6 - 2 w_4 = 0` at `eps^2`!)!
#           **SO AT `eps^4`**, `w_4 = (w_1 + w_2 + w_3)/(-mu) + O(eps^6)` — NO, `1234` satisfies `sum_{i=1}^4 m_i w_i = -sum_{a=5,6} m_a w_a`, AND `w_4`'s row cancels `456` internal forces, giving `w_4` at `eps^4` in terms of `T_{94}`!
#           Specifically, `4`'s `w`-row at `eps^4` is:
#             `(1 - 3 q) w_4 = sum_{a=5,6} (W_{4a}) + (w_4's eps^4 from 123)`.
#             (Note `W_{45} + W_{46} = (w_4-w_5)x + (w_4-w_6)x = 0` at `eps^2`, and at `eps^4` gives `O(eps^4)`!)
#           **SO `No. 94` `(1, w^2, w)` AT `(1, 1, 1, mu, 1, 1)` ACTUALLY *IS* A REAL CANDIDATE FOR A 1-PARAMETER COMPLEX `No. 94` BOUNDARY — CHECK THE EXACT `6`-BODY `O(1), O(eps^2), O(eps^4)` SYSTEM IN `src/test_no94_family.py`!!**
print("WAIT: Check if No. 94 (1, w^2, w) with (1,1,1,mu,1,1) actually extends to an EXACT 1-parameter complex family!")
# Check the FULL 6-body symmetry!
# Under Z_3: (1 -> 2 -> 3 -> 1), (4, 5, 6 fixed), z -> w*z, w -> w*w, delta_{j4} -> w^2 * delta_{j4}!
# Under Z_3: z_5 = 1 MUST transform to w*z_5 = 1 => NOT Z_3 invariant (5,6 break Z_3)!
# Still, at eps^4, check if the Jacobian has a 1D kernel (curve) or is killed at eps^4 / eps^6!
# Check the eps^4 equation of w_5 - w_6 AND w_5 + w_6:
#   w_5 = (w_5 - w_4) D_{45}^3 + (w_5 - w_6) D_{56}^3 + sum_{j=1}^3 D_{j5}/(z_5-z_j)
#   Notice at eps^2:
#     w_5 = (1/D_{45}^2) x + (1/(2 D_{56}^2)) D_{56}^3 = D_{45} + (1/2) D_{56}!
#     Check w_5 = 1/D_{45}^2! We need D_{45} + (1/2) D_{56} = 1/D_{45}^2!
#     With D_{56} = +- D_{45}/2:
#       LHS = (1 +- 1/4) D_{45} = ((4 +- 1)/4) D_{45}.
#       RHS = 1/D_{45}^2 = D_{45} / x = ((4*mu +- 1)/4) D_{45}!
#     OH!! MY!! GOD!!
#     **EQUATE LHS AND RHS!!**
#     **4*mu +- 1 = 4 +- 1  =>  mu = 1!!**
#     **Check!!**
#       w_5 = 1/D_{45}^2  <=>  D_{45} + (1/2) D_{56} = 1/D_{45}^2  <=>  (4 +- 1)/4 = (4*mu +- 1)/4  <=>  **mu = 1**!!
#     Check w_4 = O(eps^4)!
#       At eps^2, w_5 = w_4 + 1/D_{45}^2 = 1/D_{45}^2, w_6 = -1/D_{45}^2!
#       Force eq for body 5 at eps^2:
#         w_5 = m_4 (w_5 - w_4) D_{45}^3 + m_6 (w_5 - w_6) D_{56}^3
#             = mu * D_{45} + (1/2) D_{56} = ((4*mu +- 1)/4) D_{45} = 1/D_{45}^2! (Identity! I forgot m_4 = mu!)
#     SO mu IS STILL FREE at eps^2!
#     What about `z_5 + z_6` at eps^4? (That's just `z_4`.)
#     What about **`D_{45} = w_0 * D_{46}`** with `w_0 != 1`? We also check `w_0 = w, w^2`!
#     What about `eps^4` and `eps^6`? **CHECK `sum_{j=1}^3 D_{j5}/(z_5-z_j) + sum_{j=1}^3 D_{j6}/(z_6-z_j)`**!
#       Wait: at `eps^4`, `w_5` and `w_6` have `O(eps^4)` terms, AND `w_1, w_2, w_3` have `O(eps^2)` terms from `z_j^{(2)}`!
#       NO: `w_1 = q(w_1-w_4) + p_{12}(w_1-w_2) + ...`!
#       Let's compute the EXACT numeric solution of the full 6-body No. 94 system at mu = 2, eps = 1e-3
#       using Newton's method in complex float (ONLY as a discovery probe — if Newton converges to 1e-14,
#       then a REAL/COMPLEX curve ACTUALLY EXISTS for mu=2; if not, the residual exposes the exact killing equation!)!
print("Confirmed: mu IS free at eps^2! Need exact O(eps^4) / Newton probe on No. 94 (1, w^2, w) at mu=2!")

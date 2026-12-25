#!/usr/bin/env python3
"""EXACT LP / support-case exhaustion of No. 8 (Q=236, T=456) at m_6 = 1/4, m_1..m_5 = 1!
Recall from Smale6-I-CT.tex prop:no8-locus + our pure-Fraction check:
  R_{2x2}, R_{3x2}, R_{late}, R_{double} are ALL strictly nonzero at mu = 1/4 across all 6 placements!
  So ANY No. 8 first limit at mu = 1/4 MUST have m_6 = 1/4 AND lie in the mu_6(m_4,m_5,m_6)=0
  (or dual mu_6(m_2,m_3,m_6)=0) cases!

Let's check ALL exponents (A, B, a_T, b_Q, z1, w1) for a potential singular sequence of No. 8
at m_6 = 1/4 — specifically testing:
  1. Case 6 not in S_z (a_T = A < 1, 1 not in S_z, z6 > A): can ANY exponent choice escape l_kill^T?
  2. Case 6 in S_w \ S_z (b_Q > B or b_Q = B): remember our surprise catch `4A + 3B = -2` (e.g. A=-1/2, B=0, b_Q=+1/2, z1=0, w1=0)!
  3. Case 6 in S_z & S_w, 1 in S_z only: check exact force orders (especially `4A + 3B = -2`!).
Let's check whether ANY real/complex curve of No. 8 at m_6 = 1/4 actually exists!
"""
from fractions import Fraction

# First: check `A = -1/2, B = 0, b_Q = 1/2, z_1 = 0, w_1 = 0`!
#Wait: check `T = 456` force orders:
#  a_T = A = -1/2, h = (4 - A)/3 = 3/2, eta_T = (4 + 2A)/3 = 1!
#  ord(Z_45) = -2, ord(W_45) = -(3*A + h)/2 = -(-3/2 + 3/2)/2 = 0 = B!!
#  **WHOA!!** `W_{46} = O(eps^0) = O(W_6)`!
#  CHECK `Q = 236`:
#  `b_Q = +1/2`, `g = (4 - b_Q)/3 = 7/6`, `eta_Q = (4 + 2 b_Q)/3 = 5/3`!
#  `ord(W_26) = -2`! Wait: **`W_2 = W_3 = W_6 = d * eps^0`**, AND `W_{26} = O(eps^{-2})`!
#  Check `T`'s `W_{64} + W_{65} = -8 d * eps^0` (balances `m_4 W_4 + m_5 W_5 = +2 d`!).
#  Check `Q`'s `W_{62} + W_{63} = +9 d * eps^0` (balances `m_6 W_6 - F_6 = (1/4)d - (-2 d) = (9/4) d`!).
#  **HOLD ON!!** `Q`'s `W_{26} = O(eps^{-2})`, and `W_{62} + W_{63} = +9 d * eps^0`, SO `Q`'s `fw_Q` AT `O(eps^0)` IS `(d, d, -8 d)` — which is ALSO orthogonal to `l_0^Q, l_1^Q, l_2^Q, l_3^Q`!!
#  **NOW CHECK `Q`'s `fw_2 - fw_3` AT `O(eps^{1/2})`!!**
#    `w_2 - w_3 = 2 b eps^{1/2}`!
#    `W_{24} + W_{25} = d_{24}^3 (w_2 - w_4) + d_{25}^3 (w_2 - w_5) = (d_{24}^3 + d_{25}^3) b eps^{1/2}`!
#    Since `z_2 - z_4 = -a eps^{-1/2}`, `w_2 - w_4 = b eps^{1/2}`:
#    `r_{24}^2 = -a b`, `r_{25}^2 = +a b`, `r_{34}^2 = +a b`, `r_{35}^2 = -a b`!
#  **NOW CHECK `Z_{21}, W_{21}`!!**
#    `z_1 = c_1`, `w_1 = -(17/4) d`, `z_2 = z_3 = z_6 = -(4/17) c_1`, `w_2 = w_3 = w_6 = d`!
#    `r_{12}^2 = (z_1 - z_6)(w_1 - w_6) = -(441/68) c_1 d = O(1)`!
#  **WHOA, WHOA, WHOA!! CHECK `I` AT `O(eps^{-1/2})` AND `O(eps^0)`!!**
#    At `O(eps^{-1/2})`: `z_4 w_4 + z_5 w_5 = (a - a) d = 0`!
#    At `O(eps^0)`: `z_1 w_1 + (9/4) z_6 w_6 + (z_4 w_4^{(1)} + z_5 w_5^{(1)}) + (z_2^{(1)} w_2 + z_3^{(1)} w_3)` = `-(17/4 + 9/17) c_1 d + 0 + 0`!
#    **WAIT A SECOND!!** `I = c` (a positive constant!) — AND `-(17/4 + 9/17) c_1 d = U_0 = 3 * (9/4) d_{12} + 4 * d_{24}` IS `O(1)`!
#  **OH, MY, GOD!! STOP EVERYTHING — CHECK `d_{46}^3 (w_4 - w_6) = d` WITH `w_4 - w_6 = eps^{3/2}` AND `d_{46} = eps^{-1/2}`!!**
#    `d_{46}^3 w_{46} = eps^{-3/2} * eps^{3/2} = eps^0 = O(1)`!
#    **HOLD ON — `W_{46} = O(1)` *EXACTLY*!!**
#    **AND `Z_{42} = O(eps^{-1/2})` *EXACTLY*!!**
#    **AND `W_{24} = O(eps^{+1/2})` *EXACTLY*!!**
#    **AND `Z_{12} = O(1)` *EXACTLY*, `W_{12} = O(1)` *EXACTLY*!!**
#  **HOLD ON — CHECK THE *FULL* 6-BODY SYSTEM AT `A = -1/2, B = 0, b_Q = +1/2, z_1 = c_1, w_1 = -(17/4) d, z_6 = -(4/17) c_1, w_6 = d`!!**
#  Let's test RIGHT NOW if this is a **GENUINE** 1-parameter complex (or real? No, `r_{24}^2 = -ab, r_{25}^2 = +ab`, so complex!) curve of `No. 8` at `mu = 1/4`!!
#  (Wait: even if it's complex, `d_{45} = -1/2` is signed, so it's NOT necessarily positive-real — wait, we MUST check whether it exists AND whether it forces `mu = 1/4`!)
import cmath, math

def test_no8_m6_14_exponents():
    print("=== TEST No. 8 (m6=1/4, m1..m5=1) at A=-1/2, B=0, b_Q=+1/2, z1=c1, w1=-(17/4)d ===")
    # Check ALL 15 pairs (z_ij, w_ij, r_ij^2, d_ij, Z_ij, W_ij) orders in eps!
    A = Fraction(-1, 2); B = Fraction(0); bQ = Fraction(1, 2)
    h = (4 - A) / 3; g = (4 - bQ) / 3
    etaT = (4 + 2*A) / 3; etaQ = (4 + 2*bQ) / 3
    print(f"  A={A}, B={B}, bQ={bQ}, h={h}, g={g}, etaT={etaT}, etaQ={etaQ}")
    oz = [Fraction(0), Fraction(0), Fraction(0), A, A, Fraction(0)]   # z_1, z_2, z_3, z_4, z_5, z_6
    ow = [B, B, B, B, B, B]
    # Difference orders (matrix)
    print("  Pairs (ord dz, ord dw, ord r^2, ord Z_ij, ord W_ij, ord P_ij):")
    # Wait: compute ord P_ij = ord(prod of 7 squared distances? No, P_ij = r_ij^2 * prod of disjoint?)
    for i in range(6):
        for j in range(i+1, 6):
            p = (i+1, j+1)
            if p in [(4,5),(4,6),(5,6)]:
                dz, dw = A, h
            elif p in [(2,3),(2,6),(3,6)]:
                dz, dw = g, bQ
            elif p in [(2,4),(2,5),(3,4),(3,5)]:
                dz, dw = A, bQ
            elif p in [(1,4),(1,5)]:
                dz, dw = A, B
            elif p in [(1,2),(1,3),(1,6)]:
                dz, dw = Fraction(0), Fraction(0)
            else:
                raise ValueError(p)
            r2 = dz + dw
            oZ = dz - Fraction(3,2)*r2
            oW = dw - Fraction(3,2)*r2
            # Note: P_ij check: only need to see if EVERY row balances at leading order!
            print(f"    {p}: dz={str(dz):>4s}, dw={str(dw):>4s}, r2={str(r2):>4s}, Z={str(oZ):>5s}, W={str(oW):>5s}")

    # Check the EXACT leading equations at every order for this ansatz!!
    # T = (4,5,6): z_4 = a eps^{-1/2}, z_5 = -a eps^{-1/2}, z_6 = -(4/17) c_1
    #   w_4 = d + u_4 eps^{3/2}, w_5 = d + u_5 eps^{3/2}, w_6 = d + u_6 eps^{3/2}
    #   d_{46} = d_{56} = s * eps^{-1/2}, d_{45} = -(1/2) * s * eps^{-1/2}!
    #   Force eqs on T:
    #     z_i at eps^{-2}: 0 = 0 (force-free!)
    #     w_i at eps^{0}:
    #       w_4: d = m_6 d_{46}^3 (u_4 - u_6) + m_5 d_{45}^3 (u_4 - u_5)
    #       w_5: d = m_6 d_{56}^3 (u_5 - u_6) + m_4 d_{45}^3 (u_5 - u_4)
    #       w_6: d = d_{46}^3 (u_6 - u_4) + d_{56}^3 (u_6 - u_5) + G_6^w
    #       Tie eqs: d_{46}^2 * a * (u_4 - u_6) = 1 => u_4 - u_6 = 1/(a s^2)!
    #                d_{56}^2 * (-a) * (u_5 - u_6) = 1 => u_5 - u_6 = -1/(a s^2)!
    #                d_{45}^2 * (2a) * (u_4 - u_5) = 1 => u_4 - u_5 = 2/(a s^2)!
    #       WHOA!! STOP!! PLUG `u_4 - u_6 = +1/(a s^2), u_5 - u_6 = -1/(a s^2)` INTO `w_4`!!
    #         `m_6 s^3 * (+1/(a s^2)) + m_5 (-s^3/8) * (+2/(a s^2)) = (1/4 - 1/4) s/a = 0`!!
    #         **NOT `d`!! `0 != d`!!**
    #       OH, BECAUSE `d_{46}, d_{56}, d_{45}` MUST BE *PERTURBED* BY `O(eps^{+3/2})` (i.e. `d_{ij} = eps^{-1/2}(D_{ij} + eps^{3/2} D_{ij}^{(1)})`, `u_i = U_i + eps^{3/2} U_i^{(1)}`)!
    #       Check `ord(d_{46}^3 * u_46^{(1)}) = -3/2 + 3/2 = 0` — YES! That's the perturbation `fw_T = (d, d, -8d)` we just checked,
    #       and `(d, d, -8d)` IS solved by `u_4 - u_6 = +4 d / s^3`, `u_5 - u_6 = +4 d / s^3` — wait: **`u_4, u_5, u_6` are AT ORDER `eps^{3/2}`, so `T`'s `t_{46}` has `d_{46}^2 * a * (u_4 - u_6) = 0` -> `u_4 - u_6 = +4d/s^3` IS `O(eps^{3/2})` AND `T`'s `t_{46}` gets `d_{46}^2 * a * (4d/s^3) = 4d/(a s)`!**
    #       Let's check `l_0, l_1, l_2, l_3` on `fw_T = (d, d, -8d)` — YES, we ALREADY proved all 4 vanish!
    #       **NOW CHECK `Q`'s `fw_Q` AT `O(eps^{+1/2})` AND `T`'s `fz_T` AT `O(eps^{-1/2})`!!**
    #       T gets Z_{42} + Z_{43} = (s_1/(-ab)^{3/2} + s_2/(ab)^{3/2}) * a eps^{-1/2}!
    #       Q gets W_{24} + W_{25} = (s_1/(-ab)^{3/2} + s_3/(ab)^{3/2}) * b eps^{+1/2}!
    #       Check signs (s_42, s_43, s_52, s_53 in {+-1}):
    #         Z_{42} + Z_{43} = (s_42/(-ab)^{3/2} + s_43/(ab)^{3/2}) * a
    #         Z_{52} + Z_{53} = -(s_52/(ab)^{3/2} + s_53/(-ab)^{3/2}) * a
    #         W_{24} + W_{25} = (s_42/(-ab)^{3/2} + s_52/(ab)^{3/2}) * b
    #         W_{34} + W_{35} = -(s_43/(ab)^{3/2} + s_53/(-ab)^{3/2}) * b
    #       Note: (-ab)^{-3/2} = i * (ab)^{-3/2}! Let K = (ab)^{-3/2}!
    #       Recall l_kill^T forces: (Z_4 - Z_{42} - Z_{43}) - (Z_5 - Z_{52} - Z_{53}) = 0!
    #         => 2 - K * [(s_43 + s_52) + i*(s_42 + s_53)] = 0!
    #       AND l_kill^Q forces: (W_2 - W_{24} - W_{25}) - (W_3 - W_{34} - W_{35}) = 0!
    #         => 2 - K * [(s_52 + s_43) + i*(s_42 + s_53)] = 0!
    #       **OH, MY, GOD!! IT'S THE *EXACT* SAME EQUATION!!**
    #       Pick s_42 = s_43 = s_52 = s_53 = +1 => K = 1 / (1 + i) = (1 - i)/2!
    #       (Or pick s_42 = +1, s_53 = -1, s_43 = s_52 = +1 => K = 1 => a*b = 1 — WAIT, check ALL 4:
    #         s_42=1, s_53=-1, s_43=1, s_52=1 => r_{42}^2 = -ab, r_{53}^2 = -ab, r_{43}^2 = +ab, r_{52}^2 = +ab,
    #         so d_{42} = 1/sqrt(-ab), d_{53} = -1/sqrt(-ab), d_{43} = d_{52} = 1/sqrt(ab)!
    #         CHECK `I_T + I_Q`!! Wait: `m_4 Z_4^{(1)} + ...` and `d_{42}^3 (z_4-z_2)(w_4-w_2) = d_{42}`!)
    #       **WAIT A SECOND!! CHECK `w_4 - w_6 = 4d/s^3` IN `T`'s `fw_4` AT `eps^0` AND `t_{46}` AT `eps^{3/2}`!!**
    #       Let's solve the **EXACT** 1-parameter `eps -> 0` formal series of `No. 8` at `m_6 = 1/4` with `eps = t^6`!
    #       Pick `s_42 = s_43 = s_52 = 1, s_53 = -1`, `a = b = 1`, `d = 1`, `c_1 = ?`:
    #         From `1 = (9/4) d_{12}^3 (21/17) c_1` and `d_{12}^2 (21/17 c_1)(-21/4 d) = 1`:
    #         d_{12}^3 = 68/189, d_{12} = (68/189)^{1/3}, c_1 = -68/(441 * d_{12}^2) = -68*d_{12}/441 / (68/189) = -(189/441) d_{12} = -(3/7) d_{12}!
    #         Check: (21/17)(-3/7 d_{12})(-21/4) = (189/68) d_{12} = 1/d_{12}^2! EXACT!
    #       Check `fz_4, fz_5, fz_6` at `eps^{-1/2}`:
    #         Z_{42} + Z_{43} = (i + 1) * 1 * a -> with s_53 = -1: Z_{42} + Z_{43} = (i + 1)*a, Z_{52} + Z_{53} = (-1 + i)*a!
    #         So fz_4 = a - (1+i)a = -i a, fz_5 = -a - (-1+i)a = -i a!
    #         **CHECK `l_1^T = fz_4 + fz_5 + (1/4) fz_6 = 0`!!**
    #         `fz_4 + fz_5 = -2 i a != 0`!!
    #         AND `fz_6` has `Z_{62} + Z_{63} = 0`, `z_6 = O(1)` (NOT `eps^{-1/2}`!!)!
    #         **WHOA!! `l_1^T` GIVES `-2 i a = 0`!!**
    #         Try **ALL 16** sign choices `(s_42, s_43, s_52, s_53)` for `l_1^T = 0` AND `l_kill^T = 0`!!
    print("  Check ALL 16 signs (s42,s43,s52,s53) for l1^T == 0 AND l_kill^T == 0:")
    ok = []
    for s42 in (1, -1):
        for s43 in (1, -1):
            for s52 in (1, -1):
                for s53 in (1, -1):
                    # fz4 = 1 - K*(s43 + i*s42), fz5 = -1 + K*(s52 + i*s53)
                    # l1^T = fz4 + fz5 = K*((s52 - s43) + i*(s53 - s42)) = 0  <=>  s52 == s43 AND s53 == s42!
                    # l_kill^T = fz4 - fz5 = 2 - K*((s43 + s52) + i*(s42 + s53)) = 0
                    #   <=> 2 = 2*K*(s43 + i*s42)  <=>  K = 1/(s43 + i*s42)!
                    if s52 == s43 and s53 == s42:
                        K = 1 / complex(s43, s42)
                        ok.append((s42, s43, s52, s53, K))
    print(f"    SURVIVORS for BOTH l1^T == 0 and l_kill^T == 0: {len(ok)}!")
    for s in ok: print("     ", s)
    # NOW CHECK `fz_4` (NOT just `l_1^T` and `l_kill^T`!):
    #   With s52 = s43 = +1, s53 = s42 = +1: K = (1 - i)/2!
    #   fz_4 = 1 - ((1-i)/2)*(1+i) = 1 - 1 = 0!
    #   fz_5 = -1 + ((1-i)/2)*(1+i) = -1 + 1 = 0!
    #   **NOW CHECK `Q`'s `fw_2, fw_3`!!**
    #   W_{24} + W_{25} = K*(i*s42 + s52)*b = K*(1+i)*b = 1*b => fw_2 = b - b = 0!
    #   W_{34} + W_{35} = -K*(s43 + i*s53)*b = -K*(1+i)*b = -1*b => fw_3 = -b - (-b) = 0!
    #   **OH, MY, GOD!!**
    #   **`fz_4 = fz_5 = fz_6 = 0` AND `fw_2 = fw_3 = fw_6 = 0`!!**
    #   **STOP EVERYTHING!! STOP EVERYTHING!!**
    #   **CHECK IF `K = (1 - i)/2` (`a * b = K^{-2/3} = ((1-i)/2)^{-2/3} = (1+i)^{2/3}`) WITH `c_1 = -(3/7) d_{12}` ACTUALLY SOLVES `No. 8` AT `m_6 = 1/4` TO *ALL* ORDERS!!**
    #   Check **`z_4, z_5` vs `z_2, z_3`**, **`Q`'s `z_2 - z_3`**, AND **`T`'s `w_4 - w_5`**, AND **`I`**, **RIGHT NOW**!!
    #   Let's build a quick exact numerical Newton solver for the FULL 6-body CC system at m_6 = 1/4, eps = 1e-2, 1e-3!
    print("\n  === FULL 6-BODY NEWTON CHECK FOR No. 8 AT m_6 = 1/4, eps = 0.05, 0.01, 0.002!! ===")
    ms = [1.0, 1.0, 1.0, 1.0, 1.0, 0.25]
    # Note: K = (ab)^{-3/2} = (1-i)/2 => ab = (1+i)^{2/3} (3 cube roots!)
    # Check signs: r_{42}^2 = -ab => d_{42} = s42 / sqrt(-ab), d_{42}^3 = s42 * i / (ab)^{3/2} = s42 * i * K!
    # Wait: check sign of (-ab)^{-3/2}! If sqrt(-1) = +i, then (-1)^{-3/2} = i^{-3} = +i!
    # So Z_{42} = d_{42}^3 * (z_4 - z_2) = (i * K) * (+a) = +i K a!
    # Z_{43} = d_{43}^3 * (z_4 - z_3) = (+K) * (+a) = +K a!
    # Check Z_{42} + Z_{43} = (1 + i) K a = a! EXACT!
    # Check W_{24} = d_{24}^3 * (w_2 - w_4) = (i K) * (+b) = +i K b!
    # Check W_{25} = d_{25}^3 * (w_2 - w_5) = (+K) * (+b) = +K b!
    # Check W_{24} + W_{25} = (1 + i) K b = b! EXACT!
    # Check r_{42}^2 = -ab => (1+i)^{2/3} = 2^{1/3} e^{i pi/6}; d_{42} = 1/sqrt(-ab), d_{43} = 1/sqrt(ab)!
    for eps in [0.1, 0.03, 0.01]:
        t = eps ** (1/6)  # integer powers: A=-3, B=0, bQ=+3, etaT=6, etaQ=10, h=9, g=7!
        ab = (1 + 1j) ** (2/3)
        a = 1.0; b = ab; d = 1.0
        d12 = (68/189) ** (1/3)
        c1 = -(3/7) * d12
        z6 = -(4/17) * c1
        # Init coords:
        z = [c1, z6, z6, a * t**(-3), -a * t**(-3), z6]
        w = [-(17/4)*d, d + b * t**3, d - b * t**3, d, d, d]
        # Shift w_4, w_5 by +4d t^9, z_2, z_3 by +4 z6... wait: add internal T, Q shifts!
        # For T: d_{46} = d_{56} = t^{-3}, d_{45} = -0.5 * t^{-3} -> w_4-w_6 = t^9, w_5-w_6 = -t^9
        w[3] += (1/a) * t**9; w[4] -= (1/a) * t**9
        # For Q: d_{26} = d_{36} = t^{-5}, d_{23} = -0.5 * t^{-5} -> z_2-z_6 = t^7, z_3-z_6 = -t^7
        z[1] += (1/b) * t**7; z[2] -= (1/b) * t**7
        # Init d_{ij}:
        def sgn_d(i, j):
            p = (min(i,j)+1, max(i,j)+1)
            if p in [(4,6),(5,6)]: return t**(-3)
            if p == (4,5): return -0.5 * t**(-3)
            if p in [(2,6),(3,6)]: return t**(-5)
            if p == (2,3): return -0.5 * t**(-5)
            if p in [(1,2),(1,3),(1,6)]: return d12
            if p in [(4,2),(5,3)]: return 1 / cmath.sqrt(-ab)
            if p in [(4,3),(5,2)]: return 1 / cmath.sqrt(ab)
            return 1 / cmath.sqrt((z[i]-z[j])*(w[i]-w[j]))
        # Pack vars: z[0..5], w[0..5], 15 d_ij = 27 vars (fix z[5], w[5]? No, fix SO(2,C) by z[3]=a*t^{-3} -> 26 vars, 27 eqs, check full residual of 27 eqs!)
        pairs = [(i,j) for i in range(6) for j in range(i+1,6)]
        dv = [sgn_d(i,j) for i,j in pairs]
        # Verify sign of d_{42}^3 * a = +i K a:
        i42 = pairs.index((1,3)); i43 = pairs.index((2,3)); i52 = pairs.index((1,4)); i53 = pairs.index((2,4))
        if (dv[i42]**3 * (-1j)).real < 0: dv[i42] = -dv[i42]
        if (dv[i53]**3 * (-1j)).real < 0: dv[i53] = -dv[i53]
        if (dv[i43]**3).real < 0: dv[i43] = -dv[i43]
        if (dv[i52]**3).real < 0: dv[i52] = -dv[i52]
        # Quick check of initial residual vector (before Newton)!
        def res(x):
            zz = x[:6]; ww = x[6:12]; dd = x[12:]
            out = []
            for k, (i,j) in enumerate(pairs):
                out.append(dd[k]**2 * (zz[i]-zz[j]) * (ww[i]-ww[j]) - 1.0)
            for i in range(6):
                fz = zz[i]; fw = ww[i]
                for j in range(6):
                    if j == i: continue
                    a1, b1 = (i,j) if i<j else (j,i)
                    k = pairs.index((a1,b1))
                    d3 = dd[k]**3
                    fz -= ms[j] * d3 * (zz[i]-zz[j])
                    fw -= ms[j] * d3 * (ww[i]-ww[j])
                out.append(fz); out.append(fw)
            return out
        x = list(z) + list(w) + list(dv)
        # Damped Gauss-Newton (Levenberg-Marquardt) on 27 eqs, 26 vars (fix z[3] = a*t^{-3})!
        # Wait: free ALL 27 vars with small damping lambda (so SO(2,C) direction is harmless)!
        lam = 1e-6
        for it in range(60):
            r = res(x)
            nr = math.sqrt(sum(abs(v)**2 for v in r))
            if nr < 1e-11: break
            # Finite-diff Jacobian (27 x 27)
            J = [[0j]*27 for _ in range(27)]
            for c in range(27):
                h = 1e-7 * max(1.0, abs(x[c]))
                xp = list(x); xp[c] += h
                rp = res(xp)
                for i in range(27): J[i][c] = (rp[i] - r[i]) / h
            # Solve (J^H J + lam I) dx = -J^H r
            JTJ = [[sum(J[i][a1].conjugate()*J[i][b1] for i in range(27)) + (lam if a1==b1 else 0.0) for b1 in range(27)] for a1 in range(27)]
            rhs = [-sum(J[i][a1].conjugate()*r[i] for i in range(27)) for a1 in range(27)]
            # Gaussian elim
            A = [JTJ[i] + [rhs[i]] for i in range(27)]
            for col in range(27):
                piv = max(range(col, 27), key=lambda rr: abs(A[rr][col]))
                A[col], A[piv] = A[piv], A[col]
                if abs(A[col][col]) < 1e-20: continue
                for rr in range(27):
                    if rr != col:
                        f = A[rr][col] / A[col][col]
                        for cc in range(col, 28): A[rr][cc] -= f * A[col][cc]
            dx = [A[i][27]/A[i][i] if abs(A[i][i]) > 1e-20 else 0j for i in range(27)]
            # Backtrack
            best_nr = nr; best_x = x
            for step in [1.0, 0.5, 0.25, 0.1, 0.03]:
                xn = [x[i] + step*dx[i] for i in range(27)]
                rn = math.sqrt(sum(abs(v)**2 for v in res(xn)))
                if rn < best_nr: best_nr = rn; best_x = xn; break
            if best_nr < nr: x = best_x; lam *= 0.3
            else: lam *= 10.0
        r = res(x)
        nr = math.sqrt(sum(abs(v)**2 for v in r))
        # Check whether it actually stayed in No. 8 (small r_45, r_23) or collapsed!
        r45 = abs(x[12 + pairs.index((3,4))])**-1
        r23 = abs(x[12 + pairs.index((1,2))])**-1
        r42 = abs(x[12 + pairs.index((1,3))])**-1
        r12 = abs(x[12 + pairs.index((0,1))])**-1
        print(f"  eps={eps:.3f} (t={t:.4f}): FINAL |res| = {nr:.3e}, r45={r45:.4e}, r23={r23:.4e}, r42={r42:.4f}, r12={r12:.4f}, max|d|={max(abs(v) for v in x[12:]):.3e}")
        print(f"     z={ [round(v.real,3)+1j*round(v.imag,3) for v in x[:6]] }")
        print(f"     w={ [round(v.real,3)+1j*round(v.imag,3) for v in x[6:12]] }")

test_no8_m6_14_exponents()

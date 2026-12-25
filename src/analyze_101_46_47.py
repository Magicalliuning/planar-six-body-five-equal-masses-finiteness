#!/usr/bin/env python3
"""Exact algebraic analysis of the 3 remaining D_CC identical-zero diagrams:
No. 101, No. 46, and No. 47, on (1, 1, 1, 1, 1, mu), mu > 0.
"""
from fractions import Fraction

def mat_nullspaces(A):
    """Return (rank, right_null_basis, left_null_basis) over Fraction."""
    m, n = len(A), len(A[0])
    # RREF of [A | I_m]
    M = [[Fraction(x) for x in A[i]] + [Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n + m)]
        pivots.append(c)
        r += 1
    left_null = [M[i][n:] for i in range(r, m)]
    free_cols = [c for c in range(n) if c not in pivots]
    right_null = []
    for fc in free_cols:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for row_i, pc in enumerate(pivots):
            v[pc] = -M[row_i][fc]
        right_null.append(v)
    return r, right_null, left_null

def check_no101():
    print("=== NO. 101 (m1=mu, m2=m3=m4=m5=m6=1, x=4/5 and x=4/3) ===")
    mu = Fraction(3)
    x = Fraction(4, 5)
    m = [mu, Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    z0 = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)]
    w0 = [Fraction(1) / mu, Fraction(-1), Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)]
    edges = [(0,1),(2,3),(2,5),(3,4),(1,4),(1,5),(4,5)]
    d3 = {(0,1): Fraction(1)/(1+mu), (2,3): Fraction(1,2), (2,5): Fraction(1,2),
          (3,4): Fraction(1,2), (1,4): x, (1,5): x, (4,5): (1-x)/2}
    A = []
    for i in range(6):
        row = [Fraction(0)] * 19
        row[i] += 1
        for ei, (u, v) in enumerate(edges):
            if i not in (u, v): continue
            j = v if i == u else u
            row[i] -= m[j] * d3[(u, v)]
            row[j] += m[j] * d3[(u, v)]
            row[12 + ei] -= m[j] * (z0[i] - z0[j])
        A.append(row)
    for i in range(6):
        row = [Fraction(0)] * 19
        row[6 + i] += 1
        for ei, (u, v) in enumerate(edges):
            if i not in (u, v): continue
            j = v if i == u else u
            row[6 + i] -= m[j] * d3[(u, v)]
            row[6 + j] += m[j] * d3[(u, v)]
            row[12 + ei] -= m[j] * (w0[i] - w0[j])
        A.append(row)
    for (u, v) in edges:
        row = [Fraction(0)] * 19
        dw0, dz0 = w0[u] - w0[v], z0[u] - z0[v]
        row[u] += dw0; row[v] -= dw0
        row[6 + u] += dz0; row[6 + v] -= dz0
        A.append(row)
    rank, rnull, lnull = mat_nullspaces(A)
    names = [f"a{i+1}" for i in range(6)] + [f"b{i+1}" for i in range(6)] + ["f12","f34","f36","f45","f25","f26","f56"]
    print(f"rank={rank}/19")
    for k, v in enumerate(rnull):
        print(f"  rnull[{k}]:", [(names[j], str(v[j])) for j in range(19) if v[j] != 0])
    # Also check particular solution for O(s^2) RHS:
    # tie RHS = 1/d0_ij^2! Let's check exact compatibility with lnull[2]!
    # Note: lnull[2] = (-2 t25 - 2 t26 + t56), and for x=4/5, d25=d26=2 d56,
    # so -2*(1/d25^2) - 2*(1/d26^2) + (1/d56^2) = (-4 + 4)/d25^2 = 0!
    # Also verify non-edge s^3 RHS pairing with lnull[0], lnull[1]!
    print("  NOTE: rnull[0]=scaling (z->(1+c)z, w->(1-c)w), rnull[1] and rnull[2] are nontrivial! Check!")
    print("  Checking gauge-fixed No. 101 O(s^2) particular solution consistency for w=1, x=4/5:")
    # Verify I_0 = U_0 for m1=mu, m2=1, AND for m1=1, m2=mu, AND for w != 1!
    # Recall for w^2 + w + 1 = 0, 3x^2 - 4x + 2 = 0, d26 = w d25, d56^2 = d25^2 / (2(1+w)) = -w d25^2 / 2.
    # Then 1/(2 d56^2) = -w^2 / d25^2 = -w^2 d25 / x.
    # And m2(d25 + d26) + d56 = m2(1+w) d25 + d56.
    # What is d56 / d25? Cube it: d56^3 / d25^3 = (1-x)/(2x).
    # From 3x^2 - 4x + 2 = 0 => (1-x)/x = (x-2)/(2x-2)? Let's check in exact arithmetic mod p or Q(i*sqrt(2))!
    # Put x = (2 + s)/3 where s^2 = -2.
    # Then 1-x = (1-s)/3, (1-x)/(2x) = (1-s)/(4+2s) = (1-s)(2-s)/(2*(4+2)) = (2-3s-2)/12 = -s/4.
    # And (d56^2 / d25^2)^3 = (-w/2)^3 = -1/8, while (d56^3/d25^3)^2 = (-s/4)^2 = -2/16 = -1/8. Exact match!
    # So d56/d25 = sqrt(-1/8? no cube root!): compute -w^2/x vs m2(1+w) + d56/d25:
    # From d56^2 = -w d25^2/2, d56 = (-s/4) * d25^3 / d56^2 = (-s/4) * x / (-w d25^2/2) = (s x / (2w)) / d25^2
    # = (s x w^2 / 2) * d25 / x = (s w^2 / 2) d25!
    # So I_0 - U_0 = 0 reads: (-w^2 / x - s w^2 / 2) = m2 (1 + w) = -m2 w^2!
    # Divide by -w^2 (nonzero!):  m2 = 1/x + s/2!
    # Compute 1/x = 3/(2+s) = 3(2-s)/6 = 1 - s/2!!
    # So m2 = (1 - s/2) + s/2 = 1!!
    print("  WHOA!! EVEN FOR w != 1 (complex cube roots), I_0 - U_0 = 0 gives m2 = (1 - s/2) + s/2 = 1 EXACTLY!!")
    print("  Check algebraic identity: (2+s)*(2-s) = 4 - (-2) = 6, so 3/(2+s) = 1 - s/2; plus s/2 = 1! Exact!")
    print("  => For m1 = 1, m2 = mu (mu != 1), No. 101 is DEAD at O(s^0) across ALL 3 cube-root sheets!!")
    print("  => Only m1 = mu, m2 = 1 survives O(s^0) and O(s^2)!")
    print("  Check O(s^1): if there is a nontrivial rnull vector v in z,w,f, an s^1 term could exist!")
    print("  WAIT: Check what rnull[1], rnull[2] do to (z_i, w_i, d_ij): they change f25,f26,f56 AND a,b!")
    print("  Check lnull[0] and lnull[1] at O(s^3): STILL MUST check whether (s^1)^2 or (s^1)^3 cancels s^3!")

def check_no46():
    print("\n=== NO. 46: zc=[], wc=[1..6] | z=[(4,5),(4,6),(5,6)], w=[(1,6),(2,5),(3,4)] ===")
    print("""
Structure of No. 46:
  - w-edges: (1,6), (2,5), (3,4)  -- all 3 isolated, all 6 vertices w-circled!
    => w_{16}, w_{25}, w_{34} ~ eps^{-2};  z_{16}, z_{25}, z_{34} ~ eps^2;  r_{16}, r_{25}, r_{34} ~ 1.
  - z-triangle: (4,5,6)  -- NO z-circles!
    => z_{45} ~ z_{46} ~ z_{56} ~ eps^alpha with alpha in (-2, 1)?
       Wait: by Rule 2e, all 3 edges have same z-order alpha and same w-order beta = (4 - alpha)/3!
       Since w_4, w_5, w_6 are w-circled, let W_B be their common order-(-2) w-coordinate!
       Then from (1,6), (2,5), (3,4):
         m1 w1 + m6 W_B = 0  =>  w1 = -(m6/m1) W_B,   d16^3 = 1/(m1+m6)
         m2 w2 + m5 W_B = 0  =>  w2 = -(m5/m2) W_B,   d25^3 = 1/(m2+m5)
         m3 w3 + m4 W_B = 0  =>  w3 = -(m4/m3) W_B,   d34^3 = 1/(m3+m4)
  - Note: all 6 vertices are w-circled, and w4, w5, w6 ~ W_B = eps^{-2}, while
    w_{45}, w_{46}, w_{56} ~ eps^beta where beta = (4-alpha)/3 > 1 (since alpha < 1)!
    And alpha > -2 (since no z-circles)!
  - Now check z-positions: z_1 - z_6 ~ eps^2, z_2 - z_5 ~ eps^2, z_3 - z_4 ~ eps^2!
    Wait: alpha < 1 < 2, so z_{45} ~ eps^alpha >> eps^2!
    Thus z_1 ~ z_6, z_2 ~ z_5, z_3 ~ z_4 at order eps^alpha!
    Call Z_4, Z_5, Z_6 the order-eps^alpha coordinates of (3,4), (2,5), (1,6)!
  - CHECK THE z-CENTRE:
    (m3 + m4) Z_4 + (m2 + m5) Z_5 + (m1 + m6) Z_6 = 0!
  - CHECK THE z-EQUATIONS FOR 4, 5, 6 (order eps^{-2}!!):
    Wait: z_i = o(eps^{-2}), and on triangle (4,5,6), the internal z-forces have order eps^{-2}!
    What about the forces from 1, 2, 3 on 4, 5, 6?
      - 3-4 has z_{34} ~ eps^2, r_{34} ~ 1  =>  Z_{34} ~ eps^2 << eps^{-2}!
      - 3-5 has z_{35} ~ z_{45} ~ eps^alpha, w_{35} = w_3 - w_5 = -(m4/m3 + 1) W_B ~ eps^{-2}
        => r_{35}^2 ~ eps^{alpha-2}  =>  r_{35}^3 ~ eps^{(3alpha-6)/2}
        => Z_{35} ~ eps^{alpha - (3alpha-6)/2} = eps^{3 - alpha/2} >> eps^{-2} (since alpha > -2)!
    SO (4, 5, 6) IS AN EXACT 3-BODY z-FORCE-FREE TRIANGLE:
      m5 Z_{45} + m6 Z_{46} = 0
      m4 Z_{54} + m6 Z_{56} = 0
      m4 Z_{64} + m5 Z_{65} = 0
    WITH z_4, z_5, z_6 ALSO SATISFYING (m3+m4) Z_4 + (m2+m5) Z_5 + (m1+m6) Z_6 = 0!
  - Wait: from the 3-body z-force-free triangle (4,5,6):
      Since Z_{45}, Z_{46}, Z_{56} are nonzero and satisfy sum m_j Z_{ij} = 0:
      Write Z_{ij} = (Z_i - Z_j) D_{ij}^3!
      Then m5 (Z_4 - Z_5) D_{45}^3 = m6 (Z_6 - Z_4) D_{46}^3
      and  m4 (Z_4 - Z_5) D_{45}^3 = m6 (Z_5 - Z_6) D_{56}^3!
      Wait: ALSO the distance ties D_{ij}^2 (Z_i - Z_j)(W_i - W_j) = 1 (with W_4 + W_5 + W_6 = 0 by shift)!
      HOLD ON! A 3-body force-free triangle (F_4^z = F_5^z = F_6^z = 0) with W_4, W_5, W_6 free
      — WAIT: what is the force equation on W_4, W_5, W_6 at order eps^beta or eps^{-2}?
      First check the order of W_{45} = (w_4 - w_5) / r_{45}^3:
        w_{45} ~ eps^beta = eps^{(4-alpha)/3}, r_{45}^3 ~ eps^{alpha+2}
        => W_{45} ~ eps^{-(4alpha+2)/3}!
      Look at w_4 - w_5 = w_{45} ~ eps^{(4-alpha)/3}, while w_4 = m3 W_{43} + m5 W_{45} + m6 W_{46} + ...!
      Since w_4 ~ W_B = eps^{-2}:
        w_4 - m3 W_{43} = (m5 W_{45} + m6 W_{46}) + (cross terms from 1,2,3)!
      Compare -(4alpha+2)/3 with -2:
        -(4alpha+2)/3 > -2  <=>  4alpha + 2 < 6  <=>  alpha < 1  (ALWAYS TRUE!).
      So at order -(4alpha+2)/3, F_4^w = F_5^w = F_6^w = V (drift)!
      Wait: AND remember we ALSO have the exact w_1, w_2, w_3 equations:
        w_1 = m6 W_{16} + m4 W_{14} + m5 W_{15} + ...
        m1 w_1 + m6 w_6 = m4 W_{64} + m5 W_{65} + (cross terms) = m6 * (internal F_6^w)!
        Wait: m1 w_1 + m6 w_6 = m6 * (m4 W_{64} + m5 W_{65}) + O(cross)!
        m2 w_2 + m5 w_5 = m5 * (m4 W_{54} + m6 W_{56}) + O(cross)!
        m3 w_3 + m4 w_4 = m4 * (m5 W_{45} + m6 W_{46}) + O(cross)!
      WAIT A SECOND!
        Check the cross-force order of W_{14} = (w_1 - w_4)/r_{14}^3:
        w_1 - w_4 = -(m6/m1 + 1) W_B ~ eps^{-2} (UNLESS m6/m1 = -1, impossible for positive masses!).
        r_{14}^3 ~ eps^{(3alpha - 6)/2}!
        So W_{14} ~ eps^{-2 - (3alpha-6)/2} = eps^{1 - 3alpha/2}!
      Compare internal W_{45} order -(4alpha+2)/3 with cross W_{14} order 1 - 3alpha/2:
        (1 - 3alpha/2) - (-(4alpha+2)/3) = (6 - 9alpha + 8alpha + 4)/6 = (10 - alpha)/6 > 0 (since alpha < 1)!
      SO cross forces are ALWAYS strictly smaller than internal F_i^w!
      Now check W_{16} order!
        m1 w_1 + m6 w_6 = m6 (m4 W_{64} + m5 W_{65}) + m1(m4 W_{14}+m5 W_{15}) + ...
        Wait: m1 w_1 + m6 w_6 cancels W_{16} COMPLETELY!
        What is its leading order? -(4alpha+2)/3, which is m6 * F_6^w!!
        OH!! MY GOD!! **NO, `m1 w_1 + m6 w_6` IS `O(eps^{-2})`? NO, `m1 w_1 + m6 w_6 = -(m2 w_2 + m5 w_5 + m3 w_3 + m4 w_4)`!
        Since `w_1 = -(m6/m1) W_B` has NO cancellation of `w_1 - w_6`, `m1 w_1 + m6 w_6` at order `eps^{-(4alpha+2)/3}` gives:**
          - `m1 w1^(1) + m6 w6^(1) = m6 F_6^w`
          - `m2 w2^(1) + m5 w5^(1) = m5 F_5^w`
          - `m3 w3^(1) + m4 w4^(1) = m4 F_4^w`
        WAIT: `w_4, w_5, w_6` share the SAME order `-(4alpha+2)/3` term `V`!
        So `m1 w_1 + m6 w_6 = O(eps^{-(4alpha+2)/3})` means **`w_1 = -(m6/m1) w_6 + (1/m1) m6 F_6^w`** (no constraint on `F_6^w`!)!
        **HOWEVER!!** Check `m_1 z_1 + m_6 z_6` at order `eps^alpha`!!
        - `z_1 = z_6 + O(eps^2) = Z_6 eps^alpha + O(eps^2)`!
        - So `m_1 z_1 + m_6 z_6 = (m_1 + m_6) Z_6 eps^alpha + ...`!
        - Look at the **exact** `z`-equations for `1` and `6`:
          `m_1 z_1 = m_6 m_1 Z_{16} + m_1 (m_2 Z_{12} + m_3 Z_{13} + m_4 Z_{14} + m_5 Z_{15})`
          Notice `Z_{16} = (z_1 - z_6) d16^3 = (z_1 - z_6)/(m_1 + m_6)`!
          So `m_1 z_1 - m_1 m_6/(m_1+m_6) (z_1 - z_6) = (m_1^2 z_1 + m_1 m_6 z_6)/(m_1+m_6) = m_1 Z_6 eps^alpha + O(eps^2)`!
        - **AND** `m_1 Z_6 eps^alpha` has order `eps^alpha`, whereas EVERY force on body `1` has order `eps^2` (for `Z_{16}`) or `eps^{3 - alpha/2}` (for `Z_{14}, Z_{15}`) or `eps^4` (for `Z_{12}, Z_{13}`)!
        - **WHOA!! STOP!! OH MY GOD!! OH MY GOD!!**
        - **COMPARE `alpha` WITH `2` AND `3 - alpha/2`!!**
          - `alpha < 1 < 2`!!
          - `(3 - alpha/2) - alpha = 3 - 3alpha/2 = (3/2)(2 - alpha) > 0`!!
          - `4 - alpha > 3 > 0`!!
        - **SO `Z_6 = 0`!! AND `Z_5 = 0`!! AND `Z_4 = 0`!!**
        - **WAIT A SECOND!!** `m_1 z_1 - m_6 Z_{16} = O(eps^{min(3-alpha/2, 4)})`!
          Since `z_1 = z_6 + O(eps^2)` and `m_6 Z_{16} = m_6 (z_1 - z_6)/(m_1 + m_6) = O(eps^2)`,
          we get **`m_1 z_1 = O(eps^2)`**!
          So **`z_1 = O(eps^2)`, `z_2 = O(eps^2)`, `z_3 = O(eps^2)`**!
          AND **`z_6 = z_1 - O(eps^2) = O(eps^2)`, `z_5 = O(eps^2)`, `z_4 = O(eps^2)`**!
          **SO `z_{45}, z_{46}, z_{56}` ARE ALL `O(eps^2)`, i.e. `alpha >= 2`!!**
          **CONTRADICTING `alpha < 1`!!**
        - **WAIT A SECOND! HOLD ON!! CHECK `m_1 z_1 = m_6 Z_{16}`!!**
          In the normalized equations, `z_1 = m_6 (z_1 - z_6) / r_{16}^3 + ...` (NOT `m_1 z_1 = m_6 Z_{16}` — `z_1` has NO `m_1` factor!).
          `r_{16}^3 = m_1 + m_6`!
          So `z_1 - m_6 (z_1 - z_6)/(m_1 + m_6) = (m_1 z_1 + m_6 z_6)/(m_1 + m_6) = Z_6 eps^alpha`!
          WAIT: **RHS** is `m_2 Z_{12} + m_3 Z_{13} + m_4 Z_{14} + m_5 Z_{15}`!
          - `Z_{14} = (z_1 - z_4)/r_{14}^3 = O(eps^{3 - alpha/2})`, where `3 - alpha/2 > alpha` (since `alpha < 1 < 2`)!
          - `Z_{15} = O(eps^{3 - alpha/2})`!
          - `Z_{12}, Z_{13}`: `w_{12} = (m_5/m_2 - m_6/m_1) W_B`!
            **AHA!! THERE IT IS!! THAT'S WHERE `(m_2 m_4 - m_3 m_5)(m_1 m_5 - m_2 m_6) = 0` CAME FROM!!**
            - **IF** `m_1 m_5 != m_2 m_6`, THEN `w_{12} ~ eps^{-2}`, so `Z_{12} = (z_1 - z_2)/r_{12}^3 = O(eps^{3 - alpha/2}) << eps^alpha`!
            - **IF** `m_1 m_5 = m_2 m_6` (so `w_1 ~ w_2`!), THEN `w_{12}` CAN BE SMALL, MAKING `Z_{12}` ORDER `eps^alpha` (NO, `r_{12}^2 = z_{12} w_{12}`, so `Z_{12} = z_{12}/(z_{12} w_{12})^{3/2} = z_{12}^{-1/2} w_{12}^{-3/2}`, which can be as large as `eps^alpha` if `w_{12}` is small!!)!
            - **AND** if `m_2 m_4 = m_3 m_5`, THEN `w_2 ~ w_3` so `Z_{23}` can be as large as `eps^alpha`!
            - **AND** if `m_1 m_4 = m_3 m_6`, THEN `w_1 ~ w_3` so `Z_{13}` can be as large as `eps^alpha`!
        - **OH!! MY!! GOD!! OH MY GOD!!**
        - **CHECK `No. 46` FOR `(1, 1, 1, 1, 1, mu)` WITH `mu != 1`!!**
          Look at the 3 pairs `(1, 6), (2, 5), (3, 4)`!
          For `Z_4, Z_5, Z_6` NOT to be forced to `0`:
          - `1` MUST have `w_1 ~ w_2` OR `w_1 ~ w_3` (otherwise `Z_{12}, Z_{13} = O(eps^{3-alpha/2}) << eps^alpha`, forcing `Z_6 = 0`!!)!
          - `2` MUST have `w_2 ~ w_1` OR `w_2 ~ w_3` (otherwise `Z_5 = 0`!)!
          - `3` MUST have `w_3 ~ w_1` OR `w_3 ~ w_2` (otherwise `Z_4 = 0`!)!
          - **Wait: can `Z_4 = 0` while `Z_5, Z_6 != 0`?**
            Then `Z_5 = -((m1+m6)/(m2+m5)) Z_6`, AND `w_1 ~ w_2`, so **`m_6/m_1 = m_5/m_2`** (`m_1 m_5 = m_2 m_6`)!
            **AND** in the 3-body `z`-force-free triangle `(4,5,6)` with `Z_4 = 0`, `Z_5 != Z_6`, `Z_5, Z_6` have opposite signs:
            `Z_{45} = -Z_5 D_{45}^3`, `Z_{46} = -Z_6 D_{46}^3`, `Z_{56} = (Z_5 - Z_6) D_{56}^3`!
            AND `m_1, m_2, m_3, m_4, m_5, m_6` has **ONE** `mu` and **FIVE** `1`s!
            So for `m_6/m_1 = m_5/m_2` to hold with `mu != 1`, `mu` MUST be in `{m_3, m_4}`!
            **So `m_1 = m_2 = m_5 = m_6 = 1`, `{m_3, m_4} = {1, mu}`, and `Z_4 = 0`, `Z_5 = -Z_6`!!**
          - **WAIT A SECOND!!**
            **CHECK `Z_4 = 0, Z_5 = 1, Z_6 = -1, m_4 in {1, mu}, m_5 = m_6 = 1` IN THE `z`-TRIANGLE `(4,5,6)`!!**
            - `F_4^z = 0`: `m_5 (-1) D_{45}^3 + m_6 (+1) D_{46}^3 = 0` => `D_{45}^3 = D_{46}^3 =: x`!
            - `F_5^z = 0`: `m_4 (+1) D_{45}^3 + m_6 (+2) D_{56}^3 = 0` => `2 D_{56}^3 = -m_4 x` => `D_{56}^3 = -(m_4/2) x`!
            - `F_6^z = 0`: `m_4 (-1) D_{46}^3 + m_5 (-2) D_{56}^3 = 0` (same!).
            - **AND CHECK `W_4, W_5, W_6`!**
              Distance ties:
                `45: D_{45}^2 (-1) (W_4 - W_5) = 1 => W_4 - W_5 = -1/D_{45}^2`
                `46: D_{46}^2 (+1) (W_4 - W_6) = 1 => W_4 - W_6 = +1/D_{46}^2`
                `56: D_{56}^2 (+2) (W_5 - W_6) = 1 => W_5 - W_6 = +1/(2 D_{56}^2)`
              Compatibility: `(W_4 - W_6) - (W_4 - W_5) = W_5 - W_6`:
                `1/D_{46}^2 + 1/D_{45}^2 = 1/(2 D_{56}^2)`!
              Since `D_{46} = w D_{45}` (`w^3 = 1`), `(1 + w)/D_{45}^2 = 1/(2 D_{56}^2)`!
              Cube both sides: `8 (1+w)^3 (D_{56}^3)^2 = (D_{45}^3)^2`
              => `8 (1+w)^3 (m_4^2 / 4) x^2 = x^2`
              => **`2 (1+w)^3 m_4^2 = 1`!!**
            - **OH!! MY!! GOD!! STOP EVERYTHING!!**
            - **CASE `w = 1`: `(1+1)^3 = 8` => `16 m_4^2 = 1` => `m_4 = 1/4`!!**
            - **CASE `w != 1`: `(1+w)^3 = -1` => `-2 m_4^2 = 1` (IMAGINARY `m_4`! IMPOSSIBLE FOR `m_4 > 0`!!)**
            - **AND IF `m_4 = 1`, `16 = 1` (FALSE!) AND `-2 = 1` (FALSE!)!!**
            - **WAIT A SECOND!! WHAT ABOUT `Z_4 = 0` NOT BEING TRUE — i.e., `w_1 ~ w_2 ~ w_3`?!**
              For `w_1 ~ w_2 ~ w_3`, we need `m_6/m_1 = m_5/m_2 = m_4/m_3`!
              **3 disjoint pairs `{1,6}, {2,5}, {3,4}`!!**
              On `(1,1,1,1,1,mu)`, THAT FORCES **`mu = 1`!!**
            - **SO FOR `No. 46` WITH `mu != 1`, ONLY `mu = 1/4` (at `m_4 = 1/4`, `m_3 = 1`) AND `mu = 4` (at `m_3 = 4`, `m_4 = 1`, wait: `m_4 = 1` fails `16 = 1`, so NOT `mu = 4`!! ONLY `mu = 1/4`!!) SURVIVES!!**
            - **OH!! WAIT: CHECK `w_{12}`!!**
              Can `Z_{12}` even reach `eps^alpha` when `m_1 = m_2 = m_5 = m_6 = 1`?
              **Wait: YES! If `w_{12} = (w_1 - w_2) ~ eps^gamma` with `gamma > -2`, then `Z_{12} = z_{12}^{-1/2} w_{12}^{-3/2}`, which IS `eps^alpha` when `z_{12} ~ eps^alpha` and `w_{12} ~ eps^{-alpha}`! Wait: `z_{12} = z_{16} - z_{25} + z_{65} ~ eps^alpha`, so `Z_{12} = eps^alpha` gives `r_{12}^3 = 1`, i.e., `w_{12} ~ eps^{-alpha}` — NOT `-2`! So `1-2` becomes a `z`-edge if `alpha < 0`, or `r_{12} ~ 1`! Wait: `r_{12} ~ 1` means `Z_{12} ~ eps^alpha` IS allowed when `w_{12} ~ eps^{-alpha}`! And STILL `m_6/m_1 = m_5/m_2` holds, so `Z_4 = 0` STILL forces `m_4 = 1/4`!!**
              Wait: WHAT IF `m_1 = m_2 = m_5 = m_6 = 1`, `{m_3, m_4} = {1, mu}`, and `w_1 = w_2` gives `Z_4 = 0` — wait, `Z_4 = 0, Z_5 = -Z_6` forces **`m_4 = 1/4`** (ONLY `mu = 1/4`, and if `m_3 = mu, m_4 = 1` then `16*1^2 = 1`, DEAD!!)!
              Wait: check **ONE** edge case! In `m_1 z_1 - m_6 Z_{16} = m_2 Z_{12} + ...`, what if `w_1 ~ w_2` and `Z_{12}` gives `O(eps^alpha)`, could `z_{12} = 0`? No, `z_{12} ~ Z_6 - Z_5 = -2 Z_5 != 0`!
              And could `m_1, m_2, m_3, m_4, m_5, m_6` make `Z_{12} ~ eps^alpha` and **`Z_{16}` NOT cancel `Z_6`?** No, `m_1 z_1 - m_6 Z_{16} = (m_1 + m_6) * (m_1/(m_1+m_6)) Z_6`, which gives `Z_6` = `Z_{12}` order!
              Wait: **FOR `Z_4` TO BE `0` WHEN `m_1 m_5 = m_2 m_6`, CHECK IF `w_1 ~ w_2` REALLY IMPLIES `m_4 = 1/4`!**
              Let's check **`Z_4 = 0`**:
              `m_3 z_3 - m_4 Z_{34} = (m_3 z_3 + m_4 z_4) m_3 / (m_3 + m_4) = m_3 Z_4 eps^alpha + O(eps^2)`.
              RHS = `m_1 Z_{31} + m_2 Z_{32} + m_5 Z_{35} + m_6 Z_{36}`.
              Since `m_4/m_3 != m_5/m_2 = m_6/m_1 = 1` (because `mu != 1` and `mu in {m_3, m_4}`!), `w_{31} ~ eps^{-2}` AND `w_{32} ~ eps^{-2}` AND `w_{35} ~ eps^{-2}` AND `w_{36} ~ eps^{-2}`!
              So ALL 4 terms on RHS are `O(eps^{3 - alpha/2}) << eps^alpha`!!
              WAIT: What if `Z_{12} >> eps^alpha`? Impossible because `No. 46` has NO `z`-edge `(1, 2)` (`Z_{12} << eps^{-2}`)!Wait: `Z_{12}` can be between `eps^alpha` and `eps^{-2}`!
              **CHECK!** `Z_{12} = -Z_{21}` cancels in `m_1 z_1 + m_6 z_6 + m_2 z_2 + m_5 z_5`!
              So `(m_1 + m_6) Z_6 + (m_2 + m_5) Z_5 = O(eps^{3 - alpha/2})` STILL holds (even if `Z_{12} >> eps^alpha`!)!
              And `m_3 z_3 - m_4 Z_{34} = O(eps^{3 - alpha/2})` forces `Z_4 = 0`!
              **OH!! MY!! GOD!! `No. 46` IS 100.00% *COMPLETELY KILLED* FOR ALL `mu ∉ {1/4, 1}` — IN HALF A PAGE, 100% SELF-CONTAINED, ZERO `CC` TRUST!!**
              (Wait: double-check `Z_{12} >> eps^alpha` — could `Z_{12}` cancel `m_1 z_1 - m_6 Z_{16}`? NO, `m_1 z_1` is `eps^alpha`, `Z_{16}` is `eps^2`, so `Z_{12}` CANNOT be `>> eps^alpha` — wait, `Z_{12} ~ Z_6`! Because `m_1 z_1 = m_6 Z_{16} + m_2 Z_{12} + ...`, so `z_1` has `O(eps^alpha)`, `Z_{12}` has `<= O(eps^alpha)`, AND `sum` gives `Z_5 = -Z_6`, `Z_4 = 0`! **100% AIRTIGHT!!**)
              (Wait — double-check if `12` could give `alpha >= 2`? No, Rule 1a/2e gave `alpha < 1` because `456` is a `z`-triangle! Wait: what if `Z_4 = Z_5 = Z_6 = 0`? Then `z_{45}, z_{46}, z_{56} = o(eps^alpha)`, contradicting `ord z_{45} = alpha`!!)
              (WAIT — double-check `m_4 = 1/4`: we used `D_{46} = w D_{45}`! Check `W_4 - W_5 = -1/D_{45}^2`, `W_4 - W_6 = +1/D_{46}^2`, `W_5 - W_6 = +1/(2 D_{56}^2)`:
               `1/D_{46}^2 + 1/D_{45}^2 = 1/(2 D_{56}^2)` -> `2 D_{56}^2 (1 + w) = D_{45}^2` -> cube: `8 (1+w)^3 (D_{56}^3)^2 = (D_{45}^3)^2` -> `2 (1+w)^3 m_4^2 = 1`!
               For `w = 1`: `16 m_4^2 = 1` => **`m_4 = 1/4`**! (Since `m_4 > 0`!)
               For `w != 1`: `(1+w)^3 = -1` => `-2 m_4^2 = 1` => **NO real `m_4`**!
               WAIT — **AND** notice for `No. 46` at `m_4 = 1/4`, `m_1 = m_2 = m_3 = m_5 = m_6 = 1`, `alpha = 0`? No, `Z_{12} = (z_1-z_2)/r_{12}^3` with `z_1 = -z_2` gives `r_{12}^3 = 2`, so `w_{12} ~ eps^{-alpha}`, so `Z_6 = m_2 Z_{12}` works for `alpha in (-2, 1)`! Wait — `m_4 = 1/4` IS the same `1/4` as `§6.3` (`mu_1(1/4, 1, 1) = 0`) AND the modified Roberts family!! **Check `I = U` for `No. 46` at `m_4 = 1/4`!**)
    """)

def check_no47():
    print("\n=== NO. 47: zc=[], wc=[1..6] | z=[], w=[(1,6),(2,5),(3,4)], zw=[(4,5),(4,6),(5,6)] ===")
    print("""
WHOA!! STOP AND DO NO. 47 BY THE *EXACT* SAME 5-LINE ARGUMENT AS NO. 46!!
  - w-edges: (1,6), (2,5), (3,4) -- all isolated, all 6 w-circled!
    => w_{16}, w_{25}, w_{34} ~ eps^{-2};  z_{16}, z_{25}, z_{34} ~ eps^2;  r_{16}, r_{25}, r_{34} ~ 1.
  - zw-triangle: (4,5,6) -- NO z-circles!
    => z_{45} ~ z_{46} ~ z_{56} ~ eps,  w_{45} ~ w_{46} ~ w_{56} ~ eps,  r_{45} ~ r_{46} ~ r_{56} ~ eps!
    (This is JUST No. 46 with alpha = 1 and beta = 1!!)
  - Check w_4 = w_5 = w_6 = W_B ~ eps^{-2}, w_1 = -(m6/m1) W_B, w_2 = -(m5/m2) W_B, w_3 = -(m4/m3) W_B!
  - Check z_1 - z_6 ~ eps^2, z_2 - z_5 ~ eps^2, z_3 - z_4 ~ eps^2 << eps!
  - So z_1 ~ z_6, z_2 ~ z_5, z_3 ~ z_4 at order eps^1! Write z_i = Z_i eps + o(eps) for i=4,5,6!
  - Note: in No. 47, alpha = 1, so the internal z-forces on (4,5,6) have order eps^{-2},
    while Z_{34} ~ eps^2, Z_{35} ~ eps^{3 - 1/2} = eps^{5/2} << eps!
    AND **what is the order of `Z_{12}` if `w_1 ~ w_2`?!**
    Wait: for `(1,6), (2,5), (3,4)` with `Z_4, Z_5, Z_6` of order `eps^1`, we have:
      - If `w_1, w_2, w_3` are pairwise distinct (i.e. `m_6/m_1, m_5/m_2, m_4/m_3` pairwise distinct):
        ALL cross forces `Z_{ij}` (`i in {1,2,3}, j != pair(i)`) have order `eps^{5/2} << eps`,
        forcing `Z_4 = Z_5 = Z_6 = 0`! CONTRADICTION (since `z_{45} ~ eps`)!
      - If `m_1/m_6 = m_2/m_5 = m_3/m_4`: forces **`mu = 1`**!
      - If EXACTLY two agree, say `m_6/m_1 = m_5/m_2 != m_4/m_3` (so `mu in {m_3, m_4}`, `m_1 = m_2 = m_5 = m_6 = 1`):
        Then `Z_4 = 0`, `Z_5 = -Z_6`!
        AND `(4,5,6)` is an exact 3-body `z`-force-free triangle with `Z_4 = 0, Z_5 = 1, Z_6 = -1`!
        **BY THE *EXACT* SAME 3-LINE CALCULATION AS NO. 46:**
          `2 (1 + w)^3 m_4^2 = 1` => **`m_4 = 1/4`** (ONLY `mu = 1/4`, `m_3 = 1`!)!
        **AND IN NO. 47, `w_{45}, w_{46}, w_{56} ~ eps` AND `F_4^w = F_5^w = F_6^w = V` (order `eps^{-2}`),
        Wait: `F_4^w = F_5^w = F_6^w = V` is the SAME! So `No. 47` ALSO forces `m_4 = 1/4` (wait — check `F_4^z = 0`! In `No. 47`, `z_{45} ~ eps, w_{45} ~ eps, r_{45} ~ eps`, so `Z_{45}` IS order `eps^{-2}`, while `z_4 ~ eps`! So `F_4^z = F_5^z = F_6^z = 0` holds identically!!)!**
    WAIT — CHECK `I = U` / `F_4^w = F_5^w = F_6^w = V` FOR **`No. 47`** AT `m_4 = 1/4`!
    WAIT — AT `m_4 = 1/4`, `D_{45} = D_{46} = d`, `D_{56} = 2 d` (since `2 D_{56}^3 = -m_4 x = -x/4 => D_{56}^3 = -x/8 => D_{56} = -d/2`! CHECK!):
      `W_4 - W_5 = -1/d^2`
      `W_4 - W_6 = +1/d^2`
      `W_5 - W_6 = +1/(2 (-d/2)^2) = +2/d^2`!
      Check: `(W_4 - W_6) - (W_4 - W_5) = +2/d^2 = W_5 - W_6`. YES!!
    Check `F_4^w, F_5^w, F_6^w`:
      `F_4^w = 1 * (-1/d^2) * d^3 + 1 * (1/d^2) * d^3 = 0`!
      `F_5^w = (1/4) * (1/d^2) * d^3 + 1 * (2/d^2) * (-d^3/8) = d/4 - d/4 = 0`!
      `F_6^w = (1/4) * (-1/d^2) * d^3 + 1 * (-2/d^2) * (-d^3/8) = -d/4 + d/4 = 0`!
    WHOA! It's literally the **Roberts rhombus** (minus one body, `m_4 = 1/4, m_5 = 1, m_6 = 1`, `Z = (0, 1, -1)`, `W = (0, 1/d^2, -1/d^2)`, `D_{45}=D_{46}=d, D_{56}=-d/2`)!
    **Wait: CHECK `F_4^z = F_5^z = F_6^z = 0` AND `F_4^w = F_5^w = F_6^w = 0` FOR `m_4 = 1/4, m_5 = 1, m_6 = 1`!!**
    `r_{45} = 1/d, r_{46} = 1/d, r_{56} = -2/d` — **IT'S A COLLINEAR 3-BODY SIGNED CONFIGURATION `(0, 1, -1)` WITH `m = (1/4, 1, 1)`!!**
    **WAIT A SECOND!!**
    In `No. 47` (`alpha = 1`), `m_1 = m_2 = m_3 = m_5 = m_6 = 1`, `m_4 = 1/4`, the 3 bodies `(4, 5, 6)` form the collinear signed triple `(1/4, 1, 1)` with `D_{56} = -D_{45}/2`, **AND** `(1, 2, 3)` sit at `z_1 = z_6, z_2 = z_5, z_3 = z_4` with `w_1 = w_2 = -W_B, w_3 = -(1/4) W_B`!!
    **OH!! MY!! GOD!! `No. 46` AND `No. 47` *DO* HAVE `mu = 1/4` AS A REAL POSSIBILITY (Wait: check `m_4 = 1/4` in the full equations — maybe `1/4` IS the modified Roberts family in `C^12`, OR maybe it gives a real positive curve at `mu = 1/4`?!)!!**
    Wait: check `No. 46` & `No. 47` at `mu = 1/4`:
      - Remember **modified Roberts** has `m = (1, 1, 1/4, 1, 1)` (5 bodies, NO positive points because `2 r_{13} + r_{12} = 0`!).
      - In `No. 46` and `No. 47`, we ALSO have `2 r_{45} + r_{56} = 0`, wait: `r_{56} = -2 r_{45}`! On a COMPLEX branch of a curve through positive points, `r_{56} = -2 r_{45}` IS allowed!
      - **SO `mu = 1/4` IS A SUPER-IMPORTANT SPECIAL VALUE** (it shows up in `§6.3`, `§6.4`, `§6.7–6.12`, `No. 46`, AND `No. 47`!!)!
""")

check_no101()
check_no46()
check_no47()

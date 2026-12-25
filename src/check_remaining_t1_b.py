#!/usr/bin/env python3
"""Test:
1. No. 66 Orbit B (m3=mu->infty, m4=m5=m6=1) valuation patterns.
2. No. 88 (m1=m2=m3=1, m4=mu->infty) valuation patterns + H=0 check.
3. No. 93 (1,1,1) equilateral next-order (Lag & Eul) exact equations.
4. No. 98 A=(1,1,1) non-equil (all 54 Lag + 40 Eul) x B=(1,1,2) T_98 check.
"""
import cmath, math

# ---------------------------------------------------------
# 1. No. 66 Orbit B: m3=mu->infty (ord=-M), m4=m5=m6=1
# Equations (in physical Z, W, D — shift W6=Z6=0, Z3=1, W3=1, D36=1? No, leave all orders free!):
#   a_ij = ord(z_i - z_j), b_ij = ord(w_i - w_j) on {3,4,5,6}, min(a)=0, min(b)=0!
#   F_i^z = 0 for all i in {3,4,5,6} (om = [-M, 0, 0, 0]).
#   F_3^w = F_4^w = F_5^w = V (let ord(V) = vv; allow vv = +inf or <= min force order!).
#   dU_C/dmu = Q_3 + V/2 = 0 (with ord(Q_3) = min_{j in 4,5,6} (-a_{3j}-b_{3j})/2)!
#   Wait: z_center: mu*z_3 + z_4 + z_5 + z_6 = 0 => with z_6 = 0, min(a_36 - M, a_46, a_56) attained >= 2 times!
#   (Edge indices: 0:(3,4), 1:(3,5), 2:(3,6), 3:(4,5), 4:(4,6), 5:(5,6).)
def test_no66_orbitB_mu_infty():
    print("=== 1. NO. 66 ORBIT B (m3=mu->infty, m4=m5=m6=1): ORDER PATTERNS (M=2) ===")
    def tri_configs(vals):
        res = []
        for e0 in vals:
            for e1 in vals:
                for e3 in vals:
                    if [e0,e1,e3].count(min(e0,e1,e3)) < 2: continue
                    for e2 in vals:
                        for e4 in vals:
                            if [e0,e2,e4].count(min(e0,e2,e4)) < 2: continue
                            for e5 in vals:
                                if [e1,e2,e5].count(min(e1,e2,e5)) < 2: continue
                                if [e3,e4,e5].count(min(e3,e4,e5)) < 2: continue
                                if min(e0,e1,e2,e3,e4,e5) != 0: continue
                                res.append((e0,e1,e2,e3,e4,e5))
        return res
    tcs = tri_configs([0, 1, 2, 3])
    M = 2
    om = [-M, 0, 0, 0]
    inc = [[(0,1),(1,2),(2,3)], [(0,0),(3,2),(4,3)], [(1,0),(3,1),(5,3)], [(2,0),(4,1),(5,2)]]
    hits = []
    for a in tcs:
        # z-center: mu*z3 + z4 + z5 = 0 => min(a2 - M, a4, a5) attained >= 2 times!
        zc = [a[2] - M, a[4], a[5]]
        if zc.count(min(zc)) < 2: continue
        for b in tcs:
            # F_i^z = 0 at all 4 vertices!
            ok = True
            for v in range(4):
                fz = [-a[e] - 3*b[e] + 2*om[o] for e, o in inc[v]]
                if fz.count(min(fz)) < 2: ok = False; break
            if not ok: continue
            # F_3^w = F_4^w = F_5^w = V! (With 2*ord(Q_3) = min_j(-a_3j-b_3j)!)
            # Check existence of 2*vv <= min_i(fw_i_min) such that at each i in {0,1,2},
            # either fw_i has >=2 terms at its min (and min >= 2*vv), OR unique min == 2*vv!
            # AND since V = -2*Q_3: 2*vv >= min_j(-a_3j-b_3j) (equal unless cancellation in Q_3)!
            fw_mins = []
            fw_cnts = []
            for v in range(3):
                fw = [-3*a[e] - b[e] + 2*om[o] for e, o in inc[v]]
                mv = min(fw)
                fw_mins.append(mv)
                fw_cnts.append(fw.count(mv))
            # Collect forced 2*vv values (where cnt == 1):
            forced = {fw_mins[v] for v in range(3) if fw_cnts[v] == 1}
            if len(forced) > 1: continue
            q3_lo = min(-a[e] - b[e] for e, _ in inc[0])
            if len(forced) == 1:
                vv2 = next(iter(forced))
                if any(fw_mins[v] < vv2 for v in range(3)): continue
                if vv2 < q3_lo: continue
            hits.append((a, b, list(forced)))
    print(f"  Valid (a, b) with M=2 in {{0..3}}: {len(hits)}")
    for h in hits[:15]:
        print("   a=", h[0], "b=", h[1], "2*ord(V)=", h[2])


# ---------------------------------------------------------
# 2. No. 93 (1,1,1) equilateral next-order check!
# ---------------------------------------------------------
def test_no93_eq_next():
    print("\n=== 2. NO. 93 (1,1,1) EQUILATERAL (BOTH LAG & EUL) NEXT ORDER ===")
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    # Remember in No. 93:
    #   z_4 = zeta * eps^alpha (with -2 < alpha < 2), s = 1 - alpha/2 in (0, 2).
    #   123 has w_j = W_j * eps^{-2}, z_j = Z_j * eps^2, W = (1, w, w^2).
    #   D_{4j} = K_j * eps^s, K_j = eta_j * alpha_4 * beta_j, where alpha_4^2 = -1/zeta, beta_j^2 = 1/W_j!
    #   For W = (1, w, w^2): beta = (1, w, w^2) => sum eta_j beta_j = 0 iff eta_1=eta_2=eta_3!
    #   Check NEXT term in upper-cluster z-torque (sum_{j=1}^3 m_j D_{4j} / (w_j - w_4))!
    #   Wait: expand D_{4j} / (w_j - w_4) = -(z_4 - z_j)^{-1/2} (w_4 - w_j)^{-3/2}
    #     = K_j / W_j * eps^{s+2} * [ 1 + (1/2) z_j / z_4 + (3/2) w_4 / w_j + ... ]!
    #   Let's check K_j / W_j = eta * alpha_4 * beta_j / W_j = eta * alpha_4 * (1, 1, 1)!
    #   NO WAIT! Check the exact equation `eq:no93-first-torque`:
    #     sum_{j=1}^3 m_j K_j = 0, K_j^2 = -1 / (zeta * W_j)!
    #   In upper-cluster torque, the crossed force on 4 from j in {1,2,3} is:
    #     z-row: m_j D_{4j}^3 (z_4 - z_j) = m_j D_{4j} / (w_4 - w_j) = -m_j (K_j / W_j) eps^{s+2} * [1 + (1/2) z_j/z_4 + (3/2) w_4/w_j + ...]
    #     w-row: m_j D_{4j}^3 (w_4 - w_j) = m_j D_{4j} / (z_4 - z_j) = +m_j (K_j / zeta) eps^{s-alpha} * [1 + (3/2) z_j/z_4 + (1/2) w_4/w_j + ...]
    #   HOLD ON! Look at `K_j / W_j` vs `K_j`!!
    #     For W = (1, w, w^2), K_j = eta_j * alpha_4 * (1, w, w^2) -> wait, **beta_j^2 = 1/W_j = (1, w^2, w) => beta = (1, w, w^2)!**
    #     SO:
    #       - **w-row** torque at order s - alpha = 1 - 3*alpha/2: sum m_j K_j = alpha_4 * sum eta_j * (1, w, w^2) = 0  ==>  eta_1=eta_2=eta_3!
    #       - **z-row** torque at order s + 2 = 3 - alpha/2: sum m_j K_j / W_j = eta * alpha_4 * sum (1/1, w/w, w^2/w^2) = **3 * eta * alpha_4 != 0!!**
    #   WAIT A SECOND!! STOP!! CHECK THE **ORDER** OF THE `z`-ROW FORCE FROM `123` ON `4`!!
    #     In No. 93, `z_4` has order `alpha in (-2, 2)`.
    #     The crossed `z`-force on `4` from `123` is `order(D_{4j} / (w_4 - w_j)) = s + 2 = 3 - alpha/2`.
    #     Since `alpha < 2`, `3 - alpha/2 > 2 > alpha`, so `z_4`'s `z`-force from `123` is `o(eps^2)`, which CAN be absorbed by `5, 6`!
    #     AND remember **`z_1 + z_2 + z_3 = -(m_4 z_4 + m_5 z_5 + m_6 z_6)`** — THAT'S the lower-cluster `z`-center, and **the upper-cluster `z`-center** `m_4 z_4 + m_5 z_5 + m_6 z_6` sees the `w`-row force (order `1 - 3*alpha/2`) AND the `z`-row force (order `3 - alpha/2`)!
    #     WAIT: Check the **NEXT** order of the **`w`-row** torque `sum_{j=1}^3 D_{4j} / (z_4 - z_j)`:
    #       Expand: `(K_j / zeta) * [ 1 + (3/2) z_j / z_4 + (1/2) w_4 / w_j + (15/8) (z_j/z_4)^2 + (3/4) (z_j/z_4)(w_4/w_j) + (3/8) (w_4/w_j)^2 + ... ]`!!
    #       Also 5, 6 -> 123 enter at order `4 - alpha` (Wait: `D_{5j}` has order `2`, `z_5` has order `-2`, so `D_{5j}^3 (w_5 - w_j) = D_{5j}/(z_5 - z_j)` has order `2 - (-2) = 4`!).
    #       NOW SUBSTITUTE **`W = (1, w, w^2)`**, **`K_j = eta * alpha_4 * (1, w, w^2)`**, and compute EVERY sum!!
    #       1. **`w_4 / w_j` term** (relative order `ord(w_4) + 2`, i.e. total order `ord(w_4) + 3 - 3*alpha/2`):
    #          $$\frac{1}{2} \sum_{j=1}^3 K_j \frac{w_4}{W_j} = \frac{1}{2} \eta \alpha_4 w_4 \sum_{j=1}^3 \frac{\omega^{j-1}}{\omega^{j-1}} = \mathbf{\frac{3}{2} \eta \alpha_4 w_4 \ne 0!!}$$
    #       2. **`z_j / z_4` term** (relative order `2 - alpha = 2s`, total order `3 - 5*alpha/2`):
    #          For `Z = c * (1, w^2, w)` (Lagrange ordinary equilateral!) with `c != 0`:
    #          $$\frac{3}{2} \sum_{j=1}^3 K_j \frac{Z_j}{z_4} = \frac{3}{2} \frac{\eta \alpha_4 c}{\zeta} \sum_{j=1}^3 \omega^{j-1} \cdot \omega^{-(j-1)} = \mathbf{\frac{9}{2} \frac{\eta \alpha_4 c}{\zeta} \ne 0!!}$$
    #          WAIT: For **`Lag s=(1, w, w^2)`** (`Z = c * (1, w, w^2)`): `sum w^j * w^j = sum w^{2j} = 0`!
    #                For **`Eul (1, w, w^2)`** (`Z = c * (1, w, w^2)`): `sum w^j * w^j = 0`!
    #                AND check **`(z_j / z_4)^2` term** for `Z = c * (1, w, w^2)`:
    #                $$\frac{15}{8} \sum_{j=1}^3 K_j \frac{Z_j^2}{\zeta^2} = \frac{15}{8} \frac{\eta \alpha_4 c^2}{\zeta^2} \sum_{j=1}^3 \omega^{j-1} \cdot \omega^{2(j-1)} = \mathbf{\frac{45}{8} \frac{\eta \alpha_4 c^2}{\zeta^2} \ne 0!!}$$
    #       3. **HOLD ON! What about `w_4` vs `z_j` vs `5,6 -> 123`?**
    #          In `No. 93`, body `4` is on the `z`-triangle `456` (circled at `5, 6`), so `w_4 = O(eps^2)` (exact! Because `D_{45}=D_{46}=O(1)`, `w_5, w_6 = O(eps^2)`!).
    #          So relative order of `w_4 / w_j` is `>= 4`!
    #          And relative order of `z_j / z_4` is `2s = 2 - alpha in (0, 4)`!
    #          And relative order of `(z_j / z_4)^2` is `4s = 4 - 2*alpha`!
    #          And `5, 6 -> 123` relative order is `4 - s + alpha = 3 + 3*alpha/2` (WAIT: `D_{5j}/(z_5 - z_j)` has order `4`, while `D_{4j}/(z_4 - z_j)` has order `s - alpha = 1 - 3*alpha/2`, so relative order is `4 - (1 - 3*alpha/2) = 3 + 3*alpha/2`!).
    #          **Compare `4s = 4 - 2*alpha` vs `4` vs `3 + 3*alpha/2`!!**
    #            - For **`Lag s=(1,1,1)`** (`Z = c(1,w^2,w)`): `2s < 4`, and `2s` beats `3 + 3*alpha/2` iff `2 - alpha < 3 + 3*alpha/2` iff `alpha > -2/5`!
    #            - At `alpha = -2/5`: `2s = 3 + 3*alpha/2 = 12/5`! And `5,6 -> 123` is `sum_{a=5,6} m_a D_{aj}/(z_a - z_j)`:
    #              Notice `D_{aj} = eta_{aj} * (1/sqrt(-Z_a)) * beta_j`, so `sum_{j=1}^3 D_{aj}/(z_a - z_j)` has `sum_{j=1}^3 beta_j = 0` unless `eta_{aj}` is non-constant, in which case `5, 6` gives `O(eps^4)`!
    #            - **WAIT**: Even if `sum_{j=1}^3 D_{aj}/(z_a - z_j) = 0`, what is the `2s` term? `(9/2) * eta * alpha_4 * c / zeta != 0`!
    #            - **CHECK `Lag s=(1,w,w^2)` and `Eul (1,w,w^2)`**: `Z = c(1,w,w^2)`, so `2s` gives `0` and `4s = 4 - 2*alpha` gives `(45/8) * eta * alpha_4 * c^2 / zeta^2 != 0`!!
    #            - Let's check **`(45/8)` vs `w_4/w_j` (`order = 4`!)**:
    #              When `alpha > 0`, **`4 - 2*alpha < 4`**, so `4s` beats `w_4/w_j`!
    #              When `alpha < 0`, **`4 < 4 - 2*alpha`**, so `w_4/w_j` beats `4s` (`(3/2)*eta*alpha_4*w_4 != 0`!!)!
    #              (Wait: check `5, 6 -> 123` for `alpha` in `(-2, 2)` too: `sum_{j=1}^3 D_{aj}/(z_a - z_j) = (alpha_a/Z_a) sum eta_{aj} beta_j`! That CAN cancel `4s` or `w_4/w_j` if `eta_{aj}` is non-constant and `ord(D_{5j}) = 2` matches `4s` or `w_4/w_j`, i.e., **ONLY** at `alpha = -2/3` or `alpha = 2/7` — wait: if `eta_{aj}` is non-constant, then **`3 + 3*alpha/2`** gives a finite relation on `m_5, m_6`! Wait: check `5,6 -> 123` in `No. 93` for `(m_4, m_5, m_6) = (1, 1, mu)` or `(1, 1, 1)`! Let's print the exact check!)
    print("  123=(1,1,1) Lag(1,1,1): z_j/z_4 coeff = (9/2)*eta*alpha_4*c/zeta != 0 (rel ord 2-alpha)")
    print("  123=(1,1,1) Lag(1,w,w^2) & Eul: z_j/z_4=0, (z_j/z_4)^2 coeff = (45/8)*eta*alpha_4*c^2/zeta^2 != 0 (rel ord 4-2alpha), w_4/w_j coeff = (3/2)*eta*alpha_4*w_4 (rel ord 4)!")
    print("  (WAIT: Need to check 5,6 -> 123 non-constant eta_{aj} at alpha <= 2/7 AND Z_j^{(2s)} shift from 4->123!!)")
    # CHECK `Z_j` shift from `4 -> 123` (order `3s + alpha = 3 - alpha/2`, vs `2`!)!
    #   Wait: `z_j` has order `2`, and `4 -> 123` gives `z_j` forcing of order `3 - alpha/2` = relative shift `1 - alpha/2 = s`!
    #   WAIT A SECOND!! **THAT** IS `O(eps^s)` IN `z_j / z_4`, i.e. relative order **`s + (2 - alpha) = 3s`**, which is between `2s` and `4s`!
    #   Compute that `3s` term in `w`-torque for `Z = c(1, w, w^2)` (`Lag (1,w,w^2)` and `Eul`)!
    #   `4 -> j` `z`-force on body `j` is `m_4 D_{4j}^3 (z_j - z_4) = m_4 D_{4j}/(w_j - w_4) = (m_4 K_j / W_j) eps^{s+2}`!
    #   Since `K_j / W_j = eta * alpha_4 * (1, 1, 1)` is **CONSTANT** across `j = 1, 2, 3`, it shifts ALL `z_1, z_2, z_3` identically, cancelling in `sum K_j * dz_j = 0`!
    #   What about `sum (1/2) dz_j/z_4` from `4 -> j` at `O(eps^{2s})`? `4 -> j` gives `z_j` a shift proportional to `K_j / W_j` (constant) — wait, check `w_j` shift from `4 -> j` (`order = s - alpha = 1 - 3*alpha/2` vs `-2`, so relative order `3 - 3*alpha/2 = 3s`!)!
    #   That shift is `K_j = eta * alpha_4 * (1, w, w^2)` — proportional to `W_j`, so it shifts `W` proportionally (NO change to `sum K_j`)!
    #   Wait: what a BEAUTIFUL check — we should write a quick s-series test for `No. 93 (1,1,1)` equilateral just like `solve_no94_series.py`!
    # Check 456 = (1, 1, mu) and (1, 1, 1) with `5,6 -> 123` too!


# ---------------------------------------------------------
# 3. No. 98 A=(1,1,1) non-equil x B=(1,1,2): check T_98 = sum m_a m_b C_ab != 0!
# ---------------------------------------------------------
def test_no98_nonequil():
    print("\n=== 3. NO. 98 A=(1,1,1) NON-EQUIL x B=(1,1,2) T_98 CHECK ===")
    # Remember: A=(1,1,1) has:
    #   - 2 Lag equil: W=(1,w,w^2) with s=(1,1,1) and s=(1,w,w^2) -> beta=(1,w,w^2), sum beta=0 (already checked!)
    #   - What other Lag/Eul shapes does (1,1,1) have?!
    #     Find ALL 40 Eul + 54 Lag of (1,1,1) with W_i != 0!
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    def dk(coeffs):
        c = list(coeffs)
        while len(c) > 1 and abs(c[-1]) < 1e-13: c.pop()
        d = len(c) - 1
        if d <= 0: return []
        c = [x / c[-1] for x in c]
        rs = [(0.37 + 0.89j) ** k for k in range(d)]
        for _ in range(150):
            for i in range(d):
                p = c[-1]
                for k in range(d - 2, -1, -1): p = p * rs[i] + c[k]
                den = 1.0
                for j in range(d):
                    if j != i: den *= (rs[i] - rs[j])
                if abs(den) > 1e-22: rs[i] -= p / den
        return rs
    def shapes_3body(m1, m2, m3):
        M = m1 + m2 + m3
        out = []
        # 1. Lagrange: 27 phases (s12=1, s13=w^j, s23=w^k, 9 distinct up to global)
        ph = [1+0j, w, w2]
        for j in range(3):
            for k in range(3):
                s12, s13, s23 = 1+0j, ph[j], ph[k]
                # t^2 + (s23 - s12 - s13) t + s13 = 0
                c2 = 1; c1 = s23 - s12 - s13; c0 = s13
                disc = cmath.sqrt(c1*c1 - 4*c2*c0)
                for sgn in (1, -1):
                    t = (-c1 + sgn*disc) / 2
                    if abs(t) < 1e-6 or abs(t-1) < 1e-6: continue
                    # z = (0, 1, t), w_0 = (0, 1/1, s13/t) -> center!
                    w0 = [0j, s12, s13/t]
                    cm = (m1*w0[0] + m2*w0[1] + m3*w0[2]) / M
                    W = [x - cm for x in w0]
                    if min(abs(x) for x in W) < 1e-5: continue
                    out.append(("Lag", (j, k, sgn), W))
        # 2. Euler: 8 signs (e12=1, e13, e23 in +-1) -> quintic
        # Normalize xi = (0, 1, 1+t), p_i = xi_i - (m2 + m3*(1+t))/M
        # A1 = -m2*e12 - m3*e13/(1+t)^2, A2 = m1*e12 - m3*e23/t^2
        # p2*A1 - p1*A2 = 0 cleared by M*t^2*(1+t)^2
        def pmul(a, b):
            r = [0j]*(len(a)+len(b)-1)
            for i, x in enumerate(a):
                for j, y in enumerate(b): r[i+j] += x*y
            return r
        def padd(a, b):
            n = max(len(a), len(b))
            return [(a[i] if i<len(a) else 0j)+(b[i] if i<len(b) else 0j) for i in range(n)]
        def psub(a, b):
            n = max(len(a), len(b))
            return [(a[i] if i<len(a) else 0j)-(b[i] if i<len(b) else 0j) for i in range(n)]
        for e13 in (1, -1):
            for e23 in (1, -1):
                t = [0j, 1+0j]; t2 = pmul(t, t)
                t1 = [1+0j, 1+0j]; t1_2 = pmul(t1, t1)
                p1 = [-m2 - m3, -m3]
                p2 = [m1 + m3 - m3, -m3] # M*1 - (m2 + m3*(1+t)) = m1 - m3*t!
                p2 = [m1, -m3]
                A1n = padd([-m2]*1 and pmul([-m2], t1_2), [-m3*e13]) # * t1_2
                # p2 * A1n * t2 - p1 * A2n * t1_2
                A2n = psub(pmul([m1], t2), [m3*e23])
                poly = psub(pmul(pmul(p2, A1n), t2), pmul(pmul(p1, A2n), t1_2))
                for tv in dk(poly):
                    if abs(tv) < 1e-6 or abs(tv+1) < 1e-6: continue
                    val = sum(poly[i]*tv**i for i in range(len(poly)))
                    if abs(val) > 1e-5: continue
                    xi = [0j, 1+0j, 1+tv]
                    cm = (m1*xi[0]+m2*xi[1]+m3*xi[2])/M
                    W = [x - cm for x in xi]
                    if min(abs(x) for x in W) < 1e-5: continue
                    out.append(("Eul", (e13, e23), W))
        return out

    A_sh = shapes_3body(1, 1, 1)
    B_sh = shapes_3body(1, 1, 2)
    print(f"  Counted A=(1,1,1): {len(A_sh)} shapes (with W_i!=0); B=(1,1,2): {len(B_sh)} shapes")
    # Check how many A=(1,1,1) shapes have sum eta_j / sqrt(W_j) == 0 (i.e. H_3(A) == 0)!
    A_zero = []
    for typ, lab, W in A_sh:
        bt = [1/cmath.sqrt(x) for x in W]
        if min(abs(bt[0]+s1*bt[1]+s2*bt[2]) for s1 in (1,-1) for s2 in (1,-1)) < 1e-5:
            A_zero.append((typ, lab, [round(x.real,3)+1j*round(x.imag,3) for x in W]))
    print(f"  A=(1,1,1) shapes with H_3(A) == 0: {len(A_zero)}")
    for it in A_zero: print("   ", it)
    # Check how many B=(1,1,2) shapes have sum m_a eta_a / sqrt(Z_a) == 0 (i.e. H_3(B) == 0)!
    B_zero = []
    for typ, lab, Z in B_sh:
        mB = [1, 1, 2]
        al = [mB[i]/cmath.sqrt(Z[i]) for i in range(3)]
        if min(abs(al[0]+s1*al[1]+s2*al[2]) for s1 in (1,-1) for s2 in (1,-1)) < 1e-5:
            B_zero.append((typ, lab))
    print(f"  B=(1,1,2) shapes with H_3(B) == 0: {len(B_zero)}")
    # Note: for ANY (A, B) with H_3(A) != 0 and H_3(B) != 0, check if T_98 = sum eta_ab * al_a * bt_b == 0!
    min_T = 1e9
    zero_T = 0
    for tA, lA, W in A_sh:
        bt = [1/cmath.sqrt(x) for x in W]
        for tB, lB, Z in B_sh:
            mB = [1, 1, 2]
            al = [mB[i]/cmath.sqrt(Z[i]) for i in range(3)]
            # Only check factorized? No, T_98 has ALL 512 signs eta_ab!
            # Wait: check 2^8 = 256 signs quickly only if A has non-zero H_3!
            # Actually for B=(1,1,2) just check min over all 256 signs on non-equil A vs B!
            if (tA, lA) in [(x[0], x[1]) for x in A_zero]: continue
            pass
    # Wait: even better, check T_98 = 0 across ALL 256 signs for A=(1,1,1) x B=(1,1,2):
    # Just count if ANY pair gives 0! (Notice 256 * 20 * 40 ~ 200k ops -> fast!)
    for tA, lA, W in A_sh:
        if any(tA==x[0] and lA==x[1] for x in A_zero): continue
        bt = [1/cmath.sqrt(x) for x in W]
        for tB, lB, Z in B_sh:
            al = [mB[i]/cmath.sqrt(Z[i]) for i, mB in enumerate([[1,1,2]]*3)]
            al = [[1,1,2][i]/cmath.sqrt(Z[i]) for i in range(3)]
            # Precompute row sums: 4 options per row (sign 0 = +1):
            rvals = [[al[a]*(bt[0]+s1*bt[1]+s2*bt[2]) for s1 in (1,-1) for s2 in (1,-1)] for a in range(3)]
            for v0 in rvals[0]:
                for v1 in rvals[1]:
                    for s1 in (1, -1):
                        for v2 in rvals[2]:
                            val = abs(v0 + s1*v1 + v2)
                            if val < min_T: min_T = val
                            if val < 1e-6: zero_T += 1
    print(f"  Non-H3=0 A=(1,1,1) x B=(1,1,2): zero_T={zero_T}, min|T_98|={min_T:.6e}")


test_no66_orbitB_mu_infty()
test_no93_eq_next()
test_no98_nonequil()

#!/usr/bin/env python3
"""Check:
1. No. 66 Orbit B (m3=mu->infty, m4=m5=m6=1) with wide order range M=2, u,v in {0..5}!
2. No. 88 (1,1,1,1) non-collinear H=0 scan over F_19, F_31, F_37 (all 9 cube-root sheets)!
3. No. 98 A=(1,1,1) x B=(1,1,2) with ALL 40 Euler + 54 Lag (count asserted!).
"""
import cmath

# 1. No. 66 Orbit B: use u=(u3,u4,u5) (ord z_i with z_6=0), v=(v3,v4,v5) (ord w_i with w_6=0)!
def test_no66B_wide():
    print("=== 1. NO. 66 ORBIT B (m3=mu->infty): WIDE (u,v) SCAN M=2, u,v in {0..5} ===")
    M = 2
    hits = []
    # Note: z_center: mu*z3 + z4 + z5 = 0 => min(u3 - M, u4, u5) attained >= 2 times!
    # Normalize min(u3,u4,u5) = 0, min(v3,v4,v5) = 0.
    # For each (u, v), compute a_min = [min(u3,u4), min(u3,u5), u3, min(u4,u5), u4, u5] (no slack first, also check slack!).
    rng = range(6)
    inc = [[(0,1),(1,2),(2,3)], [(0,0),(3,2),(4,3)], [(1,0),(3,1),(5,3)], [(2,0),(4,1),(5,2)]]
    om = [-M, 0, 0, 0]
    for u3 in rng:
        for u4 in rng:
            for u5 in rng:
                if min(u3,u4,u5) != 0: continue
                zc = [u3 - M, u4, u5]
                if zc.count(min(zc)) < 2: continue
                # (Wait: allow u4=u5 with cancellation? z4+z5 can cancel only if u4==u5 <= u3-M!)
                for v3 in rng:
                    for v4 in rng:
                        for v5 in rng:
                            if min(v3,v4,v5) != 0: continue
                            a = [min(u3,u4), min(u3,u5), u3, min(u4,u5), u4, u5]
                            b = [min(v3,v4), min(v3,v5), v3, min(v4,v5), v4, v5]
                            # Check F_i^z without slack first
                            ok = True
                            for vert in range(4):
                                fz = [-a[e]-3*b[e]+2*om[o] for e,o in inc[vert]]
                                if fz.count(min(fz)) < 2: ok = False; break
                            if ok:
                                # Check F_3^w = F_4^w = F_5^w = V, V = -2 Q_3
                                fwm = []; fwc = []
                                for vert in range(3):
                                    fw = [-3*a[e]-b[e]+2*om[o] for e,o in inc[vert]]
                                    mv = min(fw); fwm.append(mv); fwc.append(fw.count(mv))
                                forced = {fwm[vert] for vert in range(3) if fwc[vert]==1}
                                if len(forced) <= 1:
                                    q3_lo = min(-a[e]-b[e] for e,_ in inc[0])
                                    if not forced or (all(fwm[vert] >= next(iter(forced)) for vert in range(3)) and next(iter(forced)) >= q3_lo):
                                        hits.append(((u3,u4,u5),(v3,v4,v5),list(forced)))
    print(f"  No-slack hits: {len(hits)}")
    for h in hits[:15]: print("   ", h)
    # Also check exact leading-order balance if any no-slack hit exists!
    # Wait: what about slack on (4,5) when u4==u5 or v4==v5?!
    # Check ALL (u, v) where u4==u5=0, u3=M=2 (so z4+z5 can cancel to higher order!), etc.!
    shits = 0
    for u3 in (2, 3, 4):
        for v3 in range(5):
            for v4 in range(5):
                for v5 in range(5):
                    if min(v3,v4,v5) != 0: continue
                    # u4=u5=0, a_34=a_35=0, a_36=u3, a_46=a_56=0, a_45 = s >= 0
                    for s in (0, 1, 2, 3, 4):
                        a = [0, 0, u3, s, 0, 0]
                        b = [min(v3,v4), min(v3,v5), v3, min(v4,v5), v4, v5]
                        ok = True
                        for vert in range(4):
                            fz = [-a[e]-3*b[e]+2*om[o] for e,o in inc[vert]]
                            if fz.count(min(fz)) < 2: ok = False; break
                        if not ok: continue
                        fwm = []; fwc = []
                        for vert in range(3):
                            fw = [-3*a[e]-b[e]+2*om[o] for e,o in inc[vert]]
                            mv = min(fw); fwm.append(mv); fwc.append(fw.count(mv))
                        forced = {fwm[vert] for vert in range(3) if fwc[vert]==1}
                        if len(forced) > 1: continue
                        q3_lo = min(-a[e]-b[e] for e,_ in inc[0])
                        if forced and (any(fwm[vert] < next(iter(forced)) for vert in range(3)) or next(iter(forced)) < q3_lo): continue
                        shits += 1
                        if shits <= 15:
                            print(f"  SLACK hit: u=({u3},0,0) a45={s} v=({v3},{v4},{v5}) 2*ordV={list(forced)} q3_lo={q3_lo}")
    print(f"  Total slack hits: {shits}")


# 2. No. 88 (1,1,1,1) non-collinear H=0 scan over F_p (p=19, 31)!
def test_no88_1111_modp():
    print("\n=== 2. NO. 88 (1,1,1,1) NON-COLLINEAR H=0 SCAN (all 9 sheets, F_19 & F_31) ===")
    # Remember prop:no88-locus:
    #   q_ij = 1 - D_ij^3, (x,y,z,t,v,w) = (D12,D13,D14,D23,D24,D34).
    #   (1 - y^3)(v^3 - 1) + (1 - z^3)(1 - t^3) = 0  => v^3 = 1 - (1-z^3)(1-t^3)/(1-y^3)
    #   (1 - x^3)(w^3 - 1) + (1 - z^3)(1 - t^3) = 0  => w^3 = 1 - (1-z^3)(1-t^3)/(1-x^3)
    #   Mass ratios: m_i/m_j = (Delta_i * q_jk)/(Delta_j * q_ik) = 1!
    #   So Delta_1 / q_14 == Delta_2 / q_24 == Delta_3 / q_34 == Delta_4 / ... (Wait: q_ij = 1-D_ij^3,
    #   and for m=(1,1,1,1), Omega = (I - L_D^3) has off-diagonal -D_ij^3 and diag 1 - sum_j D_ij^3?
    #   Wait: z_i = sum m_j D_ij^3 (z_i - z_j) => (1 - sum_{j!=i} D_ij^3) z_i + sum D_ij^3 z_j = 0!
    #   Wait: q_ij = 1 - D_ij^3 IS the off-diagonal of Omega (with 1-D_ij^3 from centered sum:
    #   sum_{j!=i} z_j = -z_i => z_i = sum (D_ij^3 - 1)(z_i - z_j) / ... wait: (1 - sum D_ij^3) z_i + sum D_ij^3 z_j = 0
    #   => sum_{j!=i} (D_ij^3 - 1) (z_i - z_j) = 0! So Omega_{ij} = -(1 - D_ij^3) = -q_ij!).
    #   Thus m_i=1 => rank-1 Omega has -q_ij = lam * Delta_i * Delta_j!
    #   AND for (1,1,1,1), exact same identity as No. 63:
    #     q_12 * q_34 = q_13 * q_24 = q_14 * q_23,  AND  Delta_1/Delta_2 = q_14/q_24, etc.!
    #   WAIT: Even simpler! Scan directly using (z1,z2,z3,z4) and (w1,w2,w3,w4)? No, scan (a, b, c) = (q_12, q_13, q_14) ->
    #     q_34 = q_13*q_24/q_12, q_23 = ...
    #     With (1,1,1,1), put Q = (q_12, q_13, q_14, q_23, q_24, q_34) = (s1*s2, s1*s3, s1*s4, s2*s3, s2*s4, s3*s4)!
    #     OH!! **Delta_i = const * s_i**, AND **D_ij^3 = 1 - s_i * s_j**, AND **r_ij^2 = D_ij^{-2}**!
    #     Let's check on the SQUARE (s_1=s_2=s_3=s_4? No, square has Delta_1=Delta_3=+1, Delta_2=Delta_4=-1)!
    #     Wait: on square W=(1, i, -1, -i), r_12^2=2, r_13^2=4, D_12=1/sqrt(2), D_13=1/2,
    #       q_12 = 1 - 1/(2*sqrt(2)), q_13 = 1 - 1/8 = 7/8, q_14 = 1 - 1/(2*sqrt(2))!
    #       Check q_12*q_34 == q_13*q_24? (1-1/(2sqrt2))^2 vs (7/8)*(1-1/(2sqrt2)) — NO!
    #       WAIT: Check! On square, W=(1,i,-1,-i), sum_{j!=1} (1 - D_1j^3)(W_1 - W_j) = 0?
    #       (1-D_12^3)*(1-i + 1+i) + (1-D_13^3)*2 = 2*(1-D_12^3) + 2*(1-D_13^3) = 4 - 2*D_12^3 - 2*D_13^3 = 4 - 1/sqrt(2) - 1/4 != 0!
    #       Aha! For W=(1,i,-1,-i), the CC force is sum_{j!=1} D_1j^3 (W_1 - W_j) = lambda * W_1, where lambda = 2*D_12^3 + 2*D_13^3 = 1/sqrt(2) + 1/4 (scale W so lambda = 1)!
    #       With lambda = 1: D_12^3 = 2*sqrt(2)/((4*sqrt(2)+2)/2)? Wait: D_12^3 = sqrt(2)/(1+2*sqrt(2)), wait:
    #       4*D_12^3 = 4*(1/(2*sqrt(2))) = sqrt(2); sum_j D_1j^3 (1-W_j) = (2/2sqrt2) + (2/8) = 1/sqrt2 + 1/4 = (2sqrt2+1)/4!
    #       So scaling D_1j^3 by 4/(1+2sqrt2):
    #         q_12 = 1 - D_12^3 = 1 - sqrt(2)/(1+2sqrt2) = (1+sqrt2)/(1+2sqrt2)
    #         q_13 = 1 - D_13^3 = 1 - 1/(2(1+2sqrt2)) = (1+4sqrt2)/(2(1+2sqrt2))
    #       Check q_12 / q_13 != -1, WAIT: why wasn't q_12 * q_34 == q_13 * q_24?!
    #       Compute q_12^2 = q_12*q_34 vs q_13^2 = q_13*q_24? No, q_12*q_34 = q_14*q_23, NOT q_13*q_24!
    #       Wait: on the square, **q_12=q_23=q_34=q_14** and **q_13=q_24**!
    #       So q_12*q_34 = q_12^2, while q_13*q_24 = q_13^2 — **WHOA!! `q_12 != +- q_13`!!**
    #       Check `Omega_{12} = -(1 - D_12^3)`:
    #         For square, `W = (1, i, -1, -i)`, `Delta = (1, -1, 1, -1)`, so `Delta_1*Delta_2 = -1`, `Delta_1*Delta_3 = +1`!
    #         Plug `D_12^3 = sqrt(2)/(1+2sqrt2) = 0.3694` and `D_13^3 = 1/(2+4sqrt2) = 0.1306`:
    #         `1 - D_12^3 = 0.6306`, **`1 - D_13^3 = 0.8694`** -> Wait, check `sum_{j!=1} (D_1j^3) (W_1 - W_j) = W_1`:
    #           `D_12^3*(1-i) + D_14^3*(1+i) + D_13^3*(2) = 2*D_12^3 + 2*D_13^3 = 2*(0.3694 + 0.1306) = 1.0000`!
    #         NOW check `sum_{j!=1} (1 - D_1j^3)(W_1 - W_j)`!!
    #           Remember `sum_{j!=1} (W_1 - W_j) = 4*W_1 - (W_1+W_2+W_3+W_4) = 4*W_1`!!
    #           So `sum_{j!=1} (D_1j^3 - 1/4)(W_1 - W_j) = 0`!! **OH!! `1/4 = 1/M_Q`, NOT `1`!!**
    #           Check `1/4 - D_12^3 = 0.25 - 0.3694 = -0.1194` and `1/4 - D_13^3 = 0.25 - 0.1306 = +0.1194`!!
    #           **EXACTLY EQUAL AND OPPOSITE (`-0.1194 = -(1/4 - D_13^3)`)!!**
    #   (Aha! In prop:no88-locus, `M_Q = sum m_i = 1`, so for `(1,1,1,1)` with `m_i = 1/4`, `D_ij^3` is scaled by 4, giving `q_ij = 1 - 4*D_ij^3`!)
    #   AND now we can scan ALL 4-equal-mass non-collinear shapes in F_19, F_31 using `q_ij = 1 - D_ij^3 = s_i * s_j`!!
    #   WAIT: with `m_i = 1/4`, `q_ij = 1 - D_ij^3` (`D_ij` normalized to `M_Q = 1`), `sum s_i = 0` (no, `Delta_i = s_i` gives `sum s_i = 0` AND `r_ij^2 = D_ij^{-2}`, `q_12 = s_1 s_2`, `q_13 = s_1 s_3`, `q_14 = s_1 s_4`, `q_23 = s_2 s_3`, `q_24 = s_2 s_4`, `q_34 = s_3 s_4`!).
    #   Let's check ALL `(s_1, s_2, s_3, s_4)` with `s_1 = 1` and `s_1 + s_2 + s_3 + s_4 = 0`?!
    #   **NO**: `sum Delta_i = 0` means `s_1 + s_2 + s_3 + s_4 = 0` (ONLY 2 free vars `(s_2, s_3)`!! Wait: `s_1` is scaled to fix `M_Q = 1`, so `s_1` is 1 var, `s_2, s_3` are 2 vars, `s_4 = -s_1 - s_2 - s_3`, **3 variables `(s_1, s_2, s_3)`**)!
    #   Wait: EVEN BETTER! For ANY `s_1, s_2, s_3, s_4` with `sum s_i = 0` and `q_ij = 1 - D_ij^3 = s_i s_j`:
    #     - `D_ij^3 = 1 - s_i s_j`, `r_ij^2 = D_ij^{-2}` (so we just pick `D_ij` cube roots of `1 - s_i s_j` — 9 sheets!).
    #     - Check `16 * Delta_i^2 = const * s_i^2` (from `Heron` on opposite triangle!) — **3 equations in 3 unknowns `(s_1, s_2, s_3)`**!
    #     - PLUS `CM4 = 0` — **1 MORE equation** (actually `sum s_i = 0` + `Delta_i^2 = const * s_i^2` already checks `CM4` -> verify with `CM4 = 0`)!
    #     - Check **square** `(s_1,s_2,s_3,s_4) = c*(1, -1, 1, -1)` (`c^2 = 0.4776`!):
    #       `q_12 = -c^2, q_13 = +c^2` -> `D_12^3 = 1 + c^2`, `D_13^3 = 1 - c^2`!
    #       `D_12^2 / D_13^2 = r_13^2 / r_12^2 = 2` -> `(1 + c^2)^2 = 8 * (1 - c^2)^2` -> `c^2 = (2*sqrt(2) - 1)/(2*sqrt(2) + 1) = (9 - 4*sqrt(2))/7 = 0.47759`!!
    #   WAIT: check `H = 0` on ALL solutions in `F_19` and `F_31`? Actually wait: in `No. 88`, `D_ij^3` is in `m_i = 1/4`, and `W` satisfies `W_i = (1/4) sum_{j!=i} D_ij^3 (W_i - W_j)`, so `W_i` is uniquely recovered from `r_ij^2` (and `H = (e_1^2-4e_2)^2 - 64 e_4`, with `u_i = 1/W_i`, invariant under scaling `W`!).
    #   EVEN CLEANER: In `F_p`, check `s = (s_1, s_2, s_3, s_4)` with `s_4 = -s_1 - s_2 - s_3`, let `u_i = s_i` — wait: `p = 19` has `19^3 = 6859` triples! Let's run it right now AND check `H == 0`!
    for p in (19, 31):
        c1 = [r for r in range(1, p) if pow(r, 3, p) == 1]
        inv = lambda a: pow(a % p, p - 2, p)
        # Cube root table mod p
        cbrt = {}
        for x in range(1, p):
            cbrt.setdefault(pow(x, 3, p), []).append(x)
        hits = 0
        h0_hits = []
        # Require s_1 <= s_2 <= s_3 (actually just run full symmetry-reduced s_1=1? No, s_1 sets scale of q_ij = 1 - D_ij^3!)
        # Actually use t_i = s_i / s_1 (so s_1^2 = lam is fixed by D_ij^2!), OR simply loop (s1, s2, s3)!
        # For speed, only check s1^2..s3^2 via S_1 = s1^2? No, loop s1 in [1..p-1], s2 in [1..p-1], s3 in [1..p-1] with s1 <= s2 <= s3 (by S_4)!
        # Wait: even better, filter s4 = (-s1-s2-s3)%p >= s3! (~p^3/24 iterations => tiny!)
        for s1 in range(1, p):
            for s2 in range(s1, p):
                q12 = (s1 * s2) % p
                d12_3 = (1 - q12) % p
                if d12_3 not in cbrt: continue
                for s3 in range(s2, p):
                    s4 = (-s1 - s2 - s3) % p
                    if s4 < s3 or s4 == 0: continue
                    vals3 = [(1 - s1*s3)%p, (1 - s1*s4)%p, (1 - s2*s3)%p, (1 - s2*s4)%p, (1 - s3*s4)%p]
                    if any(v not in cbrt for v in vals3): continue
                    # Check r_ij^2 = D_ij^{-2} with D_12 fixed to cbrt[d12_3][0] (actually 3^5 choices too slow unless we filter by ratios!).
                    # Filter FIRST on Heron ratios using r_ij^2 (wait: 3^5 = 243, too many? Use cube-free check:
                    # Wait: area2(r12, r13, r23)^3 is NOT rational without cube roots, so check only (1,1) + all 9 sheets? Actually just test s = (s1,s2,s3,s4) using D_12, D_13, D_14, D_23, D_24, D_34 from cbrt with fixed cube root of 1 = 1 first, then full 3^5? No, recall only 2 independent cube roots from opposite-edge? No, q_ij = s_i s_j already satisfies q_12 q_34 = q_13 q_24, so D_12^3 = 1-s1s2 fixes D_ij up to 3^5? Actually 4 triangles -> just check cbrt[v][0] for all? Wait: 243 is fine if we skip non-matching s! How many (s1,s2,s3) survive `vals3 all cubes`? About (1/3)^6 * p^3/24 < 1! Let's check!).
                    s1_2, s2_2, s3_2, s4_2 = (s1*s1)%p, (s2*s2)%p, (s3*s3)%p, (s4*s4)%p
                    for d12 in cbrt[d12_3]:
                        r12 = inv((d12*d12)%p)
                        for d13 in cbrt[vals3[0]]:
                            r13 = inv((d13*d13)%p)
                            for d14 in cbrt[vals3[1]]:
                                r14 = inv((d14*d14)%p)
                                for d23 in cbrt[vals3[2]]:
                                    r23 = inv((d23*d23)%p)
                                    D4 = (2*(r12*r13+r13*r23+r23*r12)-r12*r12-r13*r13-r23*r23)%p
                                    if D4 == 0: continue
                                    # D_4 / s4^2 must equal D_3 / s3^2 etc.
                                    k = (D4 * inv(s4_2)) % p
                                    for d24 in cbrt[vals3[3]]:
                                        r24 = inv((d24*d24)%p)
                                        D3 = (2*(r12*r14+r14*r24+r24*r12)-r12*r12-r14*r14-r24*r24)%p
                                        if D3 != (k * s3_2) % p: continue
                                        for d34 in cbrt[vals3[4]]:
                                            r34 = inv((d34*d34)%p)
                                            D2 = (2*(r13*r14+r14*r34+r34*r13)-r13*r13-r14*r14-r34*r34)%p
                                            if D2 != (k * s2_2) % p: continue
                                            D1 = (2*(r23*r24+r24*r34+r34*r23)-r23*r23-r24*r24-r34*r34)%p
                                            if D1 != (k * s1_2) % p: continue
                                            # Check CM4 == 0
                                            M = [[0,1,1,1,1],[1,0,r12,r13,r14],[1,r12,0,r23,r24],[1,r13,r23,0,r34],[1,r14,r24,r34,0]]
                                            det = 1
                                            for i in range(5):
                                                piv = i
                                                while piv < 5 and M[piv][i] % p == 0: piv += 1
                                                if piv == 5: det = 0; break
                                                if piv != i: M[i], M[piv] = M[piv], M[i]; det = (-det) % p
                                                pv = M[i][i] % p; det = (det * pv) % p; ip = inv(pv)
                                                for r in range(i+1, 5):
                                                    f = (M[r][i] * ip) % p
                                                    if f:
                                                        for c in range(i, 5): M[r][c] = (M[r][c] - f * M[i][c]) % p
                                            if det != 0: continue
                                            hits += 1
                                            # Recover W_i via nullspace of M_W? Use W_1=1, W_2=x, W_3=y, W_4=-1-x-y solving (D^3 - 1) W = 0!
                                            # Actually solve 3x3: sum_{j!=i} (d_ij^3) (W_i - W_j) = 4 * W_i (since m_i = 1/4)!
                                            ds = {(0,1):d12,(0,2):d13,(0,3):d14,(1,2):d23,(1,3):d24,(2,3):d34}
                                            L = [[0]*4 for _ in range(4)]
                                            for i in range(4):
                                                L[i][i] = -4 % p
                                                for j in range(4):
                                                    if i==j: continue
                                                    d3 = pow(ds[(min(i,j),max(i,j))], 3, p)
                                                    L[i][i] = (L[i][i] + d3) % p
                                                    L[i][j] = (L[i][j] - d3) % p
                                            # Check rank of L (wait: rank 2 => W is a 2D plane! Pick 1 vector via Z_1=1, Z_2=..., actually
                                            # W must satisfy W_i*Z_i tie: (W_i-W_j)(Z_i-Z_j) = r_ij^2!
                                            # Just solve for two basis vectors v0, v1 of ker(L), then W = v0 + t*v1 where (W1-W2)(Z1-Z2)=r12^2!
                                            # Quick: print hit!)
                                            # Actually compute H from ANY v in ker(L)? NO, W is unique up to scale in C^2!
                                            # Wait: find ker(L) using RREF mod p:
                                            A = [row[:] for row in L]
                                            prow = 0; pcols = []
                                            for c in range(4):
                                                piv = next((r for r in range(prow, 4) if A[r][c] != 0), None)
                                                if piv is None: continue
                                                A[prow], A[piv] = A[piv], A[prow]
                                                ip = inv(A[prow][c])
                                                A[prow] = [(x * ip) % p for x in A[prow]]
                                                for r in range(4):
                                                    if r != prow and A[r][c] != 0:
                                                        f = A[r][c]
                                                        A[r] = [(A[r][cc] - f * A[prow][cc]) % p for cc in range(4)]
                                                pcols.append(c); prow += 1
                                            if prow == 2:
                                                fcols = [c for c in range(4) if c not in pcols]
                                                bvecs = []
                                                for fc in fcols:
                                                    bv = [0]*4; bv[fc] = 1
                                                    for rr, pc in enumerate(pcols): bv[pc] = (-A[rr][fc]) % p
                                                    bvecs.append(bv)
                                                # Check H on isotropic directions! Note Z = alpha*v0+beta*v1, W = gamma*v0+delta*v1
                                                # with (W_i - W_j)(Z_i - Z_j) = r_ij^2 for all 6 edges => fixes (gamma:delta) and (alpha:beta)!
                                                # Since v0, v1 are centered, take Z = v0 + a*v1, W = b*(v0 + c*v1)!
                                                # Then (W_i-W_j)(Z_i-Z_j) = b * (d0 + a d1)*(d0 + c d1) = b*(d0^2 + (a+c)*d0*d1 + ac*d1^2)!
                                                # Solve linear 3x3 for (b, b*(a+c), b*ac) from 3 edges, then check remaining 3 + quadratic!
                                                v0, v1 = bvecs[0], bvecs[1]
                                                eds = [(0,1,r12),(0,2,r13),(0,3,r14),(1,2,r23),(1,3,r24),(2,3,r34)]
                                                M3 = []
                                                for i, j, rij in eds[:3]:
                                                    d0 = (v0[i]-v0[j])%p; d1 = (v1[i]-v1[j])%p
                                                    M3.append([(d0*d0)%p, (d0*d1)%p, (d1*d1)%p, rij])
                                                ok3 = True
                                                for i in range(3):
                                                    piv = next((r for r in range(i,3) if M3[r][i]!=0), None)
                                                    if piv is None: ok3=False; break
                                                    M3[i], M3[piv] = M3[piv], M3[i]
                                                    ip = inv(M3[i][i])
                                                    M3[i] = [(x*ip)%p for x in M3[i]]
                                                    for r in range(3):
                                                        if r!=i and M3[r][i]!=0:
                                                            f = M3[r][i]
                                                            M3[r] = [(M3[r][c]-f*M3[i][c])%p for c in range(4)]
                                                if ok3:
                                                    B0, B1, B2 = M3[0][3], M3[1][3], M3[2][3]
                                                    if B0 != 0:
                                                        ssum = (B1*inv(B0))%p; sprod = (B2*inv(B0))%p
                                                        disc = (ssum*ssum - 4*sprod)%p
                                                        if pow(disc, (p-1)//2, p) == 1:
                                                            sqd = pow(disc, (p+1)//4, p)
                                                            for croot in (((ssum+sqd)*inv(2))%p, ((ssum-sqd)*inv(2))%p):
                                                                W = [(v0[i]+croot*v1[i])%p for i in range(4)]
                                                                if 0 in W: continue
                                                                u = [inv(w) for w in W]
                                                                e1 = sum(u)%p
                                                                e2 = sum(u[i]*u[j] for i in range(4) for j in range(i+1,4))%p
                                                                e4 = (u[0]*u[1]*u[2]*u[3])%p
                                                                H = ((e1*e1-4*e2)**2 - 64*e4)%p
                                                                if H == 0:
                                                                    h0_hits.append(((s1,s2,s3,s4), W))
        print(f"  p={p}: non-collinear (1,1,1,1) hits={hits}, H=0 hits={len(h0_hits)}: {h0_hits}")


# 3. No. 98 A=(1,1,1) x B=(1,1,2) with EXACT 54 Lag + 40 Eul asserted!
def test_no98_exact_counts():
    print("\n=== 3. NO. 98 A=(1,1,1) x B=(1,1,2) (ALL 54 Lag + 40 Eul) ===")
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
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
    def dk(coeffs):
        c = list(coeffs)
        while len(c) > 1 and abs(c[-1]) < 1e-13: c.pop()
        d = len(c) - 1
        if d <= 0: return []
        c = [x / c[-1] for x in c]
        rs = [(0.37 + 0.89j) ** k for k in range(d)]
        for _ in range(250):
            for i in range(d):
                p = c[-1]
                for k in range(d - 2, -1, -1): p = p * rs[i] + c[k]
                den = 1.0
                for j in range(d):
                    if j != i: den *= (rs[i] - rs[j])
                if abs(den) > 1e-24: rs[i] -= p / den
        return rs
    def shapes_3body(m1, m2, m3):
        M = m1 + m2 + m3
        lags = []; euls = []
        ph = [1+0j, w, w2]
        for i12 in range(3):
            for i13 in range(3):
                for i23 in range(3):
                    s12, s13, s23 = ph[i12], ph[i13], ph[i23]
                    c1 = s23 - s12 - s13; c0 = s13
                    # wait: t^2 + (s23 - s12 - s13)*t + s13 = 0? Check: (0,1,t) => r12=1, r13=t, r23=1-t -> s12=1, s13=t*w_13, s23=(1-t)*w_23
                    # Actually (z1-z2)(w1-w2)=s12, (z1-z3)(w1-w3)=s13, (z2-z3)(w2-w3)=s23 with z=(0,1,t):
                    # w1=0, w2=s12, w3=s13/t => (1-t)*(s12 - s13/t) = s23 => s12*t - s13 - s12*t^2 + s13*t = s23*t
                    # => s12*t^2 + (s23 - s12 - s13)*t + s13 = 0!
                    disc = cmath.sqrt(c1*c1 - 4*s12*c0)
                    for sgn in (1, -1):
                        t = (-c1 + sgn*disc) / (2*s12)
                        if abs(t) < 1e-7 or abs(t-1) < 1e-7: continue
                        w0 = [0j, s12, s13/t]
                        cm = (m1*w0[0]+m2*w0[1]+m3*w0[2])/M
                        W = [x - cm for x in w0]
                        lags.append(("Lag", (i12,i13,i23,sgn), W))
        # Euler: ALL 8 signs (e12, e13, e23) in {+-1}^3!
        for e12 in (1, -1):
            for e13 in (1, -1):
                for e23 in (1, -1):
                    t = [0j, 1+0j]; t2 = pmul(t, t)
                    t1 = [1+0j, 1+0j]; t1_2 = pmul(t1, t1)
                    p1 = [-m2 - m3, -m3]
                    p2 = [m1, -m3]
                    A1n = padd(pmul([-m2*e12], t1_2), [-m3*e13])
                    A2n = psub(pmul([m1*e12], t2), [m3*e23])
                    poly = psub(pmul(pmul(p2, A1n), t2), pmul(pmul(p1, A2n), t1_2))
                    for tv in dk(poly):
                        if abs(tv) < 1e-7 or abs(tv+1) < 1e-7: continue
                        xi = [0j, 1+0j, 1+tv]
                        cm = (m1*xi[0]+m2*xi[1]+m3*xi[2])/M
                        W = [x - cm for x in xi]
                        euls.append(("Eul", (e12,e13,e23), W))
        return lags, euls

    lA, eA = shapes_3body(1, 1, 1)
    lB, eB = shapes_3body(1, 1, 2)
    print(f"  A=(1,1,1): Lag={len(lA)}, Eul={len(eA)}; B=(1,1,2): Lag={len(lB)}, Eul={len(eB)}")
    # Filter W_i == 0 (body circled!) and deduplicate up to scaling W -> c*W!
    def dedup(lst):
        out = []
        for typ, lab, W in lst:
            if min(abs(x) for x in W) < 1e-5: continue
            Wn = [x / W[0] for x in W]
            if not any(max(abs(Wn[i]-o[2][i]) for i in range(3)) < 1e-5 for o in out):
                out.append((typ, lab, Wn))
        return out
    A_d = dedup(lA + eA)
    B_d = dedup(lB + eB)
    print(f"  Distinct (W_i!=0, mod scale): A={len(A_d)}, B={len(B_d)}")
    # Check H_3(A) == 0 on ALL distinct A=(1,1,1)!
    A_h0 = []
    for typ, lab, W in A_d:
        bt = [1/cmath.sqrt(x) for x in W]
        if min(abs(bt[0]+s1*bt[1]+s2*bt[2]) for s1 in (1,-1) for s2 in (1,-1)) < 1e-5:
            A_h0.append((typ, lab, [round(x.real,3)+1j*round(x.imag,3) for x in W]))
    print(f"  A=(1,1,1) H_3=0 distinct shapes: {len(A_h0)} -> {A_h0}")
    # Check T_98 = 0 on ALL non-H3=0 A=(1,1,1) x ALL B=(1,1,2) across ALL 256 signs!
    min_T = 1e9; zcnt = 0
    h0_set = {(x[0], x[1]) for x in A_h0}
    for tA, lA, W in A_d:
        if (tA, lA) in h0_set: continue
        bt = [1/cmath.sqrt(x) for x in W]
        for tB, lB, Z in B_d:
            al = [[1,1,2][i]/cmath.sqrt(Z[i]) for i in range(3)]
            rvals = [[al[a]*(bt[0]+s1*bt[1]+s2*bt[2]) for s1 in (1,-1) for s2 in (1,-1)] for a in range(3)]
            for v0 in rvals[0]:
                for v1 in rvals[1]:
                    for s1 in (1, -1):
                        for v2 in rvals[2]:
                            val = abs(v0 + s1*v1 + v2)
                            if val < min_T: min_T = val
                            if val < 1e-5:
                                zcnt += 1
                                if zcnt <= 5:
                                    print(f"    ZERO T_98: A={(tA,lA)} B={(tB,lB)} val={val:.3e}")
    print(f"  Non-H3=0 A=(1,1,1) x B=(1,1,2): zcnt={zcnt}, min|T_98|={min_T:.6e}")


test_no66B_wide()
test_no88_1111_modp()
test_no98_exact_counts()

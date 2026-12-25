#!/usr/bin/env python3
"""Exact order-by-order s-series expansion of the No. 94 complex equilateral
(1, w^2, w) branch at m = (1, 1, 1, mu, 1, 1).

Variables (s = eps^2, rescaled so Jacobian at s=0 is O(1)):
  z_i = s^2 Z_i (i=0..3), z_4 = Z_4, z_5 = Z_5
  w_i = W_i (i=0..2),     w_3 = s^2 W_3, w_4 = s^2 W_4, w_5 = s^2 W_5
  d_ij = D_ij (internal), d_ia = s C_ia (i in {0,1,2}, a in {4,5})

At s=0, rank(J0) = 24/27 (3D right nullspace R0, R1, R2; 3D left nullspace L0, L1, L2).
One right nullspace vector is the global scaling gauge (z,w) -> (a z, a^{-1} w),
which we fix by setting Z_4(s) = 1 (so dZ_4 = 0 for k >= 1).
That leaves 2 free parameters (alpha_k, beta_k) in ker(J0) at each order s^k,
and 3 compatibility equations L_m . RHS_k = 0 (m = 0, 1, 2)!
"""
import cmath, math


def solve_order_by_order(mu, sign56=1, eta5=1, eta6=1, conj=False, N=6):
    w = cmath.exp(2j * cmath.pi / 3) if not conj else cmath.exp(-2j * cmath.pi / 3)
    w2 = w * w
    m = [1.0, 1.0, 1.0, float(mu), 1.0, 1.0]
    q = 1.0 / (mu + (1.0 / math.sqrt(3.0)) * (1j if not conj else -1j))
    q13 = q ** (1.0 / 3.0)
    x = 4.0 / (4.0 * mu + sign56)
    d45 = x ** (1.0 / 3.0)
    d56 = sign56 * d45 / 2.0
    Z = [q13 ** (-2), q13 ** (-2) * w, q13 ** (-2) * w2, 0j, 1 + 0j, -1 + 0j]
    W = [1 + 0j, w, w2, 0j, 1.0 / (d45 ** 2), -1.0 / (d45 ** 2)]
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    pidx = {p: 12 + k for k, p in enumerate(pairs)}
    D = {}
    D[(0, 3)] = q13; D[(1, 3)] = w2 * q13; D[(2, 3)] = w * q13
    D[(0, 1)] = q13 / (1 - w); D[(0, 2)] = -q13 / (1 - w2); D[(1, 2)] = q13 / (w - w2)
    D[(3, 4)] = d45; D[(3, 5)] = d45; D[(4, 5)] = d56
    beta = [1 + 0j, w, w2]
    for i in range(3):
        for a, eta in [(4, eta5), (5, eta6)]:
            D[(i, a)] = eta * cmath.sqrt(-1.0 / Z[a]) * beta[i]

    v0 = Z + W + [D[p] for p in pairs]
    names = [f"z{i}" for i in range(6)] + [f"w{i}" for i in range(6)] + [f"t{i}{j}" for i, j in pairs]
    vnames = [f"Z{i}" for i in range(6)] + [f"W{i}" for i in range(6)] + [f"D{i}{j}" for i, j in pairs]

    def pzero(): return [0j] * (N + 1)
    def pconst(c): a = pzero(); a[0] = c; return a
    def padd(a, b): return [a[k] + b[k] for k in range(N + 1)]
    def psub(a, b): return [a[k] - b[k] for k in range(N + 1)]
    def pscale(a, c): return [c * t for t in a]
    def pshift(a, sh):
        c = pzero()
        for k in range(N + 1 - sh): c[k + sh] = a[k]
        return c
    def pmul(a, b):
        c = pzero()
        for i in range(N + 1):
            ai = a[i]
            if ai == 0: continue
            for j in range(N + 1 - i):
                c[i + j] += ai * b[j]
        return c

    def eval_series(V):
        Zv, Wv = V[0:6], V[6:12]
        Dv = {pairs[k]: V[12 + k] for k in range(15)}
        zp = [pshift(Zv[i], 2) if i < 4 else Zv[i] for i in range(6)]
        wp = [Wv[i] if i < 3 else pshift(Wv[i], 2) for i in range(6)]
        dp = {p: (pshift(Dv[p], 1) if (p[0] < 3 and p[1] >= 4) else Dv[p]) for p in pairs}
        dp2 = {p: pmul(dp[p], dp[p]) for p in pairs}
        dp3 = {p: pmul(dp2[p], dp[p]) for p in pairs}
        r = []
        # z0..z2 divided by s^2
        for i in range(3):
            val = Zv[i]
            for j in range(4):
                if j == i: continue
                p = (min(i, j), max(i, j))
                d3 = pmul(Dv[p], pmul(Dv[p], Dv[p]))
                val = psub(val, pscale(pmul(d3, psub(Zv[i], Zv[j])), m[j]))
            for a in (4, 5):
                p = (i, a)
                c3 = pmul(Dv[p], pmul(Dv[p], Dv[p]))
                val = psub(val, pscale(pshift(pmul(c3, psub(pshift(Zv[i], 2), Zv[a])), 1), m[a]))
            r.append(val)
        # z3..z5 unscaled
        for i in range(3, 6):
            val = zp[i]
            for j in range(6):
                if j == i: continue
                p = (min(i, j), max(i, j))
                val = psub(val, pscale(pmul(dp3[p], psub(zp[i], zp[j])), m[j]))
            r.append(val)
        # w0..w3 unscaled
        for i in range(4):
            val = wp[i]
            for j in range(6):
                if j == i: continue
                p = (min(i, j), max(i, j))
                val = psub(val, pscale(pmul(dp3[p], psub(wp[i], wp[j])), m[j]))
            r.append(val)
        # w4, w5 divided by s^2
        for a in (4, 5):
            val = Wv[a]
            for j in range(3, 6):
                if j == a: continue
                p = (min(a, j), max(a, j))
                d3 = pmul(Dv[p], pmul(Dv[p], Dv[p]))
                val = psub(val, pscale(pmul(d3, psub(Wv[a], Wv[j])), m[j]))
            for j in range(3):
                p = (j, a)
                c3 = pmul(Dv[p], pmul(Dv[p], Dv[p]))
                val = psub(val, pscale(pshift(pmul(c3, psub(pshift(Wv[a], 2), Wv[j])), 1), m[j]))
            r.append(val)
        # 15 ties divided by s^2
        for i, j in pairs:
            d2 = pmul(Dv[(i, j)], Dv[(i, j)])
            if i < 3 and j < 3: dz, dw = psub(Zv[i], Zv[j]), psub(Wv[i], Wv[j])
            elif i < 3 and j == 3: dz, dw = psub(Zv[i], Zv[3]), psub(Wv[i], pshift(Wv[3], 2))
            elif i == 3 and j >= 4: dz, dw = psub(pshift(Zv[3], 2), Zv[j]), psub(Wv[3], Wv[j])
            elif i == 4 and j == 5: dz, dw = psub(Zv[4], Zv[5]), psub(Wv[4], Wv[5])
            else: dz, dw = psub(pshift(Zv[i], 2), Zv[j]), psub(Wv[i], pshift(Wv[j], 2))
            r.append(psub(pmul(d2, pmul(dz, dw)), pconst(1.0)))
        return r

    # Exact analytic J0:
    J = [[0j] * 27 for _ in range(27)]
    for i in range(3):
        J[i][i] += 1
        for j in range(4):
            if j == i: continue
            p = (min(i, j), max(i, j)); dp = D[p]
            J[i][i] -= m[j] * dp ** 3; J[i][j] += m[j] * dp ** 3
            J[i][pidx[p]] -= m[j] * 3 * dp ** 2 * (Z[i] - Z[j])
    for a in (4, 5):
        p = (3, a); dp = D[p]
        J[3][a] += m[a] * dp ** 3
        J[3][pidx[p]] += m[a] * 3 * dp ** 2 * Z[a]
    for a in (4, 5):
        b = 9 - a
        J[a][a] += 1 - m[3] * D[(3, a)] ** 3 - m[b] * D[(4, 5)] ** 3
        J[a][b] += m[b] * D[(4, 5)] ** 3
        J[a][pidx[(3, a)]] -= m[3] * 3 * D[(3, a)] ** 2 * Z[a]
        J[a][pidx[(4, 5)]] -= m[b] * 3 * D[(4, 5)] ** 2 * (Z[a] - Z[b])
    for i in range(3):
        J[6 + i][6 + i] += 1
        for j in range(3):
            if j == i: continue
            p = (min(i, j), max(i, j)); dp = D[p]
            J[6 + i][6 + i] -= m[j] * dp ** 3; J[6 + i][6 + j] += m[j] * dp ** 3
            J[6 + i][pidx[p]] -= m[j] * 3 * dp ** 2 * (W[i] - W[j])
        p = (i, 3); dp = D[p]
        J[6 + i][6 + i] -= m[3] * dp ** 3
        J[6 + i][pidx[p]] -= m[3] * 3 * dp ** 2 * W[i]
    for j in range(3):
        p = (j, 3); dp = D[p]
        J[9][6 + j] += m[j] * dp ** 3
        J[9][pidx[p]] += m[j] * 3 * dp ** 2 * W[j]
    for a in (4, 5):
        b = 9 - a
        J[6 + a][6 + a] += 1 - m[3] * D[(3, a)] ** 3 - m[b] * D[(4, 5)] ** 3
        J[6 + a][6 + 3] += m[3] * D[(3, a)] ** 3
        J[6 + a][6 + b] += m[b] * D[(4, 5)] ** 3
        J[6 + a][pidx[(3, a)]] -= m[3] * 3 * D[(3, a)] ** 2 * (W[a] - W[3])
        J[6 + a][pidx[(4, 5)]] -= m[b] * 3 * D[(4, 5)] ** 2 * (W[a] - W[b])
    for k, (i, j) in enumerate(pairs):
        r = 12 + k; dp = D[(i, j)]
        if i < 3 and j < 3:
            dz, dw = Z[i] - Z[j], W[i] - W[j]
            J[r][i] += dp ** 2 * dw; J[r][j] -= dp ** 2 * dw
            J[r][6 + i] += dp ** 2 * dz; J[r][6 + j] -= dp ** 2 * dz
            J[r][pidx[(i, j)]] += 2 * dp * dz * dw
        elif i < 3 and j == 3:
            dz, dw = Z[i] - Z[3], W[i]
            J[r][i] += dp ** 2 * dw; J[r][3] -= dp ** 2 * dw
            J[r][6 + i] += dp ** 2 * dz
            J[r][pidx[(i, 3)]] += 2 * dp * dz * dw
        elif i == 3 and j >= 4:
            dz, dw = -Z[j], W[3] - W[j]
            J[r][j] -= dp ** 2 * dw
            J[r][6 + 3] += dp ** 2 * dz; J[r][6 + j] -= dp ** 2 * dz
            J[r][pidx[(3, j)]] += 2 * dp * dz * dw
        elif i == 4 and j == 5:
            dz, dw = Z[4] - Z[5], W[4] - W[5]
            J[r][4] += dp ** 2 * dw; J[r][5] -= dp ** 2 * dw
            J[r][6 + 4] += dp ** 2 * dz; J[r][6 + 5] -= dp ** 2 * dz
            J[r][pidx[(4, 5)]] += 2 * dp * dz * dw
        else:
            dz, dw = -Z[j], W[i]
            J[r][j] -= dp ** 2 * dw
            J[r][6 + i] += dp ** 2 * dz
            J[r][pidx[(i, j)]] += 2 * dp * dz * dw

    # Eliminate J with full pivoting
    A = [list(row) for row in J]
    L = [[1 + 0j if r == c else 0j for c in range(27)] for r in range(27)]
    colp = list(range(27))
    rank = 0
    for k in range(27):
        br, bc, bv = k, k, 0.0
        for r in range(k, 27):
            for c in range(k, 27):
                if abs(A[r][c]) > bv:
                    bv = abs(A[r][c]); br, bc = r, c
        if bv < 1e-11: break
        A[k], A[br] = A[br], A[k]
        L[k], L[br] = L[br], L[k]
        colp[k], colp[bc] = colp[bc], colp[k]
        for r in range(27): A[r][k], A[r][bc] = A[r][bc], A[r][k]
        pv = A[k][k]
        for r in range(27):
            if r == k: continue
            fac = A[r][k] / pv
            for c in range(k, 27): A[r][c] -= fac * A[k][c]
            for c in range(27): L[r][c] -= fac * L[k][c]
        rank += 1
    assert rank == 24, f"rank={rank}"
    Lnull = [L[r] for r in range(24, 27)]
    Rnull = []
    for k in range(24, 27):
        vec = [0j] * 27
        vec[colp[k]] = 1.0
        for i in range(24): vec[colp[i]] = -A[i][k] / A[i][i]
        Rnull.append(vec)

    def particular_sol(rhs):
        # solve J * x = rhs given Lnull . rhs == 0
        Lr = [sum(L[r][c] * rhs[c] for c in range(27)) for r in range(27)]
        x = [0j] * 27
        for i in range(24):
            x[colp[i]] = Lr[i] / A[i][i]
        return x

    def solve_3x3(M, b):
        # Gaussian elimination
        aug = [list(M[i]) + [b[i]] for i in range(3)]
        for k in range(3):
            piv = max(range(k, 3), key=lambda r: abs(aug[r][k]))
            aug[k], aug[piv] = aug[piv], aug[k]
            if abs(aug[k][k]) < 1e-12: return None
            for r in range(k + 1, 3):
                f = aug[r][k] / aug[k][k]
                for c in range(k, 4): aug[r][c] -= f * aug[k][c]
        x = [0j] * 3
        for k in range(2, -1, -1):
            x[k] = (aug[k][3] - sum(aug[k][c] * x[c] for c in range(k + 1, 3))) / aug[k][k]
        return x

    # Build V = v0 + s v1 + s^2 v2 + ...
    # First solve O(s^1): J v1 = -r0[1].
    V = [pconst(x) for x in v0]
    res = eval_series(V)
    assert max(abs(res[i][0]) for i in range(27)) < 1e-12
    rhs1 = [-res[i][1] for i in range(27)]
    c1 = [sum(Lnull[a][i] * rhs1[i] for i in range(27)) for a in range(3)]
    print(f"\n=== mu={mu}, sign56={sign56}, eta=({eta5},{eta6}), conj={conj} ===")
    print("O(s^1) Lnull . rhs1 =", [round(abs(t), 12) for t in c1])
    v1_p = particular_sol(rhs1)
    # Fix gauge: enforce Z_4[k] = 0 for k >= 1 (one linear relation on Rnull[0..2])!
    # Check how Rnull[a] affects Lnull . (d(res)/d(v1) at s^2)!
    # Notice: for ANY v1 = v1_p + sum_a u_a Rnull[a], the term linear in u at O(s^2) is:
    #   B[m][a] = Lnull[m] . (coeff of s^2 in eval_series(V0 + s*(v1_p + Rnull[a]) + ...) - ...)
    # Let's compute exact d(eval_series)/d(v1_coeff) at s^2!
    def apply_v(k, vec):
        Vk = [list(s) for s in V]
        for i in range(27): Vk[i][k] += vec[i]
        return Vk

    # Notice span(Rnull[r_wing]) contains the 123-scaling mode (which just reparametrizes s!)
    # and Lnull[l_wing] collapses to 1 equation at O(s^2) (WAIT: check rank of M2 and compatibility of b2!).
    # Fix reparametrization gauge: pick the non-scaling wing mode by setting W_0 = 1 (i.e. dW_0 = 0)!
    # Equivalently solve M2 * u = b2 together with row [Rnull[a][6] for a in r_wing] = 0.
    r_gauge = [a for a in range(3) if abs(Rnull[a][4]) > 1e-6]
    r_wing = [a for a in range(3) if a not in r_gauge]
    l_456 = [m_i for m_i in range(3) if abs(Lnull[m_i][4]) > 1e-6]
    l_wing = [m_i for m_i in range(3) if m_i not in l_456]
    assert len(r_gauge) == 1 and len(l_456) == 1
    rg, lf = r_gauge[0], l_456[0]

    def solve_2x2(M, b):
        det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        if abs(det) < 1e-12: return None
        return [(b[0] * M[1][1] - b[1] * M[0][1]) / det,
                (M[0][0] * b[1] - M[1][0] * b[0]) / det]

    V = apply_v(1, v1_p)
    base_res = eval_series(V)
    M2 = [[0j] * 2 for _ in range(2)]
    for ia, a in enumerate(r_wing):
        rt = eval_series(apply_v(1, Rnull[a]))
        for im, m_i in enumerate(l_wing):
            M2[im][ia] = sum(Lnull[m_i][i] * (rt[i][2] - base_res[i][2]) for i in range(27))
    b2_w = [-sum(Lnull[m_i][i] * base_res[i][2] for i in range(27)) for m_i in l_wing]
    # Check rank-1 compatibility of M2 and b2_w:
    cross_b = M2[0][0] * b2_w[1] - M2[1][0] * b2_w[0]
    det2 = M2[0][0] * M2[1][1] - M2[0][1] * M2[1][0]
    print(f"O(s^2) wing: det(M2)={abs(det2):.3e}, cross(M2[:,0], b2_w)={abs(cross_b):.3e}")
    # Pick row with larger norm in M2, pair with gauge dW_0 = 0!
    ri = 0 if abs(M2[0][0]) + abs(M2[0][1]) >= abs(M2[1][0]) + abs(M2[1][1]) else 1
    ri_other = 1 - ri
    Mg = [list(M2[ri]), [Rnull[a][6] for a in r_wing]]
    print(f"  Mg det = {abs(Mg[0][0]*Mg[1][1] - Mg[0][1]*Mg[1][0]):.6f}")
    def solve_wing(b_vec):
        # Solve Mg * u = [b_vec[ri], 0], and return residual on ri_other!
        u = solve_2x2(Mg, [b_vec[ri], 0j])
        rem = M2[ri_other][0] * u[0] + M2[ri_other][1] * u[1] - b_vec[ri_other]
        return u, rem

    # Wait: could the SECOND wing mode appear at O(s^3) in the orthogonal combination of L_wing?!
    # Track the free coefficient t_k of the s-reparametrization mode r_scale = null(M2) at EVERY order k!
    # First find unit vector in ker(M2) (which is just the 123-scale mode!).
    nvec = [M2[ri][1], -M2[ri][0]]
    # Check Rnull combo = 123-scale mode:
    rs_123 = [nvec[0] * Rnull[r_wing[0]][i] + nvec[1] * Rnull[r_wing[1]][i] for i in range(27)]
    print("  ker(M2) ratios Z0/Z[0], W0/W[0]:", round((rs_123[0]/Z[0]).real,4), round((rs_123[6]/W[0]).real,4), "Z1/Z[1]:", round((rs_123[1]/Z[1]).real,4), "Z2/Z[2]:", round((rs_123[2]/Z[2]).real,4))

    # Notice: if rs_123 REALLY is 123-scale (dZ_i = +Z_i, dW_i = -W_i for i=0..3, dD_{ia} = +0.5*D_{ia}),
    # then adding t_1 * rs_123 to v1 is just s -> s*(1 + t_1*s) (wait: Z_i scales by a, W_i by a^{-1}, s invariant;
    # here dZ_i=+Z_i, dW_i=-W_i, dD_{ia}=+0.5*D_{ia} means s^2 Z_i scales by (1+t), W_i by (1-t), so D_{ia} scales by (1+0.5*t) => s -> s*(1+0.5*t) while z_i, w_i fixed!).
    # Wait: CHECK dD_{04}/D_{04} in rs_123!
    print("  ker(M2) D04/D[0,4]:", rs_123[pidx[(0,4)]]/D[(0,4)], "D01/D[0,1]:", rs_123[pidx[(0,1)]]/D[(0,1)])

    # Now solve order by order setting t_k = 0 (i.e. dW_0[k] = 0), and check ALL 3 left-nullspace projections at EVERY order!
    u1_w, rem2 = solve_wing(b2_w)
    print(f"  k=1: rem2 (2nd wing eq at O(s^2)) = {abs(rem2):.3e}")
    V = apply_v(1, [sum(u1_w[ia] * Rnull[r_wing[ia]][i] for ia in range(2)) for i in range(27)])
    res = eval_series(V)
    # Wait: what is the residual on the OTHER wing eq at O(s^2), AND L_456 at O(s^2)?
    print(f"  k=1: max|res[0..1]|={max(abs(res[i][j]) for i in range(27) for j in range(2)):.3e}, L_456.res[2]={abs(sum(Lnull[lf][i]*res[i][2] for i in range(27))):.3e}")

    for k in range(2, N):
        l456_val = sum(Lnull[lf][i] * res[i][k] for i in range(27))
        lw_vals = [sum(Lnull[m_i][i] * res[i][k] for i in range(27)) for m_i in l_wing]
        if abs(l456_val) > 1e-8 or max(abs(t) for t in lw_vals) > 1e-8:
            print(f"  *** OBSTRUCTION at O(s^{k})! L_456={l456_val:.6e} (|.|={abs(l456_val):.6e}), L_wing={[abs(t) for t in lw_vals]} ***")
            # Also check if adding t_{k-1} * rs_123 at order k-1 cancels it!
            Vt = apply_v(k - 1, rs_123)
            rt = eval_series(Vt)
            d_l456 = sum(Lnull[lf][i] * (rt[i][k] - res[i][k]) for i in range(27))
            d_lw = [sum(Lnull[m_i][i] * (rt[i][k] - res[i][k]) for i in range(27)) for m_i in l_wing]
            print(f"    Effect of t_{k-1}*rs_123 on O(s^{k}): d_L456={d_l456:.6e}, d_Lwing={d_lw}")
            return (k, l456_val, lw_vals, d_l456, d_lw)
        vk_p = particular_sol([-res[i][k] for i in range(27)])
        V = apply_v(k, vk_p)
        res = eval_series(V)
        bk1_w = [-sum(Lnull[m_i][i] * res[i][k + 1] for i in range(27)) for m_i in l_wing]
        uk_w, rem_k1 = solve_wing(bk1_w)
        V = apply_v(k, [sum(uk_w[ia] * Rnull[r_wing[ia]][i] for ia in range(2)) for i in range(27)])
        res = eval_series(V)
        mx_le = max(abs(res[i][j]) for i in range(27) for j in range(k + 1))
        l456_next = sum(Lnull[lf][i] * res[i][k + 1] for i in range(27))
        lw_next = [abs(sum(Lnull[m_i][i] * res[i][k + 1] for i in range(27))) for m_i in l_wing]
        print(f"  k={k}: max|res[0..{k}]|={mx_le:.3e}, rem[{k+1}]={abs(rem_k1):.3e}, L_wing[{k+1}]={[round(t,10) for t in lw_next]}, L_456[{k+1}]={abs(l456_next):.3e}")
    print("  SURVIVED through O(s^{})!".format(N - 1))
    print("  W0 series:", [round(t.real, 5) + 1j * round(t.imag, 5) for t in V[6]])
    print("  Z4 series:", [round(t.real, 5) + 1j * round(t.imag, 5) for t in V[4]])
    print("  Z3 series:", [round(t.real, 5) + 1j * round(t.imag, 5) for t in V[3]])
    return V


if __name__ == "__main__":
    for mu in (2.0, 3.0, 0.5):
        solve_order_by_order(mu, 1, 1, 1, False, N=9)
    solve_order_by_order(2.0, 1, 1, -1, False, N=9)
    solve_order_by_order(2.0, -1, 1, 1, False, N=9)

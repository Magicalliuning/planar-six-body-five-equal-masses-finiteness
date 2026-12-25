#!/usr/bin/env python3
"""Exact s-series check (s = eps^2) for:
  No. 98 with A = (1,1,1) equilateral (Lag AND Eul) and B = (1,1,mu) (any Lagrange/Euler shape)!
Rescaling (s = eps^2):
  A = {0,1,2}: z_b = s Z_b,  w_b = s^{-1} W_b  (wait: z_b ~ eps^2, w_b ~ eps^{-2} => z_b = s Z_b, w_b = s^{-1} W_b,
               multiply all z, w by s: z_b = s^2 Z_b, w_b = W_b, z_a = Z_a, w_a = s^2 W_a, d_ab = s C_ab, internal d = D!)
  (EXACT same scaling as No. 94!!)
Test with mu = 2, B = equilateral (1,1,1) AND B = (1,1,2) Lag & Eul!
"""
import cmath, math


def test_no98_series(mu, B_type="Lag", A_type="Lag", conj=False, N=7):
    w = cmath.exp(2j * cmath.pi / 3) if not conj else cmath.exp(-2j * cmath.pi / 3)
    w2 = w * w
    m = [1.0, 1.0, 1.0, 1.0, 1.0, float(mu)]
    # A = (1,1,1) equilateral: W_A = (1, w, w^2)
    W = [1+0j, w, w2, 0j, 0j, 0j]
    D = {}
    if A_type == "Lag":
        # D_ij^3 = 1/3, Z_A = c * (1, w^2, w) with c = 3^(2/3) / 3 = 3^(-1/3)?
        # Check: D_01^2 (Z0-Z1)(W0-W1) = 1 => 3^(-2/3) * c * (1-w^2)(1-w) = 1 => 3^(-2/3) * c * 3 = 1 => c = 3^(-1/3)!
        dA = (1.0 / 3.0) ** (1.0 / 3.0)
        Z0 = [dA, dA * w2, dA * w]
        D[(0,1)] = dA; D[(0,2)] = dA; D[(1,2)] = dA
    elif A_type == "Lag_tw":
        # D = dA * (1, w, w^2), Z_A = dA * (1, w, w^2)!
        dA = (1.0 / 3.0) ** (1.0 / 3.0)
        Z0 = [dA, dA * w, dA * w2]
        D[(0,1)] = dA; D[(0,2)] = dA * w; D[(1,2)] = dA * w2
        # Check: D_02^2*(Z0-Z2)*(W0-W2) = dA^2*w^2 * dA*(1-w^2)^2 = (1/3)*w^2*(-3w^2) = -w != 1!
        # Fix: Z_A = (1, w, w^2) * c, check (Z0-Z1)(W0-W1) = c*(1-w)^2 = -3cw, (Z0-Z2)(W0-W2) = -3cw^2, (Z1-Z2)(W1-W2) = -3c!
        # So D_01^2 = -w^2/(3c), D_02^2 = -w/(3c), D_12^2 = -1/(3c). Cube root with D^3 = 1/3:
        # Take c = -dA => D_01 = dA*w, D_02 = dA*w^2, D_12 = dA!
        # Check: D_01^2 = dA^2*w^2, times -3*(-dA)*w = 3*dA^3*w^3 = 1! EXACT!
        Z0 = [-dA, -dA * w, -dA * w2]
        D[(0,1)] = dA * w; D[(0,2)] = dA * w2; D[(1,2)] = dA
    elif A_type == "Eul":
        # W_A = (1, w, w^2), Z_A = c*(1, w, w^2), e = (1, -1, 1)!
        # Check from earlier: with W = Z = (1, w, w^2), lam = i / sqrt(3)!
        # Scale Z by 1/lam = -i*sqrt(3) => D_ij / ... wait: (Z_i-Z_j)(W_i-W_j) = c*(1-w)^2 = -3cw!
        # Pick c = 1/sqrt(3) * (-i) so lam = 1! Wait: D_01^2 * (-3cw) = 1 => D_01 = e01 / sqrt(-3cw).
        # With W=Z=(1,w,w^2), D_01 = +1/sqrt(-3w), D_02 = -1/sqrt(-3w^2), D_12 = +1/sqrt(-3):
        # f0 = D_01^3*(1-w) + D_02^3*(1-w^2) = i/sqrt(3) => scale D by (-i*sqrt(3))^(1/3), Z by (i/sqrt(3))^(2/3)!
        lam = 1j / math.sqrt(3.0)
        sc_d = (1.0 / lam) ** (1.0 / 3.0)
        sc_z = sc_d ** (-2)
        Z0 = [sc_z, sc_z * w, sc_z * w2]
        # Wait: ensure sqrt(-3*w) matches e=(1,-1,1):
        d01 = sc_d / cmath.sqrt((W[0]-W[1])*(1-w))
        d02 = -sc_d / cmath.sqrt((W[0]-W[2])*(1-w2))
        d12 = sc_d / cmath.sqrt((W[1]-W[2])*(w-w2))
        D[(0,1)] = d01; D[(0,2)] = d02; D[(1,2)] = d12
        # Adjust Z0 to match tie:
        Z0 = [1.0 * sc_z, w * sc_z, w2 * sc_z]
        # Verify W_0 = sum D^3 (W0 - Wj):
        chk0 = (d01**3*(W[0]-W[1]) + d02**3*(W[0]-W[2])) / W[0]
        if abs(chk0 - 1.0) > 1e-6:
            # flip sign of d01, d02, d12
            chk0m = (-d01**3*(W[0]-W[1]) - d02**3*(W[0]-W[2])) / W[0]
            if abs(chk0m - 1.0) < 1e-6:
                D[(0,1)], D[(0,2)], D[(1,2)] = -d01, -d02, -d12
            else:
                # Re-pick sc_d using exact chk0!
                f0 = (1/cmath.sqrt((1-w)**2))**3*(1-w) - (1/cmath.sqrt((1-w2)**2))**3*(1-w2)
                sc_d = (1.0 / f0) ** (1.0 / 3.0)
                sc_z = sc_d ** (-2)
                D[(0,1)] = sc_d / cmath.sqrt((1-w)**2)
                D[(0,2)] = -sc_d / cmath.sqrt((1-w2)**2)
                D[(1,2)] = sc_d / cmath.sqrt((w-w2)**2)
                Z0 = [sc_z, w * sc_z, w2 * sc_z]

    # B = (1, 1, mu):
    MB = 2.0 + mu
    if B_type == "Lag":
        # Equilateral triangle of mass (1, 1, mu), centered!
        z_raw = [1+0j, w, w2]
        cm_z = (z_raw[0] + z_raw[1] + mu*z_raw[2]) / MB
        Z_B = [x - cm_z for x in z_raw]
        w_raw = [1+0j, w2, w]
        cm_w = (w_raw[0] + w_raw[1] + mu*w_raw[2]) / MB
        W_B = [x - cm_w for x in w_raw]
        dB = (1.0 / MB) ** (1.0 / 3.0)
        # Scale Z_B, W_B so D_34^2 (Z3-Z4)(W3-W4) = 1: (1-w)(1-w^2) = 3 => scale by (dB^(-2)/3)^(1/2)
        sc = math.sqrt(1.0 / (3.0 * dB * dB))
        Z_B = [x * sc for x in Z_B]
        W_B = [x * sc for x in W_B]
        D[(3,4)] = dB; D[(3,5)] = dB; D[(4,5)] = dB
    elif B_type == "Eul":
        # Symmetric collinear (1, 1, mu) with mu at midpoint! (No, Z_mu = 0 forbidden! Use mu at END: (1, 1, mu)!)
        # For (1, 1, mu) real Euler: put 3 at 0, 4 at 1, 5 at 1+t (t > 0)!
        def eq(t):
            cm = (1.0 + mu*(1.0+t)) / MB
            p0, p1 = -cm, 1.0 - cm
            a0 = -1.0 - mu/(1+t)**2
            a1 = 1.0 - mu/(t**2)
            return p1*a0 - p0*a1
        # Wait: in Z_i = sum m_j (Z_i - Z_j)/r^3, for x_0 < x_1 < x_2:
        #   F_0 = -1/1^2 - mu/(1+t)^2,  F_1 = +1/1^2 - mu/t^2.
        # Need F_0/p_0 == F_1/p_1  =>  p_1*F_0 - p_0*F_1 = 0!
        # (Note: with x = (0, 1, 1+t), t > 0, F_0 < 0 and p_0 < 0 so F_0/p_0 > 0; check f1 using p_1!)
        lo, hi = 0.05, 5.0
        for _ in range(80):
            mid = (lo + hi) / 2
            if eq(lo) * eq(mid) <= 0: hi = mid
            else: lo = mid
        t = (lo + hi) / 2
        x = [0.0, 1.0, 1.0 + t]
        cm = (1.0 + mu*(1.0+t)) / MB
        x = [v - cm for v in x]
        f0 = (1.0*(x[0]-x[1])/abs(x[0]-x[1])**3 + mu*(x[0]-x[2])/abs(x[0]-x[2])**3) / x[0]
        f1 = (1.0*(x[1]-x[0])/abs(x[1]-x[0])**3 + mu*(x[1]-x[2])/abs(x[1]-x[2])**3) / x[1]
        assert abs(f0 - f1) < 1e-10, (t, f0, f1)
        sc = f1 ** (1.0 / 3.0)
        Z_B = [v * sc for v in x]
        W_B = list(Z_B)
        D[(3,4)] = 1.0 / abs(Z_B[0] - Z_B[1])
        D[(3,5)] = 1.0 / abs(Z_B[0] - Z_B[2])
        D[(4,5)] = 1.0 / abs(Z_B[1] - Z_B[2])

    Z = Z0 + Z_B
    W = [1+0j, w, w2] + W_B
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    pidx = {p: 12 + k for k, p in enumerate(pairs)}
    beta = [1+0j, w, w2]
    for b in range(3):
        for a in (3, 4, 5):
            D[(b, a)] = cmath.sqrt(-1.0 / Z[a]) * beta[b]

    def pzero(): return [0j] * (N + 1)
    def pconst(c): a = pzero(); a[0] = c; return a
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
            for j in range(N + 1 - i): c[i + j] += ai * b[j]
        return c

    def eval_series(V):
        Zv, Wv = V[0:6], V[6:12]
        Dv = {pairs[k]: V[12 + k] for k in range(15)}
        r = []
        # z0..z2 divided by s^2: Z_b - sum_{b'<=2} m D^3(Z_b-Z_b') - s sum_{a>=3} m_a C_{ba}^3 (s^2 Z_b - Z_a)
        for b in range(3):
            val = Zv[b]
            for j in range(3):
                if j == b: continue
                p = (min(b, j), max(b, j))
                val = psub(val, pscale(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(Zv[b], Zv[j])), m[j]))
            for a in (3, 4, 5):
                p = (b, a)
                val = psub(val, pscale(pshift(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(pshift(Zv[b], 2), Zv[a])), 1), m[a]))
            r.append(val)
        # z3..z5 unscaled: Z_a - sum_{a'>=3} m D^3(Z_a-Z_a') - s^3 sum_{b<=2} m_b C_{ba}^3 (Z_a - s^2 Z_b)
        for a in (3, 4, 5):
            val = Zv[a]
            for j in (3, 4, 5):
                if j == a: continue
                p = (min(a, j), max(a, j))
                val = psub(val, pscale(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(Zv[a], Zv[j])), m[j]))
            for b in range(3):
                p = (b, a)
                val = psub(val, pscale(pshift(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(Zv[a], pshift(Zv[b], 2))), 3), m[b]))
            r.append(val)
        # w0..w2 unscaled
        for b in range(3):
            val = Wv[b]
            for j in range(3):
                if j == b: continue
                p = (min(b, j), max(b, j))
                val = psub(val, pscale(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(Wv[b], Wv[j])), m[j]))
            for a in (3, 4, 5):
                p = (b, a)
                val = psub(val, pscale(pshift(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(Wv[b], pshift(Wv[a], 2))), 3), m[a]))
            r.append(val)
        # w3..w5 divided by s^2
        for a in (3, 4, 5):
            val = Wv[a]
            for j in (3, 4, 5):
                if j == a: continue
                p = (min(a, j), max(a, j))
                val = psub(val, pscale(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(Wv[a], Wv[j])), m[j]))
            for b in range(3):
                p = (b, a)
                val = psub(val, pscale(pshift(pmul(pmul(Dv[p], pmul(Dv[p], Dv[p])), psub(pshift(Wv[a], 2), Wv[b])), 1), m[b]))
            r.append(val)
        # 15 ties divided by s^2
        for i, j in pairs:
            d2 = pmul(Dv[(i, j)], Dv[(i, j)])
            if (i < 3 and j < 3) or (i >= 3 and j >= 3):
                dz, dw = psub(Zv[i], Zv[j]), psub(Wv[i], Wv[j])
            else:
                dz, dw = psub(pshift(Zv[i], 2), Zv[j]), psub(Wv[i], pshift(Wv[j], 2))
            r.append(psub(pmul(d2, pmul(dz, dw)), pconst(1.0)))
        return r

    v0 = Z + W + [D[p] for p in pairs]
    V0 = [pconst(x) for x in v0]
    r0 = eval_series(V0)
    mx0 = max(abs(r0[i][0]) for i in range(27))
    print(f"\n=== NO. 98 A={A_type} (1,1,1), B={B_type} (1,1,{mu}): max|r0[0]| = {mx0:.3e} ===")
    assert mx0 < 1e-11, f"Initial residual not 0: {[round(abs(r0[i][0]), 4) for i in range(27)]}"

    # Exact analytic J0 at s = 0!
    J = [[0j] * 27 for _ in range(27)]
    # z0..z2 (A internal)
    for i in range(3):
        J[i][i] += 1
        for j in range(3):
            if j == i: continue
            p = (min(i, j), max(i, j)); dp = D[p]
            J[i][i] -= m[j]*dp**3; J[i][j] += m[j]*dp**3
            J[i][pidx[p]] -= m[j]*3*dp**2*(Z[i]-Z[j])
    # z3..z5 (B internal)
    for i in (3, 4, 5):
        J[i][i] += 1
        for j in (3, 4, 5):
            if j == i: continue
            p = (min(i, j), max(i, j)); dp = D[p]
            J[i][i] -= m[j]*dp**3; J[i][j] += m[j]*dp**3
            J[i][pidx[p]] -= m[j]*3*dp**2*(Z[i]-Z[j])
    # w0..w2 (A internal)
    for i in range(3):
        J[6+i][6+i] += 1
        for j in range(3):
            if j == i: continue
            p = (min(i, j), max(i, j)); dp = D[p]
            J[6+i][6+i] -= m[j]*dp**3; J[6+i][6+j] += m[j]*dp**3
            J[6+i][pidx[p]] -= m[j]*3*dp**2*(W[i]-W[j])
    # w3..w5 (B internal)
    for i in (3, 4, 5):
        J[6+i][6+i] += 1
        for j in (3, 4, 5):
            if j == i: continue
            p = (min(i, j), max(i, j)); dp = D[p]
            J[6+i][6+i] -= m[j]*dp**3; J[6+i][6+j] += m[j]*dp**3
            J[6+i][pidx[p]] -= m[j]*3*dp**2*(W[i]-W[j])
    # 15 ties
    for k, (i, j) in enumerate(pairs):
        r = 12 + k; dp = D[(i, j)]
        if (i < 3 and j < 3) or (i >= 3 and j >= 3):
            dz, dw = Z[i]-Z[j], W[i]-W[j]
            J[r][i] += dp**2*dw; J[r][j] -= dp**2*dw
            J[r][6+i] += dp**2*dz; J[r][6+j] -= dp**2*dz
            J[r][pidx[(i,j)]] += 2*dp*dz*dw
        else:
            dz, dw = -Z[j], W[i]
            J[r][j] -= dp**2*dw
            J[r][6+i] += dp**2*dz
            J[r][pidx[(i,j)]] += 2*dp*dz*dw

    A = [list(row) for row in J]
    L = [[1+0j if r == c else 0j for c in range(27)] for r in range(27)]
    colp = list(range(27))
    rank = 0
    for k in range(27):
        br, bc, bv = k, k, 0.0
        for r in range(k, 27):
            for c in range(k, 27):
                if abs(A[r][c]) > bv:
                    bv = abs(A[r][c]); br, bc = r, c
        if bv < 1e-6: break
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
    print(f"  s=0 Jacobian rank = {rank}/27 (nullity = {27 - rank})")
    names = [f"z{i}" for i in range(6)] + [f"w{i}" for i in range(6)] + [f"t{i}{j}" for i, j in pairs]
    Lnull = [L[r] for r in range(rank, 27)]
    Rnull = []
    for k in range(rank, 27):
        vec = [0j] * 27; vec[colp[k]] = 1.0
        for i in range(rank): vec[colp[i]] = -A[i][k] / A[i][i]
        Rnull.append(vec)
    # Check O(s^1) compatibility: Lnull . (-r0[1])!
    c1 = [sum(Lnull[a][i] * (-r0[i][1]) for i in range(27)) for a in range(len(Lnull))]
    print(f"  O(s^1) |Lnull.rhs1| = {[round(abs(x), 8) for x in c1]}")
    if max(abs(x) for x in c1) > 1e-5:
        print("  *** KILLED AT O(s^1)!! ***")
        return
    # Solve v1_p and check O(s^2) compatibility M1 * u1 + Lnull.res[2] = 0!
    def part(rhs):
        Lr = [sum(L[r][c] * rhs[c] for c in range(27)) for r in range(27)]
        x = [0j] * 27
        for i in range(rank): x[colp[i]] = Lr[i] / A[i][i]
        return x
    def apply_v(V, k, vec):
        Vk = [list(s) for s in V]
        for i in range(27): Vk[i][k] += vec[i]
        return Vk
    v1_p = part([-r0[i][1] for i in range(27)])
    V = apply_v(V0, 1, v1_p)
    base_res = eval_series(V)
    # Build M1 of size (nul x nul) where M1[a][b] = Lnull[a] . (res(v1_p + Rnull[b])[2] - base_res[2])
    nul = len(Lnull)
    M1 = [[0j] * nul for _ in range(nul)]
    for b_i in range(nul):
        rt = eval_series(apply_v(V, 1, Rnull[b_i]))
        for a_i in range(nul):
            M1[a_i][b_i] = sum(Lnull[a_i][i] * (rt[i][2] - base_res[i][2]) for i in range(27))
    b2 = [-sum(Lnull[a_i][i] * base_res[i][2] for i in range(27)) for a_i in range(nul)]
    print(f"  O(s^2) |b2| = {[round(abs(x), 6) for x in b2]}")
    print(f"  O(s^2) max|M1[r]| = {[round(max(abs(x) for x in M1[r]), 6) for r in range(nul)]}")
    # Check if O(s^2) fails directly (row of M1 == 0 with b2 != 0)!
    for r in range(nul):
        if max(abs(x) for x in M1[r]) < 1e-6 and abs(b2[r]) > 1e-5:
            print(f"  *** KILLED AT O(s^2)!! row {r} has M1=0, |b2|={abs(b2[r]):.6e} ***")
            return
    # Solve M1*u1 = b2 via Gaussian elim with partial pivoting (keep free vars = 0)!
    aug = [list(M1[r]) + [b2[r]] for r in range(nul)]
    pcols = []; pr = 0
    for c in range(nul):
        piv = max(range(pr, nul), key=lambda r: abs(aug[r][c]))
        if abs(aug[piv][c]) < 1e-6: continue
        aug[pr], aug[piv] = aug[piv], aug[pr]
        pv = aug[pr][c]
        for cc in range(c, nul + 1): aug[pr][cc] /= pv
        for r in range(nul):
            if r != pr:
                f = aug[r][c]
                for cc in range(c, nul + 1): aug[r][cc] -= f * aug[pr][cc]
        pcols.append(c); pr += 1
    if any(abs(aug[r][nul]) > 1e-5 for r in range(pr, nul)):
        print(f"  *** KILLED AT O(s^2) (inconsistent M1*u1=b2)! resid={[abs(aug[r][nul]) for r in range(pr, nul)]} ***")
        return
    u1 = [0j] * nul
    for rr, pc in enumerate(pcols): u1[pc] = aug[rr][nul]
    V = apply_v(V, 1, [sum(u1[b_i] * Rnull[b_i][i] for b_i in range(nul)) for i in range(27)])
    res = eval_series(V)
    # Check O(s^3) and higher!
    for k in range(2, N):
        bk = [-sum(Lnull[a_i][i] * res[i][k] for i in range(27)) for a_i in range(nul)]
        # Also test if Lnull.res[k] == 0 modulo M1!
        # Quick check:
        if k == 2:
            print(f"  k=2: max|res[0..2]|={max(abs(res[i][j]) for i in range(27) for j in range(3)):.3e}, max|Lnull.res[2]|={max(abs(x) for x in bk):.3e}")
        # Check M1*u_{k-1} isn't already violated at k:
        vk_p = part([-res[i][k] for i in range(27)])
        V = apply_v(V, k, vk_p)
        res = eval_series(V)
        bk1 = [-sum(Lnull[a_i][i] * res[i][k + 1] for i in range(27)) for a_i in range(nul)]
        aug2 = [list(M1[r]) + [bk1[r]] for r in range(nul)]
        p2 = []; pr2 = 0
        for c in range(nul):
            piv = max(range(pr2, nul), key=lambda r: abs(aug2[r][c]))
            if abs(aug2[piv][c]) < 1e-6: continue
            aug2[pr2], aug2[piv] = aug2[piv], aug2[pr2]
            pv = aug2[pr2][c]
            for cc in range(c, nul + 1): aug2[pr2][cc] /= pv
            for r in range(nul):
                if r != pr2:
                    f = aug2[r][c]
                    for cc in range(c, nul + 1): aug2[r][cc] -= f * aug2[pr2][cc]
            p2.append(c); pr2 += 1
        incons = [abs(aug2[r][nul]) for r in range(pr2, nul)]
        if any(x > 1e-5 for x in incons):
            print(f"  *** KILLED AT O(s^{k+1})!! inconsistent M1*u_{k}=b_{k+1}, resid={incons} ***")
            return
        uk = [0j] * nul
        for rr, pc in enumerate(p2): uk[pc] = aug2[rr][nul]
        V = apply_v(V, k, [sum(uk[b_i] * Rnull[b_i][i] for b_i in range(nul)) for i in range(27)])
        res = eval_series(V)
        print(f"  k={k}: max|res[0..{k}]|={max(abs(res[i][j]) for i in range(27) for j in range(k+1)):.3e}, max|Lnull.res[{k+1}]|={max(abs(sum(Lnull[a_i][i]*res[i][k+1] for i in range(27))) for a_i in range(nul)):.3e}")
    print(f"  >>> SURVIVED THROUGH O(s^{N})!! (Potential REAL/COMPLEX 1-param curve!) <<<")


for At in ("Lag", "Lag_tw", "Eul"):
    for Bt in ("Lag", "Eul"):
        test_no98_series(2.0, B_type=Bt, A_type=At, N=7)

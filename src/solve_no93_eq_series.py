#!/usr/bin/env python3
"""Exact power-series test of No. 93 with 123 = (1,1,1) equilateral (Lag, Lag_tw, Eul)
and 456 = (mu, 1, 1) (m4 = mu, m5 = m6 = 1), checking whether L_456 kills it!

Scaling (parameter t = eps^q so all exponents are small integers):
  Take alpha in {-1, -2/3, 0, 2/5, 1}:
  - z_j = eps^2 Z_j  (j=0,1,2),   w_j = eps^{-2} W_j
  - z_3 = eps^alpha Z_3 (=1),     w_3 = eps^2 W_3
  - z_4, z_5 = eps^{-2} Z_a,      w_4, w_5 = eps^2 W_a
  - d_{j3} = eps^{1 - alpha/2} K_j,  d_{ja} = eps^2 C_{ja}
  Rescale z -> eps^2 * z, w -> eps^2 * w (physical ties d^2 dz dw = eps^4):
  Let s = eps^1 (so z_j = s^4 Z_j, w_j = W_j, z_3 = s^{2+alpha} Z_3, w_3 = s^4 W_3,
                   z_4,z_5 = Z_a, w_4,w_5 = s^4 W_a, d_{j3} = s^{1-alpha/2} K_j, d_{ja} = s^2 C_{ja}).
  Test alpha = 0 first (s = eps!):
    z_j = s^4 Z_j, w_j = W_j, z_3 = s^2 Z_3, w_3 = s^4 W_3, z_4,z_5 = Z_a, w_4,w_5 = s^4 W_a,
    d_{j3} = s K_j, d_{ja} = s^2 C_{ja}, ties = s^4!
  (Also test alpha = 1: s = eps^{1/2}; alpha = -1: s = eps^{1/2}!)
"""
import cmath, math


def test_no93_eq(mu, alpha_num=0, alpha_den=1, A_type="Lag", sign56=1, eta4=1, eta5=1, eta6=1, N=10):
    # Scale eps = t^den, so t^1 = eps^{1/den}!
    # Actually pick unit u = 1/(2*den) so ALL exponents are integers!
    # Exponents in eps:
    #   z_j: 4, w_j: 0, z_3: 2+alpha, w_3: 4, z_a: 0, w_a: 4
    #   d_j3: 1 - alpha/2, d_ja: 2, tie: 4
    # Multiply all exponents by 2*alpha_den:
    g = 2 * alpha_den
    ez_j = 4 * g
    ew_j = 0
    ez_3 = 2 * g + 2 * alpha_num
    ew_3 = 4 * g
    ez_a = 0
    ew_a = 4 * g
    ed_j3 = g - alpha_num
    ed_ja = 2 * g
    etie = 4 * g
    # Check: 2*ed_j3 + ez_3 + ew_j = 2g - 2a + 2g + 2a + 0 = 4g = etie!
    #        2*ed_ja + ez_a + ew_j = 4g = etie!
    #        ez_j = 4g, so 123 internal tie = 4g = etie!
    #        456 internal tie = 4g = etie!
    # Note: for alpha=0, den=1, g=2 -> all even, divide by 2!
    if math.gcd(g, abs(alpha_num)) % 2 == 0 and g % 2 == 0 and alpha_num % 2 == 0:
        f = 2
        ez_j//=f; ew_j//=f; ez_3//=f; ew_3//=f; ez_a//=f; ew_a//=f; ed_j3//=f; ed_ja//=f; etie//=f
    # Divide by overall gcd of all nonzero exps:
    gd = math.gcd(ez_j, ez_3, ew_3, ed_j3, ed_ja, etie)
    ez_j//=gd; ez_3//=gd; ew_3//=gd; ed_j3//=gd; ed_ja//=gd; etie//=gd

    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    m = [1.0, 1.0, 1.0, float(mu), 1.0, 1.0]
    D = {}
    if A_type == "Lag":
        dA = (1.0 / 3.0) ** (1.0 / 3.0)
        Z0 = [dA, dA * w2, dA * w]
        D[(0,1)] = dA; D[(0,2)] = dA; D[(1,2)] = dA
    elif A_type == "Lag_tw":
        dA = (1.0 / 3.0) ** (1.0 / 3.0)
        Z0 = [-dA, -dA * w, -dA * w2]
        D[(0,1)] = dA * w; D[(0,2)] = dA * w2; D[(1,2)] = dA
    elif A_type == "Eul":
        f0 = (1/cmath.sqrt((1-w)**2))**3*(1-w) - (1/cmath.sqrt((1-w2)**2))**3*(1-w2)
        sc_d = (1.0 / f0) ** (1.0 / 3.0)
        sc_z = sc_d ** (-2)
        D[(0,1)] = sc_d / cmath.sqrt((1-w)**2)
        D[(0,2)] = -sc_d / cmath.sqrt((1-w2)**2)
        D[(1,2)] = sc_d / cmath.sqrt((w-w2)**2)
        Z0 = [sc_z, w * sc_z, w2 * sc_z]
    W0 = [1+0j, w, w2]
    # 456 block (m4=mu, m5=m6=1)
    x = 4.0 / (4.0 * mu + sign56)
    d45 = x ** (1.0 / 3.0)
    d56 = sign56 * d45 / 2.0
    Z = Z0 + [1+0j, 1+0j, -1+0j] # Z_3 = zeta = 1!
    W = W0 + [0j, 1.0 / (d45 ** 2), -1.0 / (d45 ** 2)]
    D[(3,4)] = d45; D[(3,5)] = d45; D[(4,5)] = d56
    beta = [1+0j, w, w2]
    for j in range(3):
        D[(j,3)] = eta4 * cmath.sqrt(-1.0 / Z[3]) * beta[j]
        D[(j,4)] = eta5 * cmath.sqrt(-1.0 / Z[4]) * beta[j]
        D[(j,5)] = eta6 * cmath.sqrt(-1.0 / Z[5]) * beta[j]
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    pidx = {p: 12 + k for k, p in enumerate(pairs)}

    # Build exact power series evaluator up to order N!
    ez = [ez_j, ez_j, ez_j, ez_3, ez_a, ez_a]
    ew = [ew_j, ew_j, ew_j, ew_3, ew_a, ew_a]
    ed = {}
    for i, j in pairs:
        if i < 3 and j == 3: ed[(i, j)] = ed_j3
        elif i < 3 and j >= 4: ed[(i, j)] = ed_ja
        else: ed[(i, j)] = 0
    # Equation scale divisors:
    zdiv = [ez_j, ez_j, ez_j, 0, 0, 0]
    wdiv = [0, 0, 0, ed_j3, ew_a, ew_a]  # w_3 leading is from 123->4: order ed_j3!
    # Double-check w_3 internal 456 order = ew_a (4g), vs ed_j3 = g - a! Since alpha > -2, g-a < 4g!
    # Check z_3 internal 456 order = 0, vs z_3 itself = ez_3 = 2g+2a > 0!
    assert min(ed_j3, ew_a) == ed_j3 and ez_3 > 0
    # Check z_j internal = ez_j, from 3 = 3*ed_j3 + ez_3 = 3g-3a+2g+2a = 5g-a > 4g = ez_j (since a < g = 2*den <=> alpha < 2)!
    assert 3*ed_j3 + ez_3 > ez_j

    def pzero(): return [0j] * (N + 1)
    def pconst(c): a = pzero(); a[0] = c; return a
    def psub(a, b): return [a[k] - b[k] for k in range(N + 1)]
    def pscale(a, c): return [c * t for t in a]
    def pshift(a, sh):
        c = pzero()
        if sh >= 0:
            for k in range(N + 1 - sh): c[k + sh] = a[k]
        else:
            for k in range(-sh, N + 1): c[k + sh] = a[k]
        return c
    def pmul(a, b):
        c = pzero()
        for i in range(N + 1):
            ai = a[i]
            if ai == 0: continue
            for j in range(N + 1 - i): c[i + j] += ai * b[j]
        return c

    def eval_s(V):
        Zv, Wv = V[0:6], V[6:12]
        Dv = {pairs[k]: V[12 + k] for k in range(15)}
        r = []
        # z eqs divided by s^{zdiv[i]}
        for i in range(6):
            dv = zdiv[i]
            val = pshift(Zv[i], ez[i] - dv)
            for j in range(6):
                if j == i: continue
                p = (min(i, j), max(i, j))
                d3 = pmul(Dv[p], pmul(Dv[p], Dv[p]))
                dz = psub(pshift(Zv[i], ez[i] - dv + 3*ed[p]), pshift(Zv[j], ez[j] - dv + 3*ed[p]))
                val = psub(val, pscale(pmul(d3, dz), m[j]))
            r.append(val)
        # w eqs divided by s^{wdiv[i]}
        for i in range(6):
            dv = wdiv[i]
            val = pshift(Wv[i], ew[i] - dv)
            for j in range(6):
                if j == i: continue
                p = (min(i, j), max(i, j))
                d3 = pmul(Dv[p], pmul(Dv[p], Dv[p]))
                dw = psub(pshift(Wv[i], ew[i] - dv + 3*ed[p]), pshift(Wv[j], ew[j] - dv + 3*ed[p]))
                val = psub(val, pscale(pmul(d3, dw), m[j]))
            r.append(val)
        # ties divided by s^{etie}
        for i, j in pairs:
            p = (i, j)
            d2 = pmul(Dv[p], Dv[p])
            # Split shifts evenly: dz shift = ez[i] - etie + 2*ed[p] + min_w!
            mz = min(ez[i], ez[j]); mw = min(ew[i], ew[j])
            assert 2*ed[p] + mz + mw == etie, (p, ed[p], mz, mw, etie)
            dz = psub(pshift(Zv[i], ez[i] - mz), pshift(Zv[j], ez[j] - mz))
            dw = psub(pshift(Wv[i], ew[i] - mw), pshift(Wv[j], ew[j] - mw))
            r.append(psub(pmul(d2, pmul(dz, dw)), pconst(1.0)))
        return r

    v0 = Z + W + [D[p] for p in pairs]
    res0 = eval_s([pconst(x) for x in v0])
    mx0 = max(abs(res0[i][0]) for i in range(27))
    print(f"\n=== NO.93 A={A_type} alpha={alpha_num}/{alpha_den} mu={mu} (exps: zj={ez_j},z3={ez_3},wa={ew_a},dj3={ed_j3},dja={ed_ja}): |r0[0]|={mx0:.3e} ===")
    assert mx0 < 1e-11
    # Check forcing on z_4, z_5, w_4, w_5 at order 3*ed_ja (= 6g/gd)!
    # Notice L_456 = (eq_z4 - eq_z5) - d45^2 * (eq_w4 - eq_w5)!
    sh_ja = 3 * ed_ja
    sh_w3 = ew_a - ed_j3  # order of w_3 entering w_4, w_5!
    print(f"  123->5,6 order = {sh_ja}; 123->4 w_3 forcing order = {ed_j3}; ez_3 = {ez_3}; 3*ed_j3 = {3*ed_j3}; 2*ed_j3+ez_j-ez_3 = {ez_j-ez_3}")
    # Print leading nonzero residuals of z4, z5, w4, w5, w3, z3!
    for idx, nm in [(3,"z3"),(4,"z4"),(5,"z5"),(9,"w3"),(10,"w4"),(11,"w5")]:
        nz = [(k, round(res0[idx][k].real, 4) + 1j*round(res0[idx][k].imag, 4)) for k in range(N+1) if abs(res0[idx][k]) > 1e-8]
        print(f"    {nm}: {nz[:4]}")
    # Print L_456 . res0[k] for k=1..N!
    for k in range(1, N + 1):
        lv = (res0[4][k] - res0[5][k]) - d45**2 * (res0[10][k] - res0[11][k])
        if abs(lv) > 1e-8:
            print(f"    L_456 . res0[{k}] = {lv:.4f} (|.|={abs(lv):.4f})")
            break


for At in ("Lag", "Lag_tw", "Eul"):
    test_no93_eq(2.0, 0, 1, A_type=At, N=8)
test_no93_eq(2.0, 1, 1, A_type="Lag", N=10)
test_no93_eq(2.0, -1, 1, A_type="Lag_tw", N=10)

#!/usr/bin/env python3
"""Test ALL 5 Sturm-isolated roots of No. 101 Case 1 (m1=mu, others=1) at O(s^4), O(s^5), O(s^6)!
Also check w != 1 branch x = (2 +- i*sqrt(2))/3 for m1=mu, m2=1 and m1=1, m2=mu!
"""
import cmath, math

def solve_ls(A, b):
    m = len(A); n = len(A[0])
    M = [[complex(A[i][j]) for j in range(n)] + [complex(b[i])] for i in range(m)]
    piv = []; r = 0
    for c in range(n):
        best = max(range(r, m), key=lambda i: abs(M[i][c])) if r < m else r
        if r >= m or abs(M[best][c]) < 1e-9: continue
        M[r], M[best] = M[best], M[r]
        pv = M[r][c]; M[r] = [v/pv for v in M[r]]
        for i in range(m):
            if i != r and abs(M[i][c]) > 1e-14:
                f = M[i][c]; M[i] = [M[i][j] - f * M[r][j] for j in range(n + 1)]
        piv.append(c); r += 1
    resid = max((abs(M[i][n]) for i in range(r, m)), default=0.0)
    x = [0j] * n
    for idx, c in enumerate(piv): x[c] = M[idx][n]
    return x, resid, r, piv

def left_null(J0):
    m = len(J0); n = len(J0[0])
    MT = [[J0[i][j] for i in range(m)] for j in range(n)]
    pc = []; rr = 0
    for c in range(m):
        best = max(range(rr, n), key=lambda i: abs(MT[i][c])) if rr < n else rr
        if rr >= n or abs(MT[best][c]) < 1e-9: continue
        MT[rr], MT[best] = MT[best], MT[rr]
        pv = MT[rr][c]; MT[rr] = [v/pv for v in MT[rr]]
        for i in range(n):
            if i != rr and abs(MT[i][c]) > 1e-14:
                f = MT[i][c]; MT[i] = [MT[i][j] - f * MT[rr][j] for j in range(m)]
        pc.append(c); rr += 1
    vecs = []
    for fc in range(m):
        if fc in pc: continue
        v = [0j]*m; v[fc] = 1.0
        for idx, p in enumerate(pc): v[p] = -MT[idx][fc]
        vecs.append((fc, v))
    return vecs

def pmul(a, b, K):
    out = [0j]*(K+1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j in range(K+1-i): out[i+j] += x*b[j]
    return out

def padd(a, b): return [x+y for x, y in zip(a, b)]
def psub(a, b): return [x-y for x, y in zip(a, b)]

def refine_case1_root(mu_init, s0, s1, s2, s3, gt1):
    # Solve s0*0.5 + s1/sqrt(2) + s2*mu^{3/2}/sqrt(|mu-1|) + s3*mu^{3/2}/sqrt(mu+1) = 0
    mu = mu_init
    for _ in range(50):
        a = mu - 1 if gt1 else 1 - mu
        f = s0*0.5 + s1/math.sqrt(2) + s2*(mu**1.5)/math.sqrt(a) + s3*(mu**1.5)/math.sqrt(mu+1)
        if abs(f) < 1e-15: break
        h = 1e-9
        def ff(m):
            aa = m - 1 if gt1 else 1 - m
            return s0*0.5 + s1/math.sqrt(2) + s2*(m**1.5)/math.sqrt(aa) + s3*(m**1.5)/math.sqrt(m+1)
        df = (ff(mu+h) - ff(mu-h)) / (2*h)
        mu -= f / df
    return mu

# Find exact signs for the 5 Sturm roots!
roots = []
for mu0, gt1 in [(1.9546232, True), (0.2178483, False), (0.4965443, False), (0.6282868, False), (0.8210120, False)]:
    a = mu0 - 1 if gt1 else 1 - mu0
    t1 = mu0**1.5 / math.sqrt(a); t2 = mu0**1.5 / math.sqrt(mu0+1)
    best = min(((abs(s0*0.5+s1/math.sqrt(2)+s2*t1+s3*t2), (s0,s1,s2,s3))
                for s0 in (1,-1) for s1 in (1,-1) for s2 in (1,-1) for s3 in (1,-1)))
    s0,s1,s2,s3 = best[1]
    mu_ex = refine_case1_root(mu0, s0, s1, s2, s3, gt1)
    roots.append((mu_ex, gt1, (s0,s1,s2,s3)))
    print(f"Refined root: mu = {mu_ex:.15f}  gt1={gt1}  signs={(s0,s1,s2,s3)}")

# First check w != 1 branch I_0 - U_0 = 0 for m1=mu, m2=1 and m1=1, m2=mu!
print("\n=== Check w != 1 branch x = (2 +- i*sqrt(2))/3: I_0 - U_0 = 0 ===")
w3 = cmath.exp(2j*math.pi/3)
for sgn in (1, -1):
    x = (2 + 1j*sgn*math.sqrt(2)) / 3
    for w_exp in (1, 2):
        w = w3**w_exp
        d25 = x**(1/3)
        d26 = w * d25
        d56_3 = (1 - x) / 2
        # 2*(1+w)*d56^2 = d25^2 => d56^2 = d25^2 / (2*(1+w)) => 1/(2*d56^2) = (1+w)/d25^2!
        # Check d56 = d56_3 / d56^2:
        d56_2 = d25**2 / (2*(1+w))
        d56 = d56_3 / d56_2
        assert abs(d56**3 - d56_3) < 1e-12
        # I_0 - U_0 = 1/(2*d56^2) - (m2*(d25+d26) + d56) = 0 => m2 = (1/(2*d56^2) - d56) / (d25+d26)!
        m2_req = (1/(2*d56**2) - d56) / (d25 + d26)
        print(f"  x={x:.4f} w=w^{w_exp}: m2 required = {m2_req.real:+.10f}{m2_req.imag:+.10f}j")

# Now run FULL 27-equation s-series on No. 101 Case 1 for ALL 5 roots!
# Scaling: zhat_i = sum Z_i[k] s^k, what_i = sum W_i[k] s^k,
# edges (12, 34, 36, 45, 25, 26, 56): d_e = sum D_e[k] s^k (ord 0),
# non-edges (13, 14, 15, 16, 23, 24, 35, 46): delta_e = s * sum E_e[k] s^k (ord 1).
# Equations:
#   7 edge ties: d_e^2 * dz * dw - s^2 = 0   (extract coeff at s^{2+k}!)
#     WAIT! At k=0, edge tie starts at s^2: (d0)^2 * (a_i-a_j)(dw0) + ... = 1!
#     So use exact shifted diffs for (z12, z36, z45, w34, w25, w26, w56) = s^2 * u_e!
#   Tree for z (using w-edges 12, 36, 45):
#     z1 = z2 + s^2 u12,  z3 = z6 + s^2 u36,  z4 = z5 + s^2 u45!
#     Base z: z2 (starts at s^2! z2 = s^2 a2), z5 (-1), z6 (+1)!
#   Tree for w (using z-edges 34, 25, 26, 56):
#     w3 = w4 + s^2 v34,  w5 = w2 + s^2 v52,  w6 = w2 + s^2 v62!
#     (Wait: w5 - w6 = s^2 (v52 - v62)!)
#     Base w: w1 (1/mu), w2 (-1), w4 (+1)!
#   12 base/diff vars: a2, Z5, Z6, W1, W2, W4, u12, u36, u45, v34, v52, v62!
#   Check! Z2 = s^2 a2, Z1 = s^2 (a2 + u12)! Zero cancellation loss!
#   7 edge d's (ord 0) + 8 non-edge e's (ord 1) -> 12 + 15 = 27 vars, 27 eqs!

def test_101_root(mu, x_val, gt1, target_signs, K=6, d34_k=0, d36_k=0, d45_k=0, d12_k=0, d25_k=0, test_all_ne=False):
    ms = [mu, 1.0, 1.0, 1.0, 1.0, 1.0]
    w3 = cmath.exp(2j*math.pi/3)
    d12_0 = (1/(1+mu))**(1/3) * w3**d12_k
    d34_0 = (0.5)**(1/3) * w3**d34_k
    d36_0 = (0.5)**(1/3) * w3**d36_k
    d45_0 = (0.5)**(1/3) * w3**d45_k
    d25_0 = (x_val)**(1/3) * w3**d25_k
    d26_0 = d25_0
    d56_0 = ((1-x_val)/2)**(1/3) * w3**d25_k  # wait: check d56 = +- d25/2!
    if abs(x_val - 0.8) < 1e-6: d56_0 = d25_0 / 2
    else: d56_0 = -d25_0 / 2
    # Exact tie eqs at k=0:
    u12_0 = mu * d12_0
    u36_0 = d36_0
    u45_0 = d45_0
    v34_0 = d34_0
    v52_0 = -1 / d25_0**2
    v62_0 = +1 / d26_0**2
    # Solve O(s^2) force eqs for a2[0], Z5[2], Z6[2], W1[2], W2[2], W4[2], and e_edge[2]?
    # Wait: in our shifted variables, EVERY leading variable starts at ord 0 (and Z5,Z6,W1,W2,W4 have
    # k=0 fixed, k=1=0, k=2 = O(s^2) shift!).
    # Wait: AT k=0 of the 27-eq system:
    #   Edge ties (7 eqs at s^2): d^2 * dz * dw = 1 -> ALREADY SATISFIED by u12_0..v62_0!
    #   Non-edge ties (8 eqs at s^2): e_{ij}^2 * dz0 * dw0 = 1!
    #   Force eqs (12 eqs at s^0): ALREADY SATISFIED!
    # So J_0 at k = 0 IS the exact Jacobian of the s-series for ALL k >= 1!
    edges = [(1,2),(3,4),(3,6),(4,5),(2,5),(2,6),(5,6)]
    nedges = [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,6)]
    Z0 = [0, 0, 1, -1, -1, 1]
    W0 = [1/mu, -1, 1, 1, -1, -1]
    # Note: e_{13}^2 = 1/((-1)*(1/mu - 1)) = mu/(mu-1), e_{14}^2 = -mu/(mu-1), etc.
    # For target_signs = (s0, s1, s2, s3), match Case 1:
    #   4*(e35^3 - e46^3) = s0 * 0.5 ... wait: e35^2 = 1/4 => e35 = +-1/2, 4*e35^3 = +-1/2!
    #   Check: (e35^3 - e46^3) has e35 in {+1/2, -1/2} and e46 in {+i/2, -i/2}!
    #   Choose e35, e46, e23, e24, e13, e14, e15, e16 to hit target_signs!
    def pick_e(p, s_re_im):
        i, j = p[0]-1, p[1]-1
        e_base = 1 / cmath.sqrt((Z0[i]-Z0[j])*(W0[i]-W0[j]))
        # Return e_base or -e_base
        return s_re_im * e_base
    # We'll test a targeted sign vector hitting Re=Im=0 at k=3 AND also sweep random/all signs!
    e0 = {}
    for p in nedges:
        i, j = p[0]-1, p[1]-1
        e0[p] = 1 / cmath.sqrt((Z0[i]-Z0[j])*(W0[i]-W0[j]))
    # Pick signs of e0 so lnull[0] . rhs[k=3] == 0!
    # Exact formula from check_no101_s3.py:
    #   4(e35^3 - e46^3) + 2(e23^3 - e24^3) + (mu-1)(e13^3 - e14^3) + (mu+1)(e15^3 - e16^3) = 0
    s0, s1, s2, s3 = target_signs
    def match_sign(val, wanted_sgn, imag_part=False):
        v = val.imag if imag_part else val.real
        return 1 if (v * wanted_sgn >= 0) else -1
    # For gt1: (mu-1)>0 -> e13^2 = mu/(mu-1) > 0 (real), e14^2 < 0 (imag)!
    #          (mu+1)>0 -> e15^2 > 0 (real), e16^2 < 0 (imag)!
    # For 0<mu<1: (mu-1)<0 -> e13^2 < 0 (imag), e14^2 > 0 (real)!
    sg = {}
    sg[(3,5)] = match_sign(4*e0[(3,5)]**3, s0, False)
    sg[(4,6)] = match_sign(-4*e0[(4,6)]**3, s0, True)
    sg[(2,3)] = match_sign(2*e0[(2,3)]**3, s1, False)
    sg[(2,4)] = match_sign(-2*e0[(2,4)]**3, s1, True)
    if gt1:
        sg[(1,3)] = match_sign((mu-1)*e0[(1,3)]**3, s2, False)
        sg[(1,4)] = match_sign(-(mu-1)*e0[(1,4)]**3, s2, True)
    else:
        sg[(1,3)] = match_sign((mu-1)*e0[(1,3)]**3, s2, True)
        sg[(1,4)] = match_sign(-(mu-1)*e0[(1,4)]**3, s2, False)
    sg[(1,5)] = match_sign((mu+1)*e0[(1,5)]**3, s3, False)
    sg[(1,6)] = match_sign(-(mu+1)*e0[(1,6)]**3, s3, True)
    for p in nedges: e0[p] *= sg[p]
    obs3 = (4*(e0[(3,5)]**3 - e0[(4,6)]**3) + 2*(e0[(2,3)]**3 - e0[(2,4)]**3)
            + (mu-1)*(e0[(1,3)]**3 - e0[(1,4)]**3) + (mu+1)*(e0[(1,5)]**3 - e0[(1,6)]**3))
    assert abs(obs3) < 1e-11, obs3

    # Build variable list:
    # z2 = s^2 a2, z5 = Z5, z6 = Z6, w1 = W1, w2 = W2, w4 = W4, u12, u36, u45, v34, v52, v62, d_edges, e_nedges
    var_names = ['a2','Z5','Z6','W1','W2','W4','u12','u36','u45','v34','v52','v62'] + [f'd{a}{b}' for a,b in edges] + [f'e{a}{b}' for a,b in nedges]
    nv = len(var_names)
    init = {'a2': 0j, 'Z5': -1+0j, 'Z6': 1+0j, 'W1': 1/mu+0j, 'W2': -1+0j, 'W4': 1+0j,
            'u12': u12_0, 'u36': u36_0, 'u45': u45_0, 'v34': v34_0, 'v52': v52_0, 'v62': v62_0}
    init.update({f'd{a}{b}': val for (a,b), val in zip(edges, [d12_0,d34_0,d36_0,d45_0,d25_0,d26_0,d56_0])})
    init.update({f'e{a}{b}': e0[(a,b)] for a,b in nedges})
    C = {nm: [init[nm]] + [0j]*K for nm in var_names}

    def add_ls(a, b, L):
        oa, ca = a; ob, cb = b; o = min(oa, ob)
        out = [0j]*(L+1)
        for i, v in enumerate(ca):
            idx = oa + i - o
            if 0 <= idx <= L: out[idx] += v
        for i, v in enumerate(cb):
            idx = ob + i - o
            if 0 <= idx <= L: out[idx] += v
        return (o, out)
    def sub_ls(a, b, L): return add_ls(a, (b[0], [-v for v in b[1]]), L)
    def mul_ls(a, b, L):
        oa, ca = a; ob, cb = b; out = [0j]*(L+1)
        for i, x in enumerate(ca):
            if i > L or x == 0: continue
            for j, y in enumerate(cb):
                if i+j > L: break
                out[i+j] += x*y
        return (oa+ob, out)

    def ev(Cc, Ke):
        L = Ke + 8
        def get(nm, o): return (o, Cc[nm][:Ke+1] + [0j]*(L-Ke))
        z = [None]*6; w = [None]*6
        z[1] = get('a2', 2); z[0] = add_ls(z[1], get('u12', 2), L)
        z[4] = get('Z5', 0); z[3] = add_ls(z[4], get('u45', 2), L)
        z[5] = get('Z6', 0); z[2] = add_ls(z[5], get('u36', 2), L)
        w[0] = get('W1', 0); w[1] = get('W2', 0)
        w[3] = get('W4', 0); w[2] = add_ls(w[3], get('v34', 2), L)
        w[4] = add_ls(w[1], get('v52', 2), L); w[5] = add_ls(w[1], get('v62', 2), L)
        def dp(arr, i, j):
            p = (i+1, j+1)
            if arr is z:
                if p == (1,2): return get('u12', 2)
                if p == (3,6): return get('u36', 2)
                if p == (4,5): return get('u45', 2)
            else:
                if p == (3,4): return get('v34', 2)
                if p == (2,5): return (2, [-v for v in get('v52', 2)[1]])
                if p == (2,6): return (2, [-v for v in get('v62', 2)[1]])
                if p == (5,6): return sub_ls(get('v52', 2), get('v62', 2), L)
            return sub_ls(arr[i], arr[j], L)
        res = []
        for a, b in edges:
            d = get(f'd{a}{b}', 0)
            o, cs = mul_ls(mul_ls(d, d, L), mul_ls(dp(z,a-1,b-1), dp(w,a-1,b-1), L), L)
            res.append((f'tie{a}{b}', [(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else 0j)-(1.0 if e==0 else 0.0) for e in range(Ke+1)]))
        for a, b in nedges:
            d = get(f'e{a}{b}', 1)
            o, cs = mul_ls(mul_ls(d, d, L), mul_ls(dp(z,a-1,b-1), dp(w,a-1,b-1), L), L)
            res.append((f'tie{a}{b}', [(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else 0j)-(1.0 if e==0 else 0.0) for e in range(Ke+1)]))
        for i in range(6):
            fz = z[i]; fw = w[i]
            for j in range(6):
                if j == i: continue
                a, b = (i, j) if i < j else (j, i)
                sgn = 1.0 if i < j else -1.0
                p = (a+1, b+1)
                d = get(f'd{a+1}{b+1}', 0) if p in edges else get(f'e{a+1}{b+1}', 1)
                d3 = mul_ls(mul_ls(d, d, L), d, L)
                tz = mul_ls(d3, dp(z, a, b), L); tw = mul_ls(d3, dp(w, a, b), L)
                fz = sub_ls(fz, (tz[0], [ms[j]*sgn*v for v in tz[1]]), L)
                fw = sub_ls(fw, (tw[0], [ms[j]*sgn*v for v in tw[1]]), L)
            oz, csz = fz; ow, csw = fw
            res.append((f'fz{i+1}', [csz[e-oz] if 0<=e-oz<len(csz) else 0j for e in range(Ke+1)]))
            res.append((f'fw{i+1}', [csw[e-ow] if 0<=e-ow<len(csw) else 0j for e in range(Ke+1)]))
        return res

    r0 = ev(C, 0)
    assert max(abs(v[1][0]) for v in r0) < 1e-11, [(v[0], v[1][0]) for v in r0 if abs(v[1][0]) > 1e-10]
    rb1 = ev(C, 1)
    J0 = [[0j]*nv for _ in range(27)]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}; Cp[nm][1] = 1.0
        rp = ev(Cp, 1)
        for i in range(27): J0[i][j] = rp[i][1][1] - rb1[i][1][1]
    _, _, rk, piv = solve_ls(J0, [0j]*27)
    ln = left_null(J0)
    # Solve k = 1..K (wait: at k=2, a2[0] IS determined by fz1/fz2 at k=2! Actually let's check!)
    # Notice: in J0, cols for a2 enters fz2 at s^2 (k=2), NOT k=0!
    # So J0 does NOT capture a2[0] in fz2! Let's shift a2 to ord 0? No, let's check rk first!
    print(f"  mu={mu:.7f} x={x_val}: rank(J0)={rk}/27, free={[var_names[c] for c in range(nv) if c not in piv]}, len(ln)={len(ln)}")
    for k in range(1, K+1):
        rb = ev(C, k); rhs = [-rb[i][1][k] for i in range(27)]
        x, resid, _, _ = solve_ls(J0, rhs)
        if resid > 1e-8:
            dots = [(fc, sum(v[i]*rhs[i] for i in range(27))) for fc, v in ln]
            print(f"    OBS at k={k}: resid={resid:.4e}, dots={[(fc, round(d.real,6), round(d.imag,6)) for fc,d in dots if abs(d)>1e-8]}")
            return k, resid
        for j, nm in enumerate(var_names): C[nm][k] = x[j]
        print(f"    k={k}: solved! max|rhs|={max(abs(v) for v in rhs):.3e}")
    print(f"    SURVIVED TO K={K}!!")
    return None, 0.0

print("\n=== FULL s-SERIES TEST ON ALL 5 STURM ROOTS OF NO. 101 CASE 1 (x=0.8 and x=4/3) ===")
for mu_ex, gt1, tsg in roots:
    for xv in (0.8, 4/3):
        test_101_root(mu_ex, xv, gt1, tsg, K=6)

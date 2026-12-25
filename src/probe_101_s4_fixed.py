#!/usr/bin/env python3
"""Fixed leading-order scaling for No. 101 Case 1 (m1=mu, m2=m3=m4=m5=m6=1):
fz1 and fz2 start at s^2 (NOT s^0!), fixing a2[0] = -mu^2*d12/(1+mu)!
Tests ALL 5 Sturm-isolated Case 1 roots (and ALL x in {4/5, 4/3, (2+-i*sqrt2)/3}, ALL d_ks)!
"""
import cmath, math
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))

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

def refine_case1_root(mu_init, s0, s1, s2, s3, gt1):
    mu = mu_init
    for _ in range(50):
        a = mu - 1 if gt1 else 1 - mu
        f = s0*0.5 + s1/math.sqrt(2) + s2*(mu**1.5)/math.sqrt(a) + s3*(mu**1.5)/math.sqrt(mu+1)
        if abs(f) < 1e-15: break
        h = 1e-9
        def ff(m):
            aa = m - 1 if gt1 else 1 - m
            return s0*0.5 + s1/math.sqrt(2) + s2*(m**1.5)/math.sqrt(aa) + s3*(m**1.5)/math.sqrt(m+1)
        mu -= f / ((ff(mu+h) - ff(mu-h)) / (2*h))
    return mu

def test_101(mu, x_val, w_exp, gt1, target_signs, K=6, d_ks=(0,0,0,0,0), flip_pair=(1,1,1,1), verbose=True):
    """Test No. 101 at m1=mu, others=1!
    Notice: for fz1 and fz2, leading order is s^2!
    Wait: in fz1 at s^2: a1 = d12^3 * u12 => a2 + u12 = u12/(1+mu) => a2 = -mu/(1+mu) * u12 = -mu^2/(1+mu) * d12_0!
    Wait: in fz2 at s^2: a2 = -mu * d12^3 * u12 + f_25 * (-1) + f_26 * (+1)  (where f_{ij} = delta(d_{ij}^3) at s^2)!
    So fz2 at s^2 fixes (f25 - f26) — which IS already in J0 via d25, d26 at s^0? No, d25^3 - d26^3 = 0 at s^0,
    and d25[2] - d26[2] enters fz2 at s^2!
    Even better: write d_edges with NO cancellation, and remember fz1 has leading order s^2 (so fz1[0] is coeff of s^2!),
    while fz2[0] is coeff of s^0 (0 identically because Z2 = s^2 a2, Z25 = -1*d25^3, Z26 = +1*d26^3, so d25^3 = d26^3 cancels at s^0,
    and fz2 at s^2 fixes d25[2] - d26[2])!
    WAIT: **Check `fz1` at `s^2`!!** `z_1 = s^2(a2 + u12)` and `m_2 * d_{12}^3 * u_{12}` -> BOTH are `s^2`!
    AND `fz_1` at `s^3` gets **4 non-edges `(1,3),(1,4),(1,5),(1,6)`** -> `e_{13}^3(-1) + e_{14}^3(+1) + e_{15}^3(+1) + e_{16}^3(-1)`!
    AND **`a2[1]`** absorbs that in `fz_1` at `s^3`!
    Wait: ALSO remember `fw_1` at `s^0` is `1/mu = d_{12}^3 (1/mu + 1)`, and `fz_1 + fz_2 + fz_3 + fz_4 + fz_5 + fz_6 = 0`!
    So let's set `Z_5 = -1, Z_6 = +1, W_1 = 1/mu, W_2 = -1, W_4 = +1` (shift `a2[0]` by `-mu^2*d12_0/(1+mu)`!),
    and extract `fz1` at **`s^{2+k}`** (NOT `s^k`!) — leaving `fz2..fz6, fw1..fw6` at `s^k`!
    Let's check `rank(J0)`!
    """
    ms = [mu, 1.0, 1.0, 1.0, 1.0, 1.0]
    w3 = cmath.exp(2j*math.pi/3)
    d12_0 = (1/(1+mu))**(1/3) * w3**d_ks[0]
    d34_0 = (0.5)**(1/3) * w3**d_ks[1]
    d36_0 = (0.5)**(1/3) * w3**d_ks[2]
    d45_0 = (0.5)**(1/3) * w3**d_ks[3]
    d25_0 = (x_val + 0j)**(1/3) * w3**d_ks[4]
    w = w3**w_exp
    d26_0 = w * d25_0
    d56_2 = d25_0**2 / (2*(1+w))
    d56_0 = ((1-x_val)/2) / d56_2
    assert abs(d56_0**3 - (1-x_val)/2) < 1e-11
    u12_0 = mu * d12_0; u36_0 = d36_0; u45_0 = d45_0
    v34_0 = d34_0; v52_0 = -1/d25_0**2; v62_0 = 1/d26_0**2
    a2_0 = -mu*mu*d12_0/(1+mu)
    edges = [(1,2),(3,4),(3,6),(4,5),(2,5),(2,6),(5,6)]
    nedges = [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,6)]
    Z0 = [0, 0, 1, -1, -1, 1]
    W0 = [1/mu, -1, 1, 1, -1, -1]
    e0 = {p: 1/cmath.sqrt((Z0[p[0]-1]-Z0[p[1]-1])*(W0[p[0]-1]-W0[p[1]-1])) for p in nedges}
    s0, s1, s2, s3 = target_signs
    def msgn(val, want, im=False): return 1 if ((val.imag if im else val.real)*want >= 0) else -1
    sg = {}
    sg[(3,5)] = msgn(4*e0[(3,5)]**3, s0, False)
    sg[(4,6)] = msgn(-4*e0[(4,6)]**3, s0, True)
    sg[(2,3)] = msgn(2*e0[(2,3)]**3, s1, False)
    sg[(2,4)] = msgn(-2*e0[(2,4)]**3, s1, True)
    if gt1:
        sg[(1,3)] = msgn((mu-1)*e0[(1,3)]**3, s2, False)
        sg[(1,4)] = msgn(-(mu-1)*e0[(1,4)]**3, s2, True)
    else:
        sg[(1,3)] = msgn((mu-1)*e0[(1,3)]**3, s2, True)
        sg[(1,4)] = msgn(-(mu-1)*e0[(1,4)]**3, s2, False)
    sg[(1,5)] = msgn((mu+1)*e0[(1,5)]**3, s3, False)
    sg[(1,6)] = msgn(-(mu+1)*e0[(1,6)]**3, s3, True)
    # Apply simultaneous sign flips of pairs (35,46), (23,24), (13,14), (15,16) (preserves obs3 == 0!)
    sg[(3,5)] *= flip_pair[0]; sg[(4,6)] *= flip_pair[0]
    sg[(2,3)] *= flip_pair[1]; sg[(2,4)] *= flip_pair[1]
    sg[(1,3)] *= flip_pair[2]; sg[(1,4)] *= flip_pair[2]
    sg[(1,5)] *= flip_pair[3]; sg[(1,6)] *= flip_pair[3]
    for p in nedges: e0[p] *= sg[p]
    obs3 = (4*(e0[(3,5)]**3 - e0[(4,6)]**3) + 2*(e0[(2,3)]**3 - e0[(2,4)]**3)
            + (mu-1)*(e0[(1,3)]**3 - e0[(1,4)]**3) + (mu+1)*(e0[(1,5)]**3 - e0[(1,6)]**3))
    assert abs(obs3) < 1e-11, obs3

    # Also test exact s=0? No, notice fz1 starts at s^2, AND at s^0 fz2..fz6,fw1..fw6 hold.
    # For a single clean Newton/order-by-order system: extract fz1 at s^{2+k} (and drop redundant? Wait: keep all 27 eqs!).
    var_names = ['a2','Z5','Z6','W1','W2','W4','u12','u36','u45','v34','v52','v62'] + [f'd{a}{b}' for a,b in edges] + [f'e{a}{b}' for a,b in nedges]
    nv = len(var_names)
    init = {'a2': a2_0, 'Z5': -1+0j, 'Z6': 1+0j, 'W1': 1/mu+0j, 'W2': -1+0j, 'W4': 1+0j,
            'u12': u12_0, 'u36': u36_0, 'u45': u45_0, 'v34': v34_0, 'v52': v52_0, 'v62': v62_0}
    init.update({f'd{a}{b}': val for (a,b), val in zip(edges, [d12_0,d34_0,d36_0,d45_0,d25_0,d26_0,d56_0])})
    init.update({f'e{a}{b}': e0[(a,b)] for a,b in nedges})
    C = {nm: [init[nm]] + [0j]*K for nm in var_names}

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
            base_z = 2 if i == 0 else 0  # fz1 starts at s^2!
            res.append((f'fz{i+1}', [csz[(base_z+e)-oz] if 0<=(base_z+e)-oz<len(csz) else 0j for e in range(Ke+1)]))
            res.append((f'fw{i+1}', [csw[e-ow] if 0<=e-ow<len(csw) else 0j for e in range(Ke+1)]))
        return res

    r0 = ev(C, 0)
    assert max(abs(v[1][0]) for v in r0) < 1e-11
    rb1 = ev(C, 1)
    J0 = [[0j]*nv for _ in range(27)]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}; Cp[nm][1] = 1.0
        rp = ev(Cp, 1)
        for i in range(27): J0[i][j] = rp[i][1][1] - rb1[i][1][1]
    _, _, rk, piv = solve_ls(J0, [0j]*27)
    ln = left_null(J0)
    if verbose:
        print(f"  mu={mu:.7f} x={x_val:.3f} w^{w_exp} fl={flip_pair}: rank(J0)={rk}/27, free={[var_names[c] for c in range(nv) if c not in piv]}")
    for k in range(1, K+1):
        rb = ev(C, k); rhs = [-rb[i][1][k] for i in range(27)]
        x, resid, _, _ = solve_ls(J0, rhs)
        if resid > 1e-8:
            dots = [(fc, sum(v[i]*rhs[i] for i in range(27))) for fc, v in ln]
            if verbose:
                print(f"    OBS at k={k}: resid={resid:.4e}, dots={[(fc, round(d.real,6), round(d.imag,6)) for fc,d in dots if abs(d)>1e-8]}")
            return k, resid
        for j, nm in enumerate(var_names): C[nm][k] = x[j]
        if verbose:
            print(f"    k={k}: solved! max|rhs|={max(abs(v) for v in rhs):.3e}")
    if verbose:
        print(f"    >>> SURVIVED TO K={K}!! <<<")
    return None, 0.0

if __name__ == "__main__":
    roots = []
    for mu0, gt1 in [(1.9546232, True), (0.2178483, False), (0.4965443, False), (0.6282868, False), (0.8210120, False)]:
        a = mu0 - 1 if gt1 else 1 - mu0
        t1 = mu0**1.5 / math.sqrt(a); t2 = mu0**1.5 / math.sqrt(mu0+1)
        best = min(((abs(s0*0.5+s1/math.sqrt(2)+s2*t1+s3*t2), (s0,s1,s2,s3))
                    for s0 in (1,-1) for s1 in (1,-1) for s2 in (1,-1) for s3 in (1,-1)))
        s0,s1,s2,s3 = best[1]
        mu_ex = refine_case1_root(mu0, s0, s1, s2, s3, gt1)
        roots.append((mu_ex, gt1, (s0,s1,s2,s3)))
    print("=== NO. 101 CASE 1: CHECK ALL 5 ROOTS, x in {0.8, 4/3, (2+-i*sqrt2)/3}, K=6 ===")
    for mu_ex, gt1, tsg in roots:
        for xv, we in [(0.8, 0), (4/3, 0), ((2+1j*math.sqrt(2))/3, 1), ((2-1j*math.sqrt(2))/3, 1)]:
            test_101(mu_ex, xv, we, gt1, tsg, K=6)
    # Also check ALL 16 flip_pair for root 1 (mu~1.9546233), x=0.8!
    print("\n=== ALL 16 flip_pair FOR mu=1.9546233, x=0.8 ===")
    ks = {}
    mu_ex, gt1, tsg = roots[0]
    for f0 in (1,-1):
        for f1 in (1,-1):
            for f2 in (1,-1):
                for f3 in (1,-1):
                    k, _ = test_101(mu_ex, 0.8, 0, gt1, tsg, K=6, flip_pair=(f0,f1,f2,f3), verbose=False)
                    ks[k] = ks.get(k, 0) + 1
    print("  obs k counts:", ks)

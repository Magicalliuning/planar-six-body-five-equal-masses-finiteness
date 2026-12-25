#!/usr/bin/env python3
"""Exact s = eps^{1/2} Puiseux/series probe for No. 110 (m1=4, others=1)."""
import cmath, math
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from probe_103_all_phases import solve_linear_ls, left_null, add_ls, sub_ls, mul_ls

def test_110(r25_k=0, r46_k=0, d_ks=(0,0,0,0), s_signs=(1,1,1,1), w_flip=1, K=12, verbose=True):
    ms = [4.0, 1.0, 1.0, 1.0, 1.0, 1.0]
    w3 = cmath.exp(2j * math.pi / 3)
    d15_0 = (1/3)**(1/3) * (w3**d_ks[0])
    d36_0 = (2/3)**(1/3) * (w3**d_ks[1])
    d14_0 = (1/3)**(1/3) * (w3**d_ks[2])
    d23_0 = (2/3)**(1/3) * (w3**d_ks[3])
    # Z25=-2, W25=-1*w_flip => r25^4 = 1/(2*w_flip); Z46=1, W46=2*w_flip => r46^4 = 1/(2*w_flip)
    r_base = (0.5 * w_flip + 0j)**0.25
    r25_0 = r_base * (1j**r25_k)
    r46_0 = r_base * (1j**r46_k)
    u25_0 = -2 * r25_0**3; v25_0 = -w_flip * r25_0**3
    u46_0 = 1 * r46_0**3;  v46_0 = 2 * w_flip * r46_0**3
    # w15_0: d15^2 * (z1-z5) * v15 = 1, z1-z5 = 3 => v15 = 1/(3 d15^2)
    # w36_0: z3-z6 = -3 => v36 = -1/(3 d36^2)
    # z14_0: w1-w4 = 3*w_flip => u14 = 1/(3*w_flip*d14^2)
    # z23_0: w2-w3 = 3*w_flip => u23 = 1/(3*w_flip*d23^2)
    v15_0 = 1 / (3 * d15_0**2)
    v36_0 = -1 / (3 * d36_0**2)
    u14_0 = 1 / (3 * w_flip * d14_0**2)
    u23_0 = 1 / (3 * w_flip * d23_0**2)

    pair_list = [(i+1, j+1) for i in range(6) for j in range(i+1, 6)]
    d_ord = {}
    for p in pair_list:
        if p in [(1,5),(3,6),(1,4),(2,3)]: d_ord[p] = 0
        elif p in [(2,5),(4,6)]: d_ord[p] = -2
        elif p in [(1,2),(3,4),(1,6),(3,5)]: d_ord[p] = 1
        else: d_ord[p] = 4

    d0 = {(1,5): d15_0, (3,6): d36_0, (1,4): d14_0, (2,3): d23_0, (2,5): 1/r25_0, (4,6): 1/r46_0}
    # (1,2): z12=3, w12=-v25; (3,4): z34=-3, w34=-v46; (1,6): z16=u46, w16=3*w_flip; (3,5): z35=u25, w35=-3*w_flip
    d0[(1,2)] = s_signs[0] / cmath.sqrt(3 * (-v25_0))
    d0[(3,4)] = s_signs[1] / cmath.sqrt((-3) * (-v46_0))
    d0[(1,6)] = s_signs[2] / cmath.sqrt(u46_0 * 3 * w_flip)
    d0[(3,5)] = s_signs[3] / cmath.sqrt(u25_0 * (-3 * w_flip))
    Zs0 = [1, -2, -2, 1, -2, 1]
    Ws0 = [w_flip*x for x in [1, 1, -2, -2, 1, -2]]
    for p in pair_list:
        if p not in d0:
            d0[p] = 1 / cmath.sqrt((Zs0[p[0]-1]-Zs0[p[1]-1])*(Ws0[p[0]-1]-Ws0[p[1]-1]))

    var_names = ['Z5','Z6','W5','W6','u25','v25','u46','v46','u14','u23','v15','v36'] + [f'd{i}{j}' for i,j in pair_list]
    nv = len(var_names)
    init = {'Z5': -2+0j, 'Z6': 1+0j, 'W5': w_flip+0j, 'W6': -2*w_flip+0j,
            'u25': u25_0, 'v25': v25_0, 'u46': u46_0, 'v46': v46_0,
            'u14': u14_0, 'u23': u23_0, 'v15': v15_0, 'v36': v36_0}
    for i,j in pair_list: init[f'd{i}{j}'] = d0[(i,j)]
    C = {nm: [init[nm]] + [0j]*K for nm in var_names}

    def eval_eqs(C_cur, K_eval):
        L = K_eval + 16
        def get(nm, o): return (o, C_cur[nm][:K_eval+1] + [0j]*(L - K_eval))
        z = [None]*6; w = [None]*6
        z[4] = get('Z5', -4); z[5] = get('Z6', -4)
        w[4] = get('W5', -4); w[5] = get('W6', -4)
        z[3] = add_ls(z[5], get('u46', 2), L)
        z[0] = add_ls(z[3], get('u14', 4), L)
        z[1] = add_ls(z[4], get('u25', 2), L)
        z[2] = add_ls(z[1], get('u23', 4), L)
        w[0] = add_ls(w[4], get('v15', 4), L)
        w[1] = add_ls(w[4], get('v25', 2), L)
        w[2] = add_ls(w[5], get('v36', 4), L)
        w[3] = add_ls(w[5], get('v46', 2), L)
        def dp(arr, i, j):
            p = (i+1, j+1)
            if arr is z:
                if p == (2,5): return get('u25', 2)
                if p == (4,6): return get('u46', 2)
                if p == (1,4): return get('u14', 4)
                if p == (2,3): return get('u23', 4)
                if p == (1,6): return add_ls(get('u46', 2), get('u14', 4), L)
                if p == (3,5): return add_ls(get('u25', 2), get('u23', 4), L)
            else:
                if p == (2,5): return get('v25', 2)
                if p == (4,6): return get('v46', 2)
                if p == (1,5): return get('v15', 4)
                if p == (3,6): return get('v36', 4)
                if p == (1,2): return sub_ls(get('v15', 4), get('v25', 2), L)
                if p == (3,4): return sub_ls(get('v36', 4), get('v46', 2), L)
            return sub_ls(arr[i], arr[j], L)
        res = []
        for i,j in pair_list:
            p = (i, j)
            d = get(f'd{i}{j}', d_ord[p])
            prod = mul_ls(mul_ls(d, d, L), mul_ls(dp(z, i-1, j-1), dp(w, i-1, j-1), L), L)
            o, cs = prod
            res.append((f'tie{i}{j}', [(cs[e-o] if 0<=e-o<len(cs) else 0j)-(1.0 if e==0 else 0.0) for e in range(K_eval+1)]))
        for i in range(6):
            fz = z[i]; fw = w[i]
            for j in range(6):
                if j == i: continue
                a, b = (i, j) if i < j else (j, i)
                sgn = 1.0 if i < j else -1.0
                d = get(f'd{a+1}{b+1}', d_ord[(a+1,b+1)])
                d3 = mul_ls(mul_ls(d, d, L), d, L)
                tz = mul_ls(d3, dp(z, a, b), L); tw = mul_ls(d3, dp(w, a, b), L)
                fz = sub_ls(fz, (tz[0], [ms[j]*sgn*x for x in tz[1]]), L)
                fw = sub_ls(fw, (tw[0], [ms[j]*sgn*x for x in tw[1]]), L)
            oz, csz = fz; ow, csw = fw
            res.append((f'fz{i+1}', [csz[(-4+e)-oz] if 0<=(-4+e)-oz<len(csz) else 0j for e in range(K_eval+1)]))
            res.append((f'fw{i+1}', [csw[(-4+e)-ow] if 0<=(-4+e)-ow<len(csw) else 0j for e in range(K_eval+1)]))
        return res

    r0 = eval_eqs(C, 0)
    assert max(abs(x[1][0]) for x in r0) < 1e-12, max(abs(x[1][0]) for x in r0)
    rb1 = eval_eqs(C, 1)
    J0 = [[0j]*nv for _ in range(len(r0))]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}
        Cp[nm][1] = 1.0
        rp = eval_eqs(Cp, 1)
        for i in range(len(r0)): J0[i][j] = rp[i][1][1] - rb1[i][1][1]
    ln = left_null(J0)
    for k in range(1, K + 1):
        rb = eval_eqs(C, k)
        rhs = [-rb[i][1][k] for i in range(len(rb))]
        x, resid, r, piv = solve_linear_ls(J0, rhs)
        if resid > 1e-9:
            dots = [(fc, sum(v[i]*rhs[i] for i in range(len(rhs)))) for fc, v in ln]
            if verbose:
                print(f"  w={w_flip} r46_k={r46_k} s={s_signs}: OBS at k={k}, resid={resid:.4e}, dots={[(fc, round(d.real,4), round(d.imag,4)) for fc,d in dots if abs(d)>1e-9]}")
            return (k, resid)
        for j, nm in enumerate(var_names): C[nm][k] = x[j]
    if verbose:
        print(f"  w={w_flip} r46_k={r46_k} s={s_signs}: SURVIVED TO K={K}!!")
    return (None, 0.0)

if __name__ == "__main__":
    print("=== No. 110 (m1=4): w_flip=+1 and -1, all r46_k ===")
    for wf in (1, -1):
        for r46k in (0, 1, 2, 3):
            test_110(r25_k=0, r46_k=r46k, w_flip=wf, K=12)
    print("=== No. 110 (m1=4): r46_k=2, w=+1 and -1, all 16 s_signs ===")
    for wf in (1, -1):
        ks = {}
        for s0 in (1,-1):
            for s1 in (1,-1):
                for s2 in (1,-1):
                    for s3 in (1,-1):
                        k, _ = test_110(r25_k=0, r46_k=2, s_signs=(s0,s1,s2,s3), w_flip=wf, K=12, verbose=False)
                        ks[k] = ks.get(k, 0) + 1
        print(f"  w={wf} r46_k=2 s_signs obs k counts:", ks)
    print("=== No. 110 (m1=4): r46_k=2, w=+1, d_ks=all 81 ===")
    ks81 = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    k, _ = test_110(r25_k=0, r46_k=2, d_ks=(a,b,c,d), w_flip=1, K=12, verbose=False)
                    ks81[k] = ks81.get(k, 0) + 1
    print("  w=1 d_ks=81 obs k counts:", ks81)

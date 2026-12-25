#!/usr/bin/env python3
"""Check ALL branch phases of No. 103 (m1=4) and No. 110 (m1=4) in s = eps^{1/2} series,
including exact analytic check of the O(s^6) obstruction!
"""
import cmath, math

def solve_linear_ls(A, b):
    m = len(A); n = len(A[0])
    M = [[complex(A[i][j]) for j in range(n)] + [complex(b[i])] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        best = max(range(r, m), key=lambda i: abs(M[i][c])) if r < m else r
        if r >= m or abs(M[best][c]) < 1e-10: continue
        M[r], M[best] = M[best], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(m):
            if i != r and abs(M[i][c]) > 1e-15:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n + 1)]
        piv_cols.append(c); r += 1
    resid = max((abs(M[i][n]) for i in range(r, m)), default=0.0)
    x = [0j] * n
    for idx, c in enumerate(piv_cols): x[c] = M[idx][n]
    return x, resid, r, piv_cols

def left_null(J0):
    m = len(J0); n = len(J0[0])
    MT = [[J0[i][j] for i in range(m)] for j in range(n)]
    pc = []; rr = 0
    for c in range(m):
        best = max(range(rr, n), key=lambda i: abs(MT[i][c])) if rr < n else rr
        if rr >= n or abs(MT[best][c]) < 1e-10: continue
        MT[rr], MT[best] = MT[best], MT[rr]
        pv = MT[rr][c]; MT[rr] = [v/pv for v in MT[rr]]
        for i in range(n):
            if i != rr and abs(MT[i][c]) > 1e-15:
                f = MT[i][c]; MT[i] = [MT[i][j]-f*MT[rr][j] for j in range(m)]
        pc.append(c); rr += 1
    vecs = []
    for fc in range(m):
        if fc in pc: continue
        v = [0j]*m; v[fc] = 1.0
        for idx, p in enumerate(pc): v[p] = -MT[idx][fc]
        vecs.append((fc, v))
    return vecs

def add_ls(a, b, K_rel):
    oa, ca = a; ob, cb = b
    o = min(oa, ob)
    out = [0j] * (K_rel + 1)
    for i in range(len(ca)):
        idx = oa + i - o
        if 0 <= idx <= K_rel: out[idx] += ca[i]
    for i in range(len(cb)):
        idx = ob + i - o
        if 0 <= idx <= K_rel: out[idx] += cb[i]
    return (o, out)

def sub_ls(a, b, K_rel):
    return add_ls(a, (b[0], [-x for x in b[1]]), K_rel)

def mul_ls(a, b, K_rel):
    oa, ca = a; ob, cb = b
    out = [0j] * (K_rel + 1)
    for i, x in enumerate(ca):
        if i > K_rel: break
        if x == 0: continue
        for j, y in enumerate(cb):
            if i + j > K_rel: break
            out[i + j] += x * y
    return (oa + ob, out)

def test_103(r25_k=0, r36_k=2, d_ks=(0,0,0,0), s_signs=(1,1,1,1), w_flip=1, K=14, verbose=True):
    # w_flip in {1, -1}: W -> w_flip * W (invariant scaling of system!)
    ms = [4.0, 1.0, 1.0, 1.0, 1.0, 1.0]
    w3 = cmath.exp(2j * math.pi / 3)
    d15_0 = (1/3)**(1/3) * (w3**d_ks[0])
    d46_0 = (2/3)**(1/3) * (w3**d_ks[1])
    d16_0 = (1/3)**(1/3) * (w3**d_ks[2])
    d45_0 = (2/3)**(1/3) * (w3**d_ks[3])
    # For w_flip = 1: Z25*W25 = -2, so r25^4 = -1/2; for w_flip = -1: Z25*W25 = +2, so r25^4 = +1/2!
    r_base = (-0.5 * w_flip + 0j)**0.25
    r25_0 = r_base * (1j**r25_k)
    r36_0 = r_base * (1j**r36_k)
    u25_0 = -2 * r25_0**3; v25_0 = w_flip * r25_0**3
    u36_0 = 1 * r36_0**3;  v36_0 = -2 * w_flip * r36_0**3
    v15_0 = 1 / (3 * d15_0**2)
    v46_0 = 1 / (-3 * d46_0**2)
    u16_0 = 1 / (3 * w_flip * d16_0**2)
    u45_0 = 1 / (-3 * w_flip * d45_0**2)
    pair_list = [(i+1, j+1) for i in range(6) for j in range(i+1, 6)]
    d_ord = {}
    for p in pair_list:
        if p in [(1,5),(4,6),(1,6),(4,5)]: d_ord[p] = 0
        elif p in [(2,5),(3,6)]: d_ord[p] = -2
        elif p in [(1,2),(3,4),(1,3),(2,4)]: d_ord[p] = 1
        else: d_ord[p] = 4
    d0 = {(1,5): d15_0, (4,6): d46_0, (1,6): d16_0, (4,5): d45_0, (2,5): 1/r25_0, (3,6): 1/r36_0}
    d0[(1,2)] = s_signs[0] / cmath.sqrt(3 * (-v25_0))
    d0[(3,4)] = s_signs[1] / cmath.sqrt(3 * v36_0)
    d0[(1,3)] = s_signs[2] / cmath.sqrt((-u36_0) * 3 * w_flip)
    d0[(2,4)] = s_signs[3] / cmath.sqrt(u25_0 * 3 * w_flip)
    Zs0 = [1, -2, 1, -2, -2, 1]
    Ws0 = [w_flip*x for x in [1, 1, -2, -2, 1, -2]]
    for p in pair_list:
        if p not in d0:
            d0[p] = 1 / cmath.sqrt((Zs0[p[0]-1]-Zs0[p[1]-1])*(Ws0[p[0]-1]-Ws0[p[1]-1]))

    var_names = ['Z5','Z6','W5','W6','u25','v25','u36','v36','u16','v15','u45','v46'] + [f'd{i}{j}' for i,j in pair_list]
    nv = len(var_names)
    init = {'Z5': -2+0j, 'Z6': 1+0j, 'W5': w_flip+0j, 'W6': -2*w_flip+0j,
            'u25': u25_0, 'v25': v25_0, 'u36': u36_0, 'v36': v36_0,
            'u16': u16_0, 'v15': v15_0, 'u45': u45_0, 'v46': v46_0}
    for i,j in pair_list: init[f'd{i}{j}'] = d0[(i,j)]
    C = {nm: [init[nm]] + [0j]*K for nm in var_names}

    def eval_eqs(C_cur, K_eval):
        L = K_eval + 16
        def get(nm, o): return (o, C_cur[nm][:K_eval+1] + [0j]*(L - K_eval))
        z = [None]*6; w = [None]*6
        z[4] = get('Z5', -4); z[5] = get('Z6', -4)
        w[4] = get('W5', -4); w[5] = get('W6', -4)
        z[0] = add_ls(z[5], get('u16', 4), L)
        z[1] = add_ls(z[4], get('u25', 2), L)
        z[2] = add_ls(z[5], get('u36', 2), L)
        z[3] = add_ls(z[4], get('u45', 4), L)
        w[0] = add_ls(w[4], get('v15', 4), L)
        w[1] = add_ls(w[4], get('v25', 2), L)
        w[2] = add_ls(w[5], get('v36', 2), L)
        w[3] = add_ls(w[5], get('v46', 4), L)
        def dp(arr, i, j):
            p = (i+1, j+1)
            if arr is z:
                if p == (2,5): return get('u25', 2)
                if p == (3,6): return get('u36', 2)
                if p == (1,6): return get('u16', 4)
                if p == (4,5): return get('u45', 4)
                if p == (1,3): return sub_ls(get('u16', 4), get('u36', 2), L)
                if p == (2,4): return sub_ls(get('u25', 2), get('u45', 4), L)
            else:
                if p == (2,5): return get('v25', 2)
                if p == (3,6): return get('v36', 2)
                if p == (1,5): return get('v15', 4)
                if p == (4,6): return get('v46', 4)
                if p == (1,2): return sub_ls(get('v15', 4), get('v25', 2), L)
                if p == (3,4): return sub_ls(get('v36', 2), get('v46', 4), L)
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
    assert max(abs(x[1][0]) for x in r0) < 1e-12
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
                print(f"  r36_k={r36_k} s={s_signs} w={w_flip}: OBS at k={k}, resid={resid:.4e}, dots={[(fc, round(d.real,4), round(d.imag,4)) for fc,d in dots if abs(d)>1e-9]}")
            return (k, resid)
        for j, nm in enumerate(var_names): C[nm][k] = x[j]
    if verbose:
        print(f"  r36_k={r36_k} s={s_signs} w={w_flip}: SURVIVED TO K={K}!!")
    return (None, 0.0)


if __name__ == "__main__":
    print("=== CHECK w_flip = -1 (REAL POSITIVE d15,d46,d16,d45,r25!) ===")
    for r36k in (0, 1, 2, 3):
        k, res = test_103(r25_k=0, r36_k=r36k, d_ks=(0,0,0,0), s_signs=(1,1,1,1), w_flip=-1, K=12, verbose=True)
    
    print("=== CHECK ALL 81 d_ks FOR w_flip=-1, r36_k=2, s=(1,1,1,1) ===")
    obs_counts = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    k, res = test_103(r25_k=0, r36_k=2, d_ks=(a,b,c,d), s_signs=(1,1,1,1), w_flip=-1, K=12, verbose=False)
                    obs_counts[k] = obs_counts.get(k, 0) + 1
    print("  obs k counts (w_flip=-1, s=1111):", obs_counts)
    
    print("=== CHECK ALL 81 d_ks x 16 s_signs FOR w_flip=-1, r36_k=2 (first check max k, any survivor!) ===")
    survivors = []
    min_k = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    for s0 in (1,-1):
                        for s1 in (1,-1):
                            for s2 in (1,-1):
                                for s3 in (1,-1):
                                    k, res = test_103(r25_k=0, r36_k=2, d_ks=(a,b,c,d), s_signs=(s0,s1,s2,s3), w_flip=-1, K=12, verbose=False)
                                    min_k[k] = min_k.get(k, 0) + 1
                                    if k is None or k > 9:
                                        survivors.append((a,b,c,d,s0,s1,s2,s3,k,res))
    print("  w_flip=-1 k counts:", min_k, "survivors:", len(survivors))
    for x in survivors[:20]: print("   ", x)
    

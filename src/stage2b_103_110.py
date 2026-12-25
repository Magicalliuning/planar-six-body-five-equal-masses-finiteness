#!/usr/bin/env python3
"""Exact s = eps^{1/2} Puiseux/series probe for No. 103 (m1=4) and No. 110 (m1=4).
Remember: Albouy-Kaloshin system (12 force + 15 tie equations, omega=1):
  z_i = sum_{j!=i} m_j d_{ij}^3 (z_i - z_j)
  w_i = sum_{j!=i} m_j d_{ij}^3 (w_i - w_j)
  d_{ij}^2 (z_i - z_j)(w_i - w_j) = 1
Symmetry/gauge:
  - sum m_i z_i = 0, sum m_i w_i = 0 (automatic from force eqs)
  - SO(2,C): z -> lambda z, w -> lambda^{-1} w, d -> d
We test exact order-by-order solvability in s = eps^{1/2} (up to s^{16})!
"""
import cmath, math

def solve_linear_ls(A, b):
    # Complex Gaussian elimination with partial pivoting for m x n system; returns (x, resid, rank, null_vecs)
    m = len(A); n = len(A[0])
    M = [[complex(A[i][j]) for j in range(n)] + [complex(b[i])] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        best = max(range(r, m), key=lambda i: abs(M[i][c])) if r < m else r
        if r >= m or abs(M[best][c]) < 1e-10:
            continue
        M[r], M[best] = M[best], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(m):
            if i != r and abs(M[i][c]) > 1e-15:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n + 1)]
        piv_cols.append(c)
        r += 1
    resid = max((abs(M[i][n]) for i in range(r, m)), default=0.0)
    x = [0j] * n
    for idx, c in enumerate(piv_cols):
        x[c] = M[idx][n]
    return x, resid, r, piv_cols, M

def pmul_trunc(a, b, K):
    out = [0j] * (K + 1)
    for i in range(K + 1):
        if a[i] == 0: continue
        for j in range(K + 1 - i):
            out[i + j] += a[i] * b[j]
    return out

def probe_diagram(name, ms, Z0, W0, ord_z, ord_w, pairs_info, K=12, gauge_fn=None):
    """
    Each variable is a Laurent series in s starting at its leading exponent:
      z_i(s) = sum_{k=0}^K z[i][k] * s^{ord_z[i] + k}  (wait: here ALL ord_z[i] = -4, ord_w[i] = -4)
      d_{ij}(s) = sum_{k=0}^K d[e][k] * s^{ord_d[e] + k}
    Actually easier: store z_i(s) = s^{-4} * sum_{k=0}^K Z[i][k] * s^k,
    w_i(s) = s^{-4} * sum_{k=0}^K W[i][k] * s^k,
    d_e(s) = s^{ord_d[e]} * sum_{k=0}^K D[e][k] * s^k.
    Wait: for exact residuals at high orders when cancellation occurs (z_{25} starts at s^2 = s^{-4+6}!),
    we should NOT shift blindly without checking precision! So use separate shifted arrays for the
    SMALL differences (z_{25}, w_{25}, z_{16}, w_{15}, ...) or just use k up to K with exact check.
    Even better: parametrize coordinates using a TREE of differences at their true orders!
    """
    pass

# Let's build the exact difference-coordinate parameterization for No. 103 (m1=4):
# Leading Z: Z1=Z3=Z6=1, Z2=Z4=Z5=-2.  Leading W: W1=W2=W5=1, W3=W4=W6=-2.
# True difference orders (s = eps^{1/2}, so eps^{-2}=s^{-4}, eps=s^2, eps^2=s^4):
#   z25 = s^2 * u25   (order 6 above s^{-4})
#   w25 = s^2 * v25
#   z36 = s^2 * u36
#   w36 = s^2 * v36
#   z16 = s^4 * u16   (order 8 above s^{-4})
#   w15 = s^4 * v15
#   z45 = s^4 * u45
#   w46 = s^4 * v46
#   Base coords: z5 = s^{-4} * Z5, z6 = s^{-4} * Z6, w5 = s^{-4} * W5, w6 = s^{-4} * W6!
#   Wait: from those 4 base coords + 8 diff coords, ALL 12 (z_i, w_i) are exact!
#     z1 = z6 + z16,  z2 = z5 + z25,  z3 = z6 + z36,  z4 = z5 + z45
#     w1 = w5 + w15,  w2 = w5 + w25,  w3 = w6 + w36,  w4 = w6 + w46
#   Zero cancellation loss!!
#   And we can eliminate z6, w6 using COM = 0? No, keep z5, z6, w5, w6 and impose ALL 12 force eqs!
#   Gauge fix: fix Z5[k] = 0 for k >= 1 (rotations/scale? Wait: rotation z->a*z, w->a^{-1}*w fixes Z5[k]=0;
#   what about curve param s? We have eps = s^2 as the curve param, so fix u25[k]=0 or |w15|=const?
#   Specifically fix w15[k] = 0? Wait: check Z5[0]=-2, Z6[0]=1, W5[0]=1, W6[0]=-2, u25[0]=-2*r25^3, v25[0]=r25^3.
#   Homothety is NOT a symmetry (omega=1 fixed), ONLY SO(2,C) is a symmetry, which fixes Z5[k]=0 (for k>=1)!
#   Wait: the curve parameter s can be reparametrized s -> s + c s^2, fixing ONE more coeff, e.g. u25[k]=0 for k>=1!

def run_103(K=10, branches=0):
    print("=== EXACT s-SERIES TEST: No. 103 (m1=4, others=1) ===")
    ms = [4.0, 1.0, 1.0, 1.0, 1.0, 1.0]
    # Exact leading d and r values:
    # d15^3 = 1/3, d46^3 = 2/3, d16^3 = 1/3, d45^3 = 2/3
    # r25^4 = -1/2, r36^4 = -1/2
    # Try branch indices: (b15, b46, b16, b45, b25, b36, b12, b34, b13, b24)
    w3 = cmath.exp(2j * math.pi / 3)
    d15_0 = (1/3)**(1/3) * (w3**0)
    d46_0 = (2/3)**(1/3) * (w3**0)
    d16_0 = (1/3)**(1/3) * (w3**0)
    d45_0 = (2/3)**(1/3) * (w3**0)
    r25_0 = (-0.5)**0.25
    r36_0 = (-0.5)**0.25
    # Verify leading values
    u25_0 = -2 * r25_0**3; v25_0 = 1 * r25_0**3
    u36_0 = 1 * r36_0**3;  v36_0 = -2 * r36_0**3
    # w15_0: d15_0^2 * (z1-z5) * w15_0 = 1, z1-z5 = 3 => w15_0 = 1/(3 d15_0^2)
    v15_0 = 1 / (3 * d15_0**2)
    v46_0 = 1 / (-3 * d46_0**2)
    u16_0 = 1 / (3 * d16_0**2)
    u45_0 = 1 / (-3 * d45_0**2)
    # Wait: check 15 pairs exact!
    # Every variable is a tuple (order_in_s, coeffs[0..K]) representing s^ord * sum coeffs[k]*s^k.
    def add_ls(a, b, K_rel):
        # Returns (min_ord, coeffs) up to min_ord + K_rel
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

    # Test ALL 16 sign combos of (r12, r34, r13, r24) — wait, check if even r25, r36 phases matter!
    # Variables (for each k >= 0):
    #   Z5(-4), Z6(-4), W5(-4), W6(-4),
    #   u25(2), v25(2), u36(2), v36(2),
    #   u16(4), v15(4), u45(4), v46(4),
    #   and d_{ij} for all 15 pairs!
    #   Orders of d_{ij}:
    #     z-edges (1,5),(4,6): 0
    #     w-edges (1,6),(4,5): 0
    #     zw-edges (2,5),(3,6): -2  (since r ~ eps = s^2, d ~ s^{-2}!)
    #     half-edges (1,2),(3,4),(1,3),(2,4): +1 (since r^2 ~ s^{-4}*s^2 = s^{-2} => r ~ s^{-1}, d ~ s^1!)
    #     far non-edges (1,4),(2,3),(2,6),(3,5),(5,6): +4 (since r^2 ~ s^{-8} => r ~ s^{-4}, d ~ s^4!)
    pair_list = [(i+1, j+1) for i in range(6) for j in range(i+1, 6)]
    d_ord = {}
    for p in pair_list:
        if p in [(1,5),(4,6),(1,6),(4,5)]: d_ord[p] = 0
        elif p in [(2,5),(3,6)]: d_ord[p] = -2
        elif p in [(1,2),(3,4),(1,3),(2,4)]: d_ord[p] = 1
        else: d_ord[p] = 4

    # Compute exact leading d[p][0]
    d0 = {}
    d0[(1,5)] = d15_0; d0[(4,6)] = d46_0; d0[(1,6)] = d16_0; d0[(4,5)] = d45_0
    d0[(2,5)] = 1/r25_0; d0[(3,6)] = 1/r36_0
    # Half-edges: z12 = Z1-Z2 = 3, w12 = w15 - w25 = -v25_0 => r12^2 = -3*v25_0
    d0[(1,2)] = 1/cmath.sqrt(3 * (-v25_0))
    d0[(3,4)] = 1/cmath.sqrt(3 * v36_0)
    d0[(1,3)] = 1/cmath.sqrt((-u36_0) * 3)
    d0[(2,4)] = 1/cmath.sqrt(u25_0 * 3)
    # Far non-edges:
    Zs0 = [1, -2, 1, -2, -2, 1]
    Ws0 = [1, 1, -2, -2, 1, -2]
    for p in pair_list:
        if p not in d0:
            i, j = p[0]-1, p[1]-1
            d0[p] = 1/cmath.sqrt((Zs0[i]-Zs0[j])*(Ws0[i]-Ws0[j]))

    var_names = ['Z5','Z6','W5','W6','u25','v25','u36','v36','u16','v15','u45','v46'] + [f'd{i}{j}' for i,j in pair_list]
    vidx = {name: k for k, name in enumerate(var_names)}
    nv = len(var_names)  # 12 + 15 = 27

    # Initialize series coefficients (dict of lists of len K+1)
    init = {
        'Z5': -2+0j, 'Z6': 1+0j, 'W5': 1+0j, 'W6': -2+0j,
        'u25': u25_0, 'v25': v25_0, 'u36': u36_0, 'v36': v36_0,
        'u16': u16_0, 'v15': v15_0, 'u45': u45_0, 'v46': v46_0,
    }
    for i,j in pair_list:
        init[f'd{i}{j}'] = d0[(i,j)]
    C = {name: [init[name]] + [0j]*K for name in var_names}

    def eval_eqs(C_cur, K_eval):
        # Compute z_i, w_i as (ord, coeffs) with enough length! Use max_len = K_eval + 16
        L = K_eval + 16
        def get(name, o):
            return (o, C_cur[name][:K_eval+1] + [0j]*(L - K_eval))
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
        def diff_pair(arr, i, j):
            # Exact cancellation-free difference!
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
        # 15 tie equations: d^2 * dz * dw - 1 = 0 (at order 0 + k)
        for i,j in pair_list:
            p = (i, j)
            d = get(f'd{i}{j}', d_ord[p])
            d2 = mul_ls(d, d, L)
            dz = diff_pair(z, i-1, j-1)
            dw = diff_pair(w, i-1, j-1)
            prod = mul_ls(d2, mul_ls(dz, dw, L), L)
            # extract coeff at exponent 0..K_eval
            o, cs = prod
            vals = [(cs[e - o] if 0 <= e - o < len(cs) else 0j) - (1.0 if e == 0 else 0.0) for e in range(K_eval + 1)]
            res.append(('tie' + f'{i}{j}', 0, vals))
        # 12 force equations: z_i - sum m_j d_{ij}^3 (z_i - z_j) = 0
        for i in range(6):
            fz = z[i]
            fw = w[i]
            for j in range(6):
                if j == i: continue
                a, b = (i, j) if i < j else (j, i)
                sgn = 1.0 if i < j else -1.0
                d = get(f'd{a+1}{b+1}', d_ord[(a+1,b+1)])
                d3 = mul_ls(mul_ls(d, d, L), d, L)
                dz = diff_pair(z, a, b)
                dw = diff_pair(w, a, b)
                tz = mul_ls(d3, dz, L)
                tw = mul_ls(d3, dw, L)
                fz = sub_ls(fz, (tz[0], [ms[j]*sgn*x for x in tz[1]]), L)
                fw = sub_ls(fw, (tw[0], [ms[j]*sgn*x for x in tw[1]]), L)
            # Leading exponent of force eq is -4!
            oz, csz = fz
            ow, csw = fw
            res.append((f'fz{i+1}', -4, [csz[(-4+e) - oz] if 0 <= (-4+e)-oz < len(csz) else 0j for e in range(K_eval + 1)]))
            res.append((f'fw{i+1}', -4, [csw[(-4+e) - ow] if 0 <= (-4+e)-ow < len(csw) else 0j for e in range(K_eval + 1)]))
        return res

    # Verify k=0 exact!
    r0 = eval_eqs(C, 0)
    print(f"  k=0 max|res| = {max(abs(x[2][0]) for x in r0):.3e}")
    # Order-by-order linear solve! Wait: at order k, notice SOME variables enter at higher order than k!
    # E.g., d12 enters fz1 at order -1 (= -4 + 3)! So for k=3, d12[0] enters as a CONSTANT (already known!),
    # while u16[k] enters tie16 at order 0 + k (via leading d16_0^2 * w16_0 = 1/u16_0).
    # Build exact Jacobian J_k by perturbing var_j[k] by 1 (actually exact linear coeff!)
    # Notice: for ANY fixed k, the system is LINEAR in {var_j[k]}! Wait: is the Jacobian ALWAYS the SAME matrix J_0?!
    # YES! Because by Taylor theorem, coeff of s^k in F(x(s)) = J_0 * x[k] + G_k(x[0],...,x[k-1])!
    # Wait: check whether k=0 is already linear in ALL var[k]!
    # Compute J_0 once!
    J0 = [[0j]*nv for _ in range(len(r0))]
    for j, name in enumerate(var_names):
        Cp = {nm: list(v) for nm, v in C.items()}
        Cp[name][1] = 1.0 + 0j
        rp = eval_eqs(Cp, 1)
        rb = eval_eqs(C, 1)
        for i in range(len(r0)):
            J0[i][j] = rp[i][2][1] - rb[i][2][1]
    # Check rank of J0!
    _, _, rk, piv, M = solve_linear_ls(J0, [0j]*len(r0))
    print(f"  J0 shape = {len(r0)} x {nv}, rank = {rk}")
    # Print nullspace dimension and non-pivot vars
    non_piv = [var_names[c] for c in range(nv) if c not in piv]
    print(f"  free vars (col not pivot): {non_piv}")
    # Solve order by order k = 1..K!
    # Fix gauge: Z5[k]=0 for k>=1, u25[k]=0 for k>=1? First see which vars are free!
    for k in range(1, K + 1):
        rb = eval_eqs(C, k)
        rhs = [-rb[i][2][k] for i in range(len(rb))]
        x, resid, r, _, _ = solve_linear_ls(J0, rhs)
        if resid > 1e-9:
            print(f"  >>> OBSTRUCTION AT k = {k} (s^{k} = eps^{k/2})!! resid = {resid:.6e}")
            # Print which equations carry the residual!
            # Compute left nullspace basis of J0 (rows of M from r..len(rb)-1? Use transpose!)
            JT = [[J0[i][j] for i in range(len(J0))] for j in range(nv)]
            # Find left nullspace via RREF of JT
            m_t = len(JT); n_t = len(JT[0])
            MT = [[JT[i][j] for j in range(n_t)] for i in range(m_t)]
            pc = []; rr = 0
            for c in range(n_t):
                best = max(range(rr, m_t), key=lambda i: abs(MT[i][c])) if rr < m_t else rr
                if rr >= m_t or abs(MT[best][c]) < 1e-10: continue
                MT[rr], MT[best] = MT[best], MT[rr]
                pv = MT[rr][c]; MT[rr] = [v/pv for v in MT[rr]]
                for i in range(m_t):
                    if i != rr and abs(MT[i][c]) > 1e-15:
                        f = MT[i][c]; MT[i] = [MT[i][j]-f*MT[rr][j] for j in range(n_t)]
                pc.append(c); rr += 1
            for fc in range(n_t):
                if fc in pc: continue
                v = [0j]*n_t; v[fc] = 1.0
                for idx, p in enumerate(pc): v[p] = -MT[idx][fc]
                dot = sum(v[i]*rhs[i] for i in range(n_t))
                if abs(dot) > 1e-10:
                    terms = [(rb[i][0], v[i]) for i in range(n_t) if abs(v[i]) > 1e-10]
                    print(f"    lnull[{fc}] . rhs = {dot:.6f}  |  terms={[(t[0], round(t[1].real,3), round(t[1].imag,3)) for t in terms]}")
            break
        else:
            for j, name in enumerate(var_names):
                C[name][k] = x[j]
            nz_rhs = max(abs(v) for v in rhs)
            print(f"  k={k:2d}: SOLVED! max|rhs|={nz_rhs:.3e}, max|x|={max(abs(v) for v in x):.3e}")
            # Verify!
            rv = eval_eqs(C, k)
            chk = max(abs(rv[i][2][k]) for i in range(len(rv)))
            if chk > 1e-9:
                print(f"    VERIFY FAIL: {chk:.3e}")
                break

run_103(K=16)

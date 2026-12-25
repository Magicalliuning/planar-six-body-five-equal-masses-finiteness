#!/usr/bin/env python3
"""Solve the forced 3-body triangle (4,5,6) in No. 114 and No. 115 at mu = 1/3, 3,
and run the exact s = eps^{1/2} Puiseux/series obstruction test!
"""
import cmath, math

def solve_linear_ls(A, b):
    m = len(A); n = len(A[0])
    M = [[complex(A[i][j]) for j in range(n)] + [complex(b[i])] for i in range(m)]
    piv = []; r = 0
    for c in range(n):
        best = max(range(r, m), key=lambda i: abs(M[i][c])) if r < m else r
        if r >= m or abs(M[best][c]) < 1e-10: continue
        M[r], M[best] = M[best], M[r]
        pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(m):
            if i != r and abs(M[i][c]) > 1e-15:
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
        if rr >= n or abs(MT[best][c]) < 1e-10: continue
        MT[rr], MT[best] = MT[best], MT[rr]
        pv = MT[rr][c]; MT[rr] = [v / pv for v in MT[rr]]
        for i in range(n):
            if i != rr and abs(MT[i][c]) > 1e-15:
                f = MT[i][c]; MT[i] = [MT[i][j] - f * MT[rr][j] for j in range(m)]
        pc.append(c); rr += 1
    vecs = []
    for fc in range(m):
        if fc in pc: continue
        v = [0j] * m; v[fc] = 1.0
        for idx, p in enumerate(pc): v[p] = -MT[idx][fc]
        vecs.append((fc, v))
    return vecs

def solve_forced_tri(Fz, Fw, label):
    """Solve forced equal-mass triangle (4,5,6):
      sum_{b!=a} Z_{ab} = Fz[a],  sum_{b!=a} W_{ab} = Fw[a],
      Z_{45}/W_{45}? No: Z_{ab}*W_{ab} = r_{ab}^{-4}, u_{ab} = Z_{ab}*r_{ab}^3, v_{ab} = W_{ab}*r_{ab}^3,
      u_{45} + u_{56} = u_{46},  v_{45} + v_{56} = v_{46}.
    Parametrize by x = Z_{45}, y = W_{45}!
      Z_{46} = Fz[0] - x,   Z_{56} = Fz[1] + x   (check v6: -Z46-Z56 = -Fz[0]-Fz[1] = Fz[2]!)
      W_{46} = Fw[0] - y,   W_{56} = Fw[1] + y
    Then let q_k = r_k^3 (k = 1:45, 2:46, 3:56), Z = (x, Fz0-x, Fz1+x), W = (y, Fw0-y, Fw1+y):
      u_k = Z_k * q_k, v_k = W_k * q_k, with u_1 + u_3 = u_2, v_1 + v_3 = v_2!
    That's a linear 2x2 system for (q_1/q_2, q_3/q_2):
      Z_1 * t_1 + Z_3 * t_3 = Z_2
      W_1 * t_1 + W_3 * t_3 = W_2
    with det = Z_1 W_3 - Z_3 W_1!
    Then (q_k^4) = (Z_k W_k)^{-3}!! So:
      (t_1)^4 = (Z_2 W_2)^3 / (Z_1 W_1)^3,   (t_3)^4 = (Z_2 W_2)^3 / (Z_3 W_3)^3!
    (2 complex polynomial equations in (x, y)! Or check degenerate det = 0!)
    """
    # Check det = 0: Z_1 W_3 - Z_3 W_1 = 0 => Fz1*y - Fw1*x = 0 (proportional Fz, Fw -> collinear/isosceles!).
    # First check ALL generic solutions via random-start damped Newton on (x, y)!
    import random
    rng = random.Random(42)
    def eqs(x, y):
        Z1, Z2, Z3 = x, Fz[0] - x, Fz[1] + x
        W1, W2, W3 = y, Fw[0] - y, Fw[1] + y
        det = Z1 * W3 - Z3 * W1
        # Avoid division: num1 = Z2*W3 - Z3*W2, num3 = Z1*W2 - Z2*W1
        n1 = Z2 * W3 - Z3 * W2
        n3 = Z1 * W2 - Z2 * W1
        f1 = (n1**4) * ((Z1 * W1)**3) - (det**4) * ((Z2 * W2)**3)
        f2 = (n3**4) * ((Z3 * W3)**3) - (det**4) * ((Z2 * W2)**3)
        return f1, f2

    # Check degenerate proportional case: Fw = -c * Fz (No. 114!)
    is_prop = all(abs(Fw[i]*Fz[0] - Fz[i]*Fw[0]) < 1e-12 for i in range(3))
    sols = []
    if is_prop:
        c = -Fw[0] / Fz[0]  # W_k = -c Z_k
        print(f"  [{label}] PROPORTIONAL Fw = -{c:.4f}*Fz! Check y = -c*x (collinear/isosceles):")
        # When y = -c*x, det = 0 identically! So solve u45 + u56 = u46 with r_k^4 = -1/(c Z_k^2)!
        # u_k = Z_k * r_k^3 => u_k^4 = Z_k^4 * (-1/(c Z_k^2))^3 = -1/(c^3 Z_k^2)!
        # Wait: for No. 114, Fz = (1, 1, -2), Z = (x, 1-x, 1+x)!
        # Notice u_k = s_k / (c^{3/4} e^{i pi/4} sqrt(Z_k)) (s_k^4 = 1)!
        # Equation: s_1/sqrt(x) + s_3/sqrt(1+x) = s_2/sqrt(1-x)!!
        # Check x = 0: no (r_45 = inf). Wait: in isosceles u4 = 1+t, u5 = 1-t, u6 = 0, Z46 = Z56 = 1, x = Z45 ->
        #   s_1/sqrt(x) + s_3/sqrt(1+x) = s_2/sqrt(1-x), wait ALSO v_1 + v_3 = v_2 with v_k = -c u_k (same eq!).
        #   Wait: if u_45 = 0 (4,5 same z): impossible since r_45 != 0!
        #   Solve s_1/sqrt(x) + s_3/sqrt(1+x) - s_2/sqrt(1-x) = 0 for ALL 4^2 = 16 ratios (s1, s3) with s2=1!
        for s1 in (1, -1, 1j, -1j):
            for s3 in (1, -1, 1j, -1j):
                for trial in range(40):
                    x = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
                    for _ in range(60):
                        if min(abs(x), abs(1-x), abs(1+x)) < 1e-9: break
                        f = s1/cmath.sqrt(x) + s3/cmath.sqrt(1+x) - 1/cmath.sqrt(1-x)
                        if abs(f) < 1e-13: break
                        df = -0.5*s1/(x**1.5) - 0.5*s3/((1+x)**1.5) - 0.5/((1-x)**1.5)
                        if abs(df) < 1e-14: break
                        x -= f / df
                    if min(abs(x), abs(1-x), abs(1+x)) > 1e-5:
                        f = s1/cmath.sqrt(x) + s3/cmath.sqrt(1+x) - 1/cmath.sqrt(1-x)
                        if abs(f) < 1e-11:
                            # Also check: is 1/x^2, 1/(1+x)^2, 1/(1-x)^2 ok?
                            # Store up to 1e-6
                            y = -c * x
                            if not any(abs(x-a[0]) < 1e-5 and abs(y-a[1]) < 1e-5 for a in sols):
                                sols.append((x, y, 'prop', (s1, s3)))
        print(f"    found {len(sols)} prop solutions (e.g. x={[(round(s[0].real,4), round(s[0].imag,4)) for s in sols[:6]]})")
    # Also scan generic non-prop solutions!
    gen = []
    for trial in range(300):
        x = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
        y = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
        for _ in range(60):
            f1, f2 = eqs(x, y)
            if max(abs(f1), abs(f2)) < 1e-11: break
            h = 1e-7
            j11 = (eqs(x+h, y)[0] - f1)/h; j12 = (eqs(x, y+h)[0] - f1)/h
            j21 = (eqs(x+h, y)[1] - f2)/h; j22 = (eqs(x, y+h)[1] - f2)/h
            det = j11*j22 - j12*j21
            if abs(det) < 1e-15: break
            dx = (j22*f1 - j12*f2)/det; dy = (-j21*f1 + j11*f2)/det
            step = 1.0
            if max(abs(dx), abs(dy)) > 1.0: step = 1.0 / max(abs(dx), abs(dy))
            x -= step*dx; y -= step*dy
        f1, f2 = eqs(x, y)
        if max(abs(f1), abs(f2)) < 1e-10:
            Z1, Z2, Z3 = x, Fz[0]-x, Fz[1]+x
            W1, W2, W3 = y, Fw[0]-y, Fw[1]+y
            det = Z1*W3 - Z3*W1
            if min(abs(det), abs(Z1*W1), abs(Z2*W2), abs(Z3*W3)) > 1e-5:
                if not any(abs(x-a[0]) < 1e-4 and abs(y-a[1]) < 1e-4 for a in gen):
                    gen.append((x, y, 'gen', None))
    print(f"  [{label}] found {len(gen)} generic non-prop solutions (sample: {[(round(s[0].real,3),round(s[0].imag,3),round(s[1].real,3),round(s[1].imag,3)) for s in gen[:4]]})")
    return sols, gen

# No. 114: Fz = (1, 1, -2), Fw = (-c, -c, 2c), c = 1/3 (m2=1/3, m3=3) or c = 1 (m1=3)
print("=== NO. 114 FORCED TRIANGLE (4,5,6) ===")
s114_a, g114_a = solve_forced_tri((1, 1, -2), (-1/3, -1/3, 2/3), "114 m2=1/3 or m3=3")
s114_b, g114_b = solve_forced_tri((1, 1, -2), (-1, -1, 2), "114 m1=3")

# No. 115: Fz = (1, 1, -2), Fw = (-c, 2c, -c)
print("\n=== NO. 115 FORCED TRIANGLE (4,5,6) ===")
s115_a, g115_a = solve_forced_tri((1, 1, -2), (-1/3, 2/3, -1/3), "115 m2=1/3 or m3=3")
s115_b, g115_b = solve_forced_tri((1, 1, -2), (-1, 2, -1), "115 m1=3")

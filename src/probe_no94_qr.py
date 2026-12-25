#!/usr/bin/env python3
"""Well-conditioned Newton probe of No. 94 complex equilateral (1, w^2, w)
at m = (1, 1, 1, mu, 1, 1) with rescaled variables (O(1) Jacobian!).

Wait: write s = sqrt(s2) = eps^2!
  z_i = s^2 * Z_i  (i=0,1,2,3)   z_4 = Z_4 (=1),  z_5 = Z_5 (=-1)
  w_i = W_i        (i=0,1,2)     w_3 = s^2 * W_3, w_4 = s^2 * W_4, w_5 = s^2 * W_5
  d_{ij} = D_{ij}  (internal to {0,1,2,3} and {3,4,5})
  d_{ia} = s * C_{ia}  (i in {0,1,2}, a in {4,5})
Then ALL 27 equations are O(1) polynomials in (Z, W, D, C, s)!!
  - z_i = sum m_j d_{ij}^3 (z_i - z_j):
      i in {0,1,2}: divide by s^2 => Z_i = sum_{j<=3} m_j D_{ij}^3 (Z_i - Z_j) + s * sum_{a=4,5} C_{ia}^3 (s^2 Z_i - Z_a)
      i = 3:        divide by s^2 => mu*Z_3 = mu*sum_{j<=2} D_{3j}^3 (Z_3 - Z_j) + mu*sum_{a=4,5} D_{3a}^3 (s^2 Z_3 - Z_a)
        WAIT: for i=3, the leading z_3 eq has (Z_3 - Z_4)*D_{34}^3 + (Z_3 - Z_5)*D_{35}^3 at O(1),
        so divide by 1 (NOT s^2!):
          s^2 * Z_3 = sum_{j<=2} s^2 D_{3j}^3 (Z_3 - Z_j) + sum_{a=4,5} D_{3a}^3 (s^2 Z_3 - Z_a)!
        (Notice at s=0, this forces D_{34}^3 Z_4 + D_{35}^3 Z_5 = 0!)
      i in {4,5}:   Z_a = D_{3a}^3 (Z_a - s^2 Z_3) + D_{45}^3 (Z_a - Z_b) + s^3 * sum_{j<=2} C_{ja}^3 (Z_a - s^2 Z_j)
  - w_i:
      i in {0,1,2}: W_i = sum_{j<=2} D_{ij}^3 (W_i - W_j) + mu*D_{i3}^3 (W_i - s^2 W_3) + s^3 * sum_{a=4,5} C_{ia}^3 (W_i - s^2 W_a)
      i = 3:        s^2 * W_3 = sum_{j<=2} D_{j3}^3 (s^2 W_3 - W_j) + s^2 * sum_{a=4,5} D_{3a}^3 (W_3 - W_a)
      i in {4,5}:   W_a = mu*D_{3a}^3 (W_a - W_3) + D_{45}^3 (W_a - W_b) + s * sum_{j<=2} C_{ja}^3 (s^2 W_a - W_j)
  - 15 ties:
      {0,1,2,3}: D_{ij}^2 (Z_i - Z_j) (W_i - W_j) = 1   (for 3: W_3 is s^2 W_3!)
      {3,4,5}:   D_{ab}^2 (Z_a - Z_b) (W_a - W_b) = 1   (for 3: Z_3 is s^2 Z_3!)
      cross:     C_{ia}^2 (s^2 Z_i - Z_a) (s^2 W_a - W_i) = 1!

LOOK AT `i = 3` (`w_3`) AT `s = 0` AND `O(s)` AND `O(s^2)`:
  AND `i in {4,5}` (`w_4, w_5`) AT `O(s)`:
    At `s = 0`: `W_a = mu D_{3a}^3 (W_a - W_3) + D_{45}^3 (W_a - W_b)`!
    At `O(s)`:  `sum_{j<=2} C_{ja}^3 (-W_j) = sum_{j<=2} C_{ja} / Z_a = (sigma_a alpha_a / Z_a) * (1 + w + w^2) = 0`!
  AND `i = 3` (`z_3`) AT `O(s)`: **Wait: `z_4, z_5` get `s^3 * sum_{j<=2} C_{ja}^3 Z_a`!**
  Let's run rescaled Newton right now at `s = 0.01` and `s = 0.001`!
"""
import cmath, math

w = cmath.exp(2j * cmath.pi / 3)
w2 = w * w

def probe(mu, s, sign56=1, eta5=1, eta6=1):
    m = [1.0, 1.0, 1.0, float(mu), 1.0, 1.0]
    q = 1.0 / (mu + 1j / math.sqrt(3.0))
    q13 = q ** (1.0 / 3.0)
    x = 4.0 / (4.0 * mu + sign56)
    d45 = x ** (1.0 / 3.0)
    d56 = sign56 * d45 / 2.0
    Z = [q13**(-2), q13**(-2)*w, q13**(-2)*w2, 0j, 1+0j, -1+0j]
    W = [1+0j, w, w2, 0j, 1.0/(d45**2), -1.0/(d45**2)]
    pairs = [(i,j) for i in range(6) for j in range(i+1, 6)]
    D = {}
    D[(0,3)] = q13; D[(1,3)] = w2*q13; D[(2,3)] = w*q13
    D[(0,1)] = q13/(1-w); D[(0,2)] = -q13/(1-w2); D[(1,2)] = q13/(w-w2)
    D[(3,4)] = d45; D[(3,5)] = d45; D[(4,5)] = d56
    beta = [1+0j, w, w2]
    for i in range(3):
        for a, eta in [(4, eta5), (5, eta6)]:
            D[(i,a)] = eta * cmath.sqrt(1.0 / (-Z[a])) * beta[i]

    def zphys(Zv):
        return [s*s*Zv[0], s*s*Zv[1], s*s*Zv[2], s*s*Zv[3], Zv[4], Zv[5]]
    def wphys(Wv):
        return [Wv[0], Wv[1], Wv[2], s*s*Wv[3], s*s*Wv[4], s*s*Wv[5]]
    def dphys(Dv):
        out = dict(Dv)
        for i in range(3):
            for a in (4, 5):
                out[(i,a)] = s * Dv[(i,a)]
        return out

    def fvec(v):
        Zv, Wv = v[0:6], v[6:12]
        Dv = {pairs[k]: v[12+k] for k in range(15)}
        zp, wp, dp = zphys(Zv), wphys(Wv), dphys(Dv)
        r = []
        # z eqs (scaled by 1/s^2 for i=0..2, by 1 for i=3..5!)
        for i in range(6):
            val = zp[i] - sum(m[j]*(dp[(min(i,j),max(i,j))]**3)*(zp[i]-zp[j]) for j in range(6) if j!=i)
            r.append(val / (s*s) if i in (0,1,2) else val)
        # w eqs (scaled by 1 for i=0..2, by 1/s^2 for i=3..5! Wait: i=3 by 1!)
        for i in range(6):
            val = wp[i] - sum(m[j]*(dp[(min(i,j),max(i,j))]**3)*(wp[i]-wp[j]) for j in range(6) if j!=i)
            r.append(val / (s*s) if i in (4,5) else val)
        # 15 ties (scaled by 1/s^2!)
        for i, j in pairs:
            r.append(((dp[(i,j)]**2)*(zp[i]-zp[j])*(wp[i]-wp[j]) - s*s) / (s*s))
        # Gauge: Z[4] = 1 (note CoM gives 2 redundant eqs; drop Z[3]'s scale or W[3]'s? Wait: 27 vars, 27 eqs, 1 gauge => drop z[5] and w[3]? NO, keep all + solve via least-squares!)
        r.append(Zv[4] - 1.0)
        return r

    def jac(v):
        eps = 1e-7
        f0 = fvec(v)
        n = len(v)
        J = [[0j]*n for _ in range(len(f0))]
        for c in range(n):
            v1 = list(v); v1[c] += eps
            f1 = fvec(v1)
            for rr in range(len(f0)):
                J[rr][c] = (f1[rr] - f0[rr]) / eps
        return f0, J

    # Solve min ||J dx + f0|| via Householder QR (numerically rock solid!)
    def qr_solve(J, b):
        m_eq, n = len(J), len(J[0])
        R = [list(row) for row in J]
        rhs = [-x for x in b]
        # Modified Gram-Schmidt!
        Q = [[0j]*n for _ in range(m_eq)]
        Rm = [[0j]*n for _ in range(n)]
        cols = [[R[r][c] for r in range(m_eq)] for c in range(n)]
        for k in range(n):
            vcol = list(cols[k])
            for j in range(k):
                proj = sum(Q[r][j].conjugate() * vcol[r] for r in range(m_eq))
                Rm[j][k] = proj
                for r in range(m_eq):
                    vcol[r] -= proj * Q[r][j]
            nrm = math.sqrt(sum(abs(x)**2 for x in vcol))
            Rm[k][k] = nrm
            if nrm > 1e-14:
                for r in range(m_eq): Q[r][k] = vcol[r] / nrm
        qt_b = [sum(Q[r][k].conjugate() * rhs[r] for r in range(m_eq)) for k in range(n)]
        x = [0j]*n
        for k in range(n-1, -1, -1):
            if abs(Rm[k][k]) < 1e-12: continue
            x[k] = (qt_b[k] - sum(Rm[k][j]*x[j] for j in range(k+1, n))) / Rm[k][k]
        return x, min(abs(Rm[k][k]) for k in range(n))

    v = Z + W + [D[p] for p in pairs]
    for it in range(12):
        f0, J = jac(v)
        nr = max(abs(x) for x in f0)
        if nr < 1e-13: break
        dx, minr = qr_solve(J, f0)
        step = min(1.0, 0.5 / max(1e-15, max(abs(x) for x in dx)))
        v = [v[i] + step * dx[i] for i in range(len(v))]
    f0, J = jac(v)
    Zv, Wv = v[0:6], v[6:12]
    Dv = {pairs[k]: v[12+k] for k in range(15)}
    zp, wp, dp = zphys(Zv), wphys(Wv), dphys(Dv)
    U = sum(m[i]*m[j]*dp[(i,j)] for i, j in pairs)
    I = sum(m[i]*zp[i]*wp[i] for i in range(6)) / (s*s)
    # Check residuals of each equation at end!
    mx = max(range(len(f0)), key=lambda i: abs(f0[i]))
    print(f"mu={mu} s={s} sgn={sign56} eta=({eta5},{eta6}): |res|={max(abs(x) for x in f0):.3e} (worst eq {mx}), U={U:.6f}, I={I:.6f}, U-I={abs(U-I):.3e}")
    return f0

for mu in (2.0, 3.0, 0.5):
    probe(mu, 0.01, 1, 1, 1)
    probe(mu, 0.001, 1, 1, 1)
    probe(mu, 0.001, 1, 1, -1)
    probe(mu, 0.001, -1, 1, 1)

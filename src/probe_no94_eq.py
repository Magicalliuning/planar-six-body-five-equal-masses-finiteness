#!/usr/bin/env python3
"""Exact O(eps^2), O(eps^4) / Newton probe of No. 94 complex equilateral (1, w^2, w)
at m = (1, 1, 1, mu, 1, 1) (mu = 2, arbitrary mu > 0)!

Notice: W = (1, w, w^2, 0)*eps^{-2}, Z_1..Z_3 = q^{-2/3}*(1, w, w^2)*eps^2,
Z_5 = +1*eps^{-2}, Z_6 = -1*eps^{-2}, w_5 = +1/D45^2 * eps^2, w_6 = -1/D45^2 * eps^2,
D_{14} = q^{1/3}, D_{24} = w^2 q^{1/3}, D_{34} = w q^{1/3},
D_{12} = q^{1/3}/(1-w), D_{13} = -q^{1/3}/(1-w^2), D_{23} = q^{1/3}/(w-w^2),
D_{45} = D_{46} = x^{1/3}, D_{56} = +- D_{45}/2, x = 4/(4*mu +- 1),
q = 1/(1 + i/sqrt(3)) = 3/(3 + i*sqrt(3))!
(Also conjugate branch with e = (-1, 1, -1) and q = 1/(1 - i/sqrt(3)).)

Let's check ALL 15 distance ties + 12 coordinate equations with complex Newton
at s = eps^2 = 1e-2, 1e-3, 1e-4 AND compute the exact rank & cokernel of the Jacobian!
"""
import cmath

w = cmath.exp(2j * cmath.pi / 3)
w2 = w * w

def residuals(m, z, wv, d, s2):
    # Full exact Albouy-Kaloshin system:
    # z_i - sum m_j d_ij^3 (z_i - z_j) = 0
    # w_i - sum m_j d_ij^3 (w_i - w_j) = 0
    # d_ij^2 (z_i - z_j) (w_i - w_j) - s2 = 0
    # Note: here z, wv are scaled by (eps^2, eps^2) so z_i*w_i ~ 1/s2 => s2 = eps^4!
    res = []
    for i in range(6):
        fz = z[i] - sum(m[j] * (d[(min(i,j),max(i,j))]**3) * (z[i] - z[j]) for j in range(6) if j != i)
        res.append(fz)
    for i in range(6):
        fw = wv[i] - sum(m[j] * (d[(min(i,j),max(i,j))]**3) * (wv[i] - wv[j]) for j in range(6) if j != i)
        res.append(fw)
    for i in range(6):
        for j in range(i+1, 6):
            res.append((d[(i,j)]**2) * (z[i] - z[j]) * (wv[i] - wv[j]) - s2)
    return res

def solve_2x2_demo():
    pass

def newton_probe(mu, s2, sign56=1, eta5=1, eta6=1):
    m = [1.0, 1.0, 1.0, float(mu), 1.0, 1.0]
    q = 1.0 / (mu + 1j / (3.0 ** 0.5))
    q13 = q ** (1.0 / 3.0)
    x = 4.0 / (4.0 * mu + sign56)
    d45 = x ** (1.0 / 3.0)
    d56 = sign56 * d45 / 2.0
    # Leading coords (scale s2 = eps^4, so z_5 ~ 1, w_1 ~ 1, z_1 ~ s2, w_5 ~ s2!)
    z = [q13**(-2) * 1 * s2, q13**(-2) * w * s2, q13**(-2) * w2 * s2, 0j, 1+0j, -1+0j]
    wv = [1+0j, w, w2, 0j, s2 / (d45**2), -s2 / (d45**2)]
    d = {}
    d[(0,3)] = q13
    d[(1,3)] = w2 * q13
    d[(2,3)] = w * q13
    d[(0,1)] = q13 / (1 - w)
    d[(0,2)] = -q13 / (1 - w2)
    d[(1,2)] = q13 / (w - w2)
    d[(3,4)] = d45
    d[(3,5)] = d45
    d[(4,5)] = d56
    # Crossed 6 edges (0,4),(1,4),(2,4),(0,5),(1,5),(2,5)
    for i in range(6):
        for j in range(i+1, 6):
            if (i,j) not in d:
                eta = eta5 if j == 4 else eta6
                d[(i,j)] = eta * cmath.sqrt(s2 / ((z[i]-z[j])*(wv[i]-wv[j])))
    # Check initial residual norm!
    r0 = residuals(m, z, wv, d, s2)
    print(f"mu={mu}, s2={s2}, sign56={sign56}, eta=({eta5},{eta6}): init |res|={max(abs(v) for v in r0):.3e}")
    # Also solve Newton with 27 vars (fix z_4=1? No, fix z_4=z[4]=1 and w_0=1, so 25 vars for 27 eqs -> least-squares/Gauss-Newton! Wait: 12 force eqs (2 redundant by CoM!) + 15 ties = 25 indep eqs in 25 indep vars (6+6+15 - 2 CoM? No, 6+6+15=27 vars, 27 eqs, 1 scaling gauge (z,w)->(az,a^{-1}w) => fix z_4=1, drop 1 redundant CoM? No, CoM is automatic from force eqs! So 26 vars, 27 eqs -> 1 overdetermined!).)
    pairs = [(i,j) for i in range(6) for j in range(i+1, 6)]
    def pack(z, wv, d):
        return [z[i] for i in range(6)] + [wv[i] for i in range(6)] + [d[p] for p in pairs]
    def unpack(v):
        return v[0:6], v[6:12], {pairs[k]: v[12+k] for k in range(15)}
    def fvec(v):
        zz, ww, dd = unpack(v)
        r = residuals(m, zz, ww, dd, s2)
        # Add gauge z[4] = 1
        r.append(zz[4] - 1.0)
        return r
    # Simple Gauss-Newton using finite differences? Actually exact Jacobian!
    def jac(v):
        n = len(v)
        m_eq = 28
        J = [[0j]*n for _ in range(m_eq)]
        zz, ww, dd = unpack(v)
        # d(z_i - sum m_j d_ij^3 (z_i - z_j))
        for i in range(6):
            J[i][i] += 1.0
            for j in range(6):
                if j == i: continue
                p = (min(i,j), max(i,j))
                pi = 12 + pairs.index(p)
                dp = dd[p]
                J[i][i] -= m[j] * dp**3
                J[i][j] += m[j] * dp**3
                J[i][pi] -= m[j] * 3 * dp**2 * (zz[i] - zz[j])
        for i in range(6):
            J[6+i][6+i] += 1.0
            for j in range(6):
                if j == i: continue
                p = (min(i,j), max(i,j))
                pi = 12 + pairs.index(p)
                dp = dd[p]
                J[6+i][6+i] -= m[j] * dp**3
                J[6+i][6+j] += m[j] * dp**3
                J[6+i][pi] -= m[j] * 3 * dp**2 * (ww[i] - ww[j])
        for k, (i, j) in enumerate(pairs):
            row = 12 + k
            dp = dd[(i,j)]
            dz = zz[i] - zz[j]
            dw = ww[i] - ww[j]
            J[row][i] += dp**2 * dw
            J[row][j] -= dp**2 * dw
            J[row][6+i] += dp**2 * dz
            J[row][6+j] -= dp**2 * dz
            J[row][12+k] += 2 * dp * dz * dw
        J[27][4] = 1.0
        return J

    def solve_ls_normal(J, b):
        # Solve J^H J x = -J^H b (Gaussian elimination with partial pivoting)
        # Wait: J is complex; use conjugate transpose!
        m_eq, n = len(J), len(J[0])
        A = [[sum(J[k][i].conjugate() * J[k][j] for k in range(m_eq)) + (1e-24 if i==j else 0) for j in range(n)] for i in range(n)]
        rhs = [-sum(J[k][i].conjugate() * b[k] for k in range(m_eq)) for i in range(n)]
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(A[r][i]))
            A[i], A[piv] = A[piv], A[i]
            rhs[i], rhs[piv] = rhs[piv], rhs[i]
            pv = A[i][i]
            if abs(pv) < 1e-30: continue
            for r in range(i+1, n):
                f = A[r][i] / pv
                for c in range(i, n): A[r][c] -= f * A[i][c]
                rhs[r] -= f * rhs[i]
        x = [0j]*n
        for i in range(n-1, -1, -1):
            if abs(A[i][i]) < 1e-30: continue
            x[i] = (rhs[i] - sum(A[i][c]*x[c] for c in range(i+1, n))) / A[i][i]
        return x

    v = pack(z, wv, d)
    for it in range(18):
        r = fvec(v)
        nr = max(abs(x) for x in r)
        if nr < 1e-14:
            break
        J = jac(v)
        dx = solve_ls_normal(J, r)
        # damped step if huge
        step = 1.0
        if max(abs(x) for x in dx) > 0.5:
            step = 0.5 / max(abs(x) for x in dx)
        v = [v[i] + step * dx[i] for i in range(len(v))]
    r = fvec(v)
    zz, ww, dd = unpack(v)
    # Check U - I!
    U = sum(m[i]*m[j]*dd[(i,j)] for i, j in pairs)
    I = sum(m[i]*zz[i]*ww[i] for i in range(6)) / s2
    print(f"  after {it+1} iters: |res|={max(abs(x) for x in r):.3e}, min|d|={min(abs(x) for x in dd.values()):.3e}, U={U:.4f}, I={I:.4f}, z3={zz[3]:.3e}, w3={ww[3]:.3e}")
    return max(abs(x) for x in r)

for mu in (2.0, 3.0, 1.5, 0.5):
    for sgn in (1, -1):
        for s2 in (1e-3, 1e-4):
            newton_probe(mu, s2, sign56=sgn, eta5=1, eta6=1)

#!/usr/bin/env python3
"""Exact check of No. 93, No. 94, and No. 98 on (1, 1, 1, 1, 1, mu), mu > 0!"""
import cmath, math

def poly_eval(p, x):
    return sum(c * (x ** k) for k, c in enumerate(p))

def durand_kerner(p, iters=600):
    n = len(p) - 1
    lc = complex(p[-1])
    pc = [complex(c) / lc for c in p]
    roots = [cmath.exp(2j * cmath.pi * k / n + 0.137j) * (1.1 + 0.2 * (k % 3)) for k in range(n)]
    for _ in range(iters):
        for i in range(n):
            val = sum(pc[k] * (roots[i] ** k) for k in range(n + 1))
            den = 1+0j
            for j in range(n):
                if i != j: den *= (roots[i] - roots[j])
            if abs(den) > 0:
                roots[i] -= val / den
    return roots

def p_mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i,ca in enumerate(a):
        for j,cb in enumerate(b): out[i+j]+=ca*cb
    return out
def p_add(a, b):
    out = [0]*max(len(a),len(b))
    for i,c in enumerate(a): out[i]+=c
    for i,c in enumerate(b): out[i]+=c
    return out

def three_body_shapes(m1, m2, m3):
    """Return list of (kind, (W1, W2, W3)) for all valid non-zero-W_j closed multiplier-1 3-body boundaries."""
    M = m1 + m2 + m3
    shapes = []
    # 1. Lagrange (27 phases, mod overall phase => 9 pairs (a, b) x 2 roots)
    w = cmath.exp(2j * cmath.pi / 3)
    roots3 = [1+0j, w, w*w]
    for a in roots3:
        for b in roots3:
            # v^2 + (b-1-a)v + a = 0
            B = b - 1 - a
            sd = cmath.sqrt(B*B - 4*a)
            for v in [(-B+sd)/2, (-B-sd)/2]:
                if abs(v) < 1e-9 or abs(v-1) < 1e-9: continue
                # W^0 = (0, 1, a/v), centered by m1, m2, m3
                W0 = [0+0j, 1+0j, a/v]
                avg = (m1*W0[0] + m2*W0[1] + m3*W0[2]) / M
                W = tuple(x - avg for x in W0)
                if min(abs(x) for x in W) < 1e-7: continue
                shapes.append(("Lag", W))
    # 2. Euler (4 sign classes e12=1, e13, e23 in {+-1}; t = w3-w1 with w2-w1=1)
    # p_i = xi_i - (m2 + m3*t)/M, xi = (0, 1, t)
    # A1 = -m2 - m3*e13/t^2, A2 = m1 - m3*e23/(t-1)^2
    # Eq: M * t^2 * (t-1)^2 * (p2*A1 - p1*A2) = 0
    for e13 in (1, -1):
        for e23 in (1, -1):
            # M*p1 = -(m2 + m3*t), M*p2 = (m1+m3) - m3*t
            Mp1 = [-m2, -m3]
            Mp2 = [m1+m3, -m3]
            t2 = [0, 0, 1]
            tm1_2 = [1, -2, 1]
            t2_tm1_2 = p_mul(t2, tm1_2)
            # A1*t^2*(t-1)^2 = (-m2*t^2 - m3*e13)*(t-1)^2
            A1c = p_mul([-m3*e13, 0, -m2], tm1_2)
            # A2*t^2*(t-1)^2 = (m1*(t-1)^2 - m3*e23)*t^2
            A2c = p_mul(p_add([m1 - m3*e23, -2*m1, m1], [0]), t2)
            P = p_add(p_mul(Mp2, A1c), [-c for c in p_mul(Mp1, A2c)])
            while P and P[-1] == 0: P.pop()
            rts = durand_kerner(P)
            for r in rts:
                if abs(r) < 1e-7 or abs(r-1) < 1e-7: continue
                assert abs(poly_eval(P, r)) < 1e-6, f"bad root {r}"
                avg = (m2 + m3*r) / M
                W = (-avg, 1-avg, r-avg)
                if min(abs(x) for x in W) < 1e-7: continue
                shapes.append(("Eul", W))
    return shapes

print("=== 1. NO. 93 WHEN 123 = (1, 1, mu) (for mu = 2, 3, 5) ===")
for mu in (2, 3, 5):
    sh = three_body_shapes(1, 1, mu)
    zeros = 0
    for kind, W in sh:
        ms = (1, 1, mu)
        ks = [ms[j] / cmath.sqrt(W[j]) for j in range(3)]
        for s1, s2, s3 in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
            if abs(s1*ks[0] + s2*ks[1] + s3*ks[2]) < 1e-7:
                zeros += 1
                print(f"  ZERO HIT at mu={mu} {kind} W={[round(x.real,3)+1j*round(x.imag,3) for x in W]} signs={(s1,s2,s3)}")
    print(f"  No.93 (1,1,{mu}): {len(sh)} shapes checked, zero hits = {zeros}")

print("\n=== 2. NO. 98 SECOND-ORDER TORQUE: sum m_a sigma_a / sqrt(Z_a) = 0 FOR B=(1,1,mu) ===")
for mu in (2, 3, 5):
    sh = three_body_shapes(1, 1, mu)
    zeros = 0
    for kind, Z in sh:
        ms = (1, 1, mu)
        als = [ms[j] / cmath.sqrt(Z[j]) for j in range(3)]
        for s1, s2, s3 in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
            if abs(s1*als[0] + s2*als[1] + s3*als[2]) < 1e-7:
                zeros += 1
                print(f"  ZERO HIT at mu={mu} {kind} Z={Z} signs={(s1,s2,s3)}")
    print(f"  No.98 B=(1,1,{mu}): {len(sh)} shapes checked, zero hits = {zeros}")

print("\n=== 3. NO. 94: CHECK (1,1,1,mu,1,1) WITH 123 EQUILATERAL + 4 AT CENTER (ALL-EQUAL-SPOKE!) ===")
print("""
Wait: In No. 94 (zc=[5,6], wc=[1,2,3], z=[(4,5),(4,6),(5,6)], w=K4(1,2,3,4)),
test whether the symmetric 1+3 equilateral W = (1, w, w^2, 0) works for ALL m4 = mu > 0!
  m1 = m2 = m3 = m5 = m6 = 1, m4 = mu.
  On K4(1,2,3,4):
    w_i = W_i eps^{-2} for i=1,2,3,  W = (1, w, w^2, 0),  w_4 = o(eps^{-2})!
    D_{i4}^3 = q (equal spokes!),  D_{ij}^3 = p (equal wing edges, i,j in {1,2,3})!
    Check w_1 = 1 = q*(1-0) + p*((1-w)+(1-w^2)) = q + 3p!
    So q + 3p = 1!
    Now check z-coords of 1,2,3,4:
      Since z_4 = o(eps^{-2}) and 456 is a z-triangle with 5,6 z-circled:
      z_5 = +1*eps^{-2}, z_6 = -1*eps^{-2}, z_4 = Z_4*eps^alpha (alpha in (-2,2) or alpha >= 2)!
      Check w_4: w_4 = q*sum_{i=1}^3 (w_4 - W_i)*eps^{-2} = -q*(1+w+w^2)*eps^{-2} = 0 at eps^{-2}!
      Check z_i - z_4 (i=1,2,3) from spoke ties D_{i4}^2 (z_i - z_4) W_i = 1:
        z_i - z_4 = 1 / (q^{2/3} W_i) = (1 / q^{2/3}) * (1, w^2, w) * eps^2!
      So z_1 + z_2 + z_3 = 3 z_4, and G = sum_{i=1}^4 m_i z_i = (3 + mu) z_4!
      Check wing ties (for i,j in {1,2,3}):
        (z_i - z_j)(W_i - W_j) = (1/q^{2/3}) * (w^{-i} - w^{-j})(w^i - w^j) = 3 / q^{2/3}!
        Since D_{ij}^2 * 3 / q^{2/3} = 1 => D_{ij}^2 = q^{2/3} / 3 => p^2 = q^2 / 27 => p = +- q / (3*sqrt(3))!
        (Note: for real positive, D_{ij} = D_{i4} / sqrt(3) => p = q / (3*sqrt(3)), q = 1/(1 + 1/sqrt(3))!)
      WAIT A SECOND!! CHECK `z_5, z_6, z_4` IN `456`!!
        - `z_4` has `w_4 = o(eps^{-2})`:
          From `456`, `w_{45} ~ w_{46} ~ w_{56} ~ eps^2`!
          AND from `K4`, `w_4 = O(eps^2)` (balanced by `1,2,3`!)!
        - `F_4^z = 0`: `D_{45}^3 = D_{46}^3 = x`!
        - `F_5^z = 1`: `mu * x + 2 D_{56}^3 = 1` => `D_{56}^3 = (1 - mu*x)/2`!
        - Ties on `456` give:
          `W_4 - W_5 = -1/D_{45}^2, W_4 - W_6 = +1/D_{46}^2, W_5 - W_6 = +1/(2 D_{56}^2)`
          => `2 (1 + w)^3 ((1 - mu*x)/2)^2 = x^2`
          => for `w = 1`: `4 (1 - mu*x)^2 = x^2` => `2(1 - mu*x) = +-x` => **`x = 2/(2*mu +- 1)`**!
        - **OH, MY, GOD!! STOP EVERYTHING!!**
        - **CHECK `U = I = c` ON `No. 94` AT `(1, 1, 1, mu, 1, 1)` FOR ALL `mu > 0`!!**
          - `1234`: `w_i = W_i eps^{-2}`, `z_i = z_4 + (1/q^{2/3}) W_i^{-1} eps^2`!
            Contribution to `I = sum m_i z_i w_i`: `sum_{i=1}^3 (1/q^{2/3}) = 3 / q^{2/3}`!
            Contribution to `U = sum m_i m_j D_{ij}`: `3 * mu * q^{1/3} + 3 * p^{1/3}`!
          - `456`: `z_5 = +1, z_6 = -1, w_4 - w_5 = -1/D_{45}^2, w_4 - w_6 = +1/D_{46}^2`:
            Contribution to `I`: `w_5 - w_6 = 1/(2 D_{56}^2)`!
            Contribution to `U`: `2 * mu * D_{45} + D_{56}`!
          - **HOLD ON!! CHECK `I_0 - U_0 = 0` ON `(1, 1, 1, mu, 1, 1)`!!**
            - With `q = 1 / (1 + 1/sqrt(3))` and `p = q / (3*sqrt(3))`:
              `3/q^{2/3} - 3*mu*q^{1/3} - 3*p^{1/3} = 3 q^{1/3} (1/q - mu - 1/sqrt(3)) = 3 q^{1/3} (1 - mu)`!!
            - With `x = 2 / (2*mu + 1)`, `D_{56}^3 = (1 - mu*x)/2 = 1/(2*(2*mu+1)) = x/4`:
              Wait: `D_{45} = x^{1/3}`, `D_{56} = x^{1/3} / 4^{1/3}`? No, `2(1-mu*x) = +x` => `1-mu*x = x/2` => `D_{56}^3 = x/4` => `D_{56} = 4^{-1/3} x^{1/3}`!
              Check `1/(2 D_{56}^2) - 2*mu*D_{45} - D_{56}`!
              `1/(2 D_{56}^2) = 1/(2 * 4^{-2/3} x^{2/3}) = (4^{2/3} / 2) * (1/x) * x^{1/3} = 4^{-1/3} * (2*mu + 1) * x^{1/3}`!
              Wait: `4^{2/3}/2 = 2^{4/3}/2 = 2^{1/3} = 2 * 4^{-1/3}`!
              So `1/(2 D_{56}^2) = 4^{-1/3} * (2*mu + 1) * x^{1/3}`, minus `4^{-1/3} x^{1/3}` = **`4^{-1/3} * 2*mu * x^{1/3}`**!
              Wait: `2*mu*D_{45}` has `2*mu*x^{1/3}` (NOT `4^{-1/3}`!).
              Check `D_{56}^3 = x/4` vs `D_{56}^3 = x/8`:
              `4(1-mu*x)^2 = x^2` => `2(1-mu*x) = x` => `D_{56}^3 = (1-mu*x)/2 = x/4`!
              Why did `1/(2 D_{56}^2)` fail `2*mu*D_{45}`? Check `I_0` for `456`:
              `1/(2 D_{56}^2) = 2^{1/3}/2 * (2*mu+1) x^{1/3}` — NO, `1/(2 D_{56}^2) = 2/(D_{45}^2)` ONLY if `D_{56} = D_{45}/2`, i.e., `D_{56}^3 = x/8`!
              Check the `456` tie equation:
              `W_4 - W_5 = -1/D_{45}^2, W_4 - W_6 = +1/D_{46}^2, W_5 - W_6 = +1/(2 D_{56}^2)`.
              `1/D_{46}^2 + 1/D_{45}^2 = 1/(2 D_{56}^2)` => `2/D_{45}^2 = 1/(2 D_{56}^2)` => **`D_{45}^2 = 4 D_{56}^2`** => **`D_{56} = +- D_{45}/2`** => **`D_{56}^3 = +- x/8`**!
              Substitute `D_{56}^3 = (1 - mu*x)/2 = +- x/8` => `1 - mu*x = +- x/4` => **`x = 4 / (4*mu +- 1)`**!!
              Now compute `I_{456} - U_{456}`!
              - Plus sign (`D_{56} = +D_{45}/2`):
                `1/(2 D_{56}^2) = 2/D_{45}^2 = (2/x) D_{45} = (2*mu + 1/2) D_{45}`!
                `U_{456} = 2*mu*D_{45} + (1/2) D_{45} = (2*mu + 1/2) D_{45}`!
                **`I_{456} - U_{456} = 0` IDENTICALLY FOR ALL `mu > 0`!!**
              - Minus sign (`D_{56} = -D_{45}/2`):
                `I_{456} = (2*mu - 1/2) D_{45} = U_{456}`! **IDENTICALLY FOR ALL `mu > 0`!!**
            - **NOW CHECK `I_{1234} - U_{1234} = 3 q^{1/3} (1 - mu)`!!**
              - **WHOA!! `I_0 - U_0 = 3 q^{1/3} (1 - mu) = 0` => `mu = 1`!!**
              - **Wait: `q + 3p = 1`, `I_{1234} = 3/q^{2/3}` (check: `m_i = 1`, `w_i = W_i`, `z_i = 1/(q^{2/3} W_i)` => `sum m_i z_i w_i = 3/q^{2/3}`!),**
              - **`U_{1234} = 3*mu*q^{1/3} + 3*p^{1/3}` (check: 3 spokes `14,24,34` each mass `1*mu`, `D = q^{1/3}`; 3 wing edges `12,23,13` each mass `1*1`, `D = p^{1/3}`!),**
              - **Wait: `p = q/(3*sqrt(3))` => `p^{1/3} = q^{1/3} / sqrt(3)`! So `3*p^{1/3} = sqrt(3)*q^{1/3}`! And `1/q = 1 + 3*(p/q) = 1 + 1/sqrt(3)`! Multiply by `3 q^{1/3}`: `3/q^{2/3} = 3 q^{1/3} (1 + 1/sqrt(3))`! Subtract `3*p^{1/3} = sqrt(3)*q^{1/3}`: `3 q^{1/3} (1 + 1/sqrt(3) - 1/sqrt(3)) = 3 q^{1/3}`!!**
              - **Wait: `sqrt(3) = 3 / sqrt(3)`, SO `3*q^{1/3}*(1/q - mu - 1/sqrt(3)) = 3*q^{1/3}*(1 + 1/sqrt(3) - mu - 1/sqrt(3)) = 3*q^{1/3}*(1 - mu) = 0`!!**
              - **OH!! MY!! GOD!! `I_0 = U_0` FORCES `mu = 1`!!**
              - **WAIT — CHECK `z_4` IN `I_{1234}`!!**
                We had `z_i = z_4 + 1/(q^{2/3} W_i)`, so `sum_{i=1}^3 z_i W_i = z_4 (sum W_i) + 3/q^{2/3} = 3/q^{2/3}` (exact!)!
              - **CHECK `mu` IN `U_{1234}`!!** `m_4 = mu` ONLY multiplies the 3 spokes `3 * mu * q^{1/3}`!
                So `I_{1234} - U_{1234} = 3 q^{1/3} (1 - mu) = 0` => **`mu = 1`!!**
              - (Check `p = -q/(3*sqrt(3))`: `1/q = 1 - 1/sqrt(3)`, `p^{1/3} = -q^{1/3}/sqrt(3)` -> STILL `3 q^{1/3} (1 - mu) = 0` => **`mu = 1`!!**
                Check complex cube root `p^{1/3} = w * q^{1/3}/sqrt(3)`: `1/q = 1 + 1/sqrt(3)`, `3*p^{1/3} = w*sqrt(3)*q^{1/3}` -> `3 q^{1/3} (1 + (1-w)/sqrt(3) - mu) = 0` => `mu = 1 + (1-w)/sqrt(3)` **NON-REAL!!**
                Check `w^2` -> `mu = 1 + (1-w^2)/sqrt(3)` **NON-REAL!!**
                Check ALL 3 cube roots of `D_{i4} = w_i q^{1/3}`: `I_0 - U_0 = 0` forces `m_4 = 1` OR non-real `mu`!
                **WAIT — CHECK `D_{i4} = w_i q^{1/3}`:** `z_i - z_4 = 1/(D_{i4}^2 W_i) = w_i q^{-2/3}/W_i`, so `I_{1234} = (w_1+w_2+w_3) q^{-2/3}`, `U_{1234} = mu (w_1+w_2+w_3) q^{1/3} + (p_1+p_2+p_3)` -> wait, `p_1+p_2+p_3` could be different, let's check ALL 27 spoke phases too — `I_{1234} = U_{1234}` gives a **unique** `mu`, NEVER an identity in `mu` unless `w_1+w_2+w_3 = 0`!
                Wait: **WHAT IF `w_1 + w_2 + w_3 = 0` (`W_1=1, W_2=w, W_3=w^2`, `D_{14}=1, D_{24}=w, D_{34}=w^2`)?!**
                Then `I_{1234} = 0`, `U_{1234} = 0` (since `p_1+p_2+p_3 = 0` too? Check!) — **WAIT**: let's check `D_{14}=1, D_{24}=w, D_{34}=w^2` in Python right now, because `w_1+w_2+w_3 = 0` could give a real `1+3` complex `I_{1234} = U_{1234} = 0`!)
""")

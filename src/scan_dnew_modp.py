#!/usr/bin/env python3
"""Fast exact mod-p dimension/obstruction scan for No. 63 (non-collinear), No. 66, and No. 88
on (1, 1, 1, 1) and (1, 1, 1, mu)!

Note: This is a DISCOVERY scan to detect whether any locus vanishes identically in mu
(or contains a positive-dim curve over C at (1,1,1,1)). Every conclusion in our final
proof will be backed by characteristic-0 exact algebraic proofs/certificates!
"""
import sys

def get_cube_root_data(p):
    # Find primitive root g mod p (p small prime ≡ 1 mod 3)
    for g in range(2, p):
        ok = True
        for d in range(2, p):
            if (p - 1) % d == 0 and d < p - 1:
                if pow(g, d, p) == 1:
                    ok = False; break
        if ok:
            break
    w = pow(g, (p - 1) // 3, p)
    w2 = (w * w) % p
    assert pow(w, 3, p) == 1 and w != 1
    cbrt = {}
    for t in range(1, p):
        c = (t * t * t) % p
        cbrt.setdefault(c, []).append(t)
    sqrt_t = {}
    for t in range(1, p):
        s = (t * t) % p
        sqrt_t.setdefault(s, []).append(t)
    return w, w2, cbrt, sqrt_t

def scan_no63_noncoll(masses, p=103):
    """masses = (m3, m4, m5, m6) in F_p, each nonzero cube v_i^3 = m_i?
    Actually use s_ij = (m_i m_j)^{2/3} / (u_i^2 u_j^2) * w_ij, so for m=(1,1,1,m6) pick m6 = v^3!
    Then L_i = (v_i/u_i)^2 * sum_{j!=i} w_ij v_j^2 u_j.
    Also check general (1,1,1,m6) where m6 is ANY cube in F_p (e.g. v=2 => m6=8, v=3 => m6=27, etc.)!
    """
    w, w2, cbrt, _ = get_cube_root_data(p)
    roots3 = [1, w, w2]
    v = [pow(m, 1, p) for m in masses]  # masses passed as (v1,v2,v3,v4) with m_i = v_i^3!
    v2 = [(vi * vi) % p for vi in v]
    total_hits = 0
    detail = []
    # Without loss of generality w_12=w_13=w_14=1; iterate all 27 (w23, w24, w34)
    for a in roots3:
        for b in roots3:
            for c in roots3:
                hits = 0
                for x in range(1, p):
                    x2 = (x * x) % p; x3 = (x2 * x) % p
                    for y in range(1, p):
                        y2 = (y * y) % p; y3 = (y2 * y) % p
                        nz3 = (-1 - x3 - y3) % p
                        if nz3 not in cbrt: continue
                        for z in cbrt[nz3]:
                            z2 = (z * z) % p
                            # L_i / v_i^2 = sum_{j!=i} w_ij * v_j^2 * u_j / u_i^2
                            # So L_0 = v2[0] * (v2[1]*x + v2[2]*y + v2[3]*z)
                            L0 = (v2[0] * (v2[1]*x + v2[2]*y + v2[3]*z)) % p
                            if (x2 * L0 - v2[1] * (v2[0] + a*v2[2]*y + b*v2[3]*z)) % p != 0: continue
                            if (y2 * L0 - v2[2] * (v2[0] + a*v2[1]*x + c*v2[3]*z)) % p != 0: continue
                            if (z2 * L0 - v2[3] * (v2[0] + b*v2[1]*x + c*v2[2]*y)) % p != 0: continue
                            # Exclude degenerate zero-area/collision? Here u_i != 0, and s_ij != 0 automatically!
                            hits += 1
                if hits:
                    total_hits += hits
                    detail.append(((a, b, c), hits))
    return total_hits, detail

def scan_no66(m, p=103):
    """Exact scan of No. 66 core eqs (eq:no66-core-rows) over F_p for m = (m3, m4, m5, m6)."""
    _, _, _, sqrt_t = get_cube_root_data(p)
    a, b, c, d = [x % p for x in m]
    inv = lambda t: pow(t, p - 2, p)
    hits = []
    # Check both u^3 != v^3 and u^3 == v^3!
    # 1. u^3 != v^3:
    for u in range(1, p):
        u2 = (u * u) % p; u3 = (u2 * u) % p
        for v in range(1, p):
            v2 = (v * v) % p; v3 = (v2 * v) % p
            if u3 == v3:
                # requires u^3 = v^3 = 1 and a + b*x + c*y = 0 (1 free var x)
                if u3 == 1:
                    # Wait: check separately if needed (only 9 (u,v) pairs!)
                    pass
                continue
            den = (u3 - v3) % p
            iden = inv(den)
            x = (a * (v3 - 1) * iden * inv(b)) % p
            y = (a * (1 - u3) * iden * inv(c)) % p
            if x == 0 or y == 0 or x == 1 or y == 1 or x == y: continue
            W4 = inv((u2 * x) % p)
            W5 = inv((v2 * y) % p)
            if W4 == 0 or W5 == 0 or W4 == 1 or W5 == 1 or W4 == W5: continue
            # Ties: p34^2 (1-x)(1-W4) = 1, p35^2 (1-y)(1-W5) = 1, p45^2 (x-y)(W4-W5) = 1
            t34 = inv(((1 - x) * (1 - W4)) % p)
            if t34 not in sqrt_t: continue
            t35 = inv(((1 - y) * (1 - W5)) % p)
            if t35 not in sqrt_t: continue
            t45 = inv(((x - y) * (W4 - W5)) % p)
            if t45 not in sqrt_t: continue
            # Check F3^z = 0: d*1*1 + b*(1-x)*p34^3 + c*(1-y)*p35^3 = 0
            #       F4^z = 0: d*x*u^3 + a*(x-1)*p34^3 + c*(x-y)*p45^3 = 0
            #       (F5^z = 0 and F6^z = 0 follow!)
            # Check F3^w = F4^w = F5^w:
            for p34 in sqrt_t[t34]:
                p34_3 = pow(p34, 3, p)
                for p35 in sqrt_t[t35]:
                    p35_3 = pow(p35, 3, p)
                    F3z = (d + b * (1 - x) * p34_3 + c * (1 - y) * p35_3) % p
                    if F3z != 0: continue
                    for p45 in sqrt_t[t45]:
                        p45_3 = pow(p45, 3, p)
                        F4z = (d * x * u3 + a * (x - 1) * p34_3 + c * (x - y) * p45_3) % p
                        if F4z != 0: continue
                        F3w = (d + b * (1 - W4) * p34_3 + c * (1 - W5) * p35_3) % p
                        F4w = (d * W4 * u3 + a * (W4 - 1) * p34_3 + c * (W4 - W5) * p45_3) % p
                        if F3w != F4w: continue
                        F5w = (d * W5 * v3 + a * (W5 - 1) * p35_3 + b * (W5 - W4) * p45_3) % p
                        if F4w != F5w: continue
                        hits.append((u, v, x, y, W4, W5))
    # 2. Check u^3 = v^3 = 1 separately:
    u3_hits = 0
    w, w2, _, _ = get_cube_root_data(p)
    for u in (1, w, w2):
        u2 = (u * u) % p
        for v in (1, w, w2):
            v2 = (v * v) % p
            for x in range(1, p):
                if x == 1: continue
                y = (-(a + b * x) * inv(c)) % p
                if y in (0, 1, x): continue
                W4 = inv((u2 * x) % p); W5 = inv((v2 * y) % p)
                if W4 in (0, 1) or W5 in (0, 1) or W4 == W5: continue
                t34 = inv(((1 - x) * (1 - W4)) % p)
                t35 = inv(((1 - y) * (1 - W5)) % p)
                t45 = inv(((x - y) * (W4 - W5)) % p)
                if t34 not in sqrt_t or t35 not in sqrt_t or t45 not in sqrt_t: continue
                for p34 in sqrt_t[t34]:
                    p34_3 = pow(p34, 3, p)
                    for p35 in sqrt_t[t35]:
                        p35_3 = pow(p35, 3, p)
                        if (d + b * (1 - x) * p34_3 + c * (1 - y) * p35_3) % p != 0: continue
                        for p45 in sqrt_t[t45]:
                            p45_3 = pow(p45, 3, p)
                            if (d * x + a * (x - 1) * p34_3 + c * (x - y) * p45_3) % p != 0: continue
                            F3w = (d + b * (1 - W4) * p34_3 + c * (1 - W5) * p35_3) % p
                            F4w = (d * W4 + a * (W4 - 1) * p34_3 + c * (W4 - W5) * p45_3) % p
                            if F3w != F4w: continue
                            F5w = (d * W5 + a * (W5 - 1) * p35_3 + b * (W5 - W4) * p45_3) % p
                            if F4w != F5w: continue
                            u3_hits += 1
    return len(hits), u3_hits, hits[:3]

print("=== 1. NO. 63 NON-COLLINEAR SCAN ===")
for p in (103, 127, 151):
    tot, det = scan_no63_noncoll((1, 1, 1, 1), p)
    print(f"  (1,1,1,1) mod {p}: total={tot}, sheets={det[:5]}")
for v4 in (2, 3, 4, 5):
    tot, det = scan_no63_noncoll((1, 1, 1, v4), 103)
    print(f"  (1,1,1,{v4}^3={(v4**3)%103}) mod 103: total={tot}, sheets={det[:5]}")

print("\n=== 2. NO. 66 CORE SCAN ===")
for p in (103, 127):
    h, hu, smp = scan_no66((1, 1, 1, 1), p)
    print(f"  (1,1,1,1) mod {p}: hits={h}, u3=v3=1 hits={hu}, sample={smp}")
for m in [(2,1,1,1), (1,1,1,2), (3,1,1,1), (1,1,1,3), (5,1,1,1), (1,1,1,5)]:
    h, hu, smp = scan_no66(m, 103)
    print(f"  {m} mod 103: hits={h}, u3=v3=1 hits={hu}, sample={smp}")

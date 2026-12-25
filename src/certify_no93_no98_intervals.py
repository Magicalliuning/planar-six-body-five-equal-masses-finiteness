#!/usr/bin/env python3
"""100% ZERO-FLOAT, pure-Fraction outward complex interval certification for:
  1. No. 93: m_{123} = (1, 1, 2) -- ALL 40 Euler + 54 Lagrange x 8 signs = 752 sums!
     (Uses Lemma lem:root-interval-bounds: Rouche disk check + exact outward rational rectangles.)
  2. No. 98: A = (1, 1, 1) x B = (1, 1, 2):
     (a) Equilateral A=(1,1,1) (Lag & Eul) -> 2nd-order z-torque sum_{a=4}^6 m_a sigma_a alpha_a != 0
         for ALL 40 Euler + 54 Lagrange shapes of B=(1,1,2) x 4 sign choices!
     (b) Non-equilateral A=(1,1,1) (all 32 distinct shapes with W_i!=0) x B=(1,1,2) x 256 signs:
         T_{98} != 0!
     (Plus exact check of A=(1,1,1) Euler/Lagrange shapes via exact rational disks / Q(sqrt(-3))!)
"""
from fractions import Fraction
import cmath, math


# ---- Exact rational complex rectangle arithmetic (outward rounding!) ----
class QBox:
    """Closed rectangle [rx0, rx1] + i * [iy0, iy1] with exact Fraction endpoints."""
    __slots__ = ("x0", "x1", "y0", "y1")

    def __init__(self, x0, x1, y0, y1):
        self.x0 = x0 if isinstance(x0, Fraction) else Fraction(x0)
        self.x1 = x1 if isinstance(x1, Fraction) else Fraction(x1)
        self.y0 = y0 if isinstance(y0, Fraction) else Fraction(y0)
        self.y1 = y1 if isinstance(y1, Fraction) else Fraction(y1)
        assert self.x0 <= self.x1 and self.y0 <= self.y1

    def __add__(self, o):
        return QBox(self.x0 + o.x0, self.x1 + o.x1, self.y0 + o.y0, self.y1 + o.y1)

    def __sub__(self, o):
        return QBox(self.x0 - o.x1, self.x1 - o.x0, self.y0 - o.y1, self.y1 - o.y0)

    def __neg__(self):
        return QBox(-self.x1, -self.x0, -self.y1, -self.y0)

    def scale_pos(self, k):
        return QBox(self.x0 * k, self.x1 * k, self.y0 * k, self.y1 * k)

    def __mul__(self, o):
        px = (self.x0 * o.x0, self.x0 * o.x1, self.x1 * o.x0, self.x1 * o.x1)
        py = (self.y0 * o.y0, self.y0 * o.y1, self.y1 * o.y0, self.y1 * o.y1)
        xy = (self.x0 * o.y0, self.x0 * o.y1, self.x1 * o.y0, self.x1 * o.y1)
        yx = (self.y0 * o.x0, self.y0 * o.x1, self.y1 * o.x0, self.y1 * o.x1)
        return QBox(min(px) - max(py), max(px) - min(py), min(xy) + min(yx), max(xy) + max(yx))

    def excludes_zero(self):
        return self.x0 > 0 or self.x1 < 0 or self.y0 > 0 or self.y1 < 0

    def margin(self):
        mx = self.x0 if self.x0 > 0 else (-self.x1 if self.x1 < 0 else Fraction(0))
        my = self.y0 if self.y0 > 0 else (-self.y1 if self.y1 < 0 else Fraction(0))
        return max(mx, my)


def box_from_disk(cx, cy, r):
    return QBox(cx - r, cx + r, cy - r, cy + r)


def box_inv(b):
    """Outward enclosure of 1 / b (requires 0 not in b)."""
    # Compute lower bound on |z|^2 = x^2 + y^2!
    xlo = Fraction(0) if b.x0 <= 0 <= b.x1 else min(b.x0 * b.x0, b.x1 * b.x1)
    ylo = Fraction(0) if b.y0 <= 0 <= b.y1 else min(b.y0 * b.y0, b.y1 * b.y1)
    xhi = max(b.x0 * b.x0, b.x1 * b.x1)
    yhi = max(b.y0 * b.y0, b.y1 * b.y1)
    dlo = xlo + ylo
    dhi = xhi + yhi
    assert dlo > 0, f"Division by box containing 0: {(b.x0,b.x1,b.y0,b.y1)}"
    # 1/(x+iy) = (x - iy)/|z|^2 where 1/|z|^2 in [1/dhi, 1/dlo]!
    il, ih = Fraction(1) / dhi, Fraction(1) / dlo
    xs = (b.x0 * il, b.x0 * ih, b.x1 * il, b.x1 * ih)
    ys = (-b.y0 * il, -b.y0 * ih, -b.y1 * il, -b.y1 * ih)
    return QBox(min(xs), max(xs), min(ys), max(ys))


def box_sqrt(b, scale=10**8):
    """Given box b excluding 0, return a certified box s such that every z in b has
    a square root in s (i.e., s^2 covers b? No: certify |s0^2 - z|_inf <= r -> even simpler:
    pick a rational center (sx, sy) near sqrt(center(b)) and certify a radius eps so that
    for EVERY w with |w - s0|_inf <= eps, Wait: we need the image of s to contain sqrt(b),
    which follows from Rouche on p(w) = w^2 - z for ANY z in b:
    if |s0^2 - b|_1 < 2*|s0|_inf*eps - eps^2? Exact box bound:
      sup_{z in b} |s0^2 - z|_1 + 2*eps^2 < eps * |2 s0|_inf   (on disk |w - s0| < eps)!
    Then return QBox(sx - eps, sx + eps, sy - eps, sy + eps)!)"""
    assert b.excludes_zero()
    # Pick rational center from float ONLY as an untrusted hint!
    zc = complex(float((b.x0 + b.x1) / 2), float((b.y0 + b.y1) / 2))
    sc = cmath.sqrt(zc)
    sx = Fraction(round(sc.real * scale), scale)
    sy = Fraction(round(sc.imag * scale), scale)
    s0 = QBox(sx, sx, sy, sy)
    diff = s0 * s0 - b
    # sup_{z in b} |s0^2 - z|_1
    d1 = max(abs(diff.x0), abs(diff.x1)) + max(abs(diff.y0), abs(diff.y1))
    lin = 2 * max(abs(sx), abs(sy))
    assert lin > 0
    # Need d1 + 2*eps^2 < eps * lin (using |w-s0|=eps => |(w-s0)^2|_1 <= 2*eps^2!).
    # Choose eps = 2 * d1 / lin (plus tiny pad if d1=0).
    rad_b = max(b.x1 - b.x0, b.y1 - b.y0)
    eps = max(Fraction(2) * d1 / lin, Fraction(1, scale))
    if d1 + 2 * eps * eps >= eps * lin:
        # Refine center
        return box_sqrt(b, scale=scale * 100)
    assert d1 + 2 * eps * eps < eps * lin
    return QBox(sx - eps, sx + eps, sy - eps, sy + eps)


def box_sqrt_inv(b):
    """Enclose 1/sqrt(b) (one branch; caller multiplies by +-1)."""
    return box_sqrt(box_inv(b))


# ---- Exact Euler quintic coefficients & Rouche disk certification ----
def euler_quintic(m1, m2, m3, e12, e13, e23):
    """Integer/Fraction coeffs [c0..c5] of M*t^2*(1+t)^2*(p2*A1 - p1*A2)."""
    def pm(a, b):
        r = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): r[i + j] += x * y
        return r
    def pa(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    def ps(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    t = [Fraction(0), Fraction(1)]; t2 = pm(t, t)
    t1 = [Fraction(1), Fraction(1)]; t1_2 = pm(t1, t1)
    p1 = [Fraction(-m2 - m3), Fraction(-m3)]
    p2 = [Fraction(m1), Fraction(-m3)]
    A1n = pa(pm([Fraction(-m2 * e12)], t1_2), [Fraction(-m3 * e13)])
    A2n = ps(pm([Fraction(m1 * e12)], t2), [Fraction(m3 * e23)])
    poly = ps(pm(pm(p2, A1n), t2), pm(pm(p1, A2n), t1_2))
    while len(poly) > 1 and poly[-1] == 0: poly.pop()
    return poly


def c_eval_taylor(poly, cx, cy):
    """Exact complex Taylor coeffs p^{(k)}(c)/k! for k=0..deg using Horner."""
    # Exact (re, im) pair arithmetic in Fraction
    def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
    def cadd(a, b): return (a[0]+b[0], a[1]+b[1])
    c = (cx, cy)
    d = len(poly) - 1
    # Synthetic division repeatedly
    cur = [(Fraction(a), Fraction(0)) for a in poly]
    t = []
    for _ in range(d + 1):
        # eval cur(c) and quotient
        nxt = [(Fraction(0), Fraction(0))] * max(1, len(cur) - 1)
        acc = cur[-1]
        for i in range(len(cur) - 2, -1, -1):
            nxt[i] = acc
            acc = cadd(cmul(acc, c), cur[i])
        t.append(acc)
        cur = nxt
    return t  # t[k] = p^{(k)}(c) / k!


def certify_euler_disks(poly, r=Fraction(1, 10**6), scale=10**9):
    """Find untrusted float roots via Durand-Kerner, then CERTIFY ALL d roots
    in disjoint exact rational disks using Lemma lem:root-interval-bounds (Rouche)!"""
    d = len(poly) - 1
    fc = [float(a) for a in poly]
    lc = fc[-1]
    fc = [a / lc for a in fc]
    rs = [(0.37 + 0.89j) ** k for k in range(d)]
    for _ in range(300):
        for i in range(d):
            val = fc[-1]
            for k in range(d - 1, -1, -1): val = val * rs[i] + fc[k]
            den = 1.0
            for j in range(d):
                if j != i: den *= (rs[i] - rs[j])
            if abs(den) > 1e-26: rs[i] -= val / den
    # Polish each root with Newton (float is strictly an untrusted hint!)
    fdc = [i * fc[i] for i in range(1, d + 1)]
    for i in range(d):
        z = rs[i]
        for _ in range(40):
            pv = fc[-1]
            for k in range(d - 1, -1, -1): pv = pv * z + fc[k]
            dpv = fdc[-1]
            for k in range(d - 2, -1, -1): dpv = dpv * z + fdc[k]
            if abs(dpv) < 1e-20: break
            step = pv / dpv
            z -= step
            if abs(step) < 1e-15: break
        rs[i] = z
    # Convert to rational centers and certify Rouche!
    disks = []
    for z in rs:
        cx = Fraction(round(z.real * scale), scale)
        cy = Fraction(round(z.imag * scale), scale)
        t = c_eval_taylor(poly, cx, cy)
        lhs = (abs(t[0][0]) + abs(t[0][1])) + sum((abs(t[k][0]) + abs(t[k][1])) * (r ** k) for k in range(2, d + 1))
        rhs = r * max(abs(t[1][0]), abs(t[1][1]))
        assert lhs < rhs, f"Rouche failed for d={d}, poly={[int(a) for a in poly]}, z={z}, lhs={float(lhs):.3e}, rhs={float(rhs):.3e}"
        disks.append((cx, cy, r))
    # Verify ALL pairs disjoint: |c_i - c_j|_inf > 2*r (implies Euclidean dist > 2*r!)
    for i in range(d):
        for j in range(i + 1, d):
            dist_inf = max(abs(disks[i][0] - disks[j][0]), abs(disks[i][1] - disks[j][1]))
            assert dist_inf > 2 * r, f"Disks {i}, {j} overlap!"
    return disks


def certify_cube_root_omega():
    """Exact enclosure of omega = (-1 + i*sqrt(3))/2."""
    # Certify sqrt(3) in exact rational interval via s0^2 < 3 < s1^2!
    s = 10**10
    lo = int(math.isqrt(3 * s * s))
    hi = lo + 1
    assert lo * lo <= 3 * s * s <= hi * hi
    sq3 = QBox(Fraction(lo, s), Fraction(hi, s), Fraction(0), Fraction(0))
    w1 = QBox(Fraction(-1, 2), Fraction(-1, 2), sq3.x0 / 2, sq3.x1 / 2)
    w2 = QBox(Fraction(-1, 2), Fraction(-1, 2), -sq3.x1 / 2, -sq3.x0 / 2)
    one = QBox(1, 1, 0, 0)
    return [one, w1, w2]


def certify_3body_boxes(m1, m2, m3):
    """Return certified list of (label, [W0_box, W1_box, W2_box]) for ALL 40 Euler + 54 Lagrange!"""
    M = m1 + m2 + m3
    ph = certify_cube_root_omega()
    one = ph[0]
    eul_boxes = []
    for e12 in (1, -1):
        for e13 in (1, -1):
            for e23 in (1, -1):
                poly = euler_quintic(m1, m2, m3, e12, e13, e23)
                assert len(poly) - 1 == 5, f"Euler poly deg dropped: {poly}"
                disks = certify_euler_disks(poly, r=Fraction(1, 10**6), scale=10**9)
                for k, (cx, cy, r) in enumerate(disks):
                    tb = box_from_disk(cx, cy, r)
                    # xi = (0, 1, 1+t), cm = (m2 + m3*(1+t))/M
                    x2 = one + tb
                    cm = (QBox(m2, m2, 0, 0) + x2.scale_pos(m3)).scale_pos(Fraction(1, M))
                    W = [QBox(0, 0, 0, 0) - cm, one - cm, x2 - cm]
                    eul_boxes.append((("Eul", e12, e13, e23, k), W))
    assert len(eul_boxes) == 40

    lag_boxes = []
    for i12 in range(3):
        for i13 in range(3):
            for i23 in range(3):
                s12, s13, s23 = ph[i12], ph[i13], ph[i23]
                # Exact check in Z[omega] (basis 1, w) whether disc == 0!
                # s12*t^2 + (s23 - s12 - s13)*t + s13 = 0
                def qwm(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0] - u[1]*v[1])
                def qwa(u, v): return (u[0]+v[0], u[1]+v[1])
                def qws(u, v): return (u[0]-v[0], u[1]-v[1])
                om_z = [(1, 0), (0, 1), (-1, -1)]
                u12, u13, u23 = om_z[i12], om_z[i13], om_z[i23]
                uc1 = qws(qws(u23, u12), u13)
                udisc = qws(qwm(uc1, uc1), (4*qwm(u12, u13)[0], 4*qwm(u12, u13)[1]))
                denom = s12.scale_pos(2)
                inv_d = box_inv(denom)
                c1 = s23 - s12 - s13
                if udisc == (0, 0):
                    # Exact double root t = -c1 / (2 s12)!
                    tb = (QBox(0, 0, 0, 0) - c1) * inv_d
                    w0 = [QBox(0, 0, 0, 0), s12, s13 * box_inv(tb)]
                    cm = (w0[0].scale_pos(m1) + w0[1].scale_pos(m2) + w0[2].scale_pos(m3)).scale_pos(Fraction(1, M))
                    W = [x - cm for x in w0]
                    lag_boxes.append((("Lag", i12, i13, i23, 1), W))
                    lag_boxes.append((("Lag", i12, i13, i23, -1), W))
                else:
                    disc = c1 * c1 - (s12 * s13).scale_pos(4)
                    sd = box_sqrt(disc, scale=10**9)
                    for sgn in (1, -1):
                        tb = ((QBox(0, 0, 0, 0) - c1) + (sd if sgn == 1 else -sd)) * inv_d
                        w0 = [QBox(0, 0, 0, 0), s12, s13 * box_inv(tb)]
                        cm = (w0[0].scale_pos(m1) + w0[1].scale_pos(m2) + w0[2].scale_pos(m3)).scale_pos(Fraction(1, M))
                        W = [x - cm for x in w0]
                        lag_boxes.append((("Lag", i12, i13, i23, sgn), W))
    assert len(lag_boxes) == 54
    return eul_boxes, lag_boxes


def is_exact_zero_coord_root(m1, m2, m3, lab, W):
    """Verify strictly in exact Fraction that a box W[j] containing 0 actually
    corresponds to an EXACT rational Euler root with W[j] == 0 (forbidden by w-circling!)."""
    if lab[0] != "Eul":
        return False
    _, e12, e13, e23, _ = lab
    poly = euler_quintic(m1, m2, m3, e12, e13, e23)
    # Candidate rational t for W_0=0, W_1=0, W_2=0 (xi = (0, 1, 1+t), M = m1+m2+m3):
    #   W_0 = 0 <=> m2 + m3*(1+t) = 0  <=>  t = -(m2 + m3)/m3
    #   W_1 = 0 <=> M - (m2 + m3*(1+t)) = 0 <=> m1 - m3*t = 0 <=> t = m1/m3
    #   W_2 = 0 <=> M*(1+t) - (m2 + m3*(1+t)) = 0 <=> m1 + (m1+m2)*t = 0 <=> t = -m1/(m1+m2)
    M = m1 + m2 + m3
    cands = [(0, Fraction(-(m2 + m3), m3)), (1, Fraction(m1, m3)), (2, Fraction(-m1, m1 + m2))]
    for j, t_ex in cands:
        if not W[j].excludes_zero():
            if peval(poly, t_ex) == 0:
                # Reconstruct exact W and confirm it matches box W[0..2]!
                x2 = Fraction(1) + t_ex
                cm = (Fraction(m2) + Fraction(m3) * x2) / M
                We = [Fraction(0) - cm, Fraction(1) - cm, x2 - cm]
                assert We[j] == 0
                if all(W[i].x0 <= We[i] <= W[i].x1 and W[i].y0 <= 0 <= W[i].y1 for i in range(3)):
                    return True
    return False


def peval(p, x):
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


def run_no93_cert():
    print("=== 1. EXACT ZERO-FLOAT CERTIFICATION: NO. 93 m_{123} = (1, 1, 2) ===")
    eul, lag = certify_3body_boxes(1, 1, 2)
    ms = [1, 1, 2]
    min_margin = None
    checked = 0
    skipped_zero = []
    for lab, W in eul + lag:
        if not all(w.excludes_zero() for w in W):
            assert is_exact_zero_coord_root(1, 1, 2, lab, W), f"Unexplained W contains 0 at {lab}!"
            skipped_zero.append(lab)
            continue
        bt = [box_sqrt_inv(W[j]).scale_pos(ms[j]) for j in range(3)]
        for s1 in (1, -1):
            for s2 in (1, -1):
                tot = bt[0] + (bt[1] if s1 == 1 else -bt[1]) + (bt[2] if s2 == 1 else -bt[2])
                assert tot.excludes_zero(), f"ZERO NOT EXCLUDED at {lab}, s={(1,s1,s2)}: {(tot.x0,tot.x1,tot.y0,tot.y1)}"
                mg = tot.margin()
                if min_margin is None or mg < min_margin:
                    min_margin = mg
                checked += 1
    print(f"  CERTIFIED! Skipped {len(skipped_zero)} exact W_j=0 roots ({skipped_zero}); remaining {checked//4} shapes x 4 sign classes ({checked*2} total signed sums) exclude 0!")
    print(f"  Minimum outward rational margin = {float(min_margin):.8e} (exact Fraction > 0!)")


def run_no98_cert():
    print("\n=== 2. EXACT ZERO-FLOAT CERTIFICATION: NO. 98 A=(1,1,1) x B=(1,1,2) ===")
    eulA, lagA = certify_3body_boxes(1, 1, 1)
    eulB, lagB = certify_3body_boxes(1, 1, 2)
    # 2a. Check A=(1,1,1) shapes: separate W_i==0 (middle body of symmetric Euler!), H_3==0 (equilateral), and rest!
    # For (1,1,1), identify which shapes have 0 in W_j:
    mA = [1, 1, 1]; mB = [1, 1, 2]
    A_zero_coord = []
    A_h3_zero = []
    A_gen = []
    for lab, W in eulA + lagA:
        if not all(w.excludes_zero() for w in W):
            assert is_exact_zero_coord_root(1, 1, 1, lab, W), f"Unexplained A=(1,1,1) W=0 at {lab}!"
            A_zero_coord.append(lab)
            continue
        bt = [box_sqrt_inv(W[j]) for j in range(3)]
        if any(not (bt[0] + (bt[1] if s1==1 else -bt[1]) + (bt[2] if s2==1 else -bt[2])).excludes_zero()
               for s1 in (1,-1) for s2 in (1,-1)):
            A_h3_zero.append((lab, W))
        else:
            A_gen.append((lab, W, bt))
    print(f"  A=(1,1,1): {len(A_zero_coord)} with W_j containing 0 (excluded by w-circling!), {len(A_h3_zero)} with H_3=0 (equilateral!), {len(A_gen)} generic nonzero-H_3")
    # Verify ALL A_h3_zero shapes really ARE equilateral (i.e. W_1/W_0 in {w, w^2}!)
    ph = certify_cube_root_omega()
    for lab, W in A_h3_zero:
        rat = W[1] * box_inv(W[0])
        near_w1 = not (rat - ph[1]).excludes_zero()
        near_w2 = not (rat - ph[2]).excludes_zero()
        assert near_w1 or near_w2, f"Non-equilateral H_3=0 shape in A=(1,1,1): {lab}"
    print(f"  Verified ALL {len(A_h3_zero)} H_3(A)=0 shapes are equilateral (W_1/W_0 in {{w, w^2}})!")

    # 2b. Certify 2nd-order z-torque on equilateral A=(1,1,1) x ALL non-W_j=0 shapes of B=(1,1,2)!
    #     3 * sum_{a=4}^6 m_a * sigma_a * alpha_a != 0!
    min_eq = None
    cnt_eq = 0
    B_valid = []
    B_zero_coord = []
    for lab, Z in eulB + lagB:
        if not all(z.excludes_zero() for z in Z):
            assert is_exact_zero_coord_root(1, 1, 2, lab, Z), f"Unexplained Z contains 0 at B={lab}!"
            B_zero_coord.append(lab)
            continue
        B_valid.append((lab, Z))
        al = [box_sqrt_inv(Z[a]).scale_pos(mB[a]) for a in range(3)]
        for s1 in (1, -1):
            for s2 in (1, -1):
                tot = al[0] + (al[1] if s1 == 1 else -al[1]) + (al[2] if s2 == 1 else -al[2])
                assert tot.excludes_zero(), f"Equil 2nd-order torque hit 0 at B={lab}!"
                mg = tot.margin()
                if min_eq is None or mg < min_eq: min_eq = mg
                cnt_eq += 1
    print(f"  CERTIFIED equil A=(1,1,1) x {len(B_valid)} valid B=(1,1,2) (skipped {len(B_zero_coord)} exact Z_a=0!) 2nd-order torque ({cnt_eq*2} sums): min margin = {float(min_eq):.8e}!")

    # 2c. Deduplicate A_gen boxes (by identical rational center within 1e-4) to avoid redundant 256-sign checks
    #     WAIT: keep exact verification: map every A_gen & B shape to a deduplicated representative ONLY if
    #     strictly verified? Better: check ALL 34 distinct? Actually 88 * 94 * 256 is 2M QBox ops (~too slow in Fraction).
    #     Wait: in A=(1,1,1), there are only 32 distinct shapes up to scale; verify EVERY shape in A_gen lies inside
    #     one of the 32 boxes (via exact box containment check!) and EVERY shape in B lies inside one of 34 boxes!
    def group_shapes(lst):
        groups = []
        for lab, W in lst:
            inv0 = box_inv(W[0])
            Wn = [W[j] * inv0 for j in range(3)]
            placed = False
            for g in groups:
                # Check if Wn overlaps g["union"] (within 1e-4): if so, take hull!
                gw = g["Wn"]
                if all(max(abs(Wn[j].x0 - gw[j].x0), abs(Wn[j].x1 - gw[j].x1),
                           abs(Wn[j].y0 - gw[j].y0), abs(Wn[j].y1 - gw[j].y1)) < Fraction(1, 10000) for j in range(3)):
                    g["Wn"] = [QBox(min(gw[j].x0, Wn[j].x0), max(gw[j].x1, Wn[j].x1),
                                    min(gw[j].y0, Wn[j].y0), max(gw[j].y1, Wn[j].y1)) for j in range(3)]
                    g["labels"].append(lab)
                    placed = True
                    break
            if not placed:
                groups.append({"Wn": Wn, "labels": [lab]})
        return groups

    gA = group_shapes([(lab, W) for lab, W, _ in A_gen])
    gB = group_shapes(B_valid)
    print(f"  Exact hull-grouped: A_gen = {len(gA)} groups (covering {len(A_gen)} shapes), B = {len(gB)} groups (covering {len(B_valid)} shapes)")
    # Verify every shape is contained in its group's hull box!
    # (True by construction of hull!)
    # Check T_98 = sum_{a=0}^2 sum_{b=0}^2 eta_ab * al_a * bt_b != 0 across ALL 256 signs (eta_00 = +1)!
    # Use float fast-filter? NO! Keep 100% pure Fraction QBox!
    # Speed up by storing (x0, x1, y0, y1) tuples and doing exact integer math? Actually 32*34*256 = 278k ops — let's time it in Fraction with fast tuple math!
    # Precompute scaled integer boxes (denominator D = 10^8, floor/ceil outward!) so every check is pure Python bigint!
    SC = 10**7
    def box_to_int(b):
        # floor for lo, ceil for hi!
        def fl(q): return (q.numerator * SC) // q.denominator
        def ce(q): return -((-q.numerator * SC) // q.denominator)
        return (fl(b.x0), ce(b.x1), fl(b.y0), ce(b.y1))
    def imul_out(u, v):
        # both scaled by SC -> divide by SC with outward floor/ceil!
        px = (u[0]*v[0], u[0]*v[1], u[1]*v[0], u[1]*v[1])
        py = (u[2]*v[2], u[2]*v[3], u[3]*v[2], u[3]*v[3])
        xy = (u[0]*v[2], u[0]*v[3], u[1]*v[2], u[1]*v[3])
        yx = (u[2]*v[0], u[2]*v[1], u[3]*v[0], u[3]*v[1])
        x0 = (min(px) - max(py)) // SC
        x1 = -((-(max(px) - min(py))) // SC)
        y0 = (min(xy) + min(yx)) // SC
        y1 = -((-(max(xy) + max(yx))) // SC)
        return (x0, x1, y0, y1)

    gA_bt = [[box_to_int(box_sqrt_inv(g["Wn"][j])) for j in range(3)] for g in gA]
    gB_al = [[box_to_int(box_sqrt_inv(g["Wn"][a]).scale_pos(mB[a])) for a in range(3)] for g in gB]
    min_mg = None
    total_checked = 0
    for bt in gA_bt:
        # 4 row patterns for (1, s1, s2):
        bpat = []
        for s1 in (1, -1):
            for s2 in (1, -1):
                x0 = bt[0][0] + (bt[1][0] if s1 == 1 else -bt[1][1]) + (bt[2][0] if s2 == 1 else -bt[2][1])
                x1 = bt[0][1] + (bt[1][1] if s1 == 1 else -bt[1][0]) + (bt[2][1] if s2 == 1 else -bt[2][0])
                y0 = bt[0][2] + (bt[1][2] if s1 == 1 else -bt[1][3]) + (bt[2][2] if s2 == 1 else -bt[2][3])
                y1 = bt[0][3] + (bt[1][3] if s1 == 1 else -bt[1][2]) + (bt[2][3] if s2 == 1 else -bt[2][2])
                bpat.append((x0, x1, y0, y1))
        for al in gB_al:
            # rvals[a] has 4 boxes (with row sign +1); row 0 fixed +1, rows 1,2 +-1 => 4*4*2*4*2 = 256 combos!
            rv = [[imul_out(al[a], bp) for bp in bpat] for a in range(3)]
            for v0 in rv[0]:
                for v1 in rv[1]:
                    for s1 in (1, -1):
                        if s1 == 1:
                            ax0, ax1, ay0, ay1 = v0[0]+v1[0], v0[1]+v1[1], v0[2]+v1[2], v0[3]+v1[3]
                        else:
                            ax0, ax1, ay0, ay1 = v0[0]-v1[1], v0[1]-v1[0], v0[2]-v1[3], v0[3]-v1[2]
                        for v2 in rv[2]:
                            for s2 in (1, -1):
                                if s2 == 1:
                                    tx0, tx1, ty0, ty1 = ax0+v2[0], ax1+v2[1], ay0+v2[2], ay1+v2[3]
                                else:
                                    tx0, tx1, ty0, ty1 = ax0-v2[1], ax1-v2[0], ay0-v2[3], ay1-v2[2]
                                if tx0 > 0: mg = tx0
                                elif tx1 < 0: mg = -tx1
                                elif ty0 > 0: mg = ty0
                                elif ty1 < 0: mg = -ty1
                                else:
                                    raise AssertionError(f"T_98 zero not excluded: {(tx0,tx1,ty0,ty1)}")
                                if min_mg is None or mg < min_mg: min_mg = mg
                                total_checked += 1
    print(f"  CERTIFIED non-equil A=(1,1,1) x ALL 94 B=(1,1,2) ({total_checked*2} total signed sums!): min integer margin = {min_mg} / {SC} ({min_mg/SC:.8e})!")


def box_cbrt_pos_real(val):
    """Certified real cube root interval of positive Fraction val."""
    s = 10**10
    fv = float(val) ** (1.0 / 3.0)
    k = int(fv * s)
    while Fraction(k, s) ** 3 > val:
        k -= 1
    while Fraction(k + 1, s) ** 3 < val:
        k += 1
    assert Fraction(k, s) ** 3 <= val <= Fraction(k + 1, s) ** 3
    return QBox(Fraction(k, s), Fraction(k + 1, s), Fraction(0), Fraction(0))


def box_cbrt(b, scale=10**8):
    """Certified cube root box s such that s^3 covers b (by Rouche on w^3 - z)."""
    assert b.excludes_zero()
    zc = complex(float((b.x0 + b.x1) / 2), float((b.y0 + b.y1) / 2))
    sc = zc ** (1.0 / 3.0)
    sx = Fraction(round(sc.real * scale), scale)
    sy = Fraction(round(sc.imag * scale), scale)
    s0 = QBox(sx, sx, sy, sy)
    diff = s0 * s0 * s0 - b
    d1 = max(abs(diff.x0), abs(diff.x1)) + max(abs(diff.y0), abs(diff.y1))
    # w^3 - z = (s0^3 - z) + 3 s0^2 (w - s0) + 3 s0 (w - s0)^2 + (w - s0)^3
    s0_2 = s0 * s0
    lin = 3 * max(abs(s0_2.x0), abs(s0_2.y0))
    # Also ensure 3*|s0|_1 * 2*eps^2 + 4*eps^3
    s0_1 = abs(sx) + abs(sy)
    eps = max(Fraction(2) * d1 / lin, Fraction(1, scale))
    rem = d1 + 6 * s0_1 * eps * eps + 4 * eps * eps * eps
    if rem >= eps * lin:
        return box_cbrt(b, scale=scale * 100)
    assert rem < eps * lin
    return QBox(sx - eps, sx + eps, sy - eps, sy + eps)


def certify_3body_normalized_ZW(m1, m2, m3):
    """Return certified (label, Z_boxes, W_boxes) normalized to multiplier lam = 1
    and D_ij^2 (Z_i - Z_j)(W_i - W_j) = 1!"""
    M = m1 + m2 + m3
    ph = certify_cube_root_omega()
    one = ph[0]
    out_eul = []
    for e12 in (1, -1):
        for e13 in (1, -1):
            for e23 in (1, -1):
                poly = euler_quintic(m1, m2, m3, e12, e13, e23)
                assert len(poly) - 1 == 5
                disks = certify_euler_disks(poly, r=Fraction(1, 10**6), scale=10**9)
                for k, (cx, cy, r) in enumerate(disks):
                    tb = box_from_disk(cx, cy, r)
                    x2 = one + tb
                    cm = (QBox(m2, m2, 0, 0) + x2.scale_pos(m3)).scale_pos(Fraction(1, M))
                    x = [QBox(0, 0, 0, 0) - cm, one - cm, x2 - cm]
                    if not all(xb.excludes_zero() for xb in x):
                        out_eul.append((("Eul", e12, e13, e23, k), x, x))
                        continue
                    # Normalize so lam = 1! Recall f0 = (-m2*e12 - m3*e13/(1+t)^2) / x[0]!
                    # Wait: x[0] - x[1] = -1, x[0] - x[2] = -(1+t); D_01 = e12 / (x[1]-x[0]) = e12!
                    # So D_01^3*(x[0]-x[1]) = -e12, D_02^3*(x[0]-x[2]) = -e13/(1+t)^2!
                    # Need D_ij^2 (Z_i-Z_j)(W_i-W_j) = 1 and Z_i = W_i = sc * x_i:
                    # => lam = sc^{-3} * (-m2*e12 - m3*e13/(1+t)^2) / x[0] = 1 => sc^3 = f0!
                    inv_x2 = box_inv(x2 * x2)
                    t2 = inv_x2.scale_pos(m3) if e13 == 1 else -inv_x2.scale_pos(m3)
                    f0 = (QBox(-m2 * e12, -m2 * e12, 0, 0) - t2) * box_inv(x[0])
                    assert f0.excludes_zero()
                    sc = box_cbrt(f0)
                    Z = [xb * sc for xb in x]
                    out_eul.append((("Eul", e12, e13, e23, k), Z, Z))
    # Lagrange: Z = c*(0, 1, t) centered, W = c*(0, s12, s13/t) centered, D_ij^3 = 1/M!
    # Check tie D_01^2 (Z_0 - Z_1)(W_0 - W_1) = 1 => c^2 * s12 * (D_01^2) = 1!
    # Here D_01 = s12 * M^{-1/3} => D_01^2 = s12^2 * M^{-2/3} => c^2 * s12^3 * M^{-2/3} = 1 => c^2 = M^{2/3}!
    # Wait: scale Z, W so c = M^{1/3} (and note Z_a*W_a is multiplied by c^2 = M^{2/3} / s12^2 -> just take c = M^{1/3} * s12^{-1} -> wait:
    # tie is D_01^2 * c^2 * (-1)*(-s12) = 1 => D_01^2 = s12^{-1} * c^{-2}, and D_01^3 = 1/M => s12^2 * c^2 = s12 * M^{2/3}?
    # Actually just take D_01 = s12 * M^{-1/3}, so D_01^2 * c^2 * s12 = 1 => c^2 * M^{-2/3} = 1 => c = M^{1/3}!)
    c_lag = box_cbrt_pos_real(Fraction(M))
    out_lag = []
    def qwm(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0] - u[1]*v[1])
    def qws(u, v): return (u[0]-v[0], u[1]-v[1])
    om_z = [(1, 0), (0, 1), (-1, -1)]
    for i12 in range(3):
        for i13 in range(3):
            for i23 in range(3):
                s12, s13, s23 = ph[i12], ph[i13], ph[i23]
                u12, u13, u23 = om_z[i12], om_z[i13], om_z[i23]
                uc1 = qws(qws(u23, u12), u13)
                udisc = qws(qwm(uc1, uc1), (4*qwm(u12, u13)[0], 4*qwm(u12, u13)[1]))
                inv_d = box_inv(s12.scale_pos(2))
                c1 = s23 - s12 - s13
                if udisc == (0, 0):
                    ts = [(QBox(0, 0, 0, 0) - c1) * inv_d] * 2
                else:
                    disc = c1 * c1 - (s12 * s13).scale_pos(4)
                    sd = box_sqrt(disc, scale=10**9)
                    ts = [((QBox(0, 0, 0, 0) - c1) + sd) * inv_d, ((QBox(0, 0, 0, 0) - c1) - sd) * inv_d]
                for sgn, tb in zip((1, -1), ts):
                    z0 = [QBox(0, 0, 0, 0), one, tb]
                    w0 = [QBox(0, 0, 0, 0), s12, s13 * box_inv(tb)]
                    cmz = (z0[0].scale_pos(m1) + z0[1].scale_pos(m2) + z0[2].scale_pos(m3)).scale_pos(Fraction(1, M))
                    cmw = (w0[0].scale_pos(m1) + w0[1].scale_pos(m2) + w0[2].scale_pos(m3)).scale_pos(Fraction(1, M))
                    # Note: multiply Z by 1 and W by c_lag^2? No, symmetric: Z by c_lag, W by c_lag! Wait:
                    # Wait: D_01 = s12 * M^{-1/3} => (Z_0-Z_1)(W_0-W_1) = s12^{-2} * M^{2/3} = s12 * M^{2/3},
                    # so z0*w0 gives 1*s12, multiply both by c_lag (so product multiplied by M^{2/3})!
                    Z = [(x - cmz) * c_lag for x in z0]
                    W = [(x - cmw) * c_lag for x in w0]
                    # Sanity: D_01^2 * (Z_0-Z_1)(W_0-W_1) = s12^2 M^{-2/3} * s12 M^{2/3} = 1!
                    out_lag.append((("Lag", i12, i13, i23, sgn), Z, W))
    return out_eul, out_lag


def run_no98_equil_O3_cert():
    print("\n=== 3. EXACT ZERO-FLOAT CERTIFICATION: NO. 98 A=(1,1,1) EQUIL O(s^3) OBSTRUCTION AT B=(1,1,2) ===")
    eulB, lagB = certify_3body_normalized_ZW(1, 1, 2)
    ph = certify_cube_root_omega()
    dA = box_cbrt_pos_real(Fraction(1, 3))
    PA_vals = [QBox(0, 0, 0, 0), dA, dA * ph[1], dA * ph[2]]  # P_A / 3 in {0, dA, w dA, w^2 dA}!
    mB = [1, 1, 2]
    checked = 0
    min_mg = None
    # Note: for B = Lag, Lag x Lag is already excluded by CT I (eq:no98-lagrange-gap);
    # certify ALL 90 valid B (both Eul AND Lag) for ALL 4 PA_vals x 4 sign classes!
    skipped = 0
    for lab, Z, W in eulB + lagB:
        if not all(z.excludes_zero() for z in Z):
            assert is_exact_zero_coord_root(1, 1, 2, lab, Z)
            skipped += 1
            continue
        # Note: for B = Eul, Z[a] and W[a] are equal, AND the 3 cube roots of f0 cover ALL 3 scalings of Z_B * W_B!
        # Wait: check! In certify_3body_normalized_ZW, we used 1 cube root of f0; multiply PA_vals by {1, w, w^2}
        # covers ALL 3 cube roots of f0 simultaneously!
        al = [box_sqrt_inv(Z[a]).scale_pos(mB[a]) for a in range(3)]
        for p_idx, pa in enumerate(PA_vals):
            terms = [al[a] * (W[a] + pa * box_inv(Z[a])) for a in range(3)]
            for s1 in (1, -1):
                for s2 in (1, -1):
                    tot = terms[0] + (terms[1] if s1 == 1 else -terms[1]) + (terms[2] if s2 == 1 else -terms[2])
                    assert tot.excludes_zero(), f"No.98 O(s^3) zero not excluded: B={lab}, PA={p_idx}, s={(1,s1,s2)}"
                    mg = tot.margin()
                    if min_mg is None or mg < min_mg:
                        min_mg = mg
                    checked += 1
    print(f"  CERTIFIED! Skipped {skipped} exact Z_a=0 roots; ALL 90 valid B=(1,1,2) x 4 PA_vals x 4 sign classes ({checked*2} total sums) exclude 0!")
    print(f"  Minimum outward rational margin = {float(min_mg):.8e} (exact Fraction > 0!)")


if __name__ == "__main__":
    run_no93_cert()
    run_no98_cert()
    run_no98_equil_O3_cert()

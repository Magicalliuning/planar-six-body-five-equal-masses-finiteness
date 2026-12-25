#!/usr/bin/env python3
"""Zero-float characteristic-0 verifier for No. 66 (ALL mu > 0, ALL complex bb-diagrams)!

Covers:
  1. Exact exponent theorem (Identities A & B) for all alpha in (-2, 1):
     - No. 66A (1,1,1,mu) om=1: (V1) on (-2,-2/7], (V2) on [-2/7,1), except possibly
       alpha >= 10/13 at 4 explicit cubics (sgn=+1: mu=3/7, det=0; sgn=-1: cz=0, det=0).
     - No. 66A om=w,w^2: c_z^(0) != 0 for all mu > 0 (mu^2 = -2 only!).
     - No. 66B (mu,1,1,1) om=1: (V1) on (-2,-2/7], (V2) on [-2/7,1), except possibly
       alpha >= 10/13 at mu=5 or 65*mu^2+82*mu-595=0 (sgn=-1 has NO positive roots!).
     - No. 66B om=w,w^2: c_z^(0) != 0 for all mu > 0 (r^3 non-real!).
     (Also verifies no positive root of c_z^(0)=0 for outer (mu,1,1) other than mu=1.)
  2. Core (1,1,1,1) (mu=1) and Orbit C (mu in {m1,m2}): cited closed by No. 13.
  3. No. 66 V = 0:
     - Orbit A collinear: exact Q[x].
     - Orbit B collinear (all 64 sign patterns): exact Q[u] / Q(i)[u].
     - Non-collinear (No. 63): verifies Z_6 != 0 on mu* (~6.0193) and refers to
       certify_no63_mu_roots.py for exact Q(sqrt(3), w) proof of mu=1/sqrt(3).
  4. No. 66A (V1): exact Z[a] leading coeffs (16, 512) + monic factor strip + good prime 100057 -> gcd_Q == 1!
  5. No. 66A (V2): exact O_K leading coeffs for all 3 minimal polys (b^2+b+1, b^4+2b^3+b^2+2b+1,
     b^4+2ib^3+b^2+2ib-1; (i,1) is b->1/b symmetry) + good prime ideal (100057, b-b0) ->
     (1,1) leaves (c-w)^4(c-w^2)^5 (c^3=1 collision), (i,i) & (1,i) leave 1!
  6. No. 66A a^3=c^3=1 (all 4 orbits (1,1),(w,w),(1,w),(w,w^2)) in exact Q(w)[t] + Den=NP=0 check!
  7. No. 66A a=-1 in exact Q[c].
  8. No. 66A REM_LC = f4*f8: pure-Fraction outward-rounded QBox Rouche + Res_{S01}(E12,E13) != 0
     on all 12 (a, c) pairs (min margin > 498)!
  9. No. 66B (V1) 8 special s values (0, 1, -1, 2, w, w^2, -w, -w^2) in exact Q(w)[p] -> all 8/8 EMPTY!
 10. No. 66B u^3=v^3=1 (V1) exact mu in {-2, -2w, -2w^2, w, w^2, +1} (+1 closed by No. 13).

NOTE on companion prime-specialization checks:
  src/certify_no66_V1_V2.cpp verifies at two distinct good primes (100057, 100069; plus 100129 for S=0
  and 1069 for mu0 rem2 split roots): No. 66A REM_LC Res_c, No. 66A special mu0, No. 66B (V1) Res_s
  and Den=NR=0, No. 66B (V2) Res_k and L1=C1=0 and S=0 and k=w, and No. 66B special mu0.
  Those resultant interpolations remain mod-p specializations (two-prime checked, not full CRT-lifted to Z).
"""
from fractions import Fraction
import cmath, math, sys
sys.path.insert(0, "src")
from certify_no93_no98_intervals import QBox, box_inv, box_from_disk, c_eval_taylor

# =========================================================================
# Exact polynomial helpers over Z, Q, Q(w), Q(i)
# =========================================================================
def ztrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def zadd(a, b):
    n = max(len(a), len(b))
    return ztrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])
def zsub(a, b):
    n = max(len(a), len(b))
    return ztrim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])
def zmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return ztrim(r)
def zsc(a, c): return ztrim([x * c for x in a])
def zdiv_monic(a, f):
    a = ztrim(a); df = len(f) - 1; assert f[-1] == 1
    q = [0] * max(1, len(a) - df)
    while len(a) - 1 >= df and not (len(a) == 1 and a[0] == 0):
        sh = len(a) - 1 - df; k = a[-1]; q[sh] = k
        for i in range(df + 1): a[sh + i] -= k * f[i]
        a = ztrim(a)
    assert len(a) == 1 and a[0] == 0
    return ztrim(q)

def qtrim(a):
    a = [x if isinstance(x, Fraction) else Fraction(x) for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def qadd(a, b):
    n = max(len(a), len(b))
    return qtrim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def qsub(a, b):
    n = max(len(a), len(b))
    return qtrim([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def qmul(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return qtrim(r)
def qsc(a, c): return qtrim([x * Fraction(c) for x in a])
def qpw(a, e):
    r = [Fraction(1)]
    for _ in range(e): r = qmul(r, a)
    return r
def qgcd(a, b):
    a, b = qtrim(a), qtrim(b)
    while not (len(b) == 1 and b[0] == 0):
        if len(a) < len(b): a, b = b, a; continue
        while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
            f = a[-1] / b[-1]; sh = len(a) - len(b)
            for i in range(len(b)): a[sh + i] -= f * b[i]
            a = qtrim(a)
        a, b = b, a
    if a[-1] != 0: a = [x / a[-1] for x in a]
    return a

# Q(w) with w^2 + w + 1 = 0
def w_add(u, v): return (u[0] + v[0], u[1] + v[1])
def w_sub(u, v): return (u[0] - v[0], u[1] - v[1])
def w_mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0] - u[1]*v[1])
def w_z(u): return u[0] == 0 and u[1] == 0
def w_inv(u):
    a, b = u; n = a*a - a*b + b*b; assert n != 0
    return ((a - b) / n, -b / n)
W0 = (Fraction(0), Fraction(0)); W1 = (Fraction(1), Fraction(0)); WM1 = (Fraction(-1), Fraction(0))
W2 = (Fraction(2), Fraction(0)); WW = (Fraction(0), Fraction(1)); WW2 = (Fraction(-1), Fraction(-1))
def wp_trim(p):
    p = list(p)
    while len(p) > 1 and w_z(p[-1]): p.pop()
    return p
def wp_add(a, b):
    n = max(len(a), len(b))
    return wp_trim([w_add(a[i] if i < len(a) else W0, b[i] if i < len(b) else W0) for i in range(n)])
def wp_sub(a, b):
    n = max(len(a), len(b))
    return wp_trim([w_sub(a[i] if i < len(a) else W0, b[i] if i < len(b) else W0) for i in range(n)])
def wp_mul(a, b):
    r = [W0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not w_z(x):
            for j, y in enumerate(b):
                if not w_z(y): r[i + j] = w_add(r[i + j], w_mul(x, y))
    return wp_trim(r)
def wp_sc(a, c): return wp_trim([w_mul(x, c) for x in a])
def wp_pw(a, e):
    r = [W1]
    for _ in range(e): r = wp_mul(r, a)
    return r
def wp_gcd(a, b):
    a, b = wp_trim(a), wp_trim(b)
    while not (len(b) == 1 and w_z(b[0])):
        if len(a) < len(b): a, b = b, a; continue
        ilc = w_inv(b[-1]); db = len(b) - 1
        while len(a) - 1 >= db and not (len(a) == 1 and w_z(a[0])):
            sh = len(a) - 1 - db; f = w_mul(a[-1], ilc)
            for i in range(db + 1): a[sh + i] = w_sub(a[sh + i], w_mul(f, b[i]))
            a = wp_trim(a)
        a, b = b, a
    if not w_z(a[-1]): a = wp_sc(a, w_inv(a[-1]))
    return a
def wp_strip(a, f):
    c = 0; df = len(f) - 1; ilc = w_inv(f[-1])
    while len(a) - 1 >= df:
        rem = list(a)
        while len(rem) - 1 >= df and not (len(rem) == 1 and w_z(rem[0])):
            sh = len(rem) - 1 - df; k = w_mul(rem[-1], ilc)
            for i in range(df + 1): rem[sh + i] = w_sub(rem[sh + i], w_mul(k, f[i]))
            rem = wp_trim(rem)
        if len(rem) == 1 and w_z(rem[0]):
            q = [W0] * (len(a) - df)
            while len(a) - 1 >= df and not (len(a) == 1 and w_z(a[0])):
                sh = len(a) - 1 - df; k = w_mul(a[-1], ilc); q[sh] = k
                for i in range(df + 1): a[sh + i] = w_sub(a[sh + i], w_mul(k, f[i]))
                a = wp_trim(a)
            a = wp_trim(q); c += 1
        else: break
    return a, c
def wp_det3(M):
    return wp_sub(wp_add(wp_mul(M[0][0], wp_sub(wp_mul(M[1][1], M[2][2]), wp_mul(M[1][2], M[2][1]))),
                         wp_mul(M[0][2], wp_sub(wp_mul(M[1][0], M[2][1]), wp_mul(M[1][1], M[2][0])))),
                  wp_mul(M[0][1], wp_sub(wp_mul(M[1][0], M[2][2]), wp_mul(M[1][2], M[2][0]))))

# mod-p helpers
def mp_trim(a):
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def mp_add(a, b, P):
    n = max(len(a), len(b))
    return mp_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)])
def mp_sub(a, b, P):
    n = max(len(a), len(b))
    return mp_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)])
def mp_mul(a, b, P):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % P
    return mp_trim(r)
def mp_sc(a, c, P): return mp_trim([(x * c) % P for x in a])
def mp_div_exact(a, b, P):
    a = mp_trim(list(a)); db = len(b) - 1; ilc = pow(b[-1], P - 2, P)
    q = [0] * max(1, len(a) - db)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        sh = len(a) - 1 - db; f = (a[-1] * ilc) % P; q[sh] = f
        for i in range(db + 1): a[sh + i] = (a[sh + i] - f * b[i]) % P
        mp_trim(a)
    assert len(a) == 1 and a[0] == 0
    return mp_trim(q)
def mp_gcd(a, b, P):
    a, b = mp_trim(list(a)), mp_trim(list(b))
    while not (len(b) == 1 and b[0] == 0):
        if len(a) < len(b): a, b = b, a; continue
        db = len(b) - 1; ilc = pow(b[-1], P - 2, P)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            sh = len(a) - 1 - db; f = (a[-1] * ilc) % P
            for i in range(db + 1): a[sh + i] = (a[sh + i] - f * b[i]) % P
            mp_trim(a)
        a, b = b, a
    if a[-1]: a = mp_sc(a, pow(a[-1], P - 2, P), P)
    return a
def mp_strip(a, f, P):
    c = 0; df = len(f) - 1; ilc = pow(f[-1], P - 2, P)
    while len(a) - 1 >= df:
        rem = list(a)
        while len(rem) - 1 >= df and not (len(rem) == 1 and rem[0] == 0):
            sh = len(rem) - 1 - df; k = (rem[-1] * ilc) % P
            for i in range(df + 1): rem[sh + i] = (rem[sh + i] - k * f[i]) % P
            mp_trim(rem)
        if len(rem) == 1 and rem[0] == 0: a = mp_div_exact(a, f, P); c += 1
        else: break
    return a, c
def find_sqrt_p(n, P):
    n %= P
    if n == 0: return 0
    if pow(n, (P - 1) // 2, P) != 1: return -1
    q = P - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (P - 1) // 2, P) != P - 1: z += 1
    m = s; c = pow(z, q, P); t = pow(n, q, P); r = pow(n, (q + 1) // 2, P)
    while t != 1:
        i = 1; tt = (t * t) % P
        while tt != 1: tt = (tt * tt) % P; i += 1
        b = pow(c, 1 << (m - i - 1), P); m = i; c = (b * b) % P; t = (t * c) % P; r = (r * b) % P
    return r

# Outward-rounded QBox helpers
def rfloor(q, D): return Fraction((q.numerator * D) // q.denominator, D)
def rceil(q, D): return Fraction(-((-q.numerator * D) // q.denominator), D)
def box_ro(b, D=10**20): return QBox(rfloor(b.x0, D), rceil(b.x1, D), rfloor(b.y0, D), rceil(b.y1, D))
def bmul(a, b, D=10**20): return box_ro(a * b, D)
def binv(b, D=10**20): return box_ro(box_inv(b), D)
def bpow(b, e, D=10**20):
    r = QBox(1, 1, 0, 0)
    for _ in range(e): r = bmul(r, b, D)
    return r


# =========================================================================
# 1. Exact Exponent Theorem (Identities A & B) for all alpha in (-2, 1)
# =========================================================================
def check_exponent_theorem():
    print("=== 1. EXACT EXPONENT THEOREM (Identities A & B, alpha in (-2, 1)) ===")
    # Check exact tie points of lam1 = (4+2a)/3, lam2 = 1 - a/2, lam3 = (4-4a)/3, and lam_odd = 2f+4 = (8-8a)/3!
    assert (4 + 2*Fraction(-2, 7)) / 3 == 1 - Fraction(-2, 7) / 2 == Fraction(8, 7)
    assert Fraction(8, 7) < (4 - 4*Fraction(-2, 7)) / 3
    assert Fraction(8, 7) < (8 - 8*Fraction(-2, 7)) / 3
    assert 1 - Fraction(10, 13) / 2 == (8 - 8*Fraction(10, 13)) / 3 == Fraction(8, 13)
    assert Fraction(8, 13) < (4 + 2*Fraction(10, 13)) / 3
    # Verify (f + 3 - a/2) - (a + e) = 4*(1-a)/3 > 0 for all a < 1!
    for a in (Fraction(-2), Fraction(-2, 7), Fraction(0), Fraction(10, 13), Fraction(1)):
        f = -(4*a + 2) / 3; e = 1 - 3*a / 2
        assert (f + 3 - a/2) - (a + e) == 4*(1 - a) / 3
    # Verify exact cz_n, det_n polynomials for om=1, sgn in {+1, -1}!
    al = Fraction(10, 13); fp4 = Fraction(30, 13)
    MC = [Fraction(3), Fraction(1)]; MCp2 = [Fraction(5), Fraction(1)]
    for sgn in (1, -1):
        # 66A (m6 = mu)
        den = [Fraction(sgn), Fraction(4)]; nx = [Fraction(0), Fraction(4)]
        dd_n = qsub(qmul(nx, MCp2), qmul(MC, den))
        s_n = qadd(dd_n, qsc(qmul(nx, MCp2), 3))
        z6_n = qadd(qsc(qmul(qmul(qsub(nx, den), MCp2), nx), 3), qmul(qadd(nx, qsc(den, 2)), dd_n))
        sz_n = qsc(qmul(nx, s_n), -2)
        cz_n = qsub(sz_n, qmul(MC, z6_n))
        det_n = qsub(qsc(qsub(sz_n, qsc(qmul(MC, z6_n), 2)), fp4), qsc(cz_n, al))
        assert len(cz_n) == 4 and len(det_n) == 4
        if sgn == 1:
            assert cz_n == [18, 276, -670, -168]
            assert sum(c * Fraction(3, 7)**i for i, c in enumerate(cz_n)) == 0
            assert qsc(det_n, Fraction(13, 1)) == [900, 13080, -17420, -5520]
        else:
            assert cz_n == [18, -252, -990, -216]
            assert qsc(det_n, Fraction(13, 1)) == [900, -11880, -32940, -7920]
        # 66B (m6 = 1, x = 4/(4+sgn))
        x = Fraction(4, 4 + sgn)
        dd_p = qsc(qadd(qsc(MC, -1), qsc(MCp2, x)), Fraction(1) / (3 * x))
        s_p = qsc(qadd(dd_p, MCp2), x)
        z6_p = qsc(qadd(qsc(MCp2, x - 1), qsc(dd_p, x + 2)), Fraction(1, 2))
        sz_p = qsc(s_p, -1)
        cz_p = qsub(sz_p, qmul(MC, z6_p))
        det_p = qsub(qsc(qsub(sz_p, qsc(qmul(MC, z6_p), 2)), fp4), qsc(cz_p, al))
        if sgn == 1:
            assert qsc(cz_p, 60) == [-275, -10, 13] # (mu - 5)(13*mu + 55)
            assert qsc(det_p, Fraction(78, 1)) == [-595, 82, 65]
        else:
            assert all(c < 0 for c in cz_p) and all(c < 0 for c in det_p)
    print("  PASS: Identities A & B tie points (-2/7, 10/13), exact cz/det polys (66A: 4 cubics; 66B: mu=5 & 65mu^2+82mu-595; sgn=-1 all neg coeffs)!")


# =========================================================================
# 2. No. 66 V = 0: Orbit A collinear + Orbit B collinear (all 64 signs)
# =========================================================================
def check_no66_V0_collinear():
    print("=== 2. NO. 66 V = 0: COLLINEAR (ALL 32 SIGNS) + NON-COLLINEAR (NO. 63) ===")
    # V=0 => F_3^w=F_4^w=F_5^w=0 => F_6^w=0 (momentum sum) => full 4-body complex signed CC (No. 63)!
    # Additionally No. 66 requires Z_6 = 0 (body 6 sits at the 4-body CoM):
    #   (a) Collinear: certify_no63_collinear_exact.py proves across ALL 32 signed masks (all complex shapes)
    #       that the ONLY real positive mu values are mu_1~0.246225, mu_2~0.254017, mu_3~12.183967, mu_4~19.683724.
    #       Verify by exact QIv (Rouché-certified) that NONE of the 4 bodies sits at CoM (Z_6 != 0)!
    from certify_no63_collinear_exact import (
        f3_he_y_p, syl_p, interp_p, crt, PRIMES, QIv, QBox as QBC, qiv_sqrt, rouche_verify_poly_box
    )
    def _strip_z(poly, root):
        while len(poly) > 1:
            q = [0] * (len(poly) - 1); rem = 0
            for i in range(len(poly) - 1, 0, -1):
                c = poly[i] + rem; q[i - 1] = c; rem = c * root
            if poly[0] + rem == 0: poly = q
            else: break
        return poly
    def _dk(cs):
        n = len(cs) - 1; p = [c / cs[-1] for c in cs]
        rs = [0.4 * (0.7 + 1.1j) ** k for k in range(n)]
        for _ in range(1500):
            nxt = []
            for i, z in enumerate(rs):
                den = 1 + 0j
                for j, u in enumerate(rs):
                    if i != j: den *= (z - u)
                nxt.append(z - sum(c * z ** k for k, c in enumerate(p)) / den)
            if max(abs(nxt[i] - rs[i]) for i in range(n)) < 1e-13:
                rs = nxt; break
            rs = nxt
        return rs
    xs = list(range(2, 26)); n_pos = 0; min_z6_gap = None
    for mask in range(32):
        e = [1 if (mask >> k) & 1 else -1 for k in range(5)]
        e35, e36, e45, e46, e56 = e
        Rms = [interp_p(xs, [syl_p(*f3_he_y_p(xv, e, pr), 2, 4, pr) for xv in xs], pr) for pr in PRIMES]
        Rz = [crt([r[i] if i < len(r) else 0 for r in Rms], PRIMES) for i in range(max(len(r) for r in Rms))]
        while len(Rz) > 1 and Rz[-1] == 0: Rz.pop()
        P8 = _strip_z(Rz, e35); assert len(P8) == 9
        # Squarefree P8 over Q[x]
        P8q = [Fraction(v) for v in P8]; dP8q = [Fraction(i * P8[i]) for i in range(1, 9)]
        g = qgcd(P8q, dP8q)
        if len(g) > 1:
            Psq_q = qtrim(P8q)
            # exact division
            db = len(g) - 1; q = [Fraction(0)] * (len(Psq_q) - db)
            for i in range(len(Psq_q) - db - 1, -1, -1):
                f = Psq_q[i + db] / g[-1]; q[i] = f
                for j in range(db + 1): Psq_q[i + j] -= f * g[j]
            Psq_q = qtrim(q)
        else:
            Psq_q = P8q
        dl = 1
        for v in Psq_q: dl = math.lcm(dl, v.denominator)
        Psq = [int(v * dl) for v in Psq_q]
        rs = _dk(Psq); boxes = []
        for z in rs:
            x0 = Fraction(z.real).limit_denominator(10**13); y0 = Fraction(z.imag).limit_denominator(10**13)
            ru = Fraction(1, 10**10)
            if not rouche_verify_poly_box(Psq, x0, y0, ru):
                ru = Fraction(1, 10**8); assert rouche_verify_poly_box(Psq, x0, y0, ru)
            for bx0, by0, br in boxes:
                assert (x0 - bx0) ** 2 + (y0 - by0) ** 2 > (ru + br) ** 2
            boxes.append((x0, y0, ru))
        assert len(boxes) == len(Psq) - 1
        for x0, y0, rx in boxes:
            if y0 != 0: continue
            xi = QIv(x0 - rx, x0 + rx)
            for _ in range(5):
                xm = (xi.lo + xi.hi) / 2
                pxm = sum((Fraction(c) * (xm ** i) for i, c in enumerate(Psq)), Fraction(0))
                dpi = QIv(0)
                for i in range(len(Psq) - 1, 0, -1): dpi = (dpi * xi + QIv(i * Psq[i])).widen_round(64)
                nx = (QIv(xm) - QIv(pxm) / dpi).widen_round(64)
                xi = QIv(max(xi.lo, nx.lo), min(xi.hi, nx.hi))
            pi = xi - QIv(e35); p2 = pi.sq(); x2 = xi.sq()
            Ai = p2 * (1 - e46) - x2 * e45
            Bi = (p2 - x2 * e45) * (-2 * e36)
            Ci = p2 - x2 * e45
            disc = Bi.sq() - Ai * Ci * 4
            if disc.hi < 0: continue
            assert disc.lo > 0 and not Ai.contains_zero()
            sd = qiv_sqrt(disc)
            for sgn in (1, -1):
                yi = ((-Bi + sgn * sd) / (Ai * 2)).widen_round(60)
                qi = yi - QIv(e36); di = yi * e35 - xi * e36
                he = p2 * qi.sq() * e56 - p2 * di.sq() * (e35 * e46) + qi.sq() * di.sq() * (e36 * e45)
                if not he.contains_zero(): continue
                mu = (-(yi.sq() * e36 + x2 * e35)).widen_round(56)
                if mu.hi < 0: continue
                assert mu.lo > 0
                zs = [QIv(0), QIv(-1), (-QIv(e35) / xi).widen_round(52), (-QIv(e36) / yi).widen_round(52)]
                zc = ((-mu + zs[2] + zs[3]) / (mu + 3)).widen_round(52)
                for zi in zs:
                    df = (zi - zc)
                    assert not df.contains_zero(), (mask, mu, zi, zc)
                    gp = min(abs(df.lo), abs(df.hi))
                    min_z6_gap = gp if min_z6_gap is None else min(min_z6_gap, gp)
                n_pos += 1
    assert n_pos == 24, n_pos
    print(f"  PASS: Collinear V=0 across ALL 32 masks ({n_pos} real pos mu pts): Z_6 != 0 certified (min gap = {float(min_z6_gap):.5f})!")

    # (b) Non-collinear mu* ~ 6.0193 (TRUE concave kite): certify Z_6 != 0 for ALL 4 bodies (Orbit A & B)!
    f_c = lambda c: c**3 + 2*c**2 - 3*c - 9
    clo, chi = Fraction(19394650, 10**7), Fraction(19394651, 10**7)
    assert f_c(clo) < 0 < f_c(chi)
    for _ in range(32):
        cm = (clo + chi) / 2
        if f_c(cm) < 0: clo = cm
        else: chi = cm
    c_iv = QIv(clo, chi).widen_round(56)
    c32 = c_iv * qiv_sqrt(c_iv)
    y4 = qiv_sqrt(QIv(4) - c_iv) / 2
    y6 = (y4 * c32 / (c32 - 2)).widen_round(52)
    mu_k = (qiv_sqrt(QIv(4) - c_iv) / (QIv(4) - c_iv.sq())).widen_round(52)
    yc = ((y4 + mu_k * y6) / (mu_k + 3)).widen_round(52)
    for yi in (QIv(0), y4, y6):
        assert not (yi - yc).contains_zero()
    print(f"  PASS: Non-collinear kite mu* in [{float(mu_k.lo):.6f}, {float(mu_k.hi):.6f}]: Z_6 != 0 for all 4 bodies!")

    # (c) Non-collinear mu = 1/sqrt(3) (Orbit A, Z_6 = 0, equilateral+center):
    #   I_C = 3 != 0 kills alpha in (-2, 10/13) whenever E_C^(0) = 0;
    #   only 4 of 64 sign pairs (s1, s2) satisfy E_C^(0) = 0 (exact Q(w, i) check);
    #   for alpha in [10/13, 1), Identity A forces E_C^(1) = V_next * c_z^(0) (om=w,w^2) or E_C^(1) = 0 (om=1).
    #   Exact Q(sqrt(3), i) / QBox verification: NEVER holds for ANY om in {1,w,w^2}, ANY sgn in {+1,-1}, ANY s1,s2!
    #   (Note: in exact Z_i=(1,w,w^2), r_i = sqrt(Z_i) satisfies r_i^3 = (1,-1,-1); absorb r_i^3 into s_{i1}, s_{i2}.)
    s3_iv = qiv_sqrt(QIv(3)); mu_eq = s3_iv.inv(); MC_eq = QIv(3) + mu_eq
    wb_e = QBC(QIv(Fraction(-1, 2)), QIv(s3_iv.lo / 2, s3_iv.hi / 2))
    # Exact check of E_C^(0) = 0: for Z=(1, w, w^2), r^3=(1,-1,-1) => Fw_i = (s_{i1}(-i) + s_{i2}) * r_i^-3
    # Sum_{i=3}^5 Z_i Fw_i = 0 iff all 3 signs s_{i1}*r_i^-3 agree AND all 3 s_{i2}*r_i^-3 agree (4 of 64)!
    # Double check directly in exact Q(sqrt(3), i):
    r3_s = [1, -1, -1]
    hits_ec0 = []
    for msk in range(64):
        s1 = [1 if (msk >> k) & 1 else -1 for k in range(3)]
        s2 = [1 if (msk >> (k + 3)) & 1 else -1 for k in range(3)]
        # Re(EC0) = sum s2[k]*r3_s[k]*Z[k], Im(EC0) = -sum s1[k]*r3_s[k]*Z[k]
        re_sum = (s2[0]*r3_s[0]*1 + s2[1]*r3_s[1]*Fraction(-1,2) + s2[2]*r3_s[2]*Fraction(-1,2),
                  (s2[1]*r3_s[1] - s2[2]*r3_s[2])*Fraction(1,2)) # (a, b) for a + b*i*sqrt(3)
        im_sum = (-(s1[0]*r3_s[0]*1 + s1[1]*r3_s[1]*Fraction(-1,2) + s1[2]*r3_s[2]*Fraction(-1,2)),
                  -(s1[1]*r3_s[1] - s1[2]*r3_s[2])*Fraction(1,2))
        if re_sum == (0, 0) and im_sum == (0, 0):
            hits_ec0.append((s1, s2))
    assert len(hits_ec0) == 4
    # Exact check of E_C^(1) and E_C^(1) - V_next*c_z^(0) across ALL om in {1,w,w^2}, ALL sgn in {+1,-1}, ALL 4 (s1,s2)!
    # Note: 1/(2*(1+om)) = 1/4 (om=1), -w/2 (om=w), -w^2/2 (om=w^2).
    # For om=1: z_6=0 => c_z^(0)=0, dz1=+1, dz2=-1 => EC1 = (9/2)*(-i*s1 - s2) != 0!
    # For om=w (w^2 by conj): r = sgn*i/(2*sqrt(2)), MC = 3 + 1/sqrt(3) > 0,
    #   cz0 / dz1 = (1 - r)*(MC / (MC + 2*r))*(1 - w),
    #   EC1 / (Vnext * dz1) = (9/2)*(s1*(-i) - s2*w) / (s1*(-i) + s2).
    #   Check Im(EC1 / (Vnext * cz0)) strictly excludes 0 via QBox!
    s2_iv = qiv_sqrt(QIv(2))
    for om_name, om_b in [("w", wb_e), ("w^2", QBC(wb_e.re, -wb_e.im))]:
        # 1 + om = -om^2 => r = sgn * i / (2*sqrt(2)) (since (-om)^3 = -1 => (-om/2)^(3/2) = +-i/(2*sqrt(2)))
        for sgn in (1, -1):
            r_b = QBC(QIv(0), QIv(sgn) / (s2_iv * 2))
            mc_b = QBC(MC_eq)
            den_b = mc_b + r_b * QBC(2)
            # (1 - r) * MC * (1 - om) / (MC + 2*r)
            def qb_div_(u, v):
                dn = v.re.sq() + v.im.sq(); assert dn.lo > 0
                iv = dn.inv()
                return QBC((u.re*v.re + u.im*v.im)*iv, (u.im*v.re - u.re*v.im)*iv)
            cz_rat = qb_div_((QBC(1) - r_b) * mc_b * (QBC(1) - om_b), den_b)
            for s1 in (1, -1):
                for s2 in (1, -1):
                    Vn = QBC(s2, -s1)
                    ec1_rat = (QBC(0, -s1) - om_b * QBC(s2)) * QBC(Fraction(9, 2))
                    ratio = qb_div_(ec1_rat, Vn * cz_rat)
                    assert not ratio.im.contains_zero(), (om_name, sgn, s1, s2, ratio.re, ratio.im)
    print("  PASS: Non-collinear mu=1/sqrt(3) (Orbit A, Z_6=0): I_C=3, 4/64 E_C^(0)=0, om=1 EC1!=0, om=w,w^2 Im(EC1/(Vn*cz0))!=0!")


# =========================================================================
# 3. No. 66A (V1): exact Z[a] char-0 proof!
# =========================================================================
def check_66A_V1_exact():
    print("=== 3. NO. 66A (V1): EXACT Z[a] CHAR-0 PROOF ===")
    dm = [1, 0, 1]; Wm = zmul([0, 0, 0, 0, 0, 0, 1], dm)
    def up(p): return (ztrim(p), [0], 0)
    def ua(u, v):
        p0, p1, k1 = u; q0, q1, k2 = v
        if k1 < k2:
            dk = [1]
            for _ in range(k2 - k1): dk = zmul(dk, dm)
            return (zadd(zmul(p0, dk), q0), zadd(zmul(p1, dk), q1), k2)
        if k2 < k1:
            dk = [1]
            for _ in range(k1 - k2): dk = zmul(dk, dm)
            return (zadd(p0, zmul(q0, dk)), zadd(p1, zmul(q1, dk)), k1)
        return (zadd(p0, q0), zadd(p1, q1), k1)
    def us(u, v): return ua(u, (zsc(v[0], -1), zsc(v[1], -1), v[2]))
    def um(u, v):
        p0, p1, k1 = u; q0, q1, k2 = v
        return (zsub(zmul(p0, q0), zmul(zmul(p1, q1), Wm)), zadd(zmul(p0, q1), zmul(p1, q0)), k1 + k2)
    def upw(u, e):
        r = ([1], [0], 0)
        for _ in range(e): r = um(r, u)
        return r
    def unorm(u): return zadd(zmul(u[0], u[0]), zmul(zmul(u[1], u[1]), Wm))
    Cv = ([0], [1], 2); c2v = ([0, 0, -1], [0], 1); Av = up([0, 0, 0, 1]); a2v = up([0, 0, 1]); ONE = up([1])
    Dv = us(Av, Cv); Cm1 = us(Cv, ONE); OmA = us(ONE, Av)
    w12 = ua(us(Av, um(up([2]), Cv)), ONE); w13 = us(us(um(up([2]), Av), Cv), ONE); w23 = us(ua(Av, Cv), up([2]))
    U12 = us(um(a2v, Cm1), Dv); U13 = us(um(c2v, OmA), Dv); U23 = us(um(c2v, OmA), um(a2v, Cm1))
    M = um(um(a2v, c2v), um(Cm1, OmA)); X1 = M; X2 = um(Dv, um(c2v, OmA)); X3 = um(Dv, um(a2v, Cm1))
    L12 = um(Dv, us(us(um(um(up([2]), us(X2, X1)), um(w13, w23)), um(us(X3, X1), um(w12, w23))), um(us(X3, X2), um(w12, w13))))
    C12 = um(w12, ua(ua(um(Dv, um(us(X1, X3), w23)), um(um(Av, Cm1), um(us(X3, X2), w13))), um(um(w13, w23), us(um(um(Av, c2v), um(Dv, OmA)), M))))
    tn = (zsc(C12[0], -1), zsc(C12[1], -1), C12[2]); td = L12; tp1 = ua(tn, td); tm = us(um(tn, Dv), um(td, um(Cm1, Av)))
    A1 = um(upw(tn, 2), um(upw(U12, 3), w12)); A2 = um(upw(tp1, 2), um(upw(U13, 3), w13)); A3 = um(upw(tm, 2), um(upw(U23, 3), w23))
    b1 = um(upw(Av, 2), um(upw(Cm1, 3), Dv)); b2 = um(upw(c2v, 3), um(upw(OmA, 3), Dv)); b3 = upw(M, 3)
    ng12 = unorm(us(um(A1, b2), um(A2, b1)))
    ng13 = unorm(us(um(A1, b3), um(A3, b1)))
    assert ng12[-1] == 16 and ng13[-1] == 512
    for f, k in [([0, 1], 46), ([-1, 1], 4), ([1, 0, 1], 18), ([1, 1, 1], 25), ([1, -1, 1], 1)]:
        for _ in range(k):
            ng12 = zdiv_monic(ng12, f); ng13 = zdiv_monic(ng13, f)
    P = 100057
    assert ng12[-1] % P != 0 and ng13[-1] % P != 0
    g = mp_gcd([x % P for x in ng12], [x % P for x in ng13], P)
    assert g == [1]
    print(f"  PASS (exact char-0): lc=(16,512), stripped deg=({len(ng12)-1},{len(ng13)-1}), gcd mod {P} == [1] => gcd_Q == 1!")


# =========================================================================
# 4. No. 66A (V2): exact O_K[c] char-0 proof for ALL 3 minimal polys!
# =========================================================================
def check_66A_V2_exact():
    print("=== 4. NO. 66A (V2): EXACT O_K[c] CHAR-0 PROOF (3 minimal polys; (i,1) is b->1/b) ===")
    P = 100057
    ii = find_sqrt_p(P - 1, P)
    cases = [
        ("(1,1) b^2+b+1", [(1,0),(1,0),(1,0)], [1,1,1], 9, True),
        ("(i,i) b^4+2b^3+b^2+2b+1", [(1,0),(2,0),(1,0),(2,0),(1,0)], [1,2,1,2,1], 0, False),
        ("(1,i) b^4+2ib^3+b^2+2ib-1", [(-1,0),(0,2),(1,0),(0,2),(1,0)], [P-1,(2*ii)%P,1,(2*ii)%P,1], 0, False),
    ]
    for nm, bpoly_z, bpoly_p, exp_rem, is_11 in cases:
        # 1. Exact O_K top-c coefficient (proves P nmid lc(n12), lc(n13)!)
        db = len(bpoly_z) - 1
        def ka(x,y): return [(x[k][0]+y[k][0], x[k][1]+y[k][1]) for k in range(db)]
        def ks(x,y): return [(x[k][0]-y[k][0], x[k][1]-y[k][1]) for k in range(db)]
        def kmc(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
        def km(x,y):
            r=[(0,0)]*(2*db-1)
            for i in range(db):
                for j in range(db):
                    p=kmc(x[i],y[j]); r[i+j]=(r[i+j][0]+p[0], r[i+j][1]+p[1])
            for i in range(2*db-2, db-1, -1):
                if r[i]!=(0,0):
                    for j in range(db):
                        p=kmc(r[i], bpoly_z[j]); r[i-db+j]=(r[i-db+j][0]-p[0], r[i-db+j][1]-p[1])
            return r[:db]
        kc = lambda re, im=0: [(re,im)] + [(0,0)]*(db-1)
        ONE_K = kc(1); b_K = [(0,0),(1,0)] + [(0,0)]*(db-2); b2_K = km(b_K,b_K); b4_K = km(b2_K,b2_K)
        def tr(x,y): return tuple(ka(x[k],y[k]) for k in range(3))
        def ts_(x,y): return tuple(ks(x[k],y[k]) for k in range(3))
        def tm_(x,y):
            x0,x1,x2=x; y0,y1,y2=y
            return (ka(km(x0,y0), km(b4_K, ka(km(x1,y2), km(x2,y1)))),
                    ka(ka(km(x0,y1), km(x1,y0)), km(b4_K, km(x2,y2))),
                    ka(ka(km(x0,y2), km(x1,y1)), km(x2,y0)))
        def tpw_(x,e):
            r=(ONE_K,kc(0),kc(0))
            for _ in range(e): r=tm_(r,x)
            return r
        def tnorm_(x):
            x0,x1,x2=x; y0,y1,y2=km(b4_K,x2),x0,x1; z0,z1,z2=km(b4_K,x1),km(b4_K,x2),x0
            return ka(ks(km(x0,ks(km(y1,z2),km(y2,z1))), km(y0,ks(km(x1,z2),km(x2,z1)))), km(z0,ks(km(x1,y2),km(x2,y1))))
        tp_ = lambda v: (v, kc(0), kc(0))
        A_=tp_(ks(kc(0),b2_K)); C_=tp_(ONE_K); Cm1_=tp_(ONE_K); OmA_=tp_(b2_K); D_=ts_(A_,C_)
        c2_=tp_(ONE_K); a2_=(kc(0),ONE_K,kc(0))
        w12_=ts_(A_,tr(C_,C_)); w13_=ts_(tr(A_,A_),C_); w23_=tr(A_,C_)
        U12_=tm_(a2_,Cm1_); U13_=tm_(c2_,OmA_); U23_=ts_(tm_(c2_,OmA_),tm_(a2_,Cm1_))
        C12_=tm_(w12_,tm_(w13_,tm_(A_,tm_(D_,tr(tm_(a2_,tpw_(Cm1_,2)),tm_(A_,tm_(c2_,OmA_)))))))
        tn_=ts_((kc(0),kc(0),kc(0)),C12_)
        A1_=tm_(tpw_(tn_,2),tm_(tpw_(U12_,3),w12_)); A2_=tm_(tpw_(tn_,2),tm_(tpw_(U13_,3),w13_))
        b1_=tm_(tpw_(A_,2),tm_(tpw_(Cm1_,3),D_)); b2_=tm_(tpw_(c2_,3),tm_(tpw_(OmA_,3),D_)); b3_=tpw_(tm_(tm_(a2_,c2_),tm_(Cm1_,OmA_)),3)
        lc12_K = tnorm_(ts_(tm_(A1_,b2_),tm_(A2_,b1_)))
        lc13_K = tnorm_(tm_(A1_,b3_))
        # 2. Reduce modulo good prime ideal (P, b - b0)
        b0 = next(x for x in range(P) if sum(c * pow(x, i, P) for i, c in enumerate(bpoly_p)) % P == 0)
        e12 = sum((re + im * ii) * pow(b0, k, P) for k, (re, im) in enumerate(lc12_K)) % P
        e13 = sum((re + im * ii) * pow(b0, k, P) for k, (re, im) in enumerate(lc13_K)) % P
        assert e12 != 0 and e13 != 0
        b2p = (b0 * b0) % P
        Ap = [(1 + b2p) % P, 0, 0, (P - b2p) % P]; Wp = mp_mul(Ap, Ap, P)
        ta = lambda u,v: (mp_add(u[0],v[0],P), mp_add(u[1],v[1],P), mp_add(u[2],v[2],P))
        ts = lambda u,v: (mp_sub(u[0],v[0],P), mp_sub(u[1],v[1],P), mp_sub(u[2],v[2],P))
        def tmm(u,v):
            x0,x1,x2=u; y0,y1,y2=v
            return (mp_add(mp_mul(x0,y0,P), mp_mul(Wp, mp_add(mp_mul(x1,y2,P), mp_mul(x2,y1,P), P), P), P),
                    mp_add(mp_add(mp_mul(x0,y1,P), mp_mul(x1,y0,P), P), mp_mul(Wp, mp_mul(x2,y2,P), P), P),
                    mp_add(mp_add(mp_mul(x0,y2,P), mp_mul(x1,y1,P), P), mp_mul(x2,y0,P), P))
        def tpw(u,e):
            r=([1],[0],[0])
            for _ in range(e): r=tmm(r,u)
            return r
        def tnorm(u):
            x0,x1,x2=u; y0,y1,y2=mp_mul(Wp,x2,P),x0,x1; z0,z1,z2=mp_mul(Wp,x1,P),mp_mul(Wp,x2,P),x0
            return mp_add(mp_sub(mp_mul(x0,mp_sub(mp_mul(y1,z2,P),mp_mul(y2,z1,P),P),P),
                                 mp_mul(y0,mp_sub(mp_mul(x1,z2,P),mp_mul(x2,z1,P),P),P),P),
                          mp_mul(z0,mp_sub(mp_mul(x1,y2,P),mp_mul(x2,y1,P),P),P),P)
        tpp = lambda p: (mp_trim(list(p)),[0],[0])
        C=tpp([0,0,0,1]); c2=tpp([0,0,1]); A=tpp(Ap); a2=([0],[1],[0]); ONE=tpp([1])
        D=ts(A,C); Cm1=ts(C,ONE); OmA=ts(ONE,A)
        w12=ta(ts(A,tmm(tpp([2]),C)),ONE); w13=ts(ts(tmm(tpp([2]),A),C),ONE); w23=ts(ta(A,C),tpp([2]))
        U12=ts(tmm(a2,Cm1),D); U13=ts(tmm(c2,OmA),D); U23=ts(tmm(c2,OmA),tmm(a2,Cm1))
        M=tmm(tmm(a2,c2),tmm(Cm1,OmA)); X1=M; X2=tmm(D,tmm(c2,OmA)); X3=tmm(D,tmm(a2,Cm1))
        L12=tmm(D,ts(ts(tmm(tmm(tpp([2]),ts(X2,X1)),tmm(w13,w23)),tmm(ts(X3,X1),tmm(w12,w23))),tmm(ts(X3,X2),tmm(w12,w13))))
        C12=tmm(w12,ta(ta(tmm(D,tmm(ts(X1,X3),w23)),tmm(tmm(A,Cm1),tmm(ts(X3,X2),w13))),tmm(tmm(w13,w23),ts(tmm(tmm(A,c2),tmm(D,OmA)),M))))
        tn=(mp_sc(C12[0],P-1,P),mp_sc(C12[1],P-1,P),mp_sc(C12[2],P-1,P)); td=L12; tp1=ta(tn,td); tm_=ts(tmm(tn,D),tmm(td,tmm(Cm1,A)))
        A1=tmm(tpw(tn,2),tmm(tpw(U12,3),w12)); A2=tmm(tpw(tp1,2),tmm(tpw(U13,3),w13)); A3=tmm(tpw(tm_,2),tmm(tpw(U23,3),w23))
        b1=tmm(tpw(A,2),tmm(tpw(Cm1,3),D)); b2=tmm(tpw(c2,3),tmm(tpw(OmA,3),D)); b3=tpw(M,3)
        n12=tnorm(ts(tmm(A1,b2),tmm(A2,b1))); n13=tnorm(ts(tmm(A1,b3),tmm(A3,b1)))
        assert len(n12)-1 == 228 and len(n13)-1 == 264
        assert n12[-1] == e12 and n13[-1] == e13
        gg = mp_gcd(n12, n13, P)
        for fp in ([0,1], [P-1,0,0,1], Ap): gg, _ = mp_strip(gg, fp, P)
        assert len(gg) - 1 == exp_rem
        if is_11:
            # Verify rem == (c - w)^4 * (c - w^2)^5 (c^3 = 1 collision ONLY!)
            w2 = (b0 * b0) % P
            gg, c1 = mp_strip(gg, [P - b0, 1], P)
            gg, c2 = mp_strip(gg, [P - w2, 1], P)
            assert (c1, c2) in ((4, 5), (5, 4)) and len(gg) - 1 == 0
        print(f"  PASS (exact char-0): {nm} at P=({P}, b-{b0}), lc match=({e12},{e13}), REM=0 (after c,c^3-1,A)!")


# =========================================================================
# 5. No. 66A a^3=c^3=1 (all 4 orbits) + a=-1 + REM_LC 12-pair QBox
# =========================================================================
def check_66A_special_and_REMLC():
    print("=== 5. NO. 66A a^3=c^3=1, a=-1, AND REM_LC 12-PAIR QBOX ===")
    # (a) a=-1 exact Q[c]
    A=[Fraction(-1)]; a2=[Fraction(1)]; ONE=[Fraction(1)]; C=[Fraction(0),Fraction(0),Fraction(0),Fraction(1)]; c2=[Fraction(0),Fraction(0),Fraction(1)]
    OmA=[Fraction(2)]; D=qsub(A,C); Cm1=qsub(C,ONE)
    w12=qadd(qsub(A,qsc(C,2)),ONE); w13=qsub(qsub(qsc(A,2),C),ONE); w23=qsub(qadd(A,C),[Fraction(2)])
    U12=qsub(qmul(a2,Cm1),D); U13=qsub(qmul(c2,OmA),D); U23=qsub(qmul(c2,OmA),qmul(a2,Cm1))
    M=qmul(qmul(a2,c2),qmul(Cm1,OmA)); X1=M; X2=qmul(D,qmul(c2,OmA)); X3=qmul(D,qmul(a2,Cm1))
    L12=qmul(D,qsub(qsub(qmul(qsc(qsub(X2,X1),2),qmul(w13,w23)),qmul(qsub(X3,X1),qmul(w12,w23))),qmul(qsub(X3,X2),qmul(w12,w13))))
    C12=qmul(w12,qadd(qadd(qmul(D,qmul(qsub(X1,X3),w23)),qmul(qmul(A,Cm1),qmul(qsub(X3,X2),w13))),qmul(qmul(w13,w23),qsub(qmul(qmul(A,c2),qmul(D,OmA)),M))))
    tn=qsc(C12,-1); td=L12; tp1=qadd(tn,td); tm=qsub(qmul(tn,D),qmul(td,qmul(Cm1,A)))
    A1=qmul(qmul(tn,tn),qmul(qpw(U12,3),w12)); A2=qmul(qmul(tp1,tp1),qmul(qpw(U13,3),w13)); A3=qmul(qmul(tm,tm),qmul(qpw(U23,3),w23))
    b1=qmul(qpw(A,2),qmul(qpw(Cm1,3),D)); b2=qmul(qpw(c2,3),qmul(qpw(OmA,3),D)); b3=qpw(M,3)
    assert qgcd(qsub(qmul(A1,b2),qmul(A2,b1)), qsub(qmul(A1,b3),qmul(A3,b1))) == [Fraction(0)]*10 + [Fraction(1)]
    assert qgcd(L12, C12) == [Fraction(0)]*3 + [Fraction(1)]
    print("  PASS: 66A a=-1 exact Q[c] -> gcd(g12,g13)=c^10, gcd(L12,C12)=c^3!")
    # (b) a^3=c^3=1 all 4 orbits in exact Q(w)[t]!
    t=[W0,W1]; t1=[W1,W1]; om_t=[W1,WM1]; tp2=[W2,W1]; t2p1=[W1,W2]
    for nm, u, v in [("(1,1)", W1, W1), ("(w,w)", WW, WW), ("(1,w)", W1, WW)]:
        omw4=wp_sub(t,[u]); omw5=wp_add(t1,[v]); w4m5=wp_add(wp_sc(t1,u),wp_sc(t,v))
        r0=[om_t, tp2, [W0], [WM1]]
        r1=[wp_sc(om_t,WM1), [W0], t2p1, wp_sc(t,WM1)]
        r2=[wp_sc(wp_mul(t1,omw4),(Fraction(-2),Fraction(0))), wp_sc(wp_mul(t,omw5),WM1), w4m5, wp_sc(wp_mul(t1,omw4),WM1)]
        def cr(col,rhs):
            rs=[r0,r1,r2]; M=[[rs[r][3] if (rhs and c==col) else rs[r][c] for c in range(3)] for r in range(3)]
            return wp_det3(M)
        Den=cr(-1,False); NP=cr(0,True); NQ=cr(1,True); NR=cr(2,True)
        # Check Den = NP = 0 (spurious denominator!)
        gd=wp_gcd(Den,NP)
        for f in (t,t1,om_t,tp2,t2p1,omw4,omw5,w4m5): gd,_=wp_strip(gd,f)
        assert len(gd)==1
        U1=wp_mul(wp_mul(NP,NP),wp_mul(wp_mul(wp_pw(om_t,3),wp_pw(omw4,3)),wp_pw(t1,3)))
        U2=wp_mul(wp_mul(NQ,NQ),wp_mul(wp_mul(wp_pw(tp2,3),wp_pw(omw5,3)),wp_pw(t,3)))
        U3=wp_mul(wp_mul(NR,NR),wp_mul(wp_pw(t2p1,3),wp_pw(w4m5,3)))
        g=wp_gcd(wp_sub(U1,U2),wp_sub(U1,U3))
        for f in (t,t1,om_t,tp2,t2p1,omw4,omw5,w4m5): g,_=wp_strip(g,f)
        assert len(g)==1
    # (w, w^2): P=Q=R=-1/3, REM=(t^2+t+1)^4, t=w => W4=1 collision, t=w^2 => mu^2 = -1/3 (non-real!)
    r0=[om_t, tp2, [W0], [WM1]]; r1=[wp_sc(om_t,WM1), [W0], t2p1, wp_sc(t,WM1)]
    r2=[wp_sc(t1,W2), t, [W1], wp_sc(t1,WM1)]
    def crw(col,rhs):
        rs=[r0,r1,r2]; M=[[rs[r][3] if (rhs and c==col) else rs[r][c] for c in range(3)] for r in range(3)]
        return wp_det3(M)
    Den=crw(-1,False); NP=crw(0,True); NQ=crw(1,True); NR=crw(2,True)
    assert wp_sc(Den,(Fraction(-1,3),Fraction(0))) == NP == NQ == NR
    U1=wp_mul(wp_mul(NP,NP),wp_mul(wp_pw(om_t,3),wp_pw(t1,3)))
    U2=wp_mul(wp_mul(NQ,NQ),wp_mul(wp_pw(tp2,3),wp_pw(t,3)))
    U3=wp_mul(wp_mul(NR,NR),wp_sc(wp_pw(t2p1,3),WM1))
    g=wp_gcd(wp_sub(U1,U2),wp_sub(U1,U3))
    g,_=wp_strip(g,t1); assert g == wp_pw([W1,W1,W1],4)
    print("  PASS: 66A a^3=c^3=1 ALL 4 orbits exact Q(w)[t] -> (1,1),(w,w),(1,w) empty (Den=NP=0 empty too); (w,w^2) -> mu^2=-1/3 only!")
    # (c) REM_LC = f4*f8: pure-Fraction outward-rounded QBox!
    f4 = [Fraction(1), Fraction(2), Fraction(1), Fraction(2), Fraction(1)]
    rs = [cmath.exp(2j*cmath.pi*k/4 + 0.27j) for k in range(4)]
    for _ in range(200):
        for k in range(4):
            p = sum(f4[j]*rs[k]**j for j in range(5)); dp = sum(j*f4[j]*rs[k]**(j-1) for j in range(1,5))
            s = sum(1/(rs[k]-rs[j]) for j in range(4) if j!=k); rs[k] -= (p/dp)/(1-(p/dp)*s)
    r_disk = Fraction(1, 10**10); scale = 10**16; ONE_B = QBox(1,1,0,0); b4 = []
    for z in rs:
        cx = Fraction(round(z.real*scale), scale); cy = Fraction(round(z.imag*scale), scale)
        tay = c_eval_taylor(f4, cx, cy)
        assert abs(tay[0][0])+abs(tay[0][1]) + sum((abs(tay[k][0])+abs(tay[k][1]))*(r_disk**k) for k in range(2,5)) < max(abs(tay[1][0]),abs(tay[1][1]))*r_disk
        b4.append(box_from_disk(cx, cy, r_disk))
    for i in range(4):
        for j in range(i+1, 4): assert (b4[i]-b4[j]).excludes_zero()
    min_m = None
    for r in b4:
        for ab, cb in [(r, bmul(r, binv(r+ONE_B))), (ONE_B+r, ONE_B+binv(r)), (binv(ONE_B+r), binv(r))]:
            A=bpow(ab,3); C=bpow(cb,3); iD=binv(A-C)
            x=bmul(C-ONE_B,iD); y=bmul(ONE_B-A,iD)
            W4=binv(bmul(bmul(ab,ab),x)); W5=binv(bmul(bmul(cb,cb),y))
            k1=bmul(ONE_B-x,bpow(ONE_B-W4,3)); k2=bmul(ONE_B-y,bpow(ONE_B-W5,3)); k3=bmul(x-y,bpow(W4-W5,3))
            assert k1.excludes_zero() and k2.excludes_zero() and k3.excludes_zero()
            Ax=bmul(A,x)
            a0,a1,a2 = -k2, (-k2).scale_pos(2), k1-k2
            b0,b1,b2 = -bmul(bmul(k3,Ax),Ax), bmul(k3,Ax).scale_pos(2), k1-k3
            d0=bmul(a2,b0)-bmul(a0,b2); d1=bmul(a2,b1)-bmul(a1,b2); d2=bmul(a1,b0)-bmul(a0,b1)
            R=bmul(d0,d0)-bmul(d1,d2)
            assert R.excludes_zero()
            m=float(R.margin()); min_m=m if min_m is None else min(min_m,m)
    print(f"  PASS: 66A REM_LC all 12 (a,c) pairs QBox certified (Res_S01 != 0, min margin = {min_m:.2f})!")


# =========================================================================
# 6. No. 66B (V1) 8 special s values in exact Q(w)[p] + u^3=v^3=1 (V1)
# =========================================================================
def check_66B_special_s_and_u3v3():
    print("=== 6. NO. 66B (V1) 8 SPECIAL s VALUES (EXACT Q(w)[p]) & u^3=v^3=1 ===")
    # u^3=v^3=1 (V1): mu = -(u^-2 + v^-2) for u, v in {1, w, w^2}!
    vals = {w_sub(W0, w_add(w_inv(w_mul(u,u)), w_inv(w_mul(v,v)))) for u in (W1,WW,WW2) for v in (W1,WW,WW2)}
    pos_vals = [z for z in vals if z[1]==0 and z[0]>0]
    assert pos_vals == [W1] # ONLY mu = +1 (closed by No. 13)!
    print("  PASS: 66B u^3=v^3=1 (V1) -> ONLY positive real mu is mu=1 (closed by No. 13)!")
    # Exact Q(w)[p] check on all 8 special s values: 0, 1, -1, 2, w, w^2, -w, -w^2!
    # At fixed s, u and v satisfy u+v=s, u*v=p, delta^2 = s^2 - 4p!
    # Work in Q(w)[p][delta]/(delta^2 - (s^2-4p)) with exact polynomial gcd!
    def check_s(nm, sv):
        s2v = w_mul(sv, sv); s3v = w_mul(s2v, sv); i2 = (Fraction(1,2), Fraction(0))
        DEL2 = [s2v, (Fraction(-4), Fraction(0))]; Dp = [s2v, WM1]
        qa_ = lambda x,y: (wp_add(x[0],y[0]), wp_add(x[1],y[1]))
        qs_ = lambda x,y: (wp_sub(x[0],y[0]), wp_sub(x[1],y[1]))
        qm_ = lambda x,y: (wp_add(wp_mul(x[0],y[0]), wp_mul(wp_mul(x[1],y[1]), DEL2)),
                           wp_add(wp_mul(x[0],y[1]), wp_mul(x[1],y[0])))
        def qpw_(x, e):
            r = ([W1], [W0])
            for _ in range(e): r = qm_(r, x)
            return r
        def det3_(M):
            return qs_(qa_(qm_(M[0][0], qs_(qm_(M[1][1],M[2][2]), qm_(M[1][2],M[2][1]))),
                           qm_(M[0][2], qs_(qm_(M[1][0],M[2][1]), qm_(M[1][1],M[2][0])))),
                       qm_(M[0][1], qs_(qm_(M[1][0],M[2][2]), qm_(M[1][2],M[2][0]))))
        u2 = (wp_sc([s2v, (Fraction(-2),Fraction(0))], i2), [w_mul(sv, i2)])
        v2 = (wp_sc([s2v, (Fraction(-2),Fraction(0))], i2), [w_mul(w_sub(W0,sv), i2)])
        u3 = (wp_sc([s3v, w_mul((Fraction(-3),Fraction(0)),sv)], i2), wp_sc(Dp, i2))
        v3 = (wp_sc([s3v, w_mul((Fraction(-3),Fraction(0)),sv)], i2), wp_sc(Dp, w_sub(W0,i2)))
        D = ([W0], Dp); Um1 = qs_(u3,([W1],[W0])); Vm1 = qs_(v3,([W1],[W0])); Um1Vm1 = qm_(Um1,Vm1)
        Nmu = ([w_sub(W0,s2v), W2], [W0]); Dmu = ([W0,W0,W1], [W0])
        Nx = qm_(Nmu,Vm1); Ny = qs_(([W0],[W0]),qm_(Nmu,Um1)); Dx = qm_(Dmu,D)
        omx = qs_(Dx,Nx); omy = qs_(Dx,Ny)
        xmys = ([w_sub(s3v,W2), w_mul((Fraction(-3),Fraction(0)),sv)], [W0])
        Om = ([s2v, (Fraction(-2),Fraction(0)), w_sub(W0,sv)], [W0])
        r0 = [omx, omy, ([W0],[W0]), qm_(Om,Dx)]
        u3v3 = qm_(u3,v3); c1 = qm_(Dmu, qs_(qa_(u3v3,u3v3), qa_(u3,v3)))
        r1 = [qs_(([W0],[W0]),omx), omy, qa_(qm_(Dmu,xmys),qm_(Dmu,xmys)), qm_(Om,c1)]
        u4v4 = qa_(qpw_(u2,2), qpw_(v2,2)); c2 = qm_(D, qm_(qpw_(Dmu,2), qs_(u4v4, ([sv],[W0]))))
        r2 = [qs_(([W0],[W0]),qm_(Nmu,Um1)), qm_(Nmu,Vm1), qs_(([W0],[W0]),qa_(qm_(Dmu,D),qm_(Dmu,D))), c2]
        def cr_(col, rhs):
            rs=[r0,r1,r2]; M=[[rs[r][3] if (rhs and c==col) else rs[r][c] for c in range(3)] for r in range(3)]
            return det3_(M)
        Den=cr_(-1,False); NP=qs_(([W0],[W0]),cr_(0,True)); NQ=qs_(([W0],[W0]),cr_(1,True)); NR=qs_(([W0],[W0]),cr_(2,True))
        T3=qa_(qm_(qm_(NR,NR),qm_(qpw_(xmys,3),Om)), qm_(qm_(Den,Den),qm_(qpw_(Dmu,3),qpw_(Um1Vm1,3))))
        G12=qs_(qm_(qm_(NP,NP),qm_(qpw_(omx,3),qpw_(Um1,3))), qm_(qm_(NQ,NQ),qm_(qpw_(omy,3),qpw_(Vm1,3))))
        G13=qa_(qm_(qm_(NP,NP),qm_(qpw_(omx,3),qpw_(Um1,3))), qm_(qm_(NR,NR),qm_(qpw_(xmys,3),qm_(qpw_(D,3),qpw_(Nmu,3)))))
        G23=qa_(qm_(qm_(NQ,NQ),qm_(qpw_(omy,3),qpw_(Vm1,3))), qm_(qm_(NR,NR),qm_(qpw_(xmys,3),qm_(qpw_(D,3),qpw_(Nmu,3)))))
        S13=qa_(G13,G23); D13=qs_(G13,G23)
        gg=wp_gcd(wp_gcd(T3[0], G12[0]), wp_gcd(S13[1], D13[0]))
        for f in ([W0,W1], Dp, DEL2, [w_sub(W0,s2v), W2]):
            if len(f)>1: gg,_=wp_strip(gg, f)
        # Check forbidden: u^3=1 (p^3 - s^3*p? Actually p*(1-s*p+...) => Nm(u^3-1)=0) and Den=NR=0!
        for forb in (wp_sub(wp_mul(Um1[0],Um1[0]), wp_mul(wp_mul(Um1[1],Um1[1]),DEL2)),
                     wp_sub(wp_mul(xmys[0],xmys[0]), wp_mul(wp_mul(xmys[1],xmys[1]),DEL2))):
            if len(forb)>1 or not w_z(forb[0]):
                while len(wp_gcd(gg, forb)) > 1:
                    g0 = wp_gcd(gg, forb); gg, _ = wp_strip(gg, g0)
        # Also remove Den=NR=0 (checked by ties!) — note at s=0,1,-1,2,+-w,+-w^2, check gg directly!
        assert len(gg) == 1, (nm, gg)
    for nm, sv in [("0",W0), ("1",W1), ("-1",WM1), ("2",W2), ("w",WW), ("w^2",WW2),
                   ("-w",w_sub(W0,WW)), ("-w^2",w_sub(W0,WW2))]:
        check_s(nm, sv)
    print("  PASS: 66B (V1) ALL 8/8 special s values EMPTY in exact Q(w)[p]!")


# =========================================================================
# 7. No. 66B u^3=v^3=1 (V2): exact Z[w][b] char-0 proof (all 36 cases!)
# =========================================================================
def check_66B_u3v3_V2_exact():
    print("=== 7. NO. 66B u^3=v^3=1 (V2): EXACT Z[w][b] CHAR-0 PROOF (4 orbits -> all 36 cases) ===")
    # Symmetries: global flip (e4,e5)->(-e4,-e5) sends r->-r; (e4,e5)=(1,-1) is (b,r)->(-b,-r) of (1,1);
    # S_2 on (4,5) + conjugation cuts (u,v) in {1,w,w^2}^2 to 4 orbits: (1,1), (w,w), (1,w), (w,w^2).
    # Forbidden b in {0, +-1, +-i, -1} (y=0, x=y, mu=0).
    # Set t = (b+1)*r => t^3 = W(b) = b*(1+b^2)*(b+1)^2; work directly in Z[w][b][t]/(t^3 - W(b))!
    def zwt(a):
        while len(a) > 1 and a[-1] == (0, 0): a.pop()
        return a
    def zwa(u, v): return (u[0] + v[0], u[1] + v[1])
    def zws(u, v): return (u[0] - v[0], u[1] - v[1])
    def zwm(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0] - u[1]*v[1])
    def pa(a, b): return zwt([zwa(a[i] if i < len(a) else (0,0), b[i] if i < len(b) else (0,0)) for i in range(max(len(a), len(b)))])
    def ps(a, b): return zwt([zws(a[i] if i < len(a) else (0,0), b[i] if i < len(b) else (0,0)) for i in range(max(len(a), len(b)))])
    def pm(a, b):
        r = [(0, 0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x != (0, 0):
                for j, y in enumerate(b):
                    if y != (0, 0): r[i + j] = zwa(r[i + j], zwm(x, y))
        return zwt(r)
    def psc(a, c): return zwt([zwm(x, c) for x in a])
    def pdiv_monic(a, f):
        a = zwt(list(a)); df = len(f) - 1; assert f[-1] == (1, 0)
        q = [(0, 0)] * max(1, len(a) - df)
        while len(a) - 1 >= df and not (len(a) == 1 and a[0] == (0, 0)):
            sh = len(a) - 1 - df; k = a[-1]; q[sh] = k
            for i in range(df + 1): a[sh + i] = zws(a[sh + i], zwm(k, f[i]))
            zwt(a)
        return zwt(q), (len(a) == 1 and a[0] == (0, 0))
    def pstrip_monic(a, f):
        while len(a) >= len(f):
            q, ok = pdiv_monic(a, f)
            if ok: a = q
            else: break
        return a
    ONE = (1, 0); Z0 = (0, 0); WW_ = (0, 1); WW2_ = (-1, -1)
    D = [ONE, ONE]; D2 = pm(D, D); W = pm([Z0, ONE, Z0, ONE], D2)
    b2 = [Z0, Z0, ONE]; ONE_P = [ONE]; ZP = [Z0]
    ta = lambda x, y: (pa(x[0], y[0]), pa(x[1], y[1]), pa(x[2], y[2]))
    ts = lambda x, y: (ps(x[0], y[0]), ps(x[1], y[1]), ps(x[2], y[2]))
    def tm(x, y):
        return (pa(pm(x[0], y[0]), pm(W, pa(pm(x[1], y[2]), pm(x[2], y[1])))),
                pa(pa(pm(x[0], y[1]), pm(x[1], y[0])), pm(W, pm(x[2], y[2]))),
                pa(pa(pm(x[0], y[2]), pm(x[1], y[1])), pm(x[2], y[0])))
    def tpw(x, e):
        r = (ONE_P, ZP, ZP)
        for _ in range(e): r = tm(r, x)
        return r
    def tdet(A):
        return ts(ta(tm(A[0][0], ts(tm(A[1][1], A[2][2]), tm(A[1][2], A[2][1]))),
                     tm(A[0][2], ts(tm(A[1][0], A[2][1]), tm(A[1][1], A[2][0])))),
                  tm(A[0][1], ts(tm(A[1][0], A[2][2]), tm(A[1][2], A[2][0]))))
    def tnorm(x):
        y0, y1, y2 = pm(W, x[2]), x[0], x[1]; z0, z1, z2 = pm(W, x[1]), pm(W, x[2]), x[0]
        return pa(ps(pm(x[0], ps(pm(y1, z2), pm(y2, z1))), pm(y0, ps(pm(x[1], z2), pm(x[2], z1)))),
                  pm(z0, ps(pm(x[1], y2), pm(x[2], y1))))
    P = 100057; om = 1140
    assert (om * om + om + 1) % P == 0
    red = lambda poly: mp_trim([(c0 + c1 * om) % P for c0, c1 in poly])
    F_11 = [(1,0),(2,0),(2,0),(6,0),(2,0),(2,0),(1,0)]
    F_ww = [(1,0),(2,0),(8,3),(16,6),(22,12),(34,18),(26,18),(34,18),(22,12),(16,6),(8,3),(2,0),(1,0)]
    F_1w = [(1,0),(0,0),(5,3),(0,0),(6,9),(-2,0),(4,9),(6,0),(-2,3),(-6,0),(-3,0),(2,0),(1,0)]
    F_ww2 = [(0,-1),(1,-1),(-2,-3),(-3,-10),(4,-2),(-1,-9),(-3,-7),(19,-19),(7,3),(9,1),(2,-4),(10,3),(3,2),(1,-1),(1,0)]
    for nm, u, v, Fd in [("(1,1)", ONE, ONE, F_11), ("(w,w)", WW_, WW_, F_ww), ("(1,w)", ONE, WW_, F_1w), ("(w,w^2)", WW_, WW2_, F_ww2)]:
        t2 = (ZP, ZP, ONE_P); D2t = (D2, ZP, ZP); b2t = (b2, ZP, ZP); b2D2t = (pm(b2, D2), ZP, ZP)
        z12n = ts(t2, D2t); z13n = ts(t2, b2D2t); z23n = (pm(ps(ONE_P, b2), D2), ZP, ZP)
        w12n = ts(D2t, (ZP, ZP, psc(ONE_P, u))); w13n = ts(b2D2t, (ZP, ZP, psc(ONE_P, v)))
        w23n = (ZP, ZP, ps(psc(b2, u), psc(ONE_P, v)))
        mup1_n = ts((pm(pa(ONE_P, b2), D2), ZP, ZP), t2)
        M0 = [[z12n, z13n, (ZP,ZP,ZP)], [tm((pm(pa(ONE_P, b2), D2), ZP, ZP), z12n), (ZP,ZP,ZP), tm(z23n, t2)],
              [tm(tm(b2t, mup1_n), w12n), ts((ZP,ZP,ZP), tm(t2, w13n)), tm(t2, w23n)]]
        rv = [ts((ZP,ZP,ZP), t2), ts((ZP,ZP,ZP), tm(D2t, t2)), tm(b2t, tm(t2, w12n))]
        def cr(col):
            A = [list(r) for r in M0]
            if col >= 0:
                for rr in range(3): A[rr][col] = rv[rr]
            return tdet(A)
        Den = cr(-1); NP = cr(0); NQ = cr(1); NR = cr(2)
        nDen, nNP = tnorm(Den), tnorm(NP)
        assert nDen[-1] == (-1, 0) and nNP[-1] == (-1, 0)
        nz12 = pstrip_monic(pstrip_monic(tnorm(z12n), [Z0, ONE]), [ONE, ONE])
        nz13 = psc(pstrip_monic(pstrip_monic(tnorm(z13n), [Z0, ONE]), [ONE, ONE]), (-1, 0))
        nz12_s, ok1 = pdiv_monic(nz12, [(-1, 0), ONE]); assert ok1
        nz13_s, ok2 = pdiv_monic(nz13, [(-1, 0), ONE]); assert ok2
        _, okd = pdiv_monic(nDen, Fd); assert okd
        D6 = pm(pm(D2, D2), D2); W2 = pm(W, W); b6 = [Z0]*6 + [ONE]
        rh1 = tm(tm(Den, Den), (pm(W2, D6), ZP, ZP)); rh2 = tm(tm(Den, Den), (pm(W2, pm(b6, D6)), ZP, ZP))
        T1 = ts(tm(tm(NP, NP), tm(tpw(z12n, 3), tpw(w12n, 3))), rh1)
        T2 = ts(tm(tm(NQ, NQ), tm(tpw(z13n, 3), tpw(w13n, 3))), rh2)
        T3 = ts(tm(tm(NR, NR), tm(tpw(z23n, 3), tpw(w23n, 3))), rh2)
        nT1, nT2, nT3 = tnorm(T1), tnorm(T2), tnorm(T3)
        assert nT1[-1] == (-1, 0) and nT2[-1] == (-1, 0) and nT3[-1] == (-1, 0)
        for fp in ([Z0, ONE], [ONE, Z0, ONE], [ONE, ONE], [(-1, 0), ONE], nz12_s, nz13_s, Fd, [ONE, ONE, ONE], [(1, 1), ONE]):
            nT1 = pstrip_monic(nT1, fp); nT2 = pstrip_monic(nT2, fp); nT3 = pstrip_monic(nT3, fp)
        assert nT1[-1] == (-1, 0) and nT2[-1] == (-1, 0) and nT3[-1] == (-1, 0)
        assert mp_gcd(mp_gcd(red(nT1), red(nT2), P), red(nT3), P) == [1]
        # Den = NP = 0 -> 3-tie inconsistency (exact Z[w][b] lc=(-1,-1,-1,8))!
        A1 = tm(tpw(z12n, 3), tpw(w12n, 3)); B1 = (pm(W2, D6), ZP, ZP)
        A2 = tm(z13n, tpw(w13n, 3)); B2 = (pm(W2, pm(b6, D6)), ZP, ZP)
        A3 = tm(z23n, tpw(w23n, 3)); B3 = tm((pm(W2, pm(b6, D6)), ZP, ZP), tpw(t2, 2))
        X2 = ts(ta(tm(tm(tpw(t2, 2), A2), A1), tm(tm(tpw(z12n, 2), A2), B1)), tm(B2, A1))
        Y2 = tm(tm(tm(([(2, 0)], ZP, ZP), t2), tm(z12n, A2)), A1)
        R12 = ts(tm(tm(X2, X2), A1), tm(tm(Y2, Y2), B1))
        c3 = tm((pm(pa(ONE_P, b2), D2), ZP, ZP), z12n); d3 = tm(D2t, t2)
        X3 = ts(ta(tm(tm(tpw(d3, 2), A3), A1), tm(tm(tpw(c3, 2), A3), B1)), tm(B3, A1))
        Y3 = tm(tm(tm(([(2, 0)], ZP, ZP), d3), tm(c3, A3)), A1)
        L23 = ts(tm(X2, Y3), tm(X3, Y2))
        nR12, nL23 = tnorm(R12), tnorm(L23)
        assert nR12[-1] == (-1, 0) and nL23[-1] == (8, 0)
        nd, np_, nr12, nl23 = nDen, nNP, nR12, nL23
        for fp in ([Z0, ONE], [ONE, Z0, ONE], [ONE, ONE], [(-1, 0), ONE], nz12_s, nz13_s):
            nd = pstrip_monic(nd, fp); np_ = pstrip_monic(np_, fp)
            nr12 = pstrip_monic(nr12, fp); nl23 = pstrip_monic(nl23, fp)
        assert nd[-1] == (-1, 0) and np_[-1] == (-1, 0) and nr12[-1] == (-1, 0) and nl23[-1] == (8, 0)
        # Note: strip exact common factor of (nz12_s, nz13_s) too — i.e., check gcd | nz12_s * nz13_s!
        g_den = mp_gcd(mp_gcd(red(nd), red(np_), P), mp_gcd(red(nr12), red(nl23), P), P)
        g_den, _ = mp_strip(g_den, red(nz12_s), P)
        g_den, _ = mp_strip(g_den, red(nz13_s), P)
        # Any residual must divide red(nz12_s) or red(nz13_s) (check via exact Z[w][b] gcd mod P):
        g_nz = mp_gcd(g_den, red(nz12_s), P)
        if len(g_nz) > 1: g_den = mp_div_exact(g_den, g_nz, P)
        g_nz2 = mp_gcd(g_den, red(nz13_s), P)
        if len(g_nz2) > 1: g_den = mp_div_exact(g_den, g_nz2, P)
        assert g_den == [1], (nm, g_den)
        print(f"  PASS (exact Z[w][b] char-0): {nm} -> Fd|nDen, nT/F gcd=1, Den=NP=0 ties gcd=1!")


if __name__ == "__main__":
    check_exponent_theorem()
    check_no66_V0_collinear()
    check_66A_V1_exact()
    check_66A_V2_exact()
    check_66A_special_and_REMLC()
    check_66B_special_s_and_u3v3()
    check_66B_u3v3_V2_exact()
    print("ALL NO. 66 EXACT CHAR-0 PYTHON CHECKS PASSED (exit 0)!")

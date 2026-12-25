#!/usr/bin/env python3
"""Exact zero-float census of all 33 D_CC mass relations (and overview of 7 D_new)
specialized to (1, 1, 1, 1, 1, mu), mu > 0, across all 6 placements of mu.
"""
import json
import math
import pathlib
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIAGS = json.loads((ROOT / "data" / "diagrams_117.json").read_text())

# Exact univariate integer polynomial helpers: list of ints [c0, c1, ..., cd] for sum c_k x^k
def p_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def p_add(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i, c in enumerate(a): out[i] += c
    for i, c in enumerate(b): out[i] += c
    return p_trim(out)

def p_sub(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i, c in enumerate(a): out[i] += c
    for i, c in enumerate(b): out[i] -= c
    return p_trim(out)

def p_mul(a, b):
    if not a or not b: return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0: continue
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return p_trim(out)

def p_pow(a, e):
    res = [1]
    base = list(a)
    while e > 0:
        if e & 1: res = p_mul(res, base)
        e >>= 1
        if e: base = p_mul(base, base)
    return res

def p_prim(p):
    p = p_trim(p)
    if not p: return []
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    if p[-1] < 0: g = -g
    return [c // g for c in p]

def p_str(p, var="mu"):
    p = p_trim(p)
    if not p: return "0"
    parts = []
    for k in range(len(p) - 1, -1, -1):
        c = p[k]
        if c == 0: continue
        if k == 0: s = f"{abs(c)}"
        elif k == 1: s = (f"{abs(c)}*{var}" if abs(c) != 1 else var)
        else: s = (f"{abs(c)}*{var}^{k}" if abs(c) != 1 else f"{var}^{k}")
        if not parts:
            parts.append(("-" if c < 0 else "") + s)
        else:
            parts.append((" - " if c < 0 else " + ") + s)
    return "".join(parts)

def p_has_pos_root_descartes(p):
    """Quick Descartes check: 0 sign changes => strictly NO positive root."""
    p = p_trim(p)
    if not p: return "IDENTICAL_ZERO"
    coeffs = [c for c in p if c != 0]
    if len(coeffs) == 1: return "CONST_NONZERO"
    sc = sum(1 for i in range(len(coeffs) - 1) if coeffs[i] * coeffs[i + 1] < 0)
    if sc == 0: return "NO_POS_ROOT"
    return f"MAY_HAVE_POS_ROOT(sc={sc})"

def sturm_pos_roots(p):
    """Exact count of distinct positive real roots using Sturm sequence over Fraction."""
    p = p_trim(p)
    if not p: return -1  # identical zero
    # strip x^k factors
    while p and p[0] == 0:
        p = p[1:]
    if len(p) <= 1: return 0
    fp = [Fraction(c) for c in p]
    def ftrim(a):
        while a and a[-1] == 0: a.pop()
        return a
    def fderiv(a):
        return ftrim([a[i] * i for i in range(1, len(a))])
    def fdivmod(a, b):
        a = list(a)
        db = len(b) - 1
        lb = b[-1]
        while len(a) - 1 >= db and a:
            q = a[-1] / lb
            shift = len(a) - 1 - db
            for i in range(db + 1):
                a[shift + i] -= q * b[i]
            ftrim(a)
        return a
    # Make square-free via gcd(p, p')
    def fgcd(a, b):
        while b:
            r = fdivmod(a, b)
            a, b = b, r
        return a
    g = fgcd(list(fp), fderiv(fp))
    if len(g) > 1:
        # divide fp by g
        a = list(fp)
        dg = len(g) - 1
        lg = g[-1]
        q = [Fraction(0)] * (len(a) - dg)
        while len(a) - 1 >= dg and a:
            c = a[-1] / lg
            shift = len(a) - 1 - dg
            q[shift] = c
            for i in range(dg + 1):
                a[shift + i] -= c * g[i]
            ftrim(a)
        fp = ftrim(q)
    if len(fp) <= 1: return 0
    seq = [fp, fderiv(fp)]
    while len(seq[-1]) > 1:
        r = fdivmod(seq[-2], seq[-1])
        if not r: break
        seq.append([-x for x in r])
    def sign_changes(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)
    v0 = sign_changes([f[0] for f in seq if f])
    vinf = sign_changes([f[-1] for f in seq if f])
    return v0 - vinf

def eval_poly(p, val):
    res = Fraction(0)
    for c in reversed(p):
        res = res * val + c
    return res

def div_out_lin(p, a, b):
    """Divide integer poly p by (b*x - a) if exact."""
    # synthetic division in Fraction
    r = Fraction(a, b)
    if eval_poly(p, r) != 0: return p, False
    q = []
    cur = Fraction(0)
    for c in reversed(p):
        cur = cur * r + c
        q.append(cur)
    q.pop()  # remainder 0
    q.reverse()
    # scale to ints
    den = 1
    for x in q: den = math.lcm(den, x.denominator)
    return p_prim([int(x * den) for x in q]), True

def summarize_poly(p, var="mu"):
    p = p_prim(p)
    if not p:
        return "IDENTICAL_ZERO"
    # strip x factor (since mu > 0)
    while p and p[0] == 0:
        p = p[1:]
    if len(p) == 1:
        return "NO_POS_ROOT(const)"
    npr = sturm_pos_roots(p)
    if npr == 0:
        return "NO_POS_ROOT"
    # Check if (mu - 1) is the ONLY positive root!
    p_no1 = p
    m1 = 0
    while True:
        q, ok = div_out_lin(p_no1, 1, 1)
        if not ok: break
        p_no1 = q
        m1 += 1
    if m1 > 0 and sturm_pos_roots(p_no1) == 0:
        return f"ONLY_MU_1 (deg {len(p)-1})"
    # Check simple rationals
    rats = []
    p_rem = p
    for a, b in [(1,1),(1,2),(2,1),(1,3),(3,1),(1,4),(4,1),(2,3),(3,2)]:
        while True:
            q, ok = div_out_lin(p_rem, a, b)
            if not ok: break
            p_rem = q
            rats.append(f"{a}" if b == 1 else f"{a}/{b}")
    rem_r = sturm_pos_roots(p_rem)
    info = []
    if rats: info.append("rats=" + ",".join(sorted(set(rats))))
    if rem_r > 0: info.append(f"irr_pos_roots={rem_r}, rem={p_str(p_rem, var)}")
    return f"FINITE({npr} pos: {'; '.join(info)})"

# Polynomial builders in M = (m1..m6), where each entry is a poly in mu
def mk_M(k):
    """k in 1..6: m_k = [0, 1] (mu), others [1]."""
    return [[0, 1] if i + 1 == k else [1] for i in range(6)]

def mu3_pos(a, b, c):
    """mu3(a,b,c)=0 for positive masses iff sqrt(a)sqrt(b)-sqrt(b)sqrt(c)+sqrt(c)sqrt(a)=0
    or cyclic perm. Note: for (1,1,mu), let t=sqrt(mu):
    (1,1,mu): 1 - t + t = 1 != 0; (1,mu,1): t - t + 1 = 1 != 0; (mu,1,1): t - 1 + t = 2t - 1 => mu = 1/4!
    Exact algebraic form: norm over sign choices of sqrt(a), sqrt(b), sqrt(c)."""
    # Compute in t where a,b,c are squares of t_a, t_b, t_c (for (1,1,1): all 1; for (1,1,mu): 1,1,t)
    # Just return exact poly in t = sqrt(mu) since t>0 <=> mu>0!
    pass

def mu3_in_t(a, b, c):
    """Given m values as polynomials in mu (either [1] or [0,1]), return exact poly in t=sqrt(mu)."""
    def sq(m):
        return [1] if m == [1] else [0, 1]  # sqrt(1)=1, sqrt(mu)=t
    sa, sb, sc = sq(a), sq(b), sq(c)
    f1 = p_add(p_sub(p_mul(sa, sb), p_mul(sb, sc)), p_mul(sc, sa))
    f2 = p_add(p_sub(p_mul(sb, sc), p_mul(sc, sa)), p_mul(sa, sb))
    f3 = p_add(p_sub(p_mul(sc, sa), p_mul(sa, sb)), p_mul(sb, sc))
    return p_mul(p_mul(f1, f2), f3)

def mu6_poly(a, b, c):
    return p_sub(p_pow(p_mul(a, b), 3), p_mul(p_pow(c, 2), p_pow(p_add(a, b), 4)))

def mu15_poly(a, b, c):
    # From Appendix IV lines 7273-7277 of SingSeqCC20230301.tex
    terms = [
        (1, 6, 6, 0), (-2, 7, 3, 2), (1, 6, 4, 2), (6, 5, 5, 2), (1, 4, 6, 2), (-2, 3, 7, 2),
        (1, 8, 0, 4), (-1, 7, 1, 4), (1, 6, 2, 4), (2, 5, 3, 4), (-2, 4, 4, 4), (2, 3, 5, 4),
        (1, 2, 6, 4), (-1, 1, 7, 4), (1, 0, 8, 4),
    ]
    res = []
    for coef, ea, eb, ec in terms:
        t = p_mul(p_mul(p_pow(a, ea), p_pow(b, eb)), p_pow(c, ec))
        res = p_add(res, [coef * x for x in t])
    return res

def mu21_poly(a, b, c):
    # From Appendix IV lines 7283-7288
    terms = [
        (-1, 11, 2, 0), (1, 11, 0, 2), (4, 9, 2, 2), (3, 8, 3, 2), (31, 9, 0, 4),
        (31, 8, 1, 4), (-6, 7, 2, 4), (-9, 6, 3, 4), (-3, 5, 4, 4), (31, 7, 0, 6),
        (62, 6, 1, 6), (35, 5, 2, 6), (9, 4, 3, 6), (6, 3, 4, 6), (1, 2, 5, 6),
        (1, 5, 0, 8), (3, 4, 1, 8), (2, 3, 2, 8), (-2, 2, 3, 8), (-3, 1, 4, 8), (-1, 0, 5, 8),
    ]
    res = []
    for coef, ea, eb, ec in terms:
        t = p_mul(p_mul(p_pow(a, ea), p_pow(b, eb)), p_pow(c, ec))
        res = p_add(res, [coef * x for x in t])
    return res

def mu33_poly(a, b, c):
    # From Appendix IV lines 7294-7303
    terms = [
        (3, 12, 4, 0), (9, 11, 5, 0), (-24, 12, 2, 2), (-30, 11, 3, 2), (-12, 10, 4, 2),
        (-30, 9, 5, 2), (-28, 8, 6, 2), (21, 12, 0, 4), (21, 11, 1, 4), (-360, 10, 2, 4),
        (-670, 9, 3, 4), (-292, 8, 4, 4), (36, 7, 5, 4), (47, 6, 6, 4), (29, 5, 7, 4),
        (-154, 10, 0, 6), (-308, 9, 1, 6), (-514, 8, 2, 6), (-770, 7, 3, 6), (-472, 6, 4, 6),
        (-68, 5, 5, 6), (-10, 4, 6, 6), (-14, 3, 7, 6), (-10, 2, 8, 6), (21, 8, 0, 8),
        (63, 7, 1, 8), (39, 6, 2, 8), (-45, 5, 3, 8), (-51, 4, 4, 8), (-3, 3, 5, 8),
        (-3, 2, 6, 8), (-15, 1, 7, 8), (-6, 0, 8, 8),
    ]
    res = []
    for coef, ea, eb, ec in terms:
        t = p_mul(p_mul(p_pow(a, ea), p_pow(b, eb)), p_pow(c, ec))
        res = p_add(res, [coef * x for x in t])
    return res

# Sanity check: mu15, mu21, mu33 at (1,1,1) should match paper (sum of coeffs)
print("Sanity sums at (1,1,1):")
print("  mu15(1,1,1) =", eval_poly(mu15_poly([1],[1],[1]), 1))
print("  mu21(1,1,1) =", eval_poly(mu21_poly([1],[1],[1]), 1))
print("  mu33(1,1,1) =", eval_poly(mu33_poly([1],[1],[1]), 1))

# Also verify mu3(1,1,1)=1, mu3(1,1,mu) roots in t=sqrt(mu):
print("  mu3(1,1,mu) in t:", p_str(mu3_in_t([1],[1],[0,1]), "t"), "->", summarize_poly(mu3_in_t([1],[1],[0,1]), "t"))

# Now test ALL factors of f_{4,3}(a, b, c) on (1,1,1), (mu,1,1), (1,mu,1), (1,1,mu)!
print("\n=== f_{4,3}(a, b, c) factors (used by CC §6.4: 43,48,58 and §6.7-6.12: 11,13,14,16,18,27,29) ===")
for name, triple in [("(1,1,1)", ([1],[1],[1])), ("(mu,1,1)", ([0,1],[1],[1])), ("(1,mu,1)", ([1],[0,1],[1])), ("(1,1,mu)", ([1],[1],[0,1]))]:
    a, b, c = triple
    print(f"Triple {name}:")
    print(f"  mu3 (in t): {summarize_poly(mu3_in_t(a,b,c), 't')}")
    print(f"  mu6:        {summarize_poly(mu6_poly(a,b,c))}")
    lin = p_sub(p_pow(a, 3), p_mul(p_add(a, b), p_pow(c, 2)))
    print(f"  a^3-(a+b)c^2: {summarize_poly(lin)}")
    print(f"  mu15:       {summarize_poly(mu15_poly(a,b,c))}")
    print(f"  mu21:       {summarize_poly(mu21_poly(a,b,c))}")
    print(f"  mu33:       {summarize_poly(mu33_poly(a,b,c))}")

# Now test ALL 11 diagrams in CC §6.2 + No. 62 + No. 46 + No. 47 simple factors!
def check_simple(label, fn):
    print(f"\nNo.{label}:")
    has_ident = False
    for k in range(1, 7):
        M = mk_M(k)
        p = fn(M)
        s = summarize_poly(p)
        if s == "IDENTICAL_ZERO": has_ident = True
        print(f"  mu=m{k}: {s}")
    return has_ident

print("\n=== CC §6.2 (11), §6.5 (46, 62), §6.6 (47) simple factor ===")
ident_list = []
tests = [
    ("101 (m3m5-m4m6)", lambda M: p_sub(p_mul(M[2], M[4]), p_mul(M[3], M[5]))),
    ("102 (m2m4-m1m5)", lambda M: p_sub(p_mul(M[1], M[3]), p_mul(M[0], M[4]))),
    ("103 (m1m4-(m2+m5)(m3+m6))", lambda M: p_sub(p_mul(M[0], M[3]), p_mul(p_add(M[1], M[4]), p_add(M[2], M[5])))),
    ("104 (m1m4-m2m6)", lambda M: p_sub(p_mul(M[0], M[3]), p_mul(M[1], M[5]))),
    ("106 (m4(m1+m5)-m2(m3+m6))", lambda M: p_sub(p_mul(M[3], p_add(M[0], M[4])), p_mul(M[1], p_add(M[2], M[5])))),
    ("107 (m4(m1+m5)-m2(m3+m6))", lambda M: p_sub(p_mul(M[3], p_add(M[0], M[4])), p_mul(M[1], p_add(M[2], M[5])))),
    ("108 (m4(m1+m5)-m2(m3+m6))", lambda M: p_sub(p_mul(M[3], p_add(M[0], M[4])), p_mul(M[1], p_add(M[2], M[5])))),
    ("110 (m1m3-(m2+m5)(m4+m6))", lambda M: p_sub(p_mul(M[0], M[2]), p_mul(p_add(M[1], M[4]), p_add(M[3], M[5])))),
    ("114 (m1m3-m2(m4+m5+m6))", lambda M: p_sub(p_mul(M[0], M[2]), p_mul(M[1], p_add(p_add(M[3], M[4]), M[5])))),
    ("115 (m1m3-m2(m4+m5+m6))", lambda M: p_sub(p_mul(M[0], M[2]), p_mul(M[1], p_add(p_add(M[3], M[4]), M[5])))),
    ("117 (m1m3-m2m4)", lambda M: p_sub(p_mul(M[0], M[2]), p_mul(M[1], M[3]))),
    ("46  ((m2m4-m3m5)(m1m5-m2m6))", lambda M: p_mul(p_sub(p_mul(M[1], M[3]), p_mul(M[2], M[4])), p_sub(p_mul(M[0], M[4]), p_mul(M[1], M[5])))),
    ("62  (m1(m3+m5)-m2(m4+m6))", lambda M: p_sub(p_mul(M[0], p_add(M[2], M[4])), p_mul(M[1], p_add(M[3], M[5])))),
    ("47_branch4 (m1m5-m2m6)", lambda M: p_sub(p_mul(M[0], M[4]), p_mul(M[1], M[5]))),
]
for lbl, fn in tests:
    if check_simple(lbl, fn):
        ident_list.append(lbl)

print("\n=== SUMMARY OF IDENTICAL-ZERO DIAGRAMS IN §6.2, §6.5, §6.6 ===")
for lbl in ident_list:
    print(" ", lbl)
print("\nNOTE: Also check mu_111(m1, m4, m5, m6) in §6.11 (No. 16) — need exact terms from Appendix IV!")
print("NOTE: Check No. 63, 66, 88, 93, 94, 98, 8 (D_new) separately!")

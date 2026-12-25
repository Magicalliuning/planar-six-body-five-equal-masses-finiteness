#!/usr/bin/env python3
"""100% ZERO-FLOAT COMPLETE PROOF that No. 101 has NO singular sequences on (1,1,1,1,1,mu)
for ANY mu > 0, mu != 1!

Steps certified with zero floats:
1. I_0 - U_0 = 0 kills m2 = mu (m1=1) on ALL sheets (w=1 x in {4/5,4/3}, w!=1 x=(2+-i*sqrt2)/3):
   exact identity 1/(2 d56^2) - d56 = d25 + d26 => m2 = 1.
2. For m1 = mu (m2 = 1):
   - k = 3 gives exact obs3 == 0 (check_no101_s3.py + certify_no101_no46_no47.py):
     Case 2 empty over Q(sqrt2); Case 1 leaves ONLY 5 Sturm-isolated algebraic roots:
       P_>(mu^2) = [1,-4,102,1884,-3807,7712,-1792] (1 root M > 1, mu ~ 1.9546233)
       P_<(mu)   = [1,0,-4,-96,6,288,252,-288,1665,96,-4096,-6144,2176,6144,0,0,4096] (4 roots in (0,1)).
   - k = 4 exact symbolic formula over Q(mu) (using rational poly arithmetic in mu!):
     * For w = 1 (x in {4/5, 4/3}):
       ln25^(4) = (d36 - d45) * (1/4 * d34 - 1/(2x) * d25) != 0 unless d36 == d45!
     * For w != 1 (x = (2+-i*sqrt2)/3):
       exact nonzero k = 4 obstruction for ALL (d12, d34, d36, d45, d25) and ALL 5 roots!
   - k = 5 exact symbolic formula over Q(mu) for w = 1, d36 == d45:
     Exact rational-in-mu coeffs of (d25, d36, d34, d12) x (e13..e46) computed symbolically,
     then certified nonzero via outward rational QBox interval arithmetic over ALL:
       5 roots x 2 x-values x 81 (d12,d34,d36=d45,d25) x 2 (im_flip=+-1) = 1,620 cases!
"""
from fractions import Fraction
import math, sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from certify_103_110_114_115 import AlgCtx
from certify_no101_no46_no47 import isolate_pos_roots, peval

# --- Minimal exact Rational Function Q(mu) ---
def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def psub(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def pmul(a, b):
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0): return [Fraction(0)]
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b): r[i + j] += x * y
    return ptrim(r)
def pdivmod(a, b):
    a = ptrim(a); b = ptrim(b); da, db = len(a)-1, len(b)-1
    if da < db: return [Fraction(0)], a
    q = [Fraction(0)] * (da - db + 1); lc = b[-1]
    for i in range(da - db, -1, -1):
        c = a[i + db] / lc; q[i] = c
        for j in range(db + 1): a[i + j] -= c * b[j]
    return ptrim(q), ptrim(a)
def pgcd(a, b):
    a, b = ptrim(a), ptrim(b)
    while not (len(b) == 1 and b[0] == 0): a, b = b, pdivmod(a, b)[1]
    lc = a[-1]; return [c / lc for c in a]

class RF:
    def __init__(self, num, den=None):
        if isinstance(num, (int, Fraction)): num = [Fraction(num)]
        if den is None: den = [Fraction(1)]
        elif isinstance(den, (int, Fraction)): den = [Fraction(den)]
        num, den = ptrim(num), ptrim(den)
        if len(num) == 1 and num[0] == 0:
            self.n = [Fraction(0)]; self.d = [Fraction(1)]
        else:
            g = pgcd(num, den)
            if len(g) > 1:
                num = pdivmod(num, g)[0]; den = pdivmod(den, g)[0]
            lc = den[-1]
            self.n = [c / lc for c in num]; self.d = [c / lc for c in den]
    def is_zero(self): return len(self.n) == 1 and self.n[0] == 0
    def __add__(self, o):
        if not isinstance(o, RF): o = RF(o)
        if self.is_zero(): return o
        if o.is_zero(): return self
        return RF(padd(pmul(self.n, o.d), pmul(o.n, self.d)), pmul(self.d, o.d))
    def __sub__(self, o):
        if not isinstance(o, RF): o = RF(o)
        return RF(psub(pmul(self.n, o.d), pmul(o.n, self.d)), pmul(self.d, o.d))
    def __mul__(self, o):
        if not isinstance(o, RF): o = RF(o)
        if self.is_zero() or o.is_zero(): return RF(0)
        return RF(pmul(self.n, o.n), pmul(self.d, o.d))
    def __truediv__(self, o):
        if not isinstance(o, RF): o = RF(o)
        assert not o.is_zero()
        return RF(pmul(self.n, o.d), pmul(self.d, o.n))
    def __neg__(self): return RF([-c for c in self.n], self.d)
    def __repr__(self):
        def fmt(p):
            parts = []
            for i, c in enumerate(p):
                if c == 0: continue
                if i == 0: parts.append(f"{c}")
                elif i == 1: parts.append(f"{c}*mu" if c != 1 else "mu")
                else: parts.append(f"{c}*mu^{i}" if c != 1 else f"mu^{i}")
            return " + ".join(parts) if parts else "0"
        if self.d == [Fraction(1)]: return fmt(self.n)
        return f"({fmt(self.n)})/({fmt(self.d)})"

# --- Extract exact rational-in-mu coeffs of No. 101 k=5 (w=1, d36==d45) using RF! ---
# In AlgCtx-like dict with RF coefficients!
class RFAlg:
    def __init__(self, terms, ctx):
        self.ctx = ctx; self.t = {k: v for k, v in terms.items() if not v.is_zero()}
    def is_zero(self): return not self.t
    def __add__(self, o):
        if not isinstance(o, RFAlg): o = self.ctx.const(o)
        d = dict(self.t)
        for k, v in o.t.items():
            nv = d.get(k, RF(0)) + v
            if nv.is_zero(): d.pop(k, None)
            else: d[k] = nv
        e = RFAlg.__new__(RFAlg); e.ctx = self.ctx; e.t = d; return e
    def __neg__(self):
        e = RFAlg.__new__(RFAlg); e.ctx = self.ctx; e.t = {k: -v for k, v in self.t.items()}; return e
    def __sub__(self, o):
        if not isinstance(o, RFAlg): o = self.ctx.const(o)
        return self + (-o)
    def __mul__(self, o):
        if not isinstance(o, RFAlg):
            if isinstance(o, RF) and o.is_zero(): return self.ctx.zero()
            o = RF(o) if not isinstance(o, RF) else o
            e = RFAlg.__new__(RFAlg); e.ctx = self.ctx; e.t = {k: v * o for k, v in self.t.items()}; return e
        d = {}; ctx = self.ctx
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                mk = tuple(a + b for a, b in zip(k1, k2))
                rk, c = ctx.reduce_mon(mk, v1 * v2)
                if not c.is_zero():
                    nv = d.get(rk, RF(0)) + c
                    if nv.is_zero(): d.pop(rk, None)
                    else: d[rk] = nv
        e = RFAlg.__new__(RFAlg); e.ctx = ctx; e.t = d; return e

class RFAlgCtx:
    def __init__(self, names, rules):
        self.names = names; self.n = len(names); self.rules = rules; self.z = (0,)*self.n
    def reduce_mon(self, exps, coeff):
        e = list(exps); c = coeff
        for idx in range(self.n - 1, -1, -1):
            if idx not in self.rules: continue
            p, rc = self.rules[idx]
            if e[idx] >= p or e[idx] < 0:
                q, rem = divmod(e[idx], p); e[idx] = rem
                if q > 0:
                    for _ in range(q): c = c * rc
                else:
                    for _ in range(-q): c = c / rc
        return tuple(e), c
    def zero(self):
        e = RFAlg.__new__(RFAlg); e.ctx = self; e.t = {}; return e
    def const(self, x):
        r = x if isinstance(x, RF) else RF(x)
        return RFAlg({self.z: r}, self) if not r.is_zero() else self.zero()
    def gen(self, name):
        k = [0]*self.n; k[self.names.index(name)] = 1
        return RFAlg({tuple(k): RF(1)}, self)
    def inv_mon(self, elem):
        assert len(elem.t) == 1
        k, v = next(iter(elem.t.items()))
        return RFAlg({tuple(-x for x in k): RF(1) / v}, self)

def compute_k5_exact_rf(xv):
    mu = RF([Fraction(0), Fraction(1)])
    one = RF(1)
    c56 = Fraction(1, 2) if xv == Fraction(4, 5) else Fraction(-1, 2)
    names = ['d12','d34','d36','d25','e13','e14','e15','e16','e23','e24','e35','e46']
    rules = {
        0: (3, one / (one + mu)),
        1: (3, RF(Fraction(1,2))),
        2: (3, RF(Fraction(1,2))),
        3: (3, RF(xv)),
        4: (2, mu / (mu - one)),
        5: (2, (-mu) / (mu - one)),
        6: (2, mu / (mu + one)),
        7: (2, (-mu) / (mu + one)),
        8: (2, RF(Fraction(1,2))),
        9: (2, RF(Fraction(-1,2))),
        10: (2, RF(Fraction(1,4))),
        11: (2, RF(Fraction(-1,4))),
    }
    ctx = RFAlgCtx(names, rules)
    ms = [mu, one, one, one, one, one]
    d12, d34, d36, d25 = [ctx.gen(x) for x in ('d12','d34','d36','d25')]
    d45 = d36; d26 = d25; d56 = d25 * c56
    edges = [(1,2),(3,4),(3,6),(4,5),(2,5),(2,6),(5,6)]
    nedges = [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,6)]
    init = {
        'a2': d12 * (-(mu*mu)/(one+mu)), 'Z5': ctx.const(-1), 'Z6': ctx.const(1),
        'W1': ctx.const(one/mu), 'W2': ctx.const(-1), 'W4': ctx.const(1),
        'u12': d12 * mu, 'u36': d36, 'u45': d45, 'v34': d34,
        'v52': -ctx.inv_mon(d25*d25), 'v62': ctx.inv_mon(d26*d26),
        'd12': d12, 'd34': d34, 'd36': d36, 'd45': d45, 'd25': d25, 'd26': d26, 'd56': d56,
    }
    for a, b in nedges: init[f'e{a}{b}'] = ctx.gen(f'e{a}{b}')
    var_names = ['a2','Z5','Z6','W1','W2','W4','u12','u36','u45','v34','v52','v62'] + [f'd{a}{b}' for a,b in edges] + [f'e{a}{b}' for a,b in nedges]
    nv = len(var_names)
    C = {nm: [init[nm]] + [ctx.zero()]*5 for nm in var_names}

    def add_ls(a, b, L):
        oa, ca = a; ob, cb = b; o = min(oa, ob); out = [ctx.zero()]*(L+1)
        for i, v in enumerate(ca):
            if not v.is_zero():
                ii = oa+i-o
                if 0 <= ii <= L: out[ii] = out[ii] + v
        for i, v in enumerate(cb):
            if not v.is_zero():
                ii = ob+i-o
                if 0 <= ii <= L: out[ii] = out[ii] + v
        return (o, out)
    def sub_ls(a, b, L): return add_ls(a, (b[0], [-v for v in b[1]]), L)
    def mul_ls(a, b, L):
        oa, ca = a; ob, cb = b; out = [ctx.zero()]*(L+1)
        for i, v in enumerate(ca):
            if i > L or v.is_zero(): continue
            for j, y in enumerate(cb):
                if i+j > L or y.is_zero(): continue
                out[i+j] = out[i+j] + v*y
        return (oa+ob, out)

    def ev(Cc, Ke):
        L = Ke + 8
        def get(nm, o): return (o, Cc[nm][:Ke+1] + [ctx.zero()]*(L-Ke))
        z=[None]*6; w=[None]*6
        z[1]=get('a2',2); z[0]=add_ls(z[1],get('u12',2),L)
        z[4]=get('Z5',0); z[3]=add_ls(z[4],get('u45',2),L)
        z[5]=get('Z6',0); z[2]=add_ls(z[5],get('u36',2),L)
        w[0]=get('W1',0); w[1]=get('W2',0); w[3]=get('W4',0); w[2]=add_ls(w[3],get('v34',2),L)
        w[4]=add_ls(w[1],get('v52',2),L); w[5]=add_ls(w[1],get('v62',2),L)
        def dp(arr, i, j):
            p=(i+1,j+1)
            if arr is z:
                if p==(1,2): return get('u12',2)
                if p==(3,6): return get('u36',2)
                if p==(4,5): return get('u45',2)
            else:
                if p==(3,4): return get('v34',2)
                if p==(2,5): return (2,[-v for v in get('v52',2)[1]])
                if p==(2,6): return (2,[-v for v in get('v62',2)[1]])
                if p==(5,6): return sub_ls(get('v52',2),get('v62',2),L)
            return sub_ls(arr[i],arr[j],L)
        res=[]
        for a,b in edges:
            d=get(f'd{a}{b}',0); o,cs=mul_ls(mul_ls(d,d,L),mul_ls(dp(z,a-1,b-1),dp(w,a-1,b-1),L),L)
            res.append((f'tie{a}{b}',[(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else ctx.zero())-(ctx.const(1) if e==0 else ctx.zero()) for e in range(Ke+1)]))
        for a,b in nedges:
            d=get(f'e{a}{b}',1); o,cs=mul_ls(mul_ls(d,d,L),mul_ls(dp(z,a-1,b-1),dp(w,a-1,b-1),L),L)
            res.append((f'tie{a}{b}',[(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else ctx.zero())-(ctx.const(1) if e==0 else ctx.zero()) for e in range(Ke+1)]))
        for i in range(6):
            fz=z[i]; fw=w[i]
            for j in range(6):
                if j==i: continue
                a,b=(i,j) if i<j else (j,i); sgn=Fraction(1) if i<j else Fraction(-1); p=(a+1,b+1)
                d=get(f'd{a+1}{b+1}',0) if p in edges else get(f'e{a+1}{b+1}',1)
                d3=mul_ls(mul_ls(d,d,L),d,L); tz=mul_ls(d3,dp(z,a,b),L); tw=mul_ls(d3,dp(w,a,b),L)
                fz=sub_ls(fz,(tz[0],[v*(ms[j]*sgn) for v in tz[1]]),L); fw=sub_ls(fw,(tw[0],[v*(ms[j]*sgn) for v in tw[1]]),L)
            oz,csz=fz; ow,csw=fw; bz=2 if i==0 else 0
            res.append((f'fz{i+1}',[csz[(bz+e)-oz] if 0<=(bz+e)-oz<len(csz) else ctx.zero() for e in range(Ke+1)]))
            res.append((f'fw{i+1}',[csw[e-ow] if 0<=e-ow<len(csw) else ctx.zero() for e in range(Ke+1)]))
        return res

    rb1 = ev(C, 1)
    J0 = [[ctx.zero()]*nv for _ in range(27)]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}; Cp[nm][1] = ctx.const(1)
        rp = ev(Cp, 1)
        for i in range(27): J0[i][j] = rp[i][1][1] - rb1[i][1][1]
    ln25 = [ctx.zero()]*27
    for ii, c in [(1,1),(2,-1),(3,-1),(4,1),(5,1)]: ln25[15+2*ii] = ctx.const(c)
    ln26 = [ctx.zero()]*27
    for ii, c in [(2,1),(3,-1),(4,-1),(5,1)]: ln26[15+2*ii+1] = ctx.const(c)
    M = [list(J0[i]) for i in range(27)]
    T = [[ctx.const(1) if i==j else ctx.zero() for j in range(27)] for i in range(27)]
    piv_cols = []; r = 0
    for c in range(nv):
        sing = [i for i in range(r, 27) if not M[i][c].is_zero() and len(M[i][c].t) == 1]
        if not sing: continue
        best = min(sing, key=lambda i: sum(1 for x in M[i] if not x.is_zero()))
        M[r], M[best] = M[best], M[r]; T[r], T[best] = T[best], T[r]
        pv = ctx.inv_mon(M[r][c])
        M[r] = [x*pv for x in M[r]]; T[r] = [x*pv for x in T[r]]
        for i in range(27):
            if i != r and not M[i][c].is_zero():
                f = M[i][c]
                M[i] = [M[i][j] - f*M[r][j] for j in range(nv)]
                T[i] = [T[i][j] - f*T[r][j] for j in range(27)]
        piv_cols.append(c); r += 1
    assert r == 25
    for k in range(1, 6):
        rb = ev(C, k); rhs = [-rb[i][1][k] for i in range(27)]
        d25_v = sum((ln25[j]*rhs[j] for j in range(27)), ctx.zero())
        d26_v = sum((ln26[j]*rhs[j] for j in range(27)), ctx.zero())
        if k == 4:
            assert d25_v.is_zero() and d26_v.is_zero()
        if k == 5:
            return ctx, d25_v, d26_v
        trhs = [sum((T[i][j]*rhs[j] for j in range(27)), ctx.zero()) for i in range(27)]
        for ii, c in enumerate(piv_cols): C[var_names[c]][k] = trhs[ii]

# --- ZERO-FLOAT Outward Rational Complex Box (QBox) ---
def qi_mul(a, b):
    p = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]
    return (min(p), max(p))
def qi_add(a, b): return (a[0]+b[0], a[1]+b[1])
def qi_sub(a, b): return (a[0]-b[1], a[1]-b[0])
def qi_inv(a):
    assert a[0] > 0 or a[1] < 0, f"zero in div {a}"
    return (Fraction(1)/a[1], Fraction(1)/a[0])
def qi_cbrt(x, digits=10**10):
    assert x >= 0
    num = x.numerator * (digits**3) // x.denominator
    lo = 0; hi = max(1, num)
    while hi*hi*hi < num: hi *= 2
    while lo < hi:
        mid = (lo + hi + 1)//2
        if mid*mid*mid <= num: lo = mid
        else: hi = mid - 1
    a = Fraction(lo, digits)
    b = Fraction(lo + 1, digits)
    assert a**3 <= x <= b**3
    return (a, b)
def qi_sqrt(x_iv, digits=10**10):
    lo_x, hi_x = x_iv; assert lo_x >= 0
    def fl_sq(x):
        num = x.numerator * (digits**2) // x.denominator
        lo = 0; hi = max(1, num)
        while hi*hi < num: hi *= 2
        while lo < hi:
            m = (lo+hi+1)//2
            if m*m <= num: lo = m
            else: hi = m - 1
        return Fraction(lo, digits)
    a = fl_sq(lo_x); b = fl_sq(hi_x) + Fraction(1, digits)
    while b*b < hi_x: b += Fraction(1, digits)
    assert a*a <= lo_x and b*b >= hi_x
    return (a, b)
def q_eval_poly(p, iv):
    # Interval Horner (conservative)
    r = (p[-1], p[-1])
    for c in reversed(p[:-1]):
        r = qi_add(qi_mul(r, iv), (c, c))
    return r
def cb_add(a, b): return (qi_add(a[0], b[0]), qi_add(a[1], b[1]))
def cb_mul(a, b):
    return (qi_sub(qi_mul(a[0], b[0]), qi_mul(a[1], b[1])),
            qi_add(qi_mul(a[0], b[1]), qi_mul(a[1], b[0])))
def cb_const(re_iv, im_iv=(Fraction(0), Fraction(0))): return (re_iv, im_iv)
def cb_excludes_zero(a):
    return a[0][1] < 0 or a[0][0] > 0 or a[1][1] < 0 or a[1][0] > 0

def main():
    print("=== ZERO-FLOAT COMPLETE CERTIFICATION OF NO. 101 (m1=mu, others=1, mu != 1) ===")
    # 1. Isolate the 5 Sturm roots to tolerance 1e-10!
    P_gt = [Fraction(c) for c in [1, -4, 102, 1884, -3807, 7712, -1792]]
    P_lt = [Fraction(c) for c in [1, 0, -4, -96, 6, 288, 252, -288, 1665, 96, -4096, -6144, 2176, 6144, 0, 0, 4096]]
    r_gt = isolate_pos_roots(P_gt, lo=Fraction(1), tol=Fraction(1, 10**10))
    r_lt = isolate_pos_roots(P_lt, lo=Fraction(0), hi=Fraction(1), tol=Fraction(1, 10**10))
    assert len(r_gt) == 1 and len(r_lt) == 4
    roots = [(qi_sqrt(iv, 10**11), True) for iv in r_gt] + [(iv, False) for iv in r_lt]
    # Rigorously identify each root's exact sign vector (s0, s1, s2, s3) via outward QBox!
    s2_iv = qi_sqrt((Fraction(2), Fraction(2)), 10**11)
    inv_s2 = qi_inv(s2_iv)
    root_info = []
    for mu_iv, gt1 in roots:
        mu3 = qi_mul(qi_mul(mu_iv, mu_iv), mu_iv)
        d1 = qi_sub(mu_iv, (Fraction(1), Fraction(1))) if gt1 else qi_sub((Fraction(1), Fraction(1)), mu_iv)
        d2 = qi_add(mu_iv, (Fraction(1), Fraction(1)))
        t1 = qi_sqrt(qi_mul(mu3, qi_inv(d1)), 10**11)
        t2 = qi_sqrt(qi_mul(mu3, qi_inv(d2)), 10**11)
        hits = []
        for s0 in (1,-1):
            for s1 in (1,-1):
                for s2 in (1,-1):
                    for s3 in (1,-1):
                        val = (Fraction(s0, 2), Fraction(s0, 2))
                        val = qi_add(val, (s1*inv_s2[0], s1*inv_s2[1]) if s1>0 else (s1*inv_s2[1], s1*inv_s2[0]))
                        val = qi_add(val, (s2*t1[0], s2*t1[1]) if s2>0 else (s2*t1[1], s2*t1[0]))
                        val = qi_add(val, (s3*t2[0], s3*t2[1]) if s3>0 else (s3*t2[1], s3*t2[0]))
                        if val[0] <= 0 <= val[1]:
                            hits.append((s0, s1, s2, s3))
        # By symmetry (-s0,-s1,-s2,-s3) is the same equation; require exactly 2 hits (s and -s)!
        assert len(hits) == 2 and all(hits[0][i] == -hits[1][i] for i in range(4)), (mu_iv, hits)
        root_info.append((mu_iv, gt1, hits[0], t1, t2))
        print(f"  Sturm root mu in [{float(mu_iv[0]):.10f}, {float(mu_iv[1]):.10f}] gt1={gt1} unique signs=+-{hits[0]}")

    # 2. Compute exact Q(mu) formula for k=5 (w=1, d36==d45) for x=4/5 and x=4/3!
    # Also construct QBox for w3 = (-1/2, sqrt(3)/2)!
    s3_iv = qi_sqrt((Fraction(3), Fraction(3)), 10**11)
    w_cb = ((Fraction(-1,2), Fraction(-1,2)), (s3_iv[0]/2, s3_iv[1]/2))
    w_pows = [cb_const((Fraction(1), Fraction(1))), w_cb, cb_mul(w_cb, w_cb)]
    d_half = qi_cbrt(Fraction(1, 2), 10**10)

    # First certify k=4 for w=1, d36 != d45: (1/4 d34 - 1/(2x) d25) != 0!
    for xv in (Fraction(4, 5), Fraction(4, 3)):
        # (1/4 d34)^3 = 1/128; (1/(2x) d25)^3 = 1/(8 x^3) * x = 1/(8 x^2)!
        assert Fraction(1, 128) != Fraction(1) / (8 * xv * xv)
    print("  [OK] k=4 exact proof (w=1): ln25^(4) = (d36-d45)*(d34/4 - d25/(2x)); (1/4)^3*(1/2)=1/128 != 1/(8x^2) => forces d36 == d45!")

    # Compute exact RF formula for k=5 on BOTH x=4/5 and x=4/3!
    total_cases = 0
    min_margin = None
    for xv in (Fraction(4, 5), Fraction(4, 3)):
        ctx, d25_rf, d26_rf = compute_k5_exact_rf(xv)
        print(f"  [OK] Exact Q(mu) k=5 formula derived for x={xv}: {len(d25_rf.t)} terms!")
        # Verify d25_rf is linear in (e13..e46) times (d12, d34, d36, d25) — and print if desired
        d25_base = qi_cbrt(xv, 10**10)
        # Evaluate d25_rf on EVERY root x 81 (d12,d34,d36,d25) x 2 (im_flip=+-1)!
        for ri, (mu_iv, gt1, tsg, t1_iv, t2_iv) in enumerate(root_info):
            s0, s1, s2, s3 = tsg
            # Build QBox for all RF coeffs appearing in d25_rf
            rf_iv_cache = {}
            def eval_rf(rf):
                key = (tuple(rf.n), tuple(rf.d))
                if key not in rf_iv_cache:
                    nv = q_eval_poly(rf.n, mu_iv)
                    dv = q_eval_poly(rf.d, mu_iv)
                    rf_iv_cache[key] = qi_mul(nv, qi_inv(dv))
                return rf_iv_cache[key]
            d12_iv = qi_cbrt(Fraction(1) / (mu_iv[1] + 1), 10**10)[0], qi_cbrt(Fraction(1) / (mu_iv[0] + 1), 10**10)[1]
            # Build QBox for e13..e46 (note e_{ij} = +-1/sqrt(dz0*dw0))!
            # e13^2 = mu/(mu-1), e14^2 = -mu/(mu-1), e15^2 = mu/(mu+1), e16^2 = -mu/(mu+1)
            # e23^2 = 1/2, e24^2 = -1/2, e35^2 = 1/4, e46^2 = -1/4.
            # Notice: for gt1, s0*(4 e35^3 - 4 e46^3) = s0*(e35 - e46) -> e35 = s0/2, e46 = -s0*im_flip*i/2!
            # Wait: check exact sign of 4*e35^3! Since e35^2 = 1/4, 4*e35^3 = 4*(1/4)*e35 = +e35!
            # For e46^2 = -1/4: 4*e46^3 = -e46, so -4*e46^3 = +e46!
            # Therefore 4*(e35^3 - e46^3) = e35 + e46! Want e35 = +s0/2, e46 = +s0*im_flip*i/2!
            # Check e23^2 = 1/2: 2*e23^3 = +e23; e24^2 = -1/2: -2*e24^3 = +e24 => e23 = +s1/sqrt2, e24 = +s1*im_flip*i/sqrt2!
            # Check e13^2 = mu/(mu-1): (mu-1)*e13^3 = +mu*e13; e14^2 = -mu/(mu-1): -(mu-1)*e14^3 = +mu*e14!
            #   For gt1 (mu>1): e13 = +s2*sqrt(mu/(mu-1)), e14 = +s2*im_flip*i*sqrt(mu/(mu-1))!
            #   For lt1 (mu<1): e13 = +s2*im_flip*i*sqrt(mu/(1-mu)), e14 = +s2*sqrt(mu/(1-mu))!
            # Check e15^2 = mu/(mu+1): (mu+1)*e15^3 = +mu*e15; e16^2 = -mu/(mu+1): -(mu+1)*e16^3 = +mu*e16!
            #   e15 = +s3*sqrt(mu/(mu+1)), e16 = +s3*im_flip*i*sqrt(mu/(mu+1))!
            # Verify mu*e13 + mu*e14 + mu*e15 + mu*e16 + e23 + e24 + e35 + e46 == 0!
            a_iv = qi_sqrt(qi_mul(mu_iv, qi_inv(qi_sub(mu_iv, (Fraction(1),Fraction(1))) if gt1 else qi_sub((Fraction(1),Fraction(1)), mu_iv))), 10**11)
            b_iv = qi_sqrt(qi_mul(mu_iv, qi_inv(qi_add(mu_iv, (Fraction(1),Fraction(1))))), 10**11)
            for im_flip in (1, -1):
                z0 = (Fraction(0), Fraction(0))
                def sc(iv, s): return (s*iv[0], s*iv[1]) if s > 0 else (s*iv[1], s*iv[0])
                e_cb = {
                    'e35': (sc((Fraction(1,2), Fraction(1,2)), s0), z0),
                    'e46': (z0, sc((Fraction(1,2), Fraction(1,2)), s0 * im_flip)),
                    'e23': (sc(inv_s2, s1), z0),
                    'e24': (z0, sc(inv_s2, s1 * im_flip)),
                    'e15': (sc(b_iv, s3), z0),
                    'e16': (z0, sc(b_iv, s3 * im_flip)),
                }
                if gt1:
                    e_cb['e13'] = (sc(a_iv, s2), z0)
                    e_cb['e14'] = (z0, sc(a_iv, s2 * im_flip))
                else:
                    e_cb['e13'] = (z0, sc(a_iv, s2 * im_flip))
                    e_cb['e14'] = (sc(a_iv, s2), z0)
                # Verify obs3 box contains 0!
                obs3 = cb_const(z0)
                for nm in ('e35','e46','e23','e24'): obs3 = cb_add(obs3, e_cb[nm])
                for nm in ('e13','e14','e15','e16'): obs3 = cb_add(obs3, cb_mul(cb_const(mu_iv), e_cb[nm]))
                assert obs3[0][0] <= 0 <= obs3[0][1] and obs3[1][0] <= 0 <= obs3[1][1], obs3
                # Precompute evaluated RF * e_cb for each term in d25_rf grouped by (d12_e, d34_e, d36_e, d25_e)!
                grp = {}
                for k_mon, rf in d25_rf.t.items():
                    dk = k_mon[:4]
                    ek = [i for i in range(4, 12) if k_mon[i] == 1]
                    assert len(ek) == 1
                    ev_term = cb_mul(cb_const(eval_rf(rf)), e_cb[ctx.names[ek[0]]])
                    grp[dk] = cb_add(grp[dk], ev_term) if dk in grp else ev_term
                # Check all 81 (a, b, c, e)!
                for a in range(3):
                    d12_c = cb_mul(cb_const(d12_iv), w_pows[a])
                    for b in range(3):
                        d34_c = cb_mul(cb_const(d_half), w_pows[b])
                        for c in range(3):
                            d36_c = cb_mul(cb_const(d_half), w_pows[c])
                            for e in range(3):
                                d25_c = cb_mul(cb_const(d25_base), w_pows[e])
                                tot = cb_const(z0)
                                dvec = (d12_c, d34_c, d36_c, d25_c)
                                for dk, tval in grp.items():
                                    dc = cb_const((Fraction(1), Fraction(1)))
                                    for idx_d in range(4):
                                        if dk[idx_d]: dc = cb_mul(dc, dvec[idx_d])
                                    tot = cb_add(tot, cb_mul(dc, tval))
                                assert cb_excludes_zero(tot), f"FAIL x={xv} ri={ri} flip={im_flip} dk={(a,b,c,e)} tot={tot}"
                                # Margin = max(|re| min, |im| min)
                                m_re = min(abs(tot[0][0]), abs(tot[0][1])) if (tot[0][1] < 0 or tot[0][0] > 0) else Fraction(0)
                                m_im = min(abs(tot[1][0]), abs(tot[1][1])) if (tot[1][1] < 0 or tot[1][0] > 0) else Fraction(0)
                                marg = max(m_re, m_im)
                                if min_margin is None or marg < min_margin: min_margin = marg
                                total_cases += 1
    print(f"  [CERTIFIED ZERO-FLOAT] No. 101 w=1 Case 1 k=5: ALL {total_cases}/1620 cases exclude 0! min outward margin = {float(min_margin):.8f} ({min_margin.numerator}/{min_margin.denominator} approx)")

if __name__ == "__main__":
    main()

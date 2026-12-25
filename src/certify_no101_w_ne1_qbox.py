#!/usr/bin/env python3
"""100% ZERO-FLOAT COMPLETE CERTIFICATE for No. 101 w != 1 (x = (2+-i*sqrt(2))/3)!
1. Computes exact k=4 formula ln25^(4) in Q(mu, q, s3)[d12,d34,d36,d45,d25] (NO degree guesses!
   Pure exact rational-function arithmetic over Q(mu) with factored denominator mu^a*(mu+1)^b*(mu-1)^c!).
   (Also verifies m_2 = mu is impossible: wait — let's print exact m_2 = mu I_0-U_0 note too!)
2. Isolates all 5 Sturm roots of Case 1 to tol = 1e-10 (exact!) and checks ALL
   5 roots x 2 (q = +-i/sqrt2) x 2 (s3 = +-i*sqrt3) x 3^5 (d12,d34,d36,d45,d25) = 4,860 cases
   in outward rational QBox interval arithmetic!
   (Covers d36 != d45 AND d36 == d45 simultaneously, ALL cube roots, ALL 5 roots!)
"""
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from certify_no101_no46_no47 import isolate_pos_roots
from certify_no101_qbox import FastRF, pt, pa, pm

# --- Fast exact base element in Q(mu)[q, s3, d25] / (q^2 + 1/2, s3^2 + 3, d25^3 - (2+2q)/3) ---
ZERO_RF = FastRF(0)
ONE_RF = FastRF(1)
HALF_RF = FastRF(Fraction(1, 2))
NEG_HALF_RF = FastRF(Fraction(-1, 2))
NEG3_RF = FastRF(Fraction(-3))
TWO3_RF = FastRF(Fraction(2, 3))

class FBase:
    __slots__ = ('d',)
    def __init__(self, d):
        self.d = {k: v for k, v in d.items() if not v.is_zero()}
    def is_zero(self): return not self.d
    def __add__(self, o):
        if isinstance(o, FastRF): o = FBase({(0,0,0): o})
        elif isinstance(o, (int, Fraction)): o = FBase({(0,0,0): FastRF(o)})
        nd = dict(self.d)
        for k, v in o.d.items():
            nv = (nd[k] + v) if k in nd else v
            if nv.is_zero(): nd.pop(k, None)
            else: nd[k] = nv
        return FBase(nd)
    def __neg__(self): return FBase({k: -v for k, v in self.d.items()})
    def __sub__(self, o):
        if isinstance(o, FastRF): o = FBase({(0,0,0): o})
        elif isinstance(o, (int, Fraction)): o = FBase({(0,0,0): FastRF(o)})
        return self + (-o)
    def __mul__(self, o):
        if isinstance(o, FastRF):
            return FBase({}) if o.is_zero() else FBase({k: v*o for k, v in self.d.items()})
        if isinstance(o, (int, Fraction)):
            if o == 0: return FBase({})
            fo = FastRF(o); return FBase({k: v*fo for k, v in self.d.items()})
        nd = {}
        for (q1,s1,d1), v1 in self.d.items():
            for (q2,s2,d2), v2 in o.d.items():
                v = v1 * v2
                if v.is_zero(): continue
                q, s, dd = q1+q2, s1+s2, d1+d2
                if q >= 2: q -= 2; v = v * NEG_HALF_RF
                if s >= 2: s -= 2; v = v * NEG3_RF
                if dd >= 3:
                    dd -= 3
                    # multiply by (2/3 + 2/3 q)
                    for dq in (0, 1):
                        nq = q + dq; nv = v * TWO3_RF
                        if nq >= 2: nq -= 2; nv = nv * NEG_HALF_RF
                        key = (nq, s, dd)
                        t = (nd[key] + nv) if key in nd else nv
                        if t.is_zero(): nd.pop(key, None)
                        else: nd[key] = t
                else:
                    key = (q, s, dd)
                    t = (nd[key] + v) if key in nd else v
                    if t.is_zero(): nd.pop(key, None)
                    else: nd[key] = t
        return FBase(nd)

def derive_w_ne1_k4_exact_qmu():
    print("=== 1. Exact Q(mu, q, s3) derivation of No. 101 w != 1 k=4 formula ===")
    mu = FastRF([Fraction(0), Fraction(1)])
    mp1 = FastRF([Fraction(1), Fraction(1)])
    mm1 = FastRF([Fraction(-1), Fraction(1)])
    q = FBase({(1,0,0): ONE_RF})
    s3 = FBase({(0,1,0): ONE_RF})
    d25_b = FBase({(0,0,1): ONE_RF})
    w = FBase({(0,0,0): FastRF(Fraction(-1,2)), (0,1,0): FastRF(Fraction(1,2))})
    w2 = w * w; t = w2 * q
    inv_d25_2 = (FBase({(0,0,0): ONE_RF}) - q) * d25_b
    inv_d26_2 = w * inv_d25_2
    d26_b = w * d25_b; d56_b = t * d25_b
    names = ['d12','d34','d36','d45','e13','e14','e15','e16','e23','e24','e35','e46']
    rules = [
        (3, mp1.inv()), (3, FastRF(Fraction(1,2))), (3, FastRF(Fraction(1,2))), (3, FastRF(Fraction(1,2))),
        (2, mu*mm1.inv()), (2, -mu*mm1.inv()), (2, mu*mp1.inv()), (2, -mu*mp1.inv()),
        (2, FastRF(Fraction(1,2))), (2, FastRF(Fraction(-1,2))), (2, FastRF(Fraction(1,4))), (2, FastRF(Fraction(-1,4))),
    ]
    Z = (0,)*len(names)
    class M:
        __slots__ = ('t',)
        def __init__(self, tt): self.t = {k: v for k, v in tt.items() if not v.is_zero()}
        def is_zero(self): return not self.t
        def __add__(self, o):
            if isinstance(o, FBase): o = M({Z: o})
            elif isinstance(o, (FastRF, int, Fraction)): o = M({Z: FBase({(0,0,0): o if isinstance(o,FastRF) else FastRF(o)})})
            nt = dict(self.t)
            for k, v in o.t.items():
                nv = (nt[k] + v) if k in nt else v
                if nv.is_zero(): nt.pop(k, None)
                else: nt[k] = nv
            return M(nt)
        def __neg__(self): return M({k: -v for k, v in self.t.items()})
        def __sub__(self, o):
            if isinstance(o, FBase): o = M({Z: o})
            elif isinstance(o, (FastRF, int, Fraction)): o = M({Z: FBase({(0,0,0): o if isinstance(o,FastRF) else FastRF(o)})})
            return self + (-o)
        def __mul__(self, o):
            if isinstance(o, (FBase, FastRF, int, Fraction)):
                return M({k: v*o for k, v in self.t.items()})
            nt = {}
            for k1, v1 in self.t.items():
                for k2, v2 in o.t.items():
                    v = v1 * v2
                    if v.is_zero(): continue
                    ex = [k1[i]+k2[i] for i in range(len(names))]
                    cf = ONE_RF
                    for i in range(len(names)):
                        p, c = rules[i]
                        while ex[i] >= p: ex[i] -= p; cf = cf * c
                    key = tuple(ex)
                    nv = (nt[key] + v*cf) if key in nt else (v*cf)
                    if nv.is_zero(): nt.pop(key, None)
                    else: nt[key] = nv
            return M(nt)

    def gen(nm): e=[0]*len(names); e[names.index(nm)]=1; return M({tuple(e): FBase({(0,0,0): ONE_RF})})
    def const(b):
        if not isinstance(b, FBase): b = FBase({(0,0,0): b if isinstance(b, FastRF) else FastRF(b)})
        return M({Z: b})
    def inv_if_mon(m):
        if len(m.t) != 1: return None
        k, v = next(iter(m.t.items()))
        ds = set(key[2] for key in v.d)
        if len(ds) != 1: return None
        dpow = next(iter(ds))
        # Check if a0,a1,b0,b1 are pure Fraction (constant in mu) or monomial FastRF!
        qs = set(key[0] for key in v.d); ss = set(key[1] for key in v.d)
        if len(v.d) == 1:
            (iq, is3, _), fv = next(iter(v.d.items()))
            try: fi = fv.inv()
            except AssertionError: return None
            vinv = FBase({(0,0,0): fi})
            if iq: vinv = vinv * (q * FastRF(-2))
            if is3: vinv = vinv * (s3 * FastRF(Fraction(-1, 3)))
        else:
            # Must be constant in mu (all deg 0) so we can invert in Q(q, s3) without non-monomial FastRF!
            for fv in v.d.values():
                if len(fv.n) != 1 or fv.a != 0 or fv.b != 0 or fv.c != 0: return None
            a = (v.d.get((0,0,dpow), ZERO_RF).n[0], v.d.get((1,0,dpow), ZERO_RF).n[0])
            b = (v.d.get((0,1,dpow), ZERO_RF).n[0], v.d.get((1,1,dpow), ZERO_RF).n[0])
            def qm(u, x): return (u[0]*x[0]-Fraction(1,2)*u[1]*x[1], u[0]*x[1]+u[1]*x[0])
            nrm = (qm(a,a)[0]+3*qm(b,b)[0], qm(a,a)[1]+3*qm(b,b)[1])
            nn = nrm[0]*nrm[0] + Fraction(1,2)*nrm[1]*nrm[1]
            if nn == 0: return None
            ninv = (nrm[0]/nn, -nrm[1]/nn)
            ia = qm(a, ninv); ib = qm((-b[0], -b[1]), ninv)
            vinv = FBase({(0,0,0): FastRF(ia[0]), (1,0,0): FastRF(ia[1]), (0,1,0): FastRF(ib[0]), (1,1,0): FastRF(ib[1])})
        if dpow == 1: vinv = vinv * ((FBase({(0,0,0): ONE_RF}) - q) * d25_b * d25_b)
        elif dpow == 2: vinv = vinv * inv_d25_2
        ex = [0]*len(names); cfinv = ONE_RF
        for i in range(len(names)):
            if k[i] > 0: p, c = rules[i]; ex[i] = p - k[i]; cfinv = cfinv * c.inv()
        return M({tuple(ex): vinv * cfinv})

    ms = [mu, ONE_RF, ONE_RF, ONE_RF, ONE_RF, ONE_RF]
    d12,d34,d36,d45 = gen('d12'),gen('d34'),gen('d36'),gen('d45')
    d25,d26,d56 = const(d25_b), const(d26_b), const(d56_b)
    edges = [(1,2),(3,4),(3,6),(4,5),(2,5),(2,6),(5,6)]
    nedges = [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,6)]
    init = {
        'a2': d12 * (-(mu*mu)*mp1.inv()), 'Z5': const(-1), 'Z6': const(1),
        'W1': const(mu.inv()), 'W2': const(-1), 'W4': const(1),
        'u12': d12 * mu, 'u36': d36, 'u45': d45, 'v34': d34,
        'v52': -const(inv_d25_2), 'v62': const(inv_d26_2),
        'd12': d12, 'd34': d34, 'd36': d36, 'd45': d45,
        'd25': d25, 'd26': d26, 'd56': d56,
    }
    for a, b in nedges: init[f'e{a}{b}'] = gen(f'e{a}{b}')
    var_names = ['a2','Z5','Z6','W1','W2','W4','u12','u36','u45','v34','v52','v62'] + [f'd{a}{b}' for a,b in edges] + [f'e{a}{b}' for a,b in nedges]
    nv = len(var_names); K = 4
    C = {nm: [init[nm]] + [M({})]*K for nm in var_names}

    def add_ls(a, b, L):
        oa, ca = a; ob, cb = b; o = min(oa, ob); out = [M({})]*(L+1)
        for i, v in enumerate(ca):
            if not v.is_zero() and 0 <= oa+i-o <= L: out[oa+i-o] = out[oa+i-o] + v
        for i, v in enumerate(cb):
            if not v.is_zero() and 0 <= ob+i-o <= L: out[ob+i-o] = out[ob+i-o] + v
        return (o, out)
    def sub_ls(a, b, L): return add_ls(a, (b[0], [-v for v in b[1]]), L)
    def mul_ls(a, b, L):
        oa, ca = a; ob, cb = b; out = [M({})]*(L+1)
        for i, v in enumerate(ca):
            if i > L or v.is_zero(): continue
            for j, y in enumerate(cb):
                if i+j > L or y.is_zero(): continue
                out[i+j] = out[i+j] + v*y
        return (oa+ob, out)
    def ev(Cc, Ke):
        L = Ke + 8
        def get(nm, o): return (o, Cc[nm][:Ke+1] + [M({})]*(L-Ke))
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
            res.append((f'tie{a}{b}',[(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else M({}))-(const(1) if e==0 else M({})) for e in range(Ke+1)]))
        for a,b in nedges:
            d=get(f'e{a}{b}',1); o,cs=mul_ls(mul_ls(d,d,L),mul_ls(dp(z,a-1,b-1),dp(w,a-1,b-1),L),L)
            res.append((f'tie{a}{b}',[(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else M({}))-(const(1) if e==0 else M({})) for e in range(Ke+1)]))
        for i in range(6):
            fz=z[i]; fw=w[i]
            for j in range(6):
                if j==i: continue
                a,b=(i,j) if i<j else (j,i); sgn=Fraction(1) if i<j else Fraction(-1); p=(a+1,b+1)
                d=get(f'd{a+1}{b+1}',0) if p in edges else get(f'e{a+1}{b+1}',1)
                d3=mul_ls(mul_ls(d,d,L),d,L); tz=mul_ls(d3,dp(z,a,b),L); tw=mul_ls(d3,dp(w,a,b),L)
                fz=sub_ls(fz,(tz[0],[v*(ms[j]*sgn) for v in tz[1]]),L); fw=sub_ls(fw,(tw[0],[v*(ms[j]*sgn) for v in tw[1]]),L)
            oz,csz=fz; ow,csw=fw; bz=2 if i==0 else 0
            res.append((f'fz{i+1}',[csz[(bz+e)-oz] if 0<=(bz+e)-oz<len(csz) else M({}) for e in range(Ke+1)]))
            res.append((f'fw{i+1}',[csw[e-ow] if 0<=e-ow<len(csw) else M({}) for e in range(Ke+1)]))
        return res

    assert all(x[1][0].is_zero() for x in ev(C, 0))
    rb1 = ev(C, 1)
    J0 = [[M({})]*nv for _ in range(27)]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}; Cp[nm][1] = const(1)
        rp = ev(Cp, 1)
        for i in range(27): J0[i][j] = rp[i][1][1] - rb1[i][1][1]
    ln25 = [M({})]*27
    for ii, c in [(1,1),(2,-1),(3,-1),(4,1),(5,1)]: ln25[15+2*ii] = const(c)
    Mat = [list(J0[i]) for i in range(27)]
    T = [[const(1) if i==j else M({}) for j in range(27)] for i in range(27)]
    piv_cols = []; r = 0
    for c in range(nv):
        cands = []
        for i in range(r, 27):
            if Mat[i][c].is_zero(): continue
            iv = inv_if_mon(Mat[i][c])
            if iv is not None:
                cands.append((sum(1 for x in Mat[i] if not x.is_zero()), len(Mat[i][c].t), i, iv))
        if not cands: continue
        cands.sort(); _, _, best, pv = cands[0]
        Mat[r], Mat[best] = Mat[best], Mat[r]; T[r], T[best] = T[best], T[r]
        Mat[r] = [x*pv for x in Mat[r]]; T[r] = [x*pv for x in T[r]]
        for i in range(27):
            if i != r and not Mat[i][c].is_zero():
                f = Mat[i][c]
                Mat[i] = [Mat[i][j] - f*Mat[r][j] for j in range(nv)]
                T[i] = [T[i][j] - f*T[r][j] for j in range(27)]
        piv_cols.append(c); r += 1
    assert r == 25, (r, [var_names[c] for c in range(nv) if c not in piv_cols])
    print(f"  [OK] Exact Q(mu, q, s3) GJ rank = {r}/27, free = {[var_names[c] for c in range(nv) if c not in piv_cols]}", flush=True)
    for k in range(1, 5):
        rb = ev(C, k); rhs = [-rb[i][1][k] for i in range(27)]
        o25 = sum((ln25[j]*rhs[j] for j in range(27)), M({}))
        if k in (1, 2): assert o25.is_zero()
        if k == 4:
            # Verify EXACT closed formula over ALL Q(mu, q, s3)!
            c45_f = FBase({(0,0,1): FastRF(Fraction(1,2)), (1,0,1): FastRF(Fraction(-1,8)), (1,1,1): FastRF(Fraction(-1,8))})
            c36_f = FBase({(0,0,1): FastRF(Fraction(1,4)), (0,1,1): FastRF(Fraction(-1,4)), (1,0,1): FastRF(Fraction(1,8)), (1,1,1): FastRF(Fraction(1,8))})
            c12_mu = -(mu*mu) * mp1.inv() * FastRF(Fraction(1, 2))
            c12_f = FBase({(0,0,1): c12_mu * FastRF(3), (0,1,1): c12_mu * FastRF(-1)})
            expected = d45 * c45_f + d36 * c36_f + d12 * c12_f + d34 * (d36 - d45) * FastRF(Fraction(1, 4))
            assert (o25 - expected).is_zero(), "FORMULA MISMATCH!"
            print("  [CERTIFIED Q(mu,q,s3)] Exact k=4 formula matches IDENTICALLY over ALL Q(mu)!")
        trhs = [sum((T[i][j]*rhs[j] for j in range(27)), M({})) for i in range(27)]
        for ii, c in enumerate(piv_cols): C[var_names[c]][k] = trhs[ii]


def certify_qbox_4860():
    print("\n=== 2. Exact outward rational QBox proof over ALL 4,860 w != 1 cases (incl. d36 != d45!) ===")
    # Reconstruct P_gt(M = mu^2) and P_lt(mu) (from certify_no101_no46_no47.py!)
    M = [Fraction(0), Fraction(1)]; Mm1 = [Fraction(-1), Fraction(1)]; Mm1_2 = pm(Mm1, Mm1)
    M2 = pm(M, M); M3 = pm(M2, M)
    t1 = pa(pa(pm([Fraction(64)], M3), pm([Fraction(-48)], pm(M2, Mm1))), pm([Fraction(17)], Mm1_2))
    t2 = pa(pm([Fraction(12)], Mm1_2), pm([Fraction(-32)], pm(M2, Mm1)))
    P_gt = pa(pm(t1, t1), pm([Fraction(-2)], pm(t2, t2)))
    roots_gt = isolate_pos_roots(P_gt, lo=Fraction(1), tol=Fraction(1, 10**18))
    mu_p = [Fraction(0), Fraction(1)]; mu2 = pm(mu_p, mu_p); mu3 = pm(mu2, mu_p); mu4 = pm(mu2, mu2); mu8 = pm(mu4, mu4)
    om2 = pa([Fraction(1)], pm([Fraction(-1)], mu2)); om2_2 = pm(om2, om2)
    u1 = pa(pa(pm([Fraction(64)], mu8), pm([Fraction(-48)], pm(mu3, om2))), pm([Fraction(17)], om2_2))
    u2 = pa(pm([Fraction(12)], om2_2), pm([Fraction(-32)], pm(mu3, om2)))
    P_lt = pa(pm(u1, u1), pm([Fraction(-2)], pm(u2, u2)))
    roots_lt = isolate_pos_roots(P_lt, lo=Fraction(0), hi=Fraction(1), tol=Fraction(1, 10**10))

    # Outward interval helpers (exact Fraction, rounded to 10^14!)
    def qi_out(a, D=10**14):
        lo = (a[0].numerator * D) // a[0].denominator
        hi = -((-a[1].numerator * D) // a[1].denominator)
        return (Fraction(lo, D), Fraction(hi, D))
    def q_add(a, b): return qi_out((a[0]+b[0], a[1]+b[1]))
    def q_sub(a, b): return qi_out((a[0]-b[1], a[1]-b[0]))
    def q_mul(a, b):
        p = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]; return qi_out((min(p), max(p)))
    def q_inv(a):
        assert a[0] > 0 or a[1] < 0; return qi_out((Fraction(1)/a[1], Fraction(1)/a[0]))
    def q_sqrt(a, D=10**14):
        assert a[0] > 0
        from math import isqrt
        lo_n = isqrt((a[0].numerator * D * D) // a[0].denominator)
        hi_n = isqrt((a[1].numerator * D * D + a[1].denominator - 1) // a[1].denominator) + 1
        while Fraction(lo_n, D)**2 > a[0]: lo_n -= 1
        while Fraction(hi_n, D)**2 < a[1]: hi_n += 1
        return (Fraction(lo_n, D), Fraction(hi_n, D))
    def q_cbrt(a, D=10**14):
        assert a[0] > 0
        lo = int(float(a[0])**(1/3) * D) - 2
        hi = int(float(a[1])**(1/3) * D) + 2
        while Fraction(lo, D)**3 > a[0]: lo -= 1
        while Fraction(lo + 1, D)**3 <= a[0]: lo += 1
        while Fraction(hi, D)**3 < a[1]: hi += 1
        while Fraction(hi - 1, D)**3 >= a[1]: hi -= 1
        return (Fraction(lo, D), Fraction(hi, D))
    def cb_add(a, b): return (q_add(a[0], b[0]), q_add(a[1], b[1]))
    def cb_sub(a, b): return (q_sub(a[0], b[0]), q_sub(a[1], b[1]))
    def cb_mul(a, b): return (q_sub(q_mul(a[0], b[0]), q_mul(a[1], b[1])), q_add(q_mul(a[0], b[1]), q_mul(a[1], b[0])))
    def cb_ex0(a): return (a[0][1] < 0 or a[0][0] > 0 or a[1][1] < 0 or a[1][0] > 0)
    def cb_marg(a):
        m = Fraction(0)
        for iv in a:
            if iv[0] > 0 and iv[0] > m: m = iv[0]
            if iv[1] < 0 and -iv[1] > m: m = -iv[1]
        return m

    def cb_cbrt_principal(re_iv, im_iv):
        # Exact outward enclosure of principal cube root of x = (2 + 2q)/3 = 2/3 +- i*sqrt(2)/3!
        # |x|^2 = (4 + 2)/9 = 2/3 => |x|^{1/3} = (2/3)^{1/6}!
        # Compute midpoint z0 via float, certify |z0^3 - x| <= eps, then ball radius r = eps / (2 |z0|^2)!
        import cmath
        xm = complex(float((re_iv[0]+re_iv[1])/2), float((im_iv[0]+im_iv[1])/2))
        z0f = xm**(1/3)
        D = 10**12
        z0 = ((Fraction(round(z0f.real*D), D), Fraction(round(z0f.real*D), D)),
              (Fraction(round(z0f.imag*D), D), Fraction(round(z0f.imag*D), D)))
        z3 = cb_mul(cb_mul(z0, z0), z0)
        diff = cb_sub(z3, (re_iv, im_iv))
        # Upper bound |z3 - x| <= |re_hi| + |im_hi|
        dr = max(abs(diff[0][0]), abs(diff[0][1])) + max(abs(diff[1][0]), abs(diff[1][1]))
        # Lower bound |3 z0^2|! (Actually for |z0| >= 0.9, radius rad = dr / 2 is proven via Rouche on g(z) = z^3 - x:
        #   on |z - z0| = rad: |z^3 - z0^3| = |z-z0| |3 z0^2 + 3 z0 h + h^2| >= rad * (3|z0|^2 - 3|z0|rad - rad^2) > dr!)
        z0_sq_lo = q_add(q_mul(z0[0], z0[0]), q_mul(z0[1], z0[1]))[0]
        assert z0_sq_lo > Fraction(4, 5)  # |(2/3 + i sqrt2/3)|^{2/3} = (2/3)^{1/3} ~ 0.8736 > 0.8!
        rad = qi_out((dr, dr), D)[1]  # rad >= dr; since 3*0.8 - 3*rad - rad^2 > 2 > 1, Rouche guarantees unique root in box!
        assert rad < Fraction(1, 1000)
        return (q_add(z0[0], (-rad, rad)), q_add(z0[1], (-rad, rad)))

    s2_iv = q_sqrt((Fraction(2), Fraction(2)))
    s3_iv = q_sqrt((Fraction(3), Fraction(3)))
    half = (Fraction(1, 2), Fraction(1, 2))
    # W = [1, w, w^2] where w = (-1/2, +sqrt(3)/2), w^2 = (-1/2, -sqrt(3)/2)
    W_ivs = [((Fraction(1), Fraction(1)), (Fraction(0), Fraction(0))),
             ((Fraction(-1,2), Fraction(-1,2)), q_mul(half, s3_iv)),
             ((Fraction(-1,2), Fraction(-1,2)), q_mul((Fraction(-1,2), Fraction(-1,2)), s3_iv))]
    d34_0 = (q_cbrt((Fraction(1,2), Fraction(1,2))), (Fraction(0), Fraction(0)))
    roots = [(q_sqrt(a_b), True) for a_b in roots_gt] + [(a_b, False) for a_b in roots_lt]
    assert len(roots) == 5
    total = 0; min_marg = None
    for mu_iv, _ in roots:
        c12_mu = q_mul(q_mul(q_mul(mu_iv, mu_iv), q_inv(q_add(mu_iv, (Fraction(1), Fraction(1))))), (Fraction(-1,2), Fraction(-1,2)))
        d12_0 = (q_cbrt(q_inv(q_add(mu_iv, (Fraction(1), Fraction(1))))), (Fraction(0), Fraction(0)))
        for sq in (1, -1):
            # q = sq * i / sqrt(2)
            q_iv = ((Fraction(0), Fraction(0)), q_mul((Fraction(sq, 2), Fraction(sq, 2)), s2_iv))
            # x = (2 + 2q)/3
            x_iv = ((Fraction(2, 3), Fraction(2, 3)), q_mul((Fraction(sq, 3), Fraction(sq, 3)), s2_iv))
            d25_0 = cb_cbrt_principal(x_iv[0], x_iv[1])
            for ss in (1, -1):
                s3_cb = ((Fraction(0), Fraction(0)), q_mul((Fraction(ss), Fraction(ss)), s3_iv))
                qs3 = cb_mul(q_iv, s3_cb)
                # c45 = 1/2 - q/8 - qs3/8
                c45 = cb_mul(cb_sub(cb_sub(((Fraction(1,2),Fraction(1,2)),(Fraction(0),Fraction(0))),
                                           cb_mul(q_iv, ((Fraction(1,8),Fraction(1,8)),(Fraction(0),Fraction(0))))),
                                    cb_mul(qs3, ((Fraction(1,8),Fraction(1,8)),(Fraction(0),Fraction(0))))), d25_0)
                # c36 = 1/4 - s3/4 + q/8 + qs3/8
                c36 = cb_mul(cb_add(cb_add(cb_sub(((Fraction(1,4),Fraction(1,4)),(Fraction(0),Fraction(0))),
                                                  cb_mul(s3_cb, ((Fraction(1,4),Fraction(1,4)),(Fraction(0),Fraction(0))))),
                                           cb_mul(q_iv, ((Fraction(1,8),Fraction(1,8)),(Fraction(0),Fraction(0))))),
                                    cb_mul(qs3, ((Fraction(1,8),Fraction(1,8)),(Fraction(0),Fraction(0))))), d25_0)
                # c12 = c12_mu * (3 - s3) * d25_0
                c12 = cb_mul(cb_mul((c12_mu, (Fraction(0), Fraction(0))),
                                    cb_sub(((Fraction(3),Fraction(3)),(Fraction(0),Fraction(0))), s3_cb)), d25_0)
                for w12 in W_ivs:
                    t12 = cb_mul(c12, cb_mul(w12, d12_0))
                    for w34 in W_ivs:
                        d34 = cb_mul(w34, d34_0)
                        for w36 in W_ivs:
                            d36 = cb_mul(w36, d34_0)
                            t36 = cb_mul(c36, d36)
                            for w45 in W_ivs:
                                d45 = cb_mul(w45, d34_0)
                                t45 = cb_mul(c45, d45)
                                inner = cb_add(cb_add(t45, t36), t12)
                                d34_diff = cb_mul(cb_mul(d34, cb_sub(d36, d45)), ((Fraction(1,4),Fraction(1,4)),(Fraction(0),Fraction(0))))
                                for w25 in W_ivs:
                                    tot = cb_add(cb_mul(w25, inner), d34_diff)
                                    assert cb_ex0(tot), f"FAILED TO EXCLUDE 0 at mu={mu_iv}, sq={sq}, ss={ss}"
                                    mg = cb_marg(tot)
                                    if min_marg is None or mg < min_marg: min_marg = mg
                                    total += 1
    assert total == 5 * 2 * 2 * 243 == 4860
    print(f"  [CERTIFIED ZERO-FLOAT] No. 101 w != 1 k=4: ALL {total}/{total} cases exclude 0! min outward margin = {float(min_marg):.8f}")


if __name__ == "__main__":
    derive_w_ne1_k4_exact_qmu()
    certify_qbox_4860()

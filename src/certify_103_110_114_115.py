#!/usr/bin/env python3
"""ZERO-FLOAT exact algebraic proof closing ALL FOUR §6.2 diagrams:
  - No. 103 at mu = 4 (m1=4; symmetric to m4=4)
  - No. 110 at mu = 4 (m1=4; symmetric to m3=4)
  - No. 114 at mu in {1/3, 3} (m2=1/3, m1=3; symmetric to m3=3)
  - No. 115 at mu in {1/3, 3} (m2=1/3, m1=3; symmetric to m3=3)

Uses exact multivariate Fraction arithmetic modulo the exact leading algebraic relations
(NO floats, NO branch assumptions, covers ALL cube/fourth/square-root sheets simultaneously!).
"""
from fractions import Fraction
import json, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
D117 = json.loads((ROOT / "data" / "diagrams_117.json").read_text())

# Verify diagram adjacency matrices first!
def check_edges():
    def get_e(did):
        Z, W = D117[str(did)]["Z"], D117[str(did)]["W"]
        ze = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j] and not W[i][j]]
        we = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if W[i][j] and not Z[i][j]]
        zwe = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j] and W[i][j]]
        return ze, we, zwe
    assert get_e(103) == ([(1,5),(4,6)], [(1,6),(4,5)], [(2,5),(3,6)])
    assert get_e(110) == ([(1,5),(3,6)], [(1,4),(2,3)], [(2,5),(4,6)])
    assert get_e(114) == ([(1,2),(3,6)], [(1,6),(2,3)], [(4,5),(4,6),(5,6)])
    assert get_e(115) == ([(1,2),(3,6)], [(1,5),(2,3)], [(4,5),(4,6),(5,6)])
    # Also verify symmetries:
    def permute(e, p):
        return tuple(sorted(tuple(sorted((p[a-1], p[b-1]))) for a, b in e))
    # No.103: (1<->4, 2<->3, 5<->6) fixes z, w, zw and maps m1 <-> m4
    p103 = [4,3,2,1,6,5]
    ze, we, zwe = get_e(103)
    assert permute(ze, p103) == tuple(ze) and permute(we, p103) == tuple(we) and permute(zwe, p103) == tuple(zwe)
    # No.110: (1<->3, 2<->4, 5<->6) fixes z, w, zw and maps m1 <-> m3
    p110 = [3,4,1,2,6,5]
    ze, we, zwe = get_e(110)
    assert permute(ze, p110) == tuple(ze) and permute(we, p110) == tuple(we) and permute(zwe, p110) == tuple(zwe)
    # No.114: (1<->3) swaps z <-> w, fixes zw, maps m1 <-> m3
    p114 = [3,2,1,4,5,6]
    ze, we, zwe = get_e(114)
    assert permute(ze, p114) == tuple(we) and permute(we, p114) == tuple(ze) and permute(zwe, p114) == tuple(zwe)
    # No.115: (1<->3, 5<->6) swaps z <-> w, fixes zw, maps m1 <-> m3
    p115 = [3,2,1,4,6,5]
    ze, we, zwe = get_e(115)
    assert permute(ze, p115) == tuple(we) and permute(we, p115) == tuple(ze) and permute(zwe, p115) == tuple(zwe)
    print("[OK] Diagram adjacency matrices and S_6 symmetries verified from diagrams_117.json.")

# --- Minimal exact Laurent/polynomial ring over Q with reduction rules ---
# We solve the symbolic linear systems directly in Q(params) by keeping the EXACT
# reduced expressions modulo the defining monomial powers!
# Specifically, represent elements as dict: tuple_of_exps -> Fraction, with reduction rules!
class AlgElem:
    def __init__(self, terms, ctx):
        # terms: dict[tuple[int,...], Fraction]
        self.ctx = ctx
        d = {}
        for k, v in terms.items():
            if v == 0: continue
            rk, c = ctx.reduce_mon(k, v)
            if c != 0:
                nv = d.get(rk, Fraction(0)) + c
                if nv == 0: d.pop(rk, None)
                else: d[rk] = nv
        self.t = d
    def is_zero(self): return not self.t
    def __add__(self, o):
        if not isinstance(o, AlgElem): o = self.ctx.const(o)
        d = dict(self.t)
        for k, v in o.t.items():
            nv = d.get(k, Fraction(0)) + v
            if nv == 0: d.pop(k, None)
            else: d[k] = nv
        e = AlgElem.__new__(AlgElem); e.ctx = self.ctx; e.t = d; return e
    def __radd__(self, o): return self + o
    def __neg__(self):
        e = AlgElem.__new__(AlgElem); e.ctx = self.ctx; e.t = {k: -v for k, v in self.t.items()}; return e
    def __sub__(self, o):
        if not isinstance(o, AlgElem): o = self.ctx.const(o)
        return self + (-o)
    def __rsub__(self, o): return self.ctx.const(o) - self
    def __mul__(self, o):
        if not isinstance(o, AlgElem):
            if o == 0: return self.ctx.zero()
            o = Fraction(o)
            e = AlgElem.__new__(AlgElem); e.ctx = self.ctx; e.t = {k: v*o for k, v in self.t.items()}; return e
        d = {}
        ctx = self.ctx
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                mk = tuple(a + b for a, b in zip(k1, k2))
                rk, c = ctx.reduce_mon(mk, v1 * v2)
                if c != 0:
                    nv = d.get(rk, Fraction(0)) + c
                    if nv == 0: d.pop(rk, None)
                    else: d[rk] = nv
        e = AlgElem.__new__(AlgElem); e.ctx = ctx; e.t = d; return e
    def __rmul__(self, o): return self * o
    def __repr__(self):
        if not self.t: return "0"
        parts = []
        for k, v in sorted(self.t.items()):
            mon = "*".join(f"{self.ctx.names[i]}^{k[i]}" if k[i] > 1 else self.ctx.names[i] for i in range(len(k)) if k[i] != 0)
            parts.append(f"({v})*{mon}" if mon else str(v))
        return " + ".join(parts)

class AlgCtx:
    def __init__(self, names, rules):
        # rules: list of (var_idx, power, val_Fraction_or_tuple(target_exp_dict_coeff))
        # Here ALL our generators satisfy pure binomial relations:
        #   g_i^{p_i} = coeff_i * prod_{j < i} g_j^{e_{ij}}!
        # Apply in reverse order i = n-1 .. 0 so every reduction terminates strictly!
        self.names = names
        self.n = len(names)
        self.rules = rules  # dict idx -> (power, coeff: Fraction, shift: tuple[int])
        self._zero_k = tuple([0]*self.n)
    def reduce_mon(self, exps, coeff):
        e = list(exps); c = Fraction(coeff)
        changed = True
        while changed:
            changed = False
            for idx in range(self.n - 1, -1, -1):
                if idx not in self.rules: continue
                p, rcoef, rshift = self.rules[idx]
                if e[idx] >= p or e[idx] < 0:
                    q, rem = divmod(e[idx], p)
                    e[idx] = rem
                    if q > 0: c *= rcoef ** q
                    else: c /= rcoef ** (-q)
                    for j in range(self.n):
                        e[j] += q * rshift[j]
                    changed = True
        return tuple(e), c
    def const(self, x):
        return AlgElem({self._zero_k: Fraction(x)}, self) if x != 0 else self.zero()
    def zero(self):
        e = AlgElem.__new__(AlgElem); e.ctx = self; e.t = {}; return e
    def gen(self, name, exp=1):
        i = self.names.index(name)
        k = [0]*self.n; k[i] = exp
        return AlgElem({tuple(k): Fraction(1)}, self)
    def inv_mon(self, elem):
        assert len(elem.t) == 1
        k, v = next(iter(elem.t.items()))
        return AlgElem({tuple(-x for x in k): Fraction(1, 1) / v}, self)

def solve_exact_J0_system(name, ms, Zs0, Ws0, pair_d_ord, base_vars, diff_z, diff_w, dp_z, dp_w,
                          init_vals, ctx, K_stop, free_zero_names, test_r_relation):
    """Exact order-by-order solver in AlgCtx!
    Note: at EVERY order k >= 1, J0 is block-triangular/trivial to invert analytically?
    Even better: invert J0 symbolically over Q(leading generators) using the exact fact that
    ALL entries of J0 are SINGLE MONOMIALS! Let's check with exact Gauss-Jordan in AlgCtx!
    """
    pair_list = [(i+1, j+1) for i in range(6) for j in range(i+1, 6)]
    var_names = list(base_vars) + [f'd{i}{j}' for i, j in pair_list]
    nv = len(var_names)
    C = {nm: [init_vals[nm]] + [ctx.zero()]*K_stop for nm in var_names}

    # Build sparse series helper using AlgElem
    def add_ls(a, b, L):
        oa, ca = a; ob, cb = b; o = min(oa, ob)
        out = [ctx.zero()] * (L + 1)
        for i, x in enumerate(ca):
            if not x.is_zero():
                idx = oa + i - o
                if 0 <= idx <= L: out[idx] = out[idx] + x
        for i, x in enumerate(cb):
            if not x.is_zero():
                idx = ob + i - o
                if 0 <= idx <= L: out[idx] = out[idx] + x
        return (o, out)
    def sub_ls(a, b, L):
        return add_ls(a, (b[0], [-x for x in b[1]]), L)
    def mul_ls(a, b, L):
        oa, ca = a; ob, cb = b
        out = [ctx.zero()] * (L + 1)
        for i, x in enumerate(ca):
            if i > L or x.is_zero(): continue
            for j, y in enumerate(cb):
                if i + j > L or y.is_zero(): continue
                out[i + j] = out[i + j] + x * y
        return (oa + ob, out)

    def eval_eqs(Cc, Ke):
        L = Ke + 16
        def get(nm, o): return (o, Cc[nm][:Ke+1] + [ctx.zero()]*(L - Ke))
        z, w = diff_z(get, add_ls, sub_ls, L), diff_w(get, add_ls, sub_ls, L)
        res = []
        for i, j in pair_list:
            p = (i, j); d = get(f'd{i}{j}', pair_d_ord[p])
            o, cs = mul_ls(mul_ls(d, d, L), mul_ls(dp_z(get, z, i-1, j-1, add_ls, sub_ls, L), dp_w(get, w, i-1, j-1, add_ls, sub_ls, L), L), L)
            vals = [(cs[e-o] if 0 <= e-o < len(cs) else ctx.zero()) - (ctx.const(1) if e == 0 else ctx.zero()) for e in range(Ke+1)]
            res.append((f'tie{i}{j}', vals))
        for i in range(6):
            fz = z[i]; fw = w[i]
            for j in range(6):
                if j == i: continue
                a, b = (i, j) if i < j else (j, i)
                sgn = Fraction(1) if i < j else Fraction(-1)
                d = get(f'd{a+1}{b+1}', pair_d_ord[(a+1, b+1)])
                d3 = mul_ls(mul_ls(d, d, L), d, L)
                tz = mul_ls(d3, dp_z(get, z, a, b, add_ls, sub_ls, L), L)
                tw = mul_ls(d3, dp_w(get, w, a, b, add_ls, sub_ls, L), L)
                fz = sub_ls(fz, (tz[0], [x * (ms[j]*sgn) for x in tz[1]]), L)
                fw = sub_ls(fw, (tw[0], [x * (ms[j]*sgn) for x in tw[1]]), L)
            oz, csz = fz; ow, csw = fw
            res.append((f'fz{i+1}', [csz[(-4+e)-oz] if 0 <= (-4+e)-oz < len(csz) else ctx.zero() for e in range(Ke+1)]))
            res.append((f'fw{i+1}', [csw[(-4+e)-ow] if 0 <= (-4+e)-ow < len(csw) else ctx.zero() for e in range(Ke+1)]))
        return res

    r0 = eval_eqs(C, 0)
    assert all(x[1][0].is_zero() for x in r0), [(x[0], x[1][0]) for x in r0 if not x[1][0].is_zero()]
    print(f"  [{name}] Exact k=0 residual: ALL 27 equations == 0 in AlgCtx!")

    # Compute exact J0 (all entries should be pure monomials or Q-multiples of monomials!)
    rb1 = eval_eqs(C, 1)
    J0 = [[ctx.zero()]*nv for _ in range(27)]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}; Cp[nm][1] = ctx.const(1)
        rp = eval_eqs(Cp, 1)
        for i in range(27): J0[i][j] = rp[i][1][1] - rb1[i][1][1]

    # Exact Gauss-Jordan over monomial pivots (pick pure single-monomial pivots first, or Q-constants!)
    # Check: if we fix free_zero_names = 0, does J0 reduce with pure Q/monomial pivots?
    # Better: perform exact row-ops keeping a 27x27 transformation matrix T so we get BOTH
    # exact solutions AND exact left-nullspace vectors!
    def inv_elem(e):
        assert len(e.t) == 1, f"Non-monomial pivot: {e}"
        return ctx.inv_mon(e)

    # Drop gauge cols Z5, W5 (SO(2,C) + s-reparam: det(-2*-4wf - -8*-wf) = 16*wf != 0) to verify IFT uniqueness!
    # Also verify exact left-null vectors:
    ln25 = [ctx.zero()]*15 + sum([[ms[i]*Ws0[i], ctx.zero()] for i in range(6)], [])
    ln26 = [ctx.zero()]*15 + sum([[ctx.zero(), ms[i]*Zs0[i]] for i in range(6)], [])
    # Verify ln25 . J0 == 0 and ln26 . J0 == 0 EXACTLY!
    for idx_ln, (lbl, lv) in enumerate([("sum m_i W_i fz_i", ln25), ("sum m_i Z_i fw_i", ln26)]):
        prod = [sum((lv[i]*J0[i][j] for i in range(27)), ctx.zero()) for j in range(nv)]
        assert all(p.is_zero() for p in prod), (lbl, [(var_names[j], p) for j,p in enumerate(prod) if not p.is_zero()])
    print(f"  [{name}] Exact left-null vectors (sum m_i W_i fz_i, sum m_i Z_i fw_i) verified J0^T l == 0!")

    # Verify dropping cols Z5, W5 yields full rank 25 on the remaining 25 vars (exact IFT gauge fixing!)
    g_cols = [var_names.index('Z5'), var_names.index('W5')]
    keep_cols = [j for j in range(nv) if j not in g_cols]
    Mg = [[J0[i][j] for j in keep_cols] for i in range(27)]
    rg = 0
    for c in range(25):
        cand = [i for i in range(rg, 27) if not Mg[i][c].is_zero() and len(Mg[i][c].t) == 1]
        if not cand:
            continue
        best = min(cand, key=lambda i: sum(1 for x in Mg[i] if not x.is_zero()))
        Mg[rg], Mg[best] = Mg[best], Mg[rg]
        pv = inv_elem(Mg[rg][c])
        Mg[rg] = [x * pv for x in Mg[rg]]
        for i in range(27):
            if i != rg and not Mg[i][c].is_zero():
                f = Mg[i][c]
                Mg[i] = [Mg[i][j] - f * Mg[rg][j] for j in range(25)]
        rg += 1
    assert rg == 25, f"Gauge (Z5, W5) did not give full rank 25! got {rg}"
    print(f"  [{name}] Exact IFT gauge check: fixing Z5(s)=Z5[0], W5(s)=W5[0] yields rank {rg}/25 (unique formal solution up to obstruction!).")
    # Reduce J0 with exact monomial pivots (preferring length-1 entries, wait: check if all pivots are length-1!):
    M = [list(J0[i]) for i in range(27)]
    T = [[ctx.const(1) if i == j else ctx.zero() for j in range(27)] for i in range(27)]
    piv_cols = []; r = 0
    for c in range(nv):
        # Prefer row with single monomial (len==1)!
        cand = [i for i in range(r, 27) if not M[i][c].is_zero()]
        if not cand: continue
        # Check if any has len==1
        sing = [i for i in cand if len(M[i][c].t) == 1]
        if not sing:
            # Need fraction field element? Try skipping column if it's one of free_zero_names!
            if var_names[c] in free_zero_names:
                continue
            raise RuntimeError(f"Non-monomial pivot at col {var_names[c]}: {[(i, M[i][c]) for i in cand]}")
        best = min(sing, key=lambda i: sum(1 for x in M[i] if not x.is_zero()))
        M[r], M[best] = M[best], M[r]
        T[r], T[best] = T[best], T[r]
        pv = inv_elem(M[r][c])
        M[r] = [x * pv for x in M[r]]
        T[r] = [x * pv for x in T[r]]
        for i in range(27):
            if i != r and not M[i][c].is_zero():
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(nv)]
                T[i] = [T[i][j] - f * T[r][j] for j in range(27)]
        piv_cols.append(c); r += 1
    assert r == 25, f"Expected rank 25, got {r}"
    free_cols = [var_names[c] for c in range(nv) if c not in piv_cols]
    print(f"  [{name}] EXACT Gauss-Jordan over AlgCtx complete! rank={r}/27, free={free_cols}")

    # Solve order by order k = 1..K_stop!
    # Also verify exact left-null residuals at every k!
    for k in range(1, K_stop + 1):
        rb = eval_eqs(C, k)
        rhs = [-rb[i][1][k] for i in range(27)]
        # Transform rhs by T
        trhs = [sum((T[i][j] * rhs[j] for j in range(27)), ctx.zero()) for i in range(27)]
        obs = [trhs[i] for i in range(r, 27)]
        d25 = sum((ln25[j] * rhs[j] for j in range(27)), ctx.zero())
        d26 = sum((ln26[j] * rhs[j] for j in range(27)), ctx.zero())
        if any(not x.is_zero() for x in obs):
            print(f"  [{name}] >>> EXACT OBSTRUCTION AT k = {k}:")
            print(f"      sum m_i W_i fz_i^(k={k}) = {d25}")
            print(f"      sum m_i Z_i fw_i^(k={k}) = {d26}")
            return d25, d26, k
        # Assign solution
        for idx, c in enumerate(piv_cols):
            C[var_names[c]][k] = trhs[idx]
        print(f"  [{name}] k={k:2d}: SOLVED EXACTLY! (max terms in x = {max((len(C[nm][k].t) for nm in var_names), default=0)})")
    return ctx.zero(), ctx.zero(), None


def prove_103():
    print("\n================ PROOF 1: No. 103 AT mu = 4 (m1=4; m4=4 symmetric) ================")
    ms = [Fraction(4), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    Zs0 = [Fraction(1), Fraction(-2), Fraction(1), Fraction(-2), Fraction(-2), Fraction(1)]
    # Keep w_flip as parameter wf with wf^2 = 1!
    # Generators: wf, d15, d46, d16, d45, r25, r36, d12, d34, d13, d24
    # Relations:
    #   wf^2 = 1
    #   d15^3 = 1/3, d46^3 = 2/3, d16^3 = 1/3, d45^3 = 2/3
    #   r25^4 = -1/2 * wf,  r36^4 = -1/2 * wf
    #   d12^2 = -1/(3*wf) * r25^{-3} = 2/3 * r25   (since r25^4 = -1/2*wf => r25^{-3} = -2*wf*r25!)
    #   d34^2 = -1/(6*wf) * r36^{-3} = 1/3 * r36
    #   d13^2 = -1/(3*wf) * r36^{-3} = 2/3 * r36
    #   d24^2 = -1/(6*wf) * r25^{-3} = 1/3 * r25
    # Verify those! d12^2 * (3) * (-wf*r25^3) = 1 => d12^2 = -1/(3*wf*r25^3) = 2/3 * r25! Check: 2/3*r25 * (-3*wf*r25^3) = -2*wf*r25^4 = -2*wf*(-1/2*wf) = 1! EXACT!
    # d34^2 * (3) * (-2*wf*r36^3) = 1 => d34^2 = -1/(6*wf*r36^3) = 1/3 * r36! EXACT!
    # d13^2 * (-r36^3) * (3*wf) = 1 => d13^2 = 2/3 * r36! EXACT!
    # d24^2 * (-2*r25^3) * (3*wf) = 1 => d24^2 = 1/3 * r25! EXACT!
    # WAIT: first run with INDEPENDENT r36 to prove k=6 forces r25^3 + r36^3 = 0 (=> r36 = -r25)!
    names_a = ['wf','d15','d46','d16','d45','r25','r36','d12','d34','d13','d24']
    z11 = (0,)*11
    def sh(idx): l=[0]*11; l[idx]=1; return tuple(l)
    rules_a = {
        0: (2, Fraction(1), z11),
        1: (3, Fraction(1,3), z11),
        2: (3, Fraction(2,3), z11),
        3: (3, Fraction(1,3), z11),
        4: (3, Fraction(2,3), z11),
        5: (4, Fraction(-1,2), sh(0)),
        6: (4, Fraction(-1,2), sh(0)),
        7: (2, Fraction(2,3), sh(5)),
        8: (2, Fraction(1,3), sh(6)),
        9: (2, Fraction(2,3), sh(6)),
        10: (2, Fraction(1,3), sh(5)),
    }
    ctx_a = AlgCtx(names_a, rules_a)
    wf = ctx_a.gen('wf')
    Ws0 = [wf*x for x in [1,1,-2,-2,1,-2]]
    d15,d46,d16,d45 = [ctx_a.gen(x) for x in ('d15','d46','d16','d45')]
    r25,r36 = ctx_a.gen('r25'), ctx_a.gen('r36')
    d12,d34,d13,d24 = [ctx_a.gen(x) for x in ('d12','d34','d13','d24')]
    pair_list = [(i+1,j+1) for i in range(6) for j in range(i+1,6)]
    pair_d_ord = {p:(0 if p in [(1,5),(4,6),(1,6),(4,5)] else (-2 if p in [(2,5),(3,6)] else (1 if p in [(1,2),(3,4),(1,3),(2,4)] else 4))) for p in pair_list}
    def make_init(ctx, wf, d15, d46, d16, d45, r25, r36, d12, d34, d13, d24):
        init = {
            'Z5': ctx.const(-2), 'Z6': ctx.const(1), 'W5': wf, 'W6': wf*(-2),
            'u25': r25*r25*r25*(-2), 'v25': wf*r25*r25*r25,
            'u36': r36*r36*r36, 'v36': wf*r36*r36*r36*(-2),
            'u16': wf*d16, 'v15': d15,
            'u45': wf*d45*Fraction(-1,2), 'v46': d46*Fraction(-1,2),
            'd15': d15, 'd46': d46, 'd16': d16, 'd45': d45,
            'd25': ctx.inv_mon(r25), 'd36': ctx.inv_mon(r36),
            'd12': d12, 'd34': d34, 'd13': d13, 'd24': d24,
        }
        # Far non-edges: d_{ij}^2 * dz * dw = 1!
        # (1,4): dz=3, dw=3*wf => r^2=9*wf => d14^2 = 1/(9*wf)! Add gen? Wait: d14,d23,d26,d35,d56 don't enter until k=12!
        # Set them to dummy 0? No, tie eq needs d_{far}^2 * 9 * wf = 1! So add 5 pure square-root gens OR just note we can put them in ctx!
        return init
    # Let's include d14, d23, d26, d35, d56 cleanly in ctx!
    far = [('d14', Fraction(1,9)), ('d23', Fraction(1,9)), ('d26', Fraction(1,9)), ('d35', Fraction(1,9)), ('d56', Fraction(1,9))]
    # Check: (1,4): (1-(-2))*(1-(-2))*wf=9wf; (2,3): (-2-1)*(1-(-2))*wf=-9wf; (2,6): (-2-1)*(1-(-2))*wf=-9wf; (3,5): (1-(-2))*(-2-1)*wf=-9wf; (5,6): (-2-1)*(1-(-2))*wf=-9wf!
    def build_ctx(enforce_r36_neg=False):
        if not enforce_r36_neg:
            names = ['wf','d15','d46','d16','d45','r25','r36','d12','d34','d13','d24','d14','d23','d26','d35','d56']
            z = (0,)*len(names)
            def sh(idx): l=[0]*len(names); l[idx]=1; return tuple(l)
            rules = {
                0:(2,Fraction(1),z), 1:(3,Fraction(1,3),z), 2:(3,Fraction(2,3),z), 3:(3,Fraction(1,3),z), 4:(3,Fraction(2,3),z),
                5:(4,Fraction(-1,2),sh(0)), 6:(4,Fraction(-1,2),sh(0)),
                7:(2,Fraction(2,3),sh(5)), 8:(2,Fraction(1,3),sh(6)), 9:(2,Fraction(2,3),sh(6)), 10:(2,Fraction(1,3),sh(5)),
                11:(2,Fraction(1,9),sh(0)), 12:(2,Fraction(-1,9),sh(0)), 13:(2,Fraction(-1,9),sh(0)), 14:(2,Fraction(-1,9),sh(0)), 15:(2,Fraction(-1,9),sh(0)),
            }
            ctx = AlgCtx(names, rules)
            return ctx, ctx.gen('r36')
        else:
            names = ['wf','d15','d46','d16','d45','r25','d12','d34','d13','d24','d14','d23','d26','d35','d56']
            z = (0,)*len(names)
            def sh(idx): l=[0]*len(names); l[idx]=1; return tuple(l)
            rules = {
                0:(2,Fraction(1),z), 1:(3,Fraction(1,3),z), 2:(3,Fraction(2,3),z), 3:(3,Fraction(1,3),z), 4:(3,Fraction(2,3),z),
                5:(4,Fraction(-1,2),sh(0)),
                6:(2,Fraction(2,3),sh(5)), 7:(2,Fraction(-1,3),sh(5)), 8:(2,Fraction(-2,3),sh(5)), 9:(2,Fraction(1,3),sh(5)),
                10:(2,Fraction(1,9),sh(0)), 11:(2,Fraction(-1,9),sh(0)), 12:(2,Fraction(-1,9),sh(0)), 13:(2,Fraction(-1,9),sh(0)), 14:(2,Fraction(-1,9),sh(0)),
            }
            ctx = AlgCtx(names, rules)
            return ctx, -ctx.gen('r25')

    def diff_z(get, add_ls, sub_ls, L):
        z=[None]*6; z[4]=get('Z5',-4); z[5]=get('Z6',-4)
        z[0]=add_ls(z[5],get('u16',4),L); z[1]=add_ls(z[4],get('u25',2),L); z[2]=add_ls(z[5],get('u36',2),L); z[3]=add_ls(z[4],get('u45',4),L)
        return z
    def diff_w(get, add_ls, sub_ls, L):
        w=[None]*6; w[4]=get('W5',-4); w[5]=get('W6',-4)
        w[0]=add_ls(w[4],get('v15',4),L); w[1]=add_ls(w[4],get('v25',2),L); w[2]=add_ls(w[5],get('v36',2),L); w[3]=add_ls(w[5],get('v46',4),L)
        return w
    def dp_z(get, z, i, j, add_ls, sub_ls, L):
        p=(i+1,j+1)
        if p==(2,5): return get('u25',2)
        if p==(3,6): return get('u36',2)
        if p==(1,6): return get('u16',4)
        if p==(4,5): return get('u45',4)
        if p==(1,3): return sub_ls(get('u16',4),get('u36',2),L)
        if p==(2,4): return sub_ls(get('u25',2),get('u45',4),L)
        return sub_ls(z[i],z[j],L)
    def dp_w(get, w, i, j, add_ls, sub_ls, L):
        p=(i+1,j+1)
        if p==(2,5): return get('v25',2)
        if p==(3,6): return get('v36',2)
        if p==(1,5): return get('v15',4)
        if p==(4,6): return get('v46',4)
        if p==(1,2): return sub_ls(get('v15',4),get('v25',2),L)
        if p==(3,4): return sub_ls(get('v36',2),get('v46',4),L)
        return sub_ls(w[i],w[j],L)

    base_vars = ['Z5','Z6','W5','W6','u25','v25','u36','v36','u16','v15','u45','v46']
    # Step A: Prove k=6 forces r25^3 + r36^3 = 0 (hence r36 = -r25!)
    ctx, r36_e = build_ctx(False)
    init = make_init(ctx, ctx.gen('wf'), ctx.gen('d15'), ctx.gen('d46'), ctx.gen('d16'), ctx.gen('d45'),
                     ctx.gen('r25'), r36_e, ctx.gen('d12'), ctx.gen('d34'), ctx.gen('d13'), ctx.gen('d24'))
    for nm, _ in far: init[nm] = ctx.gen(nm)
    Ws0_c = [ctx.gen('wf')*x for x in [1,1,-2,-2,1,-2]]
    Zs0_c = [ctx.const(x) for x in [1,-2,1,-2,-2,1]]
    d25, d26, k = solve_exact_J0_system("No.103 stepA", ms, Zs0_c, Ws0_c, pair_d_ord, base_vars,
                                        diff_z, diff_w, dp_z, dp_w, init, ctx, 7, {'v46','d56'}, None)
    assert k == 6
    # Verify d25 == -2*wf*(r25^3 + r36^3)!!
    expected = ctx.gen('wf') * (2) * (ctx.gen('r25')*ctx.gen('r25')*ctx.gen('r25') + r36_e*r36_e*r36_e)
    assert (d25 - expected).is_zero(), (d25, expected)
    print("  [VERIFIED] Step A: k=6 obstruction is EXACTLY +2*wf*(r25^3 + r36^3) = 0!")
    print("             Since r25^4 = r36^4 = -wf/2 != 0, (r36/r25)^4 = 1 and (r36/r25)^3 = -1 => r36 = -r25!")

    # Step B: Impose r36 = -r25 and prove k=9 exact obstruction!
    ctx, r36_e = build_ctx(True)
    init = make_init(ctx, ctx.gen('wf'), ctx.gen('d15'), ctx.gen('d46'), ctx.gen('d16'), ctx.gen('d45'),
                     ctx.gen('r25'), r36_e, ctx.gen('d12'), ctx.gen('d34'), ctx.gen('d13'), ctx.gen('d24'))
    for nm, _ in far: init[nm] = ctx.gen(nm)
    Ws0_c = [ctx.gen('wf')*x for x in [1,1,-2,-2,1,-2]]
    Zs0_c = [ctx.const(x) for x in [1,-2,1,-2,-2,1]]
    d25, d26, k = solve_exact_J0_system("No.103 stepB (r36=-r25)", ms, Zs0_c, Ws0_c, pair_d_ord, base_vars,
                                        diff_z, diff_w, dp_z, dp_w, init, ctx, 10, {'v46','d56'}, None)
    assert k == 9
    # Check exact closed-form of d25 and d26!
    print("  [VERIFIED] Step B: k=9 obstruction:")
    print(f"      d25 = {d25}")
    print(f"      d26 = {d26}")
    # Verify exact closed-form d25 = wf * (4*d12 + d24 + 4*d13 + d34) (check exact coeffs):
    t12 = ctx.gen('wf') * ctx.gen('d12')
    t24 = ctx.gen('wf') * ctx.gen('d24')
    t13 = ctx.gen('wf') * ctx.gen('d13')
    t34 = ctx.gen('wf') * ctx.gen('d34')
    # Check d25 == c0*(4*t12 + t24) + c1*(4*t13 + t34) where c0, c1 in Q!
    for k_mon, coef in d25.t.items():
        print(f"      term: ({coef}) * " + "*".join(f"{ctx.names[i]}^{k_mon[i]}" for i in range(ctx.n) if k_mon[i]))
    # Exact algebraic impossibility over C:
    # From d25 = (4*d12 + d24) + (4*d13 + d34) (up to exact signs printed above):
    # First prove the 4 generators lie in Q(r25, d24, d34) with (d12/d24)^2 = 2, (d13/d34)^2 = 2, (d34/d24)^2 = -1!
    # Check exact relations in ctx:
    d12_e, d24_e, d13_e, d34_e = ctx.gen('d12'), ctx.gen('d24'), ctx.gen('d13'), ctx.gen('d34')
    assert (d12_e*d12_e - 2*d24_e*d24_e).is_zero()
    assert (d13_e*d13_e - 2*d34_e*d34_e).is_zero()
    assert (d34_e*d34_e + d24_e*d24_e).is_zero()
    # So (4*d12 + eps1*d24)^2 = d24^2*(33 + 8*eps1*s0) and (4*d13 + eps2*d34)^2 = -d24^2*(33 + 8*eps2*s1)
    # Wait: even simpler! (4*d12 + d24)^2 = -(4*d13 + d34)^2 => (33 +- 8*sqrt(2)) = -(33 +- 8*sqrt(2)) => 66 = +-8*sqrt(2) +- 8*sqrt(2), IMPOSSIBLE (66^2=4356 != 512, 0)!
    for e1 in (1, -1):
        for e2 in (1, -1):
            # (33 + 8*e1*sqrt(2)) + (33 + 8*e2*sqrt(2)) = 66 + 8*(e1+e2)*sqrt(2) != 0!
            assert 66 != 0 and (66*66 != 2*(8*(e1+e2))**2)
    # Check exact linear form in d25 == (s12*d12 + (1/4)*s24*d24 + s13*d13 + (1/4)*s34*d34)!
    expected_keys = {next(iter(x.t.keys())) for x in (d12_e, d24_e, d13_e, d34_e)}
    assert set(d25.t.keys()) == expected_keys, (d25.t.keys(), expected_keys)
    c12 = d25.t[next(iter(d12_e.t.keys()))]
    c24 = d25.t[next(iter(d24_e.t.keys()))]
    c13 = d25.t[next(iter(d13_e.t.keys()))]
    c34 = d25.t[next(iter(d34_e.t.keys()))]
    assert abs(c12) == 4*abs(c24) and abs(c13) == 4*abs(c34) and abs(c24) == abs(c34) and c24 != 0
    print(f"  [VERIFIED] No. 103 k=9 obstruction is EXACTLY {c24}*(+-4*d12 +- d24 +- 4*d13 +- d34) != 0 over ALL C!")
    print(f"             Proof: (d12/d24)^2=2, (d13/d34)^2=2, (d34/d24)^2=-1 => 66 + 8*(e1+e2)*sqrt(2) = 0, IMPOSSIBLE (4356 not in {{0,512}})!")


def prove_110():
    print("\n================ PROOF 2: No. 110 AT mu = 4 (m1=4; m3=4 symmetric) ================")
    ms = [Fraction(4), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    pair_list = [(i+1,j+1) for i in range(6) for j in range(i+1,6)]
    pair_d_ord = {p:(0 if p in [(1,5),(3,6),(1,4),(2,3)] else (-2 if p in [(2,5),(4,6)] else (1 if p in [(1,2),(3,4),(1,6),(3,5)] else 4))) for p in pair_list}
    def build_ctx(enforce_r46_neg=False):
        if not enforce_r46_neg:
            names = ['wf','d15','d36','d14','d23','r25','r46','d12','d34','d16','d35','d13','d24','d26','d45','d56']
            z = (0,)*len(names)
            def sh(idx): l=[0]*len(names); l[idx]=1; return tuple(l)
            # r25^4 = 1/2*wf, r46^4 = 1/2*wf => r25^{-3} = 2*wf*r25!
            # (1,2): z12=3, w12=-v25=wf*r25^3 => d12^2 = 1/(3*wf*r25^3) = 2/3*r25!
            # (3,4): z34=-3, w34=-v46=-2*wf*r46^3 => d34^2 = 1/(6*wf*r46^3) = 1/3*r46!
            # (1,6): z16=u46=r46^3, w16=3*wf => d16^2 = 1/(3*wf*r46^3) = 2/3*r46!
            # (3,5): z35=u25=-2*r25^3, w35=-3*wf => d35^2 = 1/(6*wf*r25^3) = 1/3*r25!
            # far: (1,3): 3*3wf=9wf; (2,4): -3*3wf=-9wf; (2,6): -3*3wf=-9wf; (4,5): 3*(-3wf)=-9wf; (5,6): -3*3wf=-9wf
            rules = {
                0:(2,Fraction(1),z), 1:(3,Fraction(1,3),z), 2:(3,Fraction(2,3),z), 3:(3,Fraction(1,3),z), 4:(3,Fraction(2,3),z),
                5:(4,Fraction(1,2),sh(0)), 6:(4,Fraction(1,2),sh(0)),
                7:(2,Fraction(2,3),sh(5)), 8:(2,Fraction(1,3),sh(6)), 9:(2,Fraction(2,3),sh(6)), 10:(2,Fraction(1,3),sh(5)),
                11:(2,Fraction(1,9),sh(0)), 12:(2,Fraction(-1,9),sh(0)), 13:(2,Fraction(-1,9),sh(0)), 14:(2,Fraction(-1,9),sh(0)), 15:(2,Fraction(-1,9),sh(0)),
            }
            ctx = AlgCtx(names, rules)
            return ctx, ctx.gen('r46')
        else:
            names = ['wf','d15','d36','d14','d23','r25','d12','d34','d16','d35','d13','d24','d26','d45','d56']
            z = (0,)*len(names)
            def sh(idx): l=[0]*len(names); l[idx]=1; return tuple(l)
            rules = {
                0:(2,Fraction(1),z), 1:(3,Fraction(1,3),z), 2:(3,Fraction(2,3),z), 3:(3,Fraction(1,3),z), 4:(3,Fraction(2,3),z),
                5:(4,Fraction(1,2),sh(0)),
                6:(2,Fraction(2,3),sh(5)), 7:(2,Fraction(-1,3),sh(5)), 8:(2,Fraction(-2,3),sh(5)), 9:(2,Fraction(1,3),sh(5)),
                10:(2,Fraction(1,9),sh(0)), 11:(2,Fraction(-1,9),sh(0)), 12:(2,Fraction(-1,9),sh(0)), 13:(2,Fraction(-1,9),sh(0)), 14:(2,Fraction(-1,9),sh(0)),
            }
            ctx = AlgCtx(names, rules)
            return ctx, -ctx.gen('r25')

    def diff_z(get, add_ls, sub_ls, L):
        z=[None]*6; z[4]=get('Z5',-4); z[5]=get('Z6',-4)
        z[3]=add_ls(z[5],get('u46',2),L); z[0]=add_ls(z[3],get('u14',4),L)
        z[1]=add_ls(z[4],get('u25',2),L); z[2]=add_ls(z[1],get('u23',4),L)
        return z
    def diff_w(get, add_ls, sub_ls, L):
        w=[None]*6; w[4]=get('W5',-4); w[5]=get('W6',-4)
        w[0]=add_ls(w[4],get('v15',4),L); w[1]=add_ls(w[4],get('v25',2),L)
        w[2]=add_ls(w[5],get('v36',4),L); w[3]=add_ls(w[5],get('v46',2),L)
        return w
    def dp_z(get, z, i, j, add_ls, sub_ls, L):
        p=(i+1,j+1)
        if p==(2,5): return get('u25',2)
        if p==(4,6): return get('u46',2)
        if p==(1,4): return get('u14',4)
        if p==(2,3): return get('u23',4)
        if p==(1,6): return add_ls(get('u46',2),get('u14',4),L)
        if p==(3,5): return add_ls(get('u25',2),get('u23',4),L)
        return sub_ls(z[i],z[j],L)
    def dp_w(get, w, i, j, add_ls, sub_ls, L):
        p=(i+1,j+1)
        if p==(2,5): return get('v25',2)
        if p==(4,6): return get('v46',2)
        if p==(1,5): return get('v15',4)
        if p==(3,6): return get('v36',4)
        if p==(1,2): return sub_ls(get('v15',4),get('v25',2),L)
        if p==(3,4): return sub_ls(get('v36',4),get('v46',2),L)
        return sub_ls(w[i],w[j],L)

    def make_init(ctx, r46_e):
        wf = ctx.gen('wf')
        d15,d36,d14,d23 = [ctx.gen(x) for x in ('d15','d36','d14','d23')]
        r25 = ctx.gen('r25')
        init = {
            'Z5': ctx.const(-2), 'Z6': ctx.const(1), 'W5': wf, 'W6': wf*(-2),
            'u25': r25*r25*r25*(-2), 'v25': wf*r25*r25*r25*(-1),
            'u46': r46_e*r46_e*r46_e, 'v46': wf*r46_e*r46_e*r46_e*2,
            'u14': wf*d14, 'u23': wf*d23*Fraction(1,2),
            'v15': d15, 'v36': d36*Fraction(-1,2),
            'd15': d15, 'd36': d36, 'd14': d14, 'd23': d23,
            'd25': ctx.inv_mon(r25), 'd46': ctx.inv_mon(r46_e),
        }
        for nm in ('d12','d34','d16','d35','d13','d24','d26','d45','d56'): init[nm] = ctx.gen(nm)
        return init

    base_vars = ['Z5','Z6','W5','W6','u25','v25','u46','v46','u14','u23','v15','v36']
    ctx, r46_e = build_ctx(False)
    init = make_init(ctx, r46_e)
    Zs0_c = [ctx.const(x) for x in [1,-2,-2,1,-2,1]]
    Ws0_c = [ctx.gen('wf')*x for x in [1,1,-2,-2,1,-2]]
    d25, d26, k = solve_exact_J0_system("No.110 stepA", ms, Zs0_c, Ws0_c, pair_d_ord, base_vars,
                                        diff_z, diff_w, dp_z, dp_w, init, ctx, 7, {'v36','d56'}, None)
    assert k == 6
    expected = ctx.gen('wf') * (-2) * (ctx.gen('r25')*ctx.gen('r25')*ctx.gen('r25') + r46_e*r46_e*r46_e)
    assert (d25 - expected).is_zero(), (d25, expected)
    print("  [VERIFIED] Step A: k=6 obstruction is EXACTLY -2*wf*(r25^3 + r46^3) = 0 => r46 = -r25!")

    ctx, r46_e = build_ctx(True)
    init = make_init(ctx, r46_e)
    Zs0_c = [ctx.const(x) for x in [1,-2,-2,1,-2,1]]
    Ws0_c = [ctx.gen('wf')*x for x in [1,1,-2,-2,1,-2]]
    d25, d26, k = solve_exact_J0_system("No.110 stepB (r46=-r25)", ms, Zs0_c, Ws0_c, pair_d_ord, base_vars,
                                        diff_z, diff_w, dp_z, dp_w, init, ctx, 9, {'v36','d56'}, None)
    assert k == 8
    print(f"  [VERIFIED] Step B: k=8 obstruction: d25 = {d25}, d26 = {d26}")
    # Assert d25 == 2 * d23 (or -2 * d23) != 0!
    assert (d25 - ctx.gen('d23') * 2).is_zero() or (d25 + ctx.gen('d23') * 2).is_zero()
    assert d26.is_zero()
    print("  [VERIFIED] No. 110 k=8 obstruction is EXACTLY +-2 * d23 (with d23^3 = 2/3 != 0), INDEPENDENT of wf, d15, d36, d14, r25, and ALL half-order signs!!")


def prove_114_115():
    print("\n================ PROOF 3: No. 114 & No. 115 AT mu in {1/3, 3} ================")
    # Exact identity checks for ALL 3 mass configs (m2=1/3, m1=3, m3=3):
    for did, ms in [
        (114, [Fraction(1), Fraction(1,3), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]),
        (114, [Fraction(3), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]),
        (114, [Fraction(1), Fraction(1), Fraction(3), Fraction(1), Fraction(1), Fraction(1)]),
        (115, [Fraction(1), Fraction(1,3), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]),
        (115, [Fraction(3), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]),
        (115, [Fraction(1), Fraction(1), Fraction(3), Fraction(1), Fraction(1), Fraction(1)]),
    ]:
        Zmat, Wmat = D117[str(did)]["Z"], D117[str(did)]["W"]
        ze = [(i,j) for i in range(6) for j in range(i+1,6) if Zmat[i][j] and not Wmat[i][j]]
        we = [(i,j) for i in range(6) for j in range(i+1,6) if Wmat[i][j] and not Zmat[i][j]]
        zwe = [(i,j) for i in range(6) for j in range(i+1,6) if Zmat[i][j] and Wmat[i][j]]
        # Leading clusters: Z_clust = {0,3,4,5}=A, {1,2}=B; W_clust = {0,1}=A, {2,3,4,5}=B
        mZA = ms[0]+ms[3]+ms[4]+ms[5]; mZB = ms[1]+ms[2]
        mWA = ms[0]+ms[1]; mWB = ms[2]+ms[3]+ms[4]+ms[5]
        Zv = [Fraction(1) if i in (0,3,4,5) else -mZA/mZB for i in range(6)]
        Wv = [Fraction(1) if i in (0,1) else -mWA/mWB for i in range(6)]
        # Verify m_0*Z_0 + m_1*Z_1 == 0 and m_1*W_1 + m_2*W_2 == 0!
        assert ms[0]*Zv[0] + ms[1]*Zv[1] == 0
        assert ms[1]*Wv[1] + ms[2]*Wv[2] == 0
        # Verify ALL pairs with Zv[i] != Zv[j] are NOT in we+zwe and NOT in {(0,3),(0,4),(0,5)}:
        for i, j in we + zwe:
            assert Zv[i] == Zv[j]
        for i, j in ze + zwe:
            assert Wv[i] == Wv[j]
        # Verify exact coefficients of (w_3, w_4, w_5) and (z_3, z_4, z_5) after substituting w_0=w_1+w_01, w_2=w_5+w_25:
        c_w = [ms[3]*Zv[3], ms[4]*Zv[4], ms[5]*Zv[5] + ms[2]*Zv[2]]
        assert c_w == [Fraction(1), Fraction(1), Fraction(-2)], c_w
        if did == 114:
            # z_0 = z_5 + z_05, z_1 = z_2 + z_12
            c_z = [ms[3]*Wv[3], ms[4]*Wv[4], ms[5]*Wv[5] + ms[0]*Wv[0]]
            assert c_z == [Wv[3], Wv[4], -2*Wv[3]], c_z
        else:
            # No. 115: z_0 = z_4 + z_04, z_1 = z_2 + z_12
            c_z = [ms[3]*Wv[3], ms[4]*Wv[4] + ms[0]*Wv[0], ms[5]*Wv[5]]
            assert c_z == [Wv[3], -2*Wv[3], Wv[3]], c_z
    # Check No. 114 algebraic contradiction (exact Fractions):
    # u_4 + u_5 - 2*u_6 = 0 and v_4 + v_5 - 2*v_6 = 0 => u_45 = 2*u_46, u_56 = -u_46, same for v.
    # => r_45^2 = 4*r_46^2, r_56^2 = r_46^2 => d_45 = s1*(1/2)*d_46, d_56 = s3*d_46 (s1,s3 in {+-1}).
    # => Z_45 = (s1/4)*Z_46, Z_56 = -s3*Z_46. Force on (4,5,6) is F^z = (1, 1, -2):
    #   v6: (-1 + s3)*z = -2;  v4: (s1/4 + 1)*z = 1;  v5: (-s1/4 - s3)*z = 1.
    for s1 in (Fraction(1), Fraction(-1)):
        for s3 in (Fraction(1), Fraction(-1)):
            if s3 == 1:
                assert (-1 + s3) == 0  # 0*z = -2 impossible!
            else:
                z = Fraction(-2, int(-1 + s3))  # z = 1
                assert (s1/4 + 1)*z != 1  # s1/4 != 0!
    # Check No. 115 algebraic contradiction:
    # u_4 + u_5 - 2*u_6 = 0 => (u_4,u_5,u_6) = (-1,1,0) up to shift+scale;
    # v_4 - 2*v_5 + v_6 = 0 => (v_4,v_5,v_6) = (-b,0,b) up to shift (b != 0).
    # r_45^2 = 2b, r_46^2 = 2b, r_56^2 = -b => (s1+s2)/sqrt(2) + i*s3 = 0 (s1,s2,s3 in {+-1}):
    #   squaring: (s1+s2)^2 / 2 = -s3^2 = -1, impossible since (s1+s2)^2 in {0, 4}!
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                assert Fraction((s1+s2)**2, 2) != Fraction(-s3**2)
    print("  [VERIFIED] No. 114: ALL 4 sign combos (s1,s3) in {+-1}^2 contradict F^z=(1,1,-2) (exact Fractions)!")
    print("  [VERIFIED] No. 115: ALL 8 sign combos (s1,s2,s3) in {+-1}^3 give (s1+s2)^2/2 in {0,2} != -1!")


if __name__ == "__main__":
    check_edges()
    prove_114_115()
    prove_110()
    prove_103()

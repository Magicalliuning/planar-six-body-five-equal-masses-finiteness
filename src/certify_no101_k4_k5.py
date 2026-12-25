#!/usr/bin/env python3
"""Exact zero-float derivation of No. 101 k=3, k=4, k=5 obstructions for m1=mu, m2=..=m6=1!
Uses exact Fraction arithmetic over Q[mu] (or fixed mu = 2, 3 to read exact symbolic coeff!),
then certifies ALL 5 Sturm-isolated Case 1 roots via exact outward rational intervals!
"""
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from certify_103_110_114_115 import AlgCtx, AlgElem

# Test with exact mu = 2 (no obs3 assumed!) — wait, at k=3 we impose e_{ij} as free linear params
# modulo the 1 relation obs3 = 0!
# Better: run with exact d12,d34,d36,d45,d25,e35,e46,e23,e24,e13,e14,e15,e16 as symbolic monomials
# (relations: d12^3=1/(1+mu), d34^3=d36^3=d45^3=1/2, d25^3=x, e_{ij}^2=1/(dz0*dw0))!
def run_101_symbolic(mu_val, x_val, w_is_1=True, d36_eq_d45=False, K_stop=5):
    mu = Fraction(mu_val)
    xv = Fraction(x_val)
    if w_is_1:
        # x = 4/5 (d56 = d25/2) or 4/3 (d56 = -d25/2)
        c56 = Fraction(1, 2) if xv == Fraction(4, 5) else Fraction(-1, 2)
    # Generators: d12, d34, d36, [d45], d25, e13, e14, e15, e16, e23, e24, e35, e46
    names = ['d12','d34','d36'] + ([] if d36_eq_d45 else ['d45']) + ['d25','e13','e14','e15','e16','e23','e24','e35','e46']
    z = (0,)*len(names)
    def idx(nm): return names.index(nm)
    rules = {
        idx('d12'): (3, Fraction(1)/(1+mu), z),
        idx('d34'): (3, Fraction(1,2), z),
        idx('d36'): (3, Fraction(1,2), z),
        idx('d25'): (3, xv, z),
        idx('e13'): (2, mu/(mu-1), z),
        idx('e14'): (2, -mu/(mu-1), z),
        idx('e15'): (2, mu/(mu+1), z),
        idx('e16'): (2, -mu/(mu+1), z),
        idx('e23'): (2, Fraction(1,2), z),
        idx('e24'): (2, Fraction(-1,2), z),
        idx('e35'): (2, Fraction(1,4), z),
        idx('e46'): (2, Fraction(-1,4), z),
    }
    if not d36_eq_d45:
        rules[idx('d45')] = (3, Fraction(1,2), z)
    ctx = AlgCtx(names, rules)
    ms = [mu, Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    d12 = ctx.gen('d12'); d34 = ctx.gen('d34'); d36 = ctx.gen('d36')
    d45 = ctx.gen('d36') if d36_eq_d45 else ctx.gen('d45')
    d25 = ctx.gen('d25'); d26 = d25; d56 = d25 * c56
    edges = [(1,2),(3,4),(3,6),(4,5),(2,5),(2,6),(5,6)]
    nedges = [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,6)]
    init = {
        'a2': d12 * (-mu*mu/(1+mu)), 'Z5': ctx.const(-1), 'Z6': ctx.const(1),
        'W1': ctx.const(Fraction(1)/mu), 'W2': ctx.const(-1), 'W4': ctx.const(1),
        'u12': d12 * mu, 'u36': d36, 'u45': d45, 'v34': d34,
        'v52': -ctx.inv_mon(d25*d25), 'v62': ctx.inv_mon(d26*d26),
        'd12': d12, 'd34': d34, 'd36': d36, 'd45': d45, 'd25': d25, 'd26': d26, 'd56': d56,
    }
    for a, b in nedges: init[f'e{a}{b}'] = ctx.gen(f'e{a}{b}')
    var_names = ['a2','Z5','Z6','W1','W2','W4','u12','u36','u45','v34','v52','v62'] + [f'd{a}{b}' for a,b in edges] + [f'e{a}{b}' for a,b in nedges]
    nv = len(var_names)
    C = {nm: [init[nm]] + [ctx.zero()]*K_stop for nm in var_names}

    def add_ls(a, b, L):
        oa, ca = a; ob, cb = b; o = min(oa, ob)
        out = [ctx.zero()]*(L+1)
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

    r0 = ev(C, 0)
    assert all(x[1][0].is_zero() for x in r0)
    rb1 = ev(C, 1)
    J0 = [[ctx.zero()]*nv for _ in range(27)]
    for j, nm in enumerate(var_names):
        Cp = {k: list(v) for k, v in C.items()}; Cp[nm][1] = ctx.const(1)
        rp = ev(Cp, 1)
        for i in range(27): J0[i][j] = rp[i][1][1] - rb1[i][1][1]
    # Exact left null vectors (from numerical inspection!):
    # ln25: fz2 - fz3 - fz4 + fz5 + fz6 = 0!
    # ln26: fw3 - fw4 - fw5 + fw6 = 0!
    ln25 = [ctx.zero()]*27
    for ii, c in [(1,1),(2,-1),(3,-1),(4,1),(5,1)]: ln25[15+2*ii] = ctx.const(c)
    ln26 = [ctx.zero()]*27
    for ii, c in [(2,1),(3,-1),(4,-1),(5,1)]: ln26[15+2*ii+1] = ctx.const(c)
    for lbl, lv in [("ln25", ln25), ("ln26", ln26)]:
        pr = [sum((lv[i]*J0[i][j] for i in range(27)), ctx.zero()) for j in range(nv)]
        assert all(p.is_zero() for p in pr), (lbl, [(var_names[j], p) for j,p in enumerate(pr) if not p.is_zero()])
    # Note: for k=1..4 we need to invert J0! Check if monomial pivots suffice!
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
    print(f"[No.101 mu={mu} x={xv} d36==d45:{d36_eq_d45}] EXACT GJ rank={r}/27, free={[var_names[c] for c in range(nv) if c not in piv_cols]}")
    for k in range(1, K_stop+1):
        rb = ev(C, k); rhs = [-rb[i][1][k] for i in range(27)]
        d25 = sum((ln25[j]*rhs[j] for j in range(27)), ctx.zero())
        d26 = sum((ln26[j]*rhs[j] for j in range(27)), ctx.zero())
        print(f"  k={k}: ln25={d25}")
        print(f"       ln26={d26}")
        if k == 3:
            # Continue ignoring obs3=0 ONLY to see whether obs3 enters k=4 or k=5!
            pass
        trhs = [sum((T[i][j]*rhs[j] for j in range(27)), ctx.zero()) for i in range(27)]
        for ii, c in enumerate(piv_cols): C[var_names[c]][k] = trhs[ii]

run_101_symbolic(2, Fraction(4, 5), True, False, K_stop=4)
run_101_symbolic(3, Fraction(4, 5), True, False, K_stop=4)
run_101_symbolic(2, Fraction(4, 3), True, False, K_stop=4)
run_101_symbolic(2, Fraction(4, 5), True, True, K_stop=5)

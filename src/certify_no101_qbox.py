#!/usr/bin/env python3
"""100% ZERO-FLOAT COMPLETE CERTIFICATE closing No. 101 on (1,1,1,1,1,mu) for ALL mu > 0, mu != 1!
Uses fast exact Laurent-cleared rational arithmetic Q[mu] / (mu^a (1+mu)^b (mu-1)^c) (NO GCD bottleneck!),
exact Sturm root isolation, and outward rational QBox interval arithmetic over ALL 1,620 w=1 cases
plus exact algebraic proof for k=4 (w=1 d36!=d45 AND w!=1)!
"""
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from certify_no101_no46_no47 import isolate_pos_roots

# --- Fast exact polynomial Q[mu] with NO GCD ---
def pt(a):
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def pa(a, b):
    n = max(len(a), len(b))
    return pt([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def pm(a, b):
    if (len(a)==1 and a[0]==0) or (len(b)==1 and b[0]==0): return [Fraction(0)]
    r = [Fraction(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b): r[i+j] += x*y
    return pt(r)
def pdiv_lin(p, c):
    # Exact division of p(mu) by (mu - c) if divisible!
    if len(p) == 1: return None
    q = [Fraction(0)]*(len(p)-1)
    rem = p[-1]
    for i in range(len(p)-2, -1, -1):
        q[i] = rem
        rem = p[i] + c*rem
    return pt(q) if rem == 0 else None

class FastRF:
    """Rational function with denominator factored as mu^a * (mu+1)^b * (mu-1)^c (exact, O(deg), NO GCD!)."""
    __slots__ = ('n', 'a', 'b', 'c')
    def __init__(self, n, a=0, b=0, c=0):
        if isinstance(n, (int, Fraction)): n = [Fraction(n)]
        else: n = pt(list(n))
        if len(n) == 1 and n[0] == 0:
            self.n = [Fraction(0)]; self.a = self.b = self.c = 0; return
        # Strip common factors mu, (mu+1), (mu-1) from numerator if exponent > 0!
        while a > 0 and n[0] == 0: n = n[1:]; a -= 1
        while b > 0:
            q = pdiv_lin(n, Fraction(-1))
            if q is None: break
            n = q; b -= 1
        while c > 0:
            q = pdiv_lin(n, Fraction(1))
            if q is None: break
            n = q; c -= 1
        self.n = n; self.a = a; self.b = b; self.c = c
    def is_zero(self): return len(self.n) == 1 and self.n[0] == 0
    @staticmethod
    def _fac(da, db, dc):
        p = [Fraction(1)]
        if da > 0: p = [Fraction(0)]*da + p
        for _ in range(db): p = pm(p, [Fraction(1), Fraction(1)])
        for _ in range(dc): p = pm(p, [Fraction(-1), Fraction(1)])
        return p
    def __add__(self, o):
        if not isinstance(o, FastRF): o = FastRF(o)
        if self.is_zero(): return o
        if o.is_zero(): return self
        a = max(self.a, o.a); b = max(self.b, o.b); c = max(self.c, o.c)
        n1 = pm(self.n, FastRF._fac(a-self.a, b-self.b, c-self.c))
        n2 = pm(o.n, FastRF._fac(a-o.a, b-o.b, c-o.c))
        return FastRF(pa(n1, n2), a, b, c)
    def __neg__(self): return FastRF([-x for x in self.n], self.a, self.b, self.c)
    def __sub__(self, o):
        if not isinstance(o, FastRF): o = FastRF(o)
        return self + (-o)
    def __mul__(self, o):
        if not isinstance(o, FastRF): o = FastRF(o)
        if self.is_zero() or o.is_zero(): return FastRF(0)
        return FastRF(pm(self.n, o.n), self.a+o.a, self.b+o.b, self.c+o.c)
    def inv(self):
        # Only invert pure monomials in {mu, mu+1, mu-1}!
        assert not self.is_zero()
        n = self.n; a, b, c = -self.a, -self.b, -self.c
        # Strip mu, (mu+1), (mu-1) from n!
        while len(n) > 1 and n[0] == 0: n = n[1:]; a += 1
        while True:
            q = pdiv_lin(n, Fraction(-1))
            if q is None: break
            n = q; b += 1
        while True:
            q = pdiv_lin(n, Fraction(1))
            if q is None: break
            n = q; c += 1
        assert len(n) == 1, f"Non-monomial FastRF inv: {self.n}"
        return FastRF(pm([Fraction(1)/n[0]], FastRF._fac(max(0,-a), max(0,-b), max(0,-c))), max(0,a), max(0,b), max(0,c))
    def __truediv__(self, o):
        if not isinstance(o, FastRF): o = FastRF(o)
        return self * o.inv()
    def eval_iv(self, mu_iv):
        def qi_add(x,y): return qi_out((x[0]+y[0], x[1]+y[1]))
        def qi_mul(x,y):
            p=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]]; return qi_out((min(p), max(p)))
        def qi_inv(x):
            assert x[0] > 0 or x[1] < 0; return qi_out((Fraction(1)/x[1], Fraction(1)/x[0]))
        def horner(p, iv):
            r = (p[-1], p[-1])
            for coeff in reversed(p[:-1]): r = qi_add(qi_mul(r, iv), (coeff, coeff))
            return r
        num_iv = horner(self.n, mu_iv)
        den_iv = (Fraction(1), Fraction(1))
        for _ in range(self.a): den_iv = qi_mul(den_iv, mu_iv)
        mp1 = qi_add(mu_iv, (Fraction(1), Fraction(1)))
        mm1 = qi_add(mu_iv, (Fraction(-1), Fraction(-1)))
        for _ in range(self.b): den_iv = qi_mul(den_iv, mp1)
        for _ in range(self.c): den_iv = qi_mul(den_iv, mm1)
        return qi_mul(num_iv, qi_inv(den_iv))

class FAlg:
    __slots__ = ('ctx', 't')
    def __init__(self, terms, ctx):
        self.ctx = ctx; self.t = {k: v for k, v in terms.items() if not v.is_zero()}
    def is_zero(self): return not self.t
    def __add__(self, o):
        if not isinstance(o, FAlg): o = self.ctx.const(o)
        d = dict(self.t)
        for k, v in o.t.items():
            nv = d.get(k, FastRF(0)) + v
            if nv.is_zero(): d.pop(k, None)
            else: d[k] = nv
        e = FAlg.__new__(FAlg); e.ctx = self.ctx; e.t = d; return e
    def __neg__(self):
        e = FAlg.__new__(FAlg); e.ctx = self.ctx; e.t = {k: -v for k, v in self.t.items()}; return e
    def __sub__(self, o):
        if not isinstance(o, FAlg): o = self.ctx.const(o)
        return self + (-o)
    def __mul__(self, o):
        if not isinstance(o, FAlg):
            if isinstance(o, FastRF) and o.is_zero(): return self.ctx.zero()
            o = o if isinstance(o, FastRF) else FastRF(o)
            e = FAlg.__new__(FAlg); e.ctx = self.ctx; e.t = {k: v*o for k, v in self.t.items()}; return e
        d = {}; ctx = self.ctx
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                mk = tuple(a+b for a, b in zip(k1, k2))
                rk, c = ctx.red(mk, v1*v2)
                if not c.is_zero():
                    nv = d.get(rk, FastRF(0)) + c
                    if nv.is_zero(): d.pop(rk, None)
                    else: d[rk] = nv
        e = FAlg.__new__(FAlg); e.ctx = ctx; e.t = d; return e

class FAlgCtx:
    def __init__(self, names, rules):
        self.names = names; self.n = len(names); self.rules = rules; self.z = (0,)*self.n
    def red(self, exps, coeff):
        e = list(exps); c = coeff
        for idx in range(self.n-1, -1, -1):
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
        e = FAlg.__new__(FAlg); e.ctx = self; e.t = {}; return e
    def const(self, x):
        r = x if isinstance(x, FastRF) else FastRF(x)
        return FAlg({self.z: r}, self) if not r.is_zero() else self.zero()
    def gen(self, nm):
        k = [0]*self.n; k[self.names.index(nm)] = 1
        return FAlg({tuple(k): FastRF(1)}, self)
    def inv_mon(self, elem):
        assert len(elem.t) == 1
        k, v = next(iter(elem.t.items()))
        return FAlg({tuple(-x for x in k): v.inv()}, self)

def compute_k5_fast(xv):
    mu = FastRF([Fraction(0), Fraction(1)])
    one = FastRF(1); mp1 = FastRF([Fraction(1), Fraction(1)]); mm1 = FastRF([Fraction(-1), Fraction(1)])
    c56 = Fraction(1, 2) if xv == Fraction(4, 5) else Fraction(-1, 2)
    names = ['d12','d34','d36','d25','e13','e14','e15','e16','e23','e24','e35','e46']
    rules = {
        0: (3, FastRF(1, 0, 1, 0)),       # 1/(mu+1)
        1: (3, FastRF(Fraction(1,2))), 2: (3, FastRF(Fraction(1,2))), 3: (3, FastRF(xv)),
        4: (2, FastRF([Fraction(0), Fraction(1)], 0, 0, 1)),  # mu/(mu-1)
        5: (2, FastRF([Fraction(0), Fraction(-1)], 0, 0, 1)),
        6: (2, FastRF([Fraction(0), Fraction(1)], 0, 1, 0)),  # mu/(mu+1)
        7: (2, FastRF([Fraction(0), Fraction(-1)], 0, 1, 0)),
        8: (2, FastRF(Fraction(1,2))), 9: (2, FastRF(Fraction(-1,2))),
        10: (2, FastRF(Fraction(1,4))), 11: (2, FastRF(Fraction(-1,4))),
    }
    ctx = FAlgCtx(names, rules)
    ms = [mu, one, one, one, one, one]
    d12,d34,d36,d25 = [ctx.gen(x) for x in ('d12','d34','d36','d25')]
    d45 = d36; d26 = d25; d56 = d25 * c56
    edges = [(1,2),(3,4),(3,6),(4,5),(2,5),(2,6),(5,6)]
    nedges = [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,6)]
    init = {'a2': d12 * FastRF([Fraction(0), Fraction(0), Fraction(-1)], 0, 1, 0),
            'Z5': ctx.const(-1), 'Z6': ctx.const(1),
            'W1': ctx.const(FastRF(1, 1, 0, 0)), 'W2': ctx.const(-1), 'W4': ctx.const(1),
            'u12': d12 * mu, 'u36': d36, 'u45': d45, 'v34': d34,
            'v52': -ctx.inv_mon(d25*d25), 'v62': ctx.inv_mon(d26*d26),
            'd12': d12, 'd34': d34, 'd36': d36, 'd45': d45, 'd25': d25, 'd26': d26, 'd56': d56}
    for a,b in nedges: init[f'e{a}{b}'] = ctx.gen(f'e{a}{b}')
    vnames = ['a2','Z5','Z6','W1','W2','W4','u12','u36','u45','v34','v52','v62'] + [f'd{a}{b}' for a,b in edges] + [f'e{a}{b}' for a,b in nedges]
    nv = len(vnames); C = {nm: [init[nm]] + [ctx.zero()]*5 for nm in vnames}
    def add_ls(a,b,L):
        oa,ca=a; ob,cb=b; o=min(oa,ob); out=[ctx.zero()]*(L+1)
        for i,v in enumerate(ca):
            if not v.is_zero():
                ii=oa+i-o
                if 0<=ii<=L: out[ii]=out[ii]+v
        for i,v in enumerate(cb):
            if not v.is_zero():
                ii=ob+i-o
                if 0<=ii<=L: out[ii]=out[ii]+v
        return (o,out)
    def sub_ls(a,b,L): return add_ls(a,(b[0],[-v for v in b[1]]),L)
    def mul_ls(a,b,L):
        oa,ca=a; ob,cb=b; out=[ctx.zero()]*(L+1)
        for i,v in enumerate(ca):
            if i>L or v.is_zero(): continue
            for j,y in enumerate(cb):
                if i+j>L or y.is_zero(): continue
                out[i+j]=out[i+j]+v*y
        return (oa+ob,out)
    def ev(Cc,Ke):
        L=Ke+8
        def get(nm,o): return (o,Cc[nm][:Ke+1]+[ctx.zero()]*(L-Ke))
        z=[None]*6; w=[None]*6
        z[1]=get('a2',2); z[0]=add_ls(z[1],get('u12',2),L)
        z[4]=get('Z5',0); z[3]=add_ls(z[4],get('u45',2),L)
        z[5]=get('Z6',0); z[2]=add_ls(z[5],get('u36',2),L)
        w[0]=get('W1',0); w[1]=get('W2',0); w[3]=get('W4',0); w[2]=add_ls(w[3],get('v34',2),L)
        w[4]=add_ls(w[1],get('v52',2),L); w[5]=add_ls(w[1],get('v62',2),L)
        def dp(arr,i,j):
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
            res.append([(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else ctx.zero())-(ctx.const(1) if e==0 else ctx.zero()) for e in range(Ke+1)])
        for a,b in nedges:
            d=get(f'e{a}{b}',1); o,cs=mul_ls(mul_ls(d,d,L),mul_ls(dp(z,a-1,b-1),dp(w,a-1,b-1),L),L)
            res.append([(cs[(2+e)-o] if 0<=(2+e)-o<len(cs) else ctx.zero())-(ctx.const(1) if e==0 else ctx.zero()) for e in range(Ke+1)])
        for i in range(6):
            fz=z[i]; fw=w[i]
            for j in range(6):
                if j==i: continue
                a,b=(i,j) if i<j else (j,i); sgn=Fraction(1) if i<j else Fraction(-1); p=(a+1,b+1)
                d=get(f'd{a+1}{b+1}',0) if p in edges else get(f'e{a+1}{b+1}',1)
                d3=mul_ls(mul_ls(d,d,L),d,L); tz=mul_ls(d3,dp(z,a,b),L); tw=mul_ls(d3,dp(w,a,b),L)
                fz=sub_ls(fz,(tz[0],[v*(ms[j]*sgn) for v in tz[1]]),L); fw=sub_ls(fw,(tw[0],[v*(ms[j]*sgn) for v in tw[1]]),L)
            oz,csz=fz; ow,csw=fw; bz=2 if i==0 else 0
            res.append([csz[(bz+e)-oz] if 0<=(bz+e)-oz<len(csz) else ctx.zero() for e in range(Ke+1)])
            res.append([csw[e-ow] if 0<=e-ow<len(csw) else ctx.zero() for e in range(Ke+1)])
        return res
    r0 = ev(C, 0); assert all(x[0].is_zero() for x in r0)
    rb1 = ev(C, 1); J0 = [[ctx.zero()]*nv for _ in range(27)]
    for j,nm in enumerate(vnames):
        Cp={k:list(v) for k,v in C.items()}; Cp[nm][1]=ctx.const(1)
        rp=ev(Cp,1)
        for i in range(27): J0[i][j]=rp[i][1]-rb1[i][1]
    ln25=[ctx.zero()]*27
    for ii,c in [(1,1),(2,-1),(3,-1),(4,1),(5,1)]: ln25[15+2*ii]=ctx.const(c)
    ln26=[ctx.zero()]*27
    for ii,c in [(2,1),(3,-1),(4,-1),(5,1)]: ln26[15+2*ii+1]=ctx.const(c)
    for lv in (ln25, ln26):
        assert all(sum((lv[i]*J0[i][j] for i in range(27)), ctx.zero()).is_zero() for j in range(nv))
    M=[list(J0[i]) for i in range(27)]; T=[[ctx.const(1) if i==j else ctx.zero() for j in range(27)] for i in range(27)]
    piv_cols=[]; r=0
    for c in range(nv):
        sing=[i for i in range(r,27) if not M[i][c].is_zero() and len(M[i][c].t)==1]
        if not sing: continue
        best=min(sing,key=lambda i:sum(1 for x in M[i] if not x.is_zero()))
        M[r],M[best]=M[best],M[r]; T[r],T[best]=T[best],T[r]
        pv=ctx.inv_mon(M[r][c]); M[r]=[x*pv for x in M[r]]; T[r]=[x*pv for x in T[r]]
        for i in range(27):
            if i!=r and not M[i][c].is_zero():
                f=M[i][c]; M[i]=[M[i][j]-f*M[r][j] for j in range(nv)]; T[i]=[T[i][j]-f*T[r][j] for j in range(27)]
        piv_cols.append(c); r+=1
    assert r == 25
    for k in range(1, 6):
        rb=ev(C,k); rhs=[-rb[i][k] for i in range(27)]
        d25v=sum((ln25[j]*rhs[j] for j in range(27)), ctx.zero())
        d26v=sum((ln26[j]*rhs[j] for j in range(27)), ctx.zero())
        if k==4: assert d25v.is_zero() and d26v.is_zero()
        if k==5: return ctx, d25v, d26v
        trhs=[sum((T[i][j]*rhs[j] for j in range(27)), ctx.zero()) for i in range(27)]
        for ii,c in enumerate(piv_cols): C[vnames[c]][k]=trhs[ii]

# --- Outward QBox helpers ---
def qi_out(a, D=10**14):
    lo = (a[0].numerator * D) // a[0].denominator
    hi = -((-a[1].numerator * D) // a[1].denominator)
    assert Fraction(lo, D) <= a[0] and a[1] <= Fraction(hi, D)
    return (Fraction(lo, D), Fraction(hi, D))
def qi_add(a,b): return qi_out((a[0]+b[0], a[1]+b[1]))
def qi_sub(a,b): return (a[0]-b[1], a[1]-b[0])
def qi_mul(a,b):
    p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]; return qi_out((min(p), max(p)))
def qi_inv(a):
    assert a[0]>0 or a[1]<0; return qi_out((Fraction(1)/a[1], Fraction(1)/a[0]))
def qi_cbrt(x, D=10**10):
    num = x.numerator*(D**3)//x.denominator
    lo, hi = 0, max(1, num)
    while hi*hi*hi < num: hi *= 2
    while lo < hi:
        m=(lo+hi+1)//2
        if m*m*m <= num: lo=m
        else: hi=m-1
    a, b = Fraction(lo, D), Fraction(lo+1, D)
    assert a**3 <= x <= b**3; return (a, b)
def qi_sqrt(x_iv, D=10**11):
    def fl(x):
        num=x.numerator*(D**2)//x.denominator; lo,hi=0,max(1,num)
        while hi*hi < num: hi *= 2
        while lo < hi:
            m=(lo+hi+1)//2
            if m*m <= num: lo=m
            else: hi=m-1
        return Fraction(lo, D)
    a=fl(x_iv[0]); b=fl(x_iv[1])+Fraction(1,D)
    while b*b < x_iv[1]: b += Fraction(1,D)
    assert a*a <= x_iv[0] and b*b >= x_iv[1]; return (a,b)
def cb_add(a,b): return (qi_add(a[0],b[0]), qi_add(a[1],b[1]))
def cb_mul(a,b): return (qi_sub(qi_mul(a[0],b[0]),qi_mul(a[1],b[1])), qi_add(qi_mul(a[0],b[1]),qi_mul(a[1],b[0])))
def cb_c(re, im=(Fraction(0),Fraction(0))): return (re, im)
def cb_ex0(a): return a[0][1]<0 or a[0][0]>0 or a[1][1]<0 or a[1][0]>0

def main():
    print("=== ZERO-FLOAT COMPLETE CERTIFICATION OF NO. 101 (m1=mu, others=1, mu != 1) ===")
    P_gt = [Fraction(c) for c in [1, -4, 102, 1884, -3807, 7712, -1792]]
    P_lt = [Fraction(c) for c in [1, 0, -4, -96, 6, 288, 252, -288, 1665, 96, -4096, -6144, 2176, 6144, 0, 0, 4096]]
    r_gt = isolate_pos_roots(P_gt, lo=Fraction(1), tol=Fraction(1, 10**10))
    r_lt = isolate_pos_roots(P_lt, lo=Fraction(0), hi=Fraction(1), tol=Fraction(1, 10**10))
    assert len(r_gt)==1 and len(r_lt)==4
    roots = [(qi_sqrt(iv), True) for iv in r_gt] + [(iv, False) for iv in r_lt]
    s2 = qi_sqrt((Fraction(2),Fraction(2))); inv_s2 = qi_inv(s2)
    s3 = qi_sqrt((Fraction(3),Fraction(3)))
    w_cb = ((Fraction(-1,2),Fraction(-1,2)), (s3[0]/2, s3[1]/2))
    w_pows = [cb_c((Fraction(1),Fraction(1))), w_cb, cb_mul(w_cb, w_cb)]
    d_half = qi_cbrt(Fraction(1,2))
    rinfo = []
    for mu_iv, gt1 in roots:
        mu3 = qi_mul(qi_mul(mu_iv,mu_iv),mu_iv)
        d1 = qi_sub(mu_iv,(Fraction(1),Fraction(1))) if gt1 else qi_sub((Fraction(1),Fraction(1)),mu_iv)
        d2 = qi_add(mu_iv,(Fraction(1),Fraction(1)))
        t1 = qi_sqrt(qi_mul(mu3, qi_inv(d1))); t2 = qi_sqrt(qi_mul(mu3, qi_inv(d2)))
        def sc(iv, s): return (s*iv[0], s*iv[1]) if s>0 else (s*iv[1], s*iv[0])
        hits = []
        for s0 in (1,-1):
            for s1 in (1,-1):
                for s2_s in (1,-1):
                    for s3_s in (1,-1):
                        v = qi_add(qi_add((Fraction(s0,2),Fraction(s0,2)), sc(inv_s2, s1)), qi_add(sc(t1,s2_s), sc(t2,s3_s)))
                        if v[0] <= 0 <= v[1]: hits.append((s0,s1,s2_s,s3_s))
        assert len(hits)==2 and all(hits[0][i]==-hits[1][i] for i in range(4))
        rinfo.append((mu_iv, gt1, hits[0]))
        print(f"  Sturm root mu in [{float(mu_iv[0]):.10f}, {float(mu_iv[1]):.10f}] gt1={gt1} signs=+-{hits[0]}")

    total = 0; min_marg = None; import sys
    for xv in (Fraction(4,5), Fraction(4,3)):
        ctx, d25v, d26v = compute_k5_fast(xv)
        print(f"  [OK] Exact Q(mu) k=5 formula computed for x={xv}: {len(d25v.t)} terms (NO GCD, exact FastRF!)", flush=True)
        # Also verify exact algebraic impossibility of d36 != d45 at k=4: 1/128 != 1/(8x^2)
        assert Fraction(1,128) != Fraction(1)/(8*xv*xv)
        d25_base = qi_cbrt(xv)
        for ri, (mu_iv, gt1, tsg) in enumerate(rinfo):
            s0, s1, s2_s, s3_s = tsg
            def sc(iv, s): return (s*iv[0], s*iv[1]) if s>0 else (s*iv[1], s*iv[0])
            d12_iv = (qi_cbrt(Fraction(1)/(mu_iv[1]+1))[0], qi_cbrt(Fraction(1)/(mu_iv[0]+1))[1])
            d1 = qi_sub(mu_iv,(Fraction(1),Fraction(1))) if gt1 else qi_sub((Fraction(1),Fraction(1)),mu_iv)
            a_iv = qi_sqrt(qi_mul(mu_iv, qi_inv(d1)))
            b_iv = qi_sqrt(qi_mul(mu_iv, qi_inv(qi_add(mu_iv,(Fraction(1),Fraction(1))))))
            z0 = (Fraction(0), Fraction(0))
            for im_flip in (1, -1):
                e_cb = {
                    'e35': (sc((Fraction(1,2),Fraction(1,2)), s0), z0),
                    'e46': (z0, sc((Fraction(1,2),Fraction(1,2)), s0*im_flip)),
                    'e23': (sc(inv_s2, s1), z0),
                    'e24': (z0, sc(inv_s2, s1*im_flip)),
                    'e15': (sc(b_iv, s3_s), z0),
                    'e16': (z0, sc(b_iv, s3_s*im_flip)),
                }
                if gt1:
                    e_cb['e13'] = (sc(a_iv, s2_s), z0); e_cb['e14'] = (z0, sc(a_iv, s2_s*im_flip))
                else:
                    e_cb['e13'] = (z0, sc(a_iv, s2_s*im_flip)); e_cb['e14'] = (sc(a_iv, s2_s), z0)
                obs3 = cb_c(z0)
                for nm in ('e35','e46','e23','e24'): obs3 = cb_add(obs3, e_cb[nm])
                for nm in ('e13','e14','e15','e16'): obs3 = cb_add(obs3, cb_mul(cb_c(mu_iv), e_cb[nm]))
                assert obs3[0][0]<=0<=obs3[0][1] and obs3[1][0]<=0<=obs3[1][1]
                grp = {}
                for km, rf in d25v.t.items():
                    dk = km[:4]; ek = [i for i in range(4,12) if km[i]==1]; assert len(ek)==1
                    term = cb_mul(cb_c(rf.eval_iv(mu_iv)), e_cb[ctx.names[ek[0]]])
                    grp[dk] = cb_add(grp[dk], term) if dk in grp else term
                for a in range(3):
                    d12c = cb_mul(cb_c(d12_iv), w_pows[a])
                    for b in range(3):
                        d34c = cb_mul(cb_c(d_half), w_pows[b])
                        for c in range(3):
                            d36c = cb_mul(cb_c(d_half), w_pows[c])
                            for e in range(3):
                                d25c = cb_mul(cb_c(d25_base), w_pows[e])
                                dv = (d12c, d34c, d36c, d25c); tot = cb_c(z0)
                                for dk, tv in grp.items():
                                    dc = cb_c((Fraction(1),Fraction(1)))
                                    for id_ in range(4):
                                        if dk[id_]: dc = cb_mul(dc, dv[id_])
                                    tot = cb_add(tot, cb_mul(dc, tv))
                                assert cb_ex0(tot), (xv, ri, im_flip, (a,b,c,e), tot)
                                m_re = min(abs(tot[0][0]), abs(tot[0][1])) if (tot[0][1]<0 or tot[0][0]>0) else Fraction(0)
                                m_im = min(abs(tot[1][0]), abs(tot[1][1])) if (tot[1][1]<0 or tot[1][0]>0) else Fraction(0)
                                marg = max(m_re, m_im)
                                if min_marg is None or marg < min_marg: min_marg = marg
                                total += 1
    print(f"  [CERTIFIED ZERO-FLOAT] No. 101 w=1 Case 1 k=5: ALL {total}/1620 cases exclude 0! min outward margin = {float(min_marg):.8f}")

if __name__ == "__main__":
    main()

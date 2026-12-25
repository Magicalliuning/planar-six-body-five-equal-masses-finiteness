#!/usr/bin/env python3
"""Exact algebraic investigation of No. 16 Case 4 (mu_{111}(1,1,1,mu) = 0, (9 mu^2+2)^3 = 16)!
Checks:
  1. Exact solution at (m1, m4, m5, m6) = (1, 1, 1, mu):
       x = 1/3,  r = k * s (k^3 = 2),  s = -1/(mu*(k+1)),  mu^2 = 2*(k - 1)/9!
     Wait: verify 9 mu^2 + 2 = 2 k => (9 mu^2 + 2)^3 = 8 k^3 = 16! EXACT!!
  2. Why did (1, mu111, 1, 1) have |Res| = 9.85e-7 in probe_no16_mu111.py?
     Because mu_{111}(m1, m4, m5, m6) is zero on (1, mu, 1, 1) too! Find its exact (r, s, x)!
  3. Compute the exact 9x9 left-nullvector l_kill eliminating fz_6 AND fw_6, and test dot(Z_shift)!
"""
import cmath, math
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from certify_103_110_114_115 import AlgCtx

print("=== 1. Exact Q(k, mu) verification of No. 16 Case 4 at (1, 1, 1, mu111) ===")
# Generators: k (k^3 = 2), mu (mu^2 = 2*(k-1)/9 -> Wait: put mu as generator in Q(k)?
# Easier: express everything in terms of k and mu with exact check in Q(mu)[k]/(k - (9*mu^2+2)/2)!
# Since k = (9 mu^2 + 2)/2, we ONLY need ONE generator: mu, with mu^6 = ...
# Wait: (9 mu^2 + 2)^3 = 16 => 729 mu^6 + 486 mu^4 + 108 mu^2 - 8 = 0!
# Better: let M = mu^2 = (2k - 2)/9, so k = (9M + 2)/2! Every rational fn of (k, M) is in Q(k)/(k^3 - 2)!!
names = ['k', 'mu']
# Note: in Q(k, mu), rules: k^3 = 2, wait: mu^2 = (2k-2)/9 is NOT monomial, so write a tiny exact poly mod (k^3-2)!
class Qk:
    __slots__ = ('c',) # (c0, c1, c2) for c0 + c1*k + c2*k^2, k^3 = 2
    def __init__(self, c0, c1=0, c2=0):
        self.c = (Fraction(c0), Fraction(c1), Fraction(c2))
    def is_zero(self): return self.c == (0, 0, 0)
    def __add__(self, o):
        if not isinstance(o, Qk): o = Qk(o)
        return Qk(self.c[0]+o.c[0], self.c[1]+o.c[1], self.c[2]+o.c[2])
    def __neg__(self): return Qk(-self.c[0], -self.c[1], -self.c[2])
    def __sub__(self, o): return self + (-o if isinstance(o, Qk) else Qk(-o))
    def __mul__(self, o):
        if not isinstance(o, Qk): o = Qk(o)
        a, b, c = self.c; d, e, f = o.c
        return Qk(a*d + 2*(b*f + c*e), a*e + b*d + 2*c*f, a*f + b*e + c*d)
    def inv(self):
        # Solve (a + b k + c k^2)(x + y k + z k^2) = 1 (exact 3x3 linear system!)
        a, b, c = self.c
        M = [[a, 2*c, 2*b, Fraction(1)],
             [b, a,   2*c, Fraction(0)],
             [c, b,   a,   Fraction(0)]]
        for col in range(3):
            piv = next(r for r in range(col, 3) if M[r][col] != 0)
            M[col], M[piv] = M[piv], M[col]
            iv = Fraction(1)/M[col][col]
            M[col] = [v*iv for v in M[col]]
            for r in range(3):
                if r != col:
                    f = M[r][col]; M[r] = [M[r][j]-f*M[col][j] for j in range(4)]
        return Qk(M[0][3], M[1][3], M[2][3])
    def __truediv__(self, o): return self * (o.inv() if isinstance(o, Qk) else Qk(Fraction(1)/Fraction(o)))
    def __repr__(self): return f"({self.c[0]} + {self.c[1]}*k + {self.c[2]}*k^2)"

k = Qk(0, 1, 0)
M = (k * 2 - 2) / 9  # mu^2!
# Verify (9 M + 2)^3 == 16:
assert (M*9 + 2)*(M*9 + 2)*(M*9 + 2) - 16 == Qk(0) or ((M*9 + 2)*(M*9 + 2)*(M*9 + 2) - 16).is_zero()
# Test Case 4 eqs with S := mu * s = -1/(k + 1), R := mu * r = -k/(k + 1)!
#   Wait: s = -1/(mu*(k+1)) => s^3 = -1/(mu^3*(k+1)^3) => mu*s^3 = -1/(M*(k+1)^3)!
#   Check e1: 1/r^3 + 1/s^3 + mu = 0  <=>  mu*(1/R^3 + 1/S^3) + mu = 0  <=>  (1/k^3 + 1)/S^3 + 1 = 0?
#   Check! 1/R^3 + 1/S^3 = (1/2 + 1)/S^3 = (3/2) * (-(k+1)^3) * M^1?!
#   NO! R = mu*r, so 1/r^3 = mu^3 / R^3 = mu * M / R^3!
#   Divide e1 by mu: M * (1/R^3 + 1/S^3) + 1 = 0!
S = Qk(-1) / (k + 1)
R = k * S
e1_check = M * (Qk(1)/(R*R*R) + Qk(1)/(S*S*S)) + 1
print(f"  Check e1/mu = {e1_check}  (== 0? {e1_check.is_zero()})")
assert e1_check.is_zero()
# Check e3: fw4 = -1 + mu^2*r^4 = -1 + R^4 / M!  fw5 = 1 - mu^2*s^4 = 1 - S^4 / M!
fw4 = Qk(-1) + (R*R*R*R) / M
fw5 = Qk(1) - (S*S*S*S) / M
assert (fw4 - fw5 * 2).is_zero()
print(f"  Check fw4 - 2*fw5 = {fw4 - fw5*2}  (== 0 EXACTLY in Q(k)!!)")
# Check x = -1/(mu * r^3) = -1/(M * R^3) * ... = -1 / (mu * (R/mu)^3) = -M / R^3!
x = (-M) / (R*R*R)
print(f"  Check x = {x}  (== 1/3 EXACTLY in Q(k)!!)")
assert (x - Qk(Fraction(1,3))).is_zero()
# Check U0 = 1 + mu*(r + s) = 1 + R + S!
U0 = Qk(1) + R + S
print(f"  Check U0 = {U0}  (== 0 EXACTLY in Q(k)!!)")
assert U0.is_zero()
# Check exact 9x9 Jacobian & left-nullspace in Q(k)! (Multiply d46, d56 by mu? Keep r, s scaled by mu!)
# Let dd = (1, R, S), ms_scaled = (1, 1, 1) — wait, exact row scaling:
#   fz_a = sum_{b} m_b d_{ab}^3 (z_a - z_b), fw_a = ..., t_{ab} = d_{ab}^2 (z_a-z_b)(w_a-w_b) - 1!
#   Notice d46 = R/mu, d56 = S/mu, m6 = mu => m6*d46^3 = R^3 / M, m6*d46^2 = R^2 / mu!
#   Replace var d46 -> R (so dd_R = d46*mu) and d56 -> S, and replace eq fz_6 -> mu*fz_6, fw_6 -> mu*fw_6!
#   Check! ALL entries are pure Q(k)!! ZERO `mu` needed at all!!
zz = [Qk(0), Qk(1), Qk(Fraction(1,3))]
ww = [Qk(0), Qk(1), Qk(1) - M / (Qk(Fraction(2,3)) * S * S)]
# Verify ties:
assert (Qk(1)*Qk(1)*(zz[0]-zz[1])*(ww[0]-ww[1]) - 1).is_zero()
assert (R*R*(zz[0]-zz[2])*(ww[0]-ww[2]) - M).is_zero()
assert (S*S*(zz[1]-zz[2])*(ww[1]-ww[2]) - M).is_zero()
# Build exact 9x9 Jacobian in Q(k) for vars [z4,z5,z6, w4,w5,w6, d45, R, S] and eqs [fz4,fz5,mu*fz6, fw4,fw5,mu*fw6, t45, M*t46, M*t56]:
J = [[Qk(0)]*9 for _ in range(9)]
# Force entries m_a * fz_a: (a=0,1,2 with m = (1, 1, mu)):
#   m_a*m_b*d_{ab}^3: (0,1)->1, (0,2)->R^3/M, (1,2)->S^3/M!
coeff_m = {(0,1): Qk(1), (1,0): Qk(1), (0,2): (R*R*R)/M, (2,0): (R*R*R)/M, (1,2): (S*S*S)/M, (2,1): (S*S*S)/M}
# Derivative w.r.t. var_d (1, R, S): d(m_a*m_b*d_{ab}^3)/d(var_d): (0,1)->3, (0,2)->3 R^2/M, (1,2)->3 S^2/M!
dcoeff = {(0,1): Qk(3), (1,0): Qk(3), (0,2): (R*R*3)/M, (2,0): (R*R*3)/M, (1,2): (S*S*3)/M, (2,1): (S*S*3)/M}
pr = [(0,1),(0,2),(1,2)]
for a in range(3):
    for b in range(3):
        if b==a: continue
        pi = pr.index((min(a,b),max(a,b)))
        J[a][a] += coeff_m[(a,b)]; J[a][b] -= coeff_m[(a,b)]; J[a][6+pi] += dcoeff[(a,b)]*(zz[a]-zz[b])
        J[3+a][3+a] += coeff_m[(a,b)]; J[3+a][3+b] -= coeff_m[(a,b)]; J[3+a][6+pi] += dcoeff[(a,b)]*(ww[a]-ww[b])
# Tie eqs (1, M, M):
tsc = [Qk(1), R*R, S*S]; tds = [Qk(2), R*2, S*2]
for pi, (a, b) in enumerate(pr):
    J[6+pi][a] += tsc[pi]*(ww[a]-ww[b]); J[6+pi][b] -= tsc[pi]*(ww[a]-ww[b])
    J[6+pi][3+a] += tsc[pi]*(zz[a]-zz[b]); J[6+pi][3+b] -= tsc[pi]*(zz[a]-zz[b])
    J[6+pi][6+pi] += tds[pi]*(zz[a]-zz[b])*(ww[a]-ww[b])

# Exact RREF of [J | I] in Q(k)!
AI = [list(J[i]) + [Qk(1 if i==j else 0) for j in range(9)] for i in range(9)]
rk = 0
for c in range(9):
    p = next((rr for rr in range(rk, 9) if not AI[rr][c].is_zero()), None)
    if p is None: continue
    AI[rk], AI[p] = AI[p], AI[rk]
    iv = AI[rk][c].inv(); AI[rk] = [v*iv for v in AI[rk]]
    for rr in range(9):
        if rr != rk and not AI[rr][c].is_zero():
            f = AI[rr][c]; AI[rr] = [AI[rr][j]-f*AI[rk][j] for j in range(18)]
    rk += 1
print(f"  EXACT 9x9 Jacobian rank in Q(k) = {rk}/9  (left-null dim = {9-rk})!")
lnulls = [AI[rr][9:] for rr in range(rk, 9)]
for idx, lv in enumerate(lnulls):
    # Verify exact lv * J == 0
    for c in range(9): assert sum((lv[i]*J[i][c] for i in range(9)), Qk(0)).is_zero()
    lk = [lv[i] - (lv[2] if i in (0,1,2) else (lv[5] if i in (3,4,5) else Qk(0))) for i in range(9)]
    nz = [(i, lk[i]) for i in range(9) if not lk[i].is_zero()]
    print(f"  lnull[{idx}] after eliminating (m6*fz6, m6*fw6): nz={len(nz)}")
    if nz:
        print(f"    m4*fz4: {lk[0]}")
        print(f"    m5*fz5: {lk[1]}")
        print(f"    m4*fw4: {lk[3]}")
        print(f"    m5*fw5: {lk[4]}")
        print(f"    t45,t46,t56: {lk[6]}, {lk[7]}, {lk[8]}")
        # Evaluate on shifted Z = (c - 1/3, c + 2/3, c) with (M14=2, m5=1, m6=mu), fw=0:
        c_coeff = lk[0]*2 + lk[1]*1
        const_val = lk[0]*Qk(Fraction(-2,3)) + lk[1]*Qk(Fraction(2,3))
        print(f"    dot(Z_shift, fw=0) = {const_val} + c * {c_coeff}")
        # Evaluate on Z = (c, c, c) with M14=2, m5=1, m6=mu:
        # Evaluate on fw = (2*W0, 1*W0, -3*W0):
        fw_dot = lk[3]*2 + lk[4]*1
        print(f"    dot(Z=0, fw=(2,1,-3)*W0) = W0 * {fw_dot}")
        # Evaluate on tidal fw = (2*z4, 1*z5, *)*B = (2*(c-1/3), c+2/3, *)*B:
        fw_tid_0 = lk[3]*Qk(Fraction(-2,3)) + lk[4]*Qk(Fraction(2,3))
        fw_tid_c = lk[3]*2 + lk[4]*1
        print(f"    dot(Z=0, fw_tidal=B*Z) = B * ({fw_tid_0} + c * {fw_tid_c})")
        # Evaluate on (M14=2) pure force fz4=z4-z_c: recall in 6-body (1,4,5,6) has m1+m4=2 at z4, m5=1 at z5, m6=mu at z6:
        # Wait: check pure Z = (z4, z5, z6) with z4=0, z5=1, z6=1/3, shifted by c_z!
        # Since z4-z6 = -1/3, z5-z6 = +2/3, (m1+m4)*(z4-z6) = -2/3, m5*(z5-z6) = +2/3 (zero net dipole!!).
        # Also check `dot` with pure (fz4, fz5) = (m1*z4, 0) = (z4, 0) when body 1 is at z4? That IS (2*(c-1/3), c+2/3)!
        # What about tidal fz = A * m_i * z_i, fw = B * m_i * w_i (with w_4=0, w_5=1, w_6=w6)?
        w6_val = ww[2]
        fw_w_0 = lk[4]*1
        fw_w_c = lk[3]*2 + lk[4]*1
        print(f"    dot(Z=0, fw=B*(2*d, 1*(1+d), *)) = B * ({fw_w_0} + d * {fw_w_c})")
        # Check dot with pure (fz4, fz5, fz6) = (0, 0, 0), (fw4, fw5, fw6) = (fw4, fw5, fw6) where m4 fw4 + m5 fw5 + m6 fw6 = 0:
        # AND check (fz4, fz5, fz6) = (1, 1, 1) * (m4, m5, m6) -> already c_coeff!

print("\n=== 2. Check (1, mu111, 1, 1) exact root! ===")
mu_f = math.sqrt(2*(2**(1/3)-1))/3
# Note: in probe_no16_mu111.py, Res at (1, mu111, 1, 1) was 9.85e-7! Search wider box!
import random
rng = random.Random(99)
sols = []
for _ in range(1000):
    r = complex(rng.uniform(-10,10), rng.uniform(-10,10))
    for _it in range(80):
        s = mu_f*(-1 - r)
        if abs(r)<1e-7 or abs(s)<1e-7: break
        f = 1/r**3 + mu_f/s**3 + 1
        if abs(f)<1e-13: break
        df = -3/r**4 + 3*mu_f*mu_f/s**4
        if abs(df)<1e-16: break
        r -= f/df
        if abs(r)>100: break
    s = mu_f*(-1 - r)
    if abs(r)<1e-6 or abs(s)<1e-6 or abs(r)>80: continue
    e1 = 1/r**3 + mu_f/s**3 + 1
    fw4 = -1 + r**4; fw5 = mu_f - s**4/mu_f
    e3 = mu_f*fw4 - (1+mu_f)*fw5
    if abs(e1)<1e-8 and abs(e3)<1e-4:
        if not any(abs(r-rr)<1e-4 for rr,_ in sols): sols.append((r, s))
print(f"  (1, mu111, 1, 1) roots found: {sols}")
# Check if r = -1, s = 0? No! Check (1, mu111, 1, 1) with r = 1/(k)...
# Wait: check exact mu_{111}(1, mu, 1, 1) by plugging r = -1/mu? No, check fw4=fw5*...
# Also check exact x = -1/r^3, 1-x = -mu/s^3! At mu = 0.24033359:
# Test r = -1 - s/mu: plug r in {-2..2} + i*{-2..2} — wait, check if Res(1, mu, 1, 1) == 0 is for mu = mu111 or a tiny factor!
from certify_tidal_2_3body_mu14 import psylvester_res
def check_c4_f(m1, m4, m5, m6):
    r=[Fraction(0),Fraction(1)]; s=[-m4/m6, -m4/m5]
    def pm(a,b):
        o=[Fraction(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): o[i+j]+=x*y
        return o
    def pa(a,b): return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    r3=pm(pm(r,r),r); s3=pm(pm(s,s),s); r4=pm(r3,r); s4=pm(s3,s)
    e1=pa(pa([m5*c for c in s3],[m4*c for c in r3]),[m6*c for c in pm(r3,s3)])
    e3=pa(pa([-m4*m5],[m4*m6*m6/m5*c for c in r4]),[-(m1+m4)*m4] + [0]*0)
    e3=pa(e3, [(m1+m4)*m6*m6/m4*c for c in s4])
    return psylvester_res(e1, e3)
print("  Check (1, mu111, 1, 1) Res as mu approaches mu111 (1e-6, 1e-8, 1e-10):")
for d in [1e-5, 1e-7, 1e-9]:
    mf = Fraction(mu_f).limit_denominator(int(1/d))
    print(f"    tol={d}: err={abs(float(mf)-mu_f):.2e}, Res(1,mu,1,1)={abs(float(check_c4_f(Fraction(1),mf,Fraction(1),Fraction(1)))):.3e}, Res(1,1,1,mu)={abs(float(check_c4_f(Fraction(1),Fraction(1),Fraction(1),mf))):.3e}")

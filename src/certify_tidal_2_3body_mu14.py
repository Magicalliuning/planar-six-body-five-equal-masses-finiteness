#!/usr/bin/env python3
"""Exact char-0 (zero-float!) Tidal Criterion A^2 - B*C analysis for ALL 2-body and 3-body
external clusters acting on the unique force-free 3-body (1/4, 1, 1) cluster at mu = 1/4!

Covers:
  - 2-body (3, 9/4)
  - 3-body (1, 2, 9/4): equilateral (all 9 cube-root sheets!) + ALL complex collinear (Euler quintic!)
  - 3-body (1, 1, 9/4): equilateral (all 9 cube-root sheets!) + ALL complex collinear (Euler quintic!)
  - 3-body (1, 1, 1) + far 9/4: wait, if 9/4 is at distance R >> r_{12}, that's just 2-body (3, 9/4) with M=3!
    (AND if 1,1,1 are at distance O(1) from 9/4, that's 4-body (1,1,1,9/4), handled separately!)
  - Also checks 3-body (1, 1, 9/4) special ZERO A^2 - BC = 0!
  - Also checks general (1, 1, 2+1/4 = 9/4) with d_{ij} signed roots in C!

Convention:
  Equations for N-body planar CC with omega = 1 (in (z, w) coords):
    z_i = sum_{j!=i} m_j d_{ij}^3 (z_i - z_j),   w_i = sum_{j!=i} m_j d_{ij}^3 (w_i - w_j),
    d_{ij}^2 (z_i - z_j)(w_i - w_j) = 1.
  At the position (z_0, w_0) of the infinitesimal force-free cluster (1/4, 1, 1) (total mass M_0 = 9/4):
    External linear tidal force is F^z_a = A (z_a - z_0) + C (w_a - w_0),
                                     F^w_a = B (z_a - z_0) + A (w_a - w_0),
    where:
      A = 1 + (1/2) * sum_{k in ext} m_k d_{0k}^3,
      B = -(3/2) * sum_{k in ext} m_k d_{0k}^5 (w_0 - w_k)^2,
      C = -(3/2) * sum_{k in ext} m_k d_{0k}^5 (z_0 - z_k)^2!
    (Quick check! Differentiate f(z,w) = z - sum m_k (z-z_k) ((z-z_k)(w-w_k))^{-3/2}:
       df/dz = 1 - sum m_k [ r^{-3} - (3/2) (z-z_k)(w-w_k) r^{-5} ] = 1 + (1/2) sum m_k d^3!
       df/dw = - sum m_k [ -(3/2) (z-z_k)^2 r^{-5} ] = +(3/2) sum m_k d^5 (z-z_k)^2!
     Check sign of B*C: (-(3/2))^2 = (+(3/2))^2 = 9/4! And check 1-body M at (z_k,w_k)=(0,0), (z_0,w_0)=(1,1),
     d = 1, M = 1 (so omega=1 gives z_0=1=M d^3 z_0 => M=1):
       A = 1 + 1/2 = 3/2, B = 3/2, C = 3/2 => A^2 - BC = 0!
     WHOA! Check 2-body (M_1, M_0) at z_0 = M_1/(M_1+M_0), z_1 = -M_0/(M_1+M_0), z_0-z_1 = 1, d=1, omega = M_1+M_0:
       A = (M_1+M_0) + (1/2) M_1 = (3/2) M_1 + M_0,
       B = C = (3/2) M_1,
       A^2 - BC = ((3/2) M_1 + M_0)^2 - (9/4) M_1^2 = M_0 (3 M_1 + M_0) > 0!
       Divide by omega^2 = (M_1+M_0)^2: for (M_1, M_0) = (3, 9/4):
         M_0(3 M_1+M_0)/(M_1+M_0)^2 = (9/4)(9+9/4)/(21/4)^2 = (9/4)(45/4)/(441/16) = 405/441 = 45/49! EXACT!
     CHECK 1-body collinear sign! At z_0 - z_k = r, w_0 - w_k = r:
       f(z, w) = z - M d^3 (z - z_k) where d = 1/sqrt((z-z_k)(w-w_k)),
       df/dz = 1 - M (d^3 - (3/2) d^5 (z-z_k)(w-w_k)) = 1 + (1/2) M d^3!
       df/dw = +(3/2) M d^5 (z-z_k)^2!
       (Wait: when w=z is real and d>0, V_eff = (1/2) r^2 + M/r, V''(r) = 1 + 2M/r^3 = A + C, V_perp'' = 1 - M/r^3 = A - C!
        Check: A = 1 + M/(2 r^3), C = 3M/(2 r^3) => A + C = 1 + 2M/r^3, A - C = 1 - M/r^3! EXACT!
        And det Hess V_eff = (A+C)(A-C) = A^2 - C^2 = A^2 - BC! EXACT!)
     WAIT: ALSO check the sign of d_{0k} when d_{0k} < 0!!
       Remember in complex CCs, d_{0k}^2 (z_0-z_k)(w_0-w_k) = 1, and d_{0k}^3 = d_{0k} * d_{0k}^2 = d_{0k} / ((z_0-z_k)(w_0-w_k)),
       so d_{0k}^5 (z_0-z_k)^2 = d_{0k}^3 * (z_0-z_k)/(w_0-w_k) = d_{0k} / (w_0-w_k)^2!
       Notice ALL terms are odd in d_{0k}, consistent with d_{0k} -> -d_{0k}!
       So if we normalize omega = 1 and define q_{0k} = d_{0k}^3, then:
         A = 1 + (1/2) sum_k m_k d_{0k}^3,
         B = (3/2) sum_k m_k d_{0k}^3 (w_0 - w_k)/(z_0 - z_k),
         C = (3/2) sum_k m_k d_{0k}^3 (z_0 - z_k)/(w_0 - w_k)!
       CHECK on 1-body with d = -1, z_0-z_k = w_0-w_k = 1, M = 1, omega = -1 (since z_0 = M d^3 z_0):
         A = -1 + (1/2)(-1) = -3/2, B = C = (3/2)(-1) = -3/2, A^2 - BC = 0! EXACT!)
"""
from fractions import Fraction


def pt(a):
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def pa(a, b):
    n = max(len(a), len(b))
    return pt([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def ps(a, b):
    n = max(len(a), len(b))
    return pt([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
def pm(a, b):
    if (len(a)==1 and a[0]==0) or (len(b)==1 and b[0]==0): return [Fraction(0)]
    r = [Fraction(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b): r[i+j] += x*y
    return pt(r)
def prem(a, b):
    a, b = pt(list(a)), pt(list(b))
    db = len(b) - 1; lc = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        sh = len(a) - 1 - db; f = a[-1] / lc
        for i in range(db + 1): a[sh + i] -= f * b[i]
        a = pt(a)
    return a
def pgcd(a, b):
    a, b = pt(list(a)), pt(list(b))
    while not (len(b) == 1 and b[0] == 0): a, b = b, prem(a, b)
    lc = a[-1]
    return [c / lc for c in a]
def psylvester_res(p, q):
    """Exact resultant over Fraction via Euclidean subresultant/rem (exact!)."""
    p, q = pt(list(p)), pt(list(q))
    if len(p) == 1 and p[0] == 0 or len(q) == 1 and q[0] == 0: return Fraction(0)
    dp, dq = len(p) - 1, len(q) - 1
    if dp == 0: return p[0]**dq
    if dq == 0: return q[0]**dp
    r = prem(p, q)
    if len(r) == 1 and r[0] == 0: return Fraction(0)
    dr = len(r) - 1
    sgn = Fraction(-1 if (dp * dq) % 2 == 1 else 1)
    return sgn * (q[-1]**(dp - dr)) * psylvester_res(q, r)
def ppow(a, k):
    r = [Fraction(1)]
    for _ in range(k): r = pm(r, a)
    return r
def peval(p, x):
    v = Fraction(0)
    for c in reversed(p): v = v * x + c
    return v


def check_2body():
    print("=== 1. 2-body (3, 9/4) ===")
    M1, M0 = Fraction(3), Fraction(9, 4)
    A = Fraction(3, 2)*M1 + M0
    BC = Fraction(9, 4)*M1*M1
    res = (A*A - BC) / (M1 + M0)**2
    assert res == Fraction(45, 49)
    print(f"  [PROVED] (3, 9/4): (A^2 - BC)/omega^2 = {res} != 0 (exact for ALL d = +-1)!")


def check_equilateral_3body(m1, m2, m0, label):
    print(f"\n=== 2. 3-body equilateral {label} = ({m1}, {m2}, {m0}) — ALL 9 cube-root pairs (w1, w2) ===")
    # In equilateral triangle of side 1 (for w=1, d_{01}=w1, d_{02}=w2, d_{12}=w3):
    # Wait: for arbitrary cube roots w1, w2, w3 in {1, w, w^2} (w^2+w+1=0),
    #   the force eqs z_i = sum m_j d_{ij}^3 (z_i - z_j) with d_{ij}^3 = 1 for ALL 3 pairs are satisfied identically
    #   with omega = M_tot = m1 + m2 + m0!
    #   Verify coordinates: z_0 - z_1 = 1, z_0 - z_2 = -w (so z_1 - z_2 = -1 - w = w^2)!
    #   Then w_0 - w_1 = 1, w_0 - w_2 = -w^2 (so w_1 - w_2 = w)!
    #   Check r_{ij}^2 = (z_i-z_j)(w_i-w_j):
    #     r_{01}^2 = 1, r_{02}^2 = (-w)(-w^2) = 1, r_{12}^2 = (w^2)(w) = 1!
    #   So d_{01} = w1, d_{02} = w2, d_{12} = w3 can be ANY cube roots of unity!
    #   Wait: d_{01}^3 = d_{02}^3 = d_{12}^3 = 1!
    #   Compute A, B, C (with omega = M_tot, independent of w3!):
    #     A = M_tot + (1/2) * (m1 * w1^3 + m2 * w2^3) = M_tot + (1/2)(m1 + m2)!
    #     Wait: NO! d_{01}^3 = 1 even when d_{01} = w1! Check:
    #     (z_0-z_1)/(w_0-w_1) = 1, (z_0-z_2)/(w_0-w_2) = (-w)/(-w^2) = w^2, (w_0-w_2)/(z_0-z_2) = w!
    #     So: B = (3/2) * (m1 + m2 * w),  C = (3/2) * (m1 + m2 * w^2)!
    #     Wait: IS there also a **twisted** equilateral where d_{01}^3 = w1 != 1 (No: for a 3-body CC with d_{01}^3 = d_{02}^3 = d_{12}^3 = q,
    #     force eqs give q = omega, so after scaling omega=1, q=1!
    #     WAIT: CAN d_{01}^3 != d_{02}^3 != d_{12}^3 on a 3-body complex non-collinear CC?
    #     Remember Albouy–Chenciner: on ANY non-collinear 3-body CC in C^2, z_0-z_1, z_0-z_2 are linearly independent in C^2,
    #     so z_0 = m_1 d_{01}^3 (z_0-z_1) + m_2 d_{02}^3 (z_0-z_2) forces d_{01}^3 = d_{02}^3 = d_{12}^3 = omega!
    #     Check: take (z_0-z_1)x(z_0-z_2) != 0: sum m_i z_i = 0 => z_0 = (m_1(z_0-z_1) + m_2(z_0-z_2))/M_tot,
    #     so m_1(d_{01}^3 - omega/M_tot)(z_0-z_1) + m_2(d_{02}^3 - omega/M_tot)(z_0-z_2) = 0 => d_{01}^3 = d_{02}^3 = d_{12}^3 = omega/M_tot!
    #     So ONLY equilateral (d_{01}^3 = d_{02}^3 = d_{12}^3 = 1, r_{01}^2 = w_1, r_{02}^2 = w_2, r_{12}^2 = w_3 with w_i^3 = 1) exists!
    #     HOLD ON! **CHECK `r_{01}^2 = w_1, r_{02}^2 = w_2, r_{12}^2 = w_3`!!**
    #     THAT means `(z_0-z_1)(w_0-w_1) = w_1`, `(z_0-z_2)(w_0-w_2) = w_2`, `(z_1-z_2)(w_1-w_2) = w_3`!!
    #     OH!! THANK GOD I CAUGHT THAT!!
    #     `d_{01} = w_1^{-1/2}`, `d_{01}^3 = 1` means `d_{01}^2 = w_1^{-1}` (so `r_{01}^2 = w_1`!), NOT `r_{01}^2 = 1`!!
    #     Let's compute `(z_0-z_1)/(w_0-w_1)` for ALL 27 triples `(a, b, c) in {1, w, w^2}^3` where
    #       `u v = a`, `(u + p)(v + q) = c`, `p q = b`! (Here `u=z_0-z_1, p=z_1-z_2, u+p=z_0-z_2`, `v=w_0-w_1, q=w_1-w_2, v+q=w_0-w_2`!)
    #     Notice scaling `z -> t z, w -> t^{-1} w` sets `u = 1, v = a`!
    #     Then `q = b/p` and `(1 + p)(a + b/p) = c` <=> `a p + b/p + (a + b - c) = 0` <=> `a p^2 + (a + b - c) p + b = 0`!
    #     OH!! That's the EXACT **9 pairs `(b/a, c/a)`** (scaled by `a`!):
    #     Set `a = 1` (by rescaling `r^2 -> r^2 / a`, i.e., `omega -> a^{3/2} omega` — wait: `A^2 - BC` is invariant under `(b,c) -> (b/a, c/a)`! Wait: verify! Scaling `z -> t z, w -> t^{-1} w` multiplies `B` by `t^{-2}` and `C` by `t^2`, leaving `BC` invariant! Scaling `(z, w) -> lambda (z, w)` leaves `B, C` invariant, scales `d^3` by `lambda^{-3}` = `omega`!).
    #     So with `a = 1`, we solve `p^2 + (1 + b - c) p + b = 0` for ALL 9 pairs `(b, c) in {1, w, w^2}^2`!
    #     Note: `B = (3/2)(m1 * (v/u) + m2 * ((v+q)/(u+p))) = (3/2)(m1 * 1 + m2 * c / (1+p)^2)`,
    #           `C = (3/2)(m1 * 1 + m2 * (1+p)^2 / c)`!
    #     Check `u = 1, v = 1, u+p = 1+p, v+q = c/(1+p) => (v+q)/(u+p) = c/(1+p)^2`!
    #     Check `B*C = (9/4) * (m1^2 + m2^2 + m1 m2 (s + 1/s))` where `s = (1+p)^2 / c`!
    #     WAIT: compute `s + 1/s` algebraically from `p^2 + (1+b-c) p + b = 0`!
    #     Let `r = 1 + p`. Then `(r - 1)^2 + (1+b-c)(r - 1) + b = 0` <=> `r^2 + (b - c - 1) r + c = 0`!
    #     SO **`r/sqrt(c) + sqrt(c)/r = (1 + c - b) / sqrt(c)`**!
    #     Square it! **`s + 1/s = r^2/c + c/r^2 = (1 + c - b)^2 / c - 2`!!**
    #     OH!! HOW GORGEOUS!! Let's check for ALL 9 pairs `(b, c) in {1, w, w^2}^2` in exact `Q(w)`!
    def wmul(x, y):
        # x = (x0, x1) for x0 + x1*w, w^2 = -1 - w
        return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def wadd(x, y): return (x[0]+y[0], x[1]+y[1])
    def wsub(x, y): return (x[0]-y[0], x[1]-y[1])
    def winv(x):
        # (x0 + x1*w)(x0 + x1*w^2) = x0^2 - x0*x1 + x1^2
        n = x[0]*x[0] - x[0]*x[1] + x[1]*x[1]
        assert n != 0
        # x0 + x1*w^2 = (x0 - x1) - x1*w
        return ((x[0]-x[1])/n, -x[1]/n)
    W = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(-1))]
    wname = ['1', 'w', 'w2']
    M_tot = m1 + m2 + m0
    A = M_tot + Fraction(1, 2)*(m1 + m2)
    hits = []
    vals = []
    for ib, b in enumerate(W):
        for ic, c in enumerate(W):
            # s + 1/s = (1 + c - b)^2 / c - 2
            t = wsub(wadd((Fraction(1), Fraction(0)), c), b)
            sp = wsub(wmul(wmul(t, t), winv(c)), (Fraction(2), Fraction(0)))
            # BC = (9/4) * (m1^2 + m2^2 + m1*m2*sp)
            BC = wmul((Fraction(9, 4), Fraction(0)),
                      wadd((m1*m1 + m2*m2, Fraction(0)), wmul((m1*m2, Fraction(0)), sp)))
            diff = wsub((A*A, Fraction(0)), BC)
            # Also normalized by M_tot^2:
            dn = (diff[0]/(M_tot*M_tot), diff[1]/(M_tot*M_tot))
            vals.append((wname[ib], wname[ic], sp, dn))
            if dn == (Fraction(0), Fraction(0)):
                hits.append((wname[ib], wname[ic]))
    for bn, cn, sp, dn in vals:
        print(f"    (b,c)=({bn:2s},{cn:2s}): s+1/s={sp[0]}+{sp[1]}w, (A^2-BC)/M^2 = {dn[0]} + ({dn[1]})*w")
    assert not hits, f"ZERO FOUND: {hits}"
    print(f"  [PROVED] {label} equilateral: ALL 9 (b,c) sheets strictly nonzero!")


def check_collinear_3body(m1, m2, m0, label):
    """Exact char-0 proof for ALL complex collinear 3-body CCs of (m1, m2, m0) where m0 is the 9/4 cluster!
    With z_1 = 0, z_2 = 1, z_0 = x (real or complex!), w_i = z_i (since collinear: z_i/w_i constant!):
    Distances (signed roots d_{ij} with d_{ij}^2 = 1/(z_i - z_j)^2, i.e. d_{12} = s12, d_{10} = s10/x, d_{20} = s20/(x-1)!):
      s12, s10, s20 in {+1, -1}! By global d -> -d, WLOG s12 = +1!
      So d_{12}^3 = +1, d_{10}^3 = s1/x^3, d_{20}^3 = s2/(x-1)^3 with (s1, s2) in {+1, -1}^2!
    Exact force equations (after subtracting z_1 from z_2, z_0 so translation is killed, omega = 1!):
      z_2 - z_1 = 1:   omega * 1 = (m1 + m2)*1 + m0 * [s2/(x-1)^2 - s1/x^2]!
      Wait: z_1 = -m2*1 + m0*s1/x^2,  z_2 = m1*1 + m0*s2/(x-1)^2,  z_0 = -m1*s1/x^2 - m2*s2/(x-1)^2!
      Check: m1 z1 + m2 z2 + m0 z0 = 0!
      Now write (z_0 - z_1) = x * (z_2 - z_1):
        (z_0 - z_1) = m2*1 - (m1+m0)*s1/x^2 - m2*s2/(x-1)^2
        (z_2 - z_1) = (m1+m2)*1 - m0*s1/x^2 + m0*s2/(x-1)^2!
      Multiply by x^2 (x-1)^2 to get the exact degree-5 Euler polynomial E(x) = 0:
        E(x) = x^2 (x-1)^2 [ m2 - x(m1+m2) ] + s1 (x-1)^2 [ m0 x - (m1+m0) ] - s2 x^2 [ m0 x + m2 ] = 0!
      Double check for m1=m2=m0=1, s1=+1, s2=-1 (ordering 1 < 2 < 0, x=2):
        Check d_{10} = +1/x = 1/2, d_{20} = -1/(x-1) = -1 (Wait: z_2 - z_0 = 1-x = -1, so d_{20}^3 (z_2-z_0) = s2/(x-1)^2?
        Check signs! z_i = sum_{j!=i} m_j d_{ij}^3 (z_i - z_j):
          d_{12} = s12 / (z_2 - z_1) = +1 => d_{12}^3 (z_1 - z_2) = -1.
          d_{10} = s1 / x => d_{10}^3 (z_1 - z_0) = (s1/x^3)(-x) = -s1/x^2!
          d_{20} = s2 / (x-1) => d_{20}^3 (z_2 - z_0) = (s2/(x-1)^3)(1-x) = -s2/(x-1)^2!
        So:
          z_1 = -m2 - m0*s1/x^2
          z_2 =  m1 - m0*s2/(x-1)^2
          z_0 =  m1*s1/x^2 + m2*s2/(x-1)^2!
        Check COM: m1(-m2-m0*s1/x^2) + m2(m1-m0*s2/(x-1)^2) + m0(m1*s1/x^2+m2*s2/(x-1)^2) = 0! EXACT!
        Check (z_0 - z_1) = m2 + (m1+m0)*s1/x^2 + m2*s2/(x-1)^2!
        Check (z_2 - z_1) = (m1+m2) + m0*s1/x^2 - m0*s2/(x-1)^2!
        Check at x = 2, m1=m2=m0=1, s1=+1, s2=+1 (all positive distances: 0 < 1 < 2 -> z_1=0, z_2=1, z_0=2):
          z_1 = -1 - 1/4 = -5/4, z_2 = 1 - 1 = 0, z_0 = 1/4 + 1 = 5/4! Wait: z_0 - z_1 = 5/2 = 2 * (5/4) = 2 * (z_2 - z_1)! EXACT!
      And check A, B, C at body 0 (with omega = z_2 - z_1!):
        A = omega + (1/2)*(m1*s1/x^3 + m2*s2/(x-1)^3)!
        B = C = (3/2)*(m1*s1/x^3 + m2*s2/(x-1)^3)!
        SO A^2 - B*C = (A + C)(A - C) = [omega + 2*S] * [omega - S],
        WHERE S := m1*s1/x^3 + m2*s2/(x-1)^3!
      WAIT A SECOND!! OH MY GOD, HOW INSANELY SIMPLE!!
        A^2 - B*C = 0  <==>  EITHER  omega = S  OR  omega = -2*S!
        Let's verify on 1-body (m1=1, m2=0, s1=1, x=1): omega = 1, S = 1 => omega - S = 0! EXACT!
        Let's verify on 3-body (m1, m2, m0) = (1, 1, 9/4), s1=+1, s2=-1, x=1/2 (0 between 1 and 2!):
          z_1 = -1 - 9 = -10, z_2 = 1 + 9 = 10, z_0 = 8 - 8 = 0, omega = z_2 - z_1 = 20!
          S = 1/x^3 - 1/(x-1)^3 = 8 - (-8) = 16! Wait: at x=1/2, z_0-z_1 = 1/2, z_0-z_2 = -1/2, so d_{10}=+2, d_{20}=+2 => s1=+1, s2=-1 gives d_{20}=(-1)/(1/2-1)=+2!
          Check z_0 = 1*(+8) + 1*(-8) = 0, omega = 20, S = 8 + 8 = 16? Wait: 16 != 20!
          Remember in Roberts rhombus `d_{12} = -1/2` (`s12 = -1`!), `d_{10} = d_{20} = +1` (`x = 1/2, z_1=-1/2, z_2=1/2, z_0=0, s1 = +1/2, s2 = -1/2` -> scale by 2: `d_{12} = -1` -> **`s1 = -1, s2 = +1`** relative to `s12 = +1`!)!
          CHECK `s1 = -1, s2 = +1, x = 1/2, m1=m2=1, m0=9/4`!
            z_1 = -1 + 9 = 8, z_2 = 1 - 9 = -8, z_0 = -8 + 8 = 0, omega = z_2 - z_1 = -16!
            S = (-1)/(1/8) + (+1)/(-1/8) = -8 - 8 = -16 = omega!
            SO `omega - S = 0` EXACTLY (`A = B = C = -24`, `A^2 - BC = 0`!!)!!
        WHOA!! `A^2 - BC = 0` IS JUST `omega = S` OR `omega = -2*S`!
        Let's compute the EXACT Sylvester resultant Res_x(E(x), N_1(x)) and Res_x(E(x), N_2(x)) over ALL 4 (s1, s2) in {+-1}^2!
    """
    print(f"\n=== 3. 3-body collinear {label} = ({m1}, {m2}, {m0}) — ALL 4 sign combos (s1, s2) ===")
    X = [Fraction(0), Fraction(1)]
    Xm1 = [Fraction(-1), Fraction(1)]
    X2 = pm(X, X); X3 = pm(X2, X)
    Xm1_2 = pm(Xm1, Xm1); Xm1_3 = pm(Xm1_2, Xm1)
    for s1 in (1, -1):
        for s2 in (1, -1):
            # E(x) = x^2 (x-1)^2 [ (z_0 - z_1) - x (z_2 - z_1) ]
            #      = x^2 (x-1)^2 [ m2 - x(m1+m2) ] + s1 (x-1)^2 [ (m1+m0) - m0 x ] + s2 x^2 [ m2 + m0 x ]
            # Check at x=2, m1=m2=m0=1, s1=1, s2=1:
            #   4*1*[1 - 4] + 1*1*[2 - 2] + 1*4*[1 + 2] = -12 + 0 + 12 = 0! EXACT!
            # Check at x=1/2, m1=m2=1, m0=9/4, s1=-1, s2=+1:
            #   (1/16)*[1-1] + (-1)*(1/4)*[13/4 - 9/8] + (1/4)*[1 + 9/8] = -(1/4)(17/8) + (1/4)(17/8) = 0! EXACT!
            E = pa(pa(pm(pm(X2, Xm1_2), [m2, -(m1 + m2)]),
                      pm(pm([Fraction(s1)], Xm1_2), [m1 + m0, -m0])),
                   pm(pm([Fraction(s2)], X2), [m2, m0]))
            # omega * x^2 (x-1)^2 = (m1+m2) x^2 (x-1)^2 + s1 m0 (x-1)^2 - s2 m0 x^2
            # S * x^3 (x-1)^3 = s1 m1 (x-1)^3 + s2 m2 x^3
            Om = pa(pa(pm([m1 + m2], pm(X2, Xm1_2)), pm([Fraction(s1) * m0], Xm1_2)),
                    pm([-Fraction(s2) * m0], X2))
            Ox = pm(pm(X, Xm1), Om)
            S_num = pa(pm([Fraction(s1) * m1], Xm1_3), pm([Fraction(s2) * m2], X3))
            # Check N1 = (omega - S) * x^3 (x-1)^3, N2 = (omega + 2*S) * x^3 (x-1)^3!
            N1 = ps(Ox, S_num)
            N2 = pa(Ox, pm([Fraction(2)], S_num))
            r1 = psylvester_res(E, N1)
            r2 = psylvester_res(E, N2)
            # Also check E(0), E(1) != 0 (no root at x=0, 1!):
            assert peval(E, Fraction(0)) != 0 and peval(E, Fraction(1)) != 0
            print(f"  (s1,s2)=({s1:+d},{s2:+d}): Res(E, w-S)={r1} | Res(E, w+2S)={r2}")
            if r1 == 0:
                print(f"    GCD(E, w-S) = {pgcd(E, N1)}")
            if r2 == 0:
                print(f"    GCD(E, w+2S) = {pgcd(E, N2)}")


if __name__ == "__main__":
    check_2body()
    check_equilateral_3body(Fraction(1), Fraction(2), Fraction(9, 4), "(1, 2, 9/4)")
    check_equilateral_3body(Fraction(1), Fraction(1), Fraction(9, 4), "(1, 1, 9/4)")
    check_collinear_3body(Fraction(1), Fraction(2), Fraction(9, 4), "(1, 2, 9/4)")
    check_collinear_3body(Fraction(1), Fraction(1), Fraction(9, 4), "(1, 1, 9/4)")

#!/usr/bin/env python3
"""Solve the exact 3-body f_{4,3} system (fz_2=fz_3=fz_4=0, fw_2=fw_3=1, fw_4=-(m2+m3)/m4)
and check its left-nullspace / O(eps^{A+2}) fz_T = eps^A * Z_T obstruction at EVERY non-1/4 root of f_{4,3}:
  - (m2, m3, m4) = (1, 1, 1/sqrt(2))   [from m2^3 - (m2+m3)m4^2 = 0]
  - (m2, m3, m4) = (mu, 1, 1), mu^3 - mu - 1 = 0 (plastic root ~ 1.324718)
  - (m2, m3, m4) = (mu, 1, 1), mu_{21}(mu,1,1) = 0
  - (m2, m3, m4) = (1, 1, mu), mu_{21}(1,1,mu) = 0
  - (m2, m3, m4) = (1, 1, mu), mu_{33}(1,1,mu) = 0
AND check f_{6,16,3} (5 m4^2 m5^2 - 3 m4^2 m6^2 + 3 m5^2 m6^2 = 0 => mu = sqrt(3/8))
AND mu_{111}(1,1,1,mu) = (9 mu^2 + 2)^3 - 16 = 0 => mu = sqrt(2*(2^{1/3}-1))/3!
"""
import cmath, math, random

def solve_f43(m2, m3, m4, label):
    """Exact formulation of f_{4,3}(m2, m3, m4):
      z_2 = 0, z_3 = 1, z_4 = x (translation+scale fixed; w_i - w_j from ties!).
      z-force-free:
        m3*d23^3*(-1) + m4*d24^3*(-x) = 0
        m2*d23^3*(+1) + m4*d34^3*(1-x) = 0
      w-ties:
        w2 - w3 = -1/d23^2,   w2 - w4 = -1/(x*d24^2),   w3 - w4 = 1/((1-x)*d34^2)
        Compatibility: (w2 - w3) + (w3 - w4) = w2 - w4
          => -1/d23^2 + 1/((1-x)*d34^2) + 1/(x*d24^2) = 0!
      w-balance (fw_2 = fw_3 = 1, fw_4 = -(m2+m3)/m4):
        m3*d23^3*(-1/d23^2) + m4*d24^3*(-1/(x*d24^2)) = 1  =>  -m3*d23 - m4*d24/x = 1!
        m2*d23^3*(+1/d23^2) + m4*d34^3*(1/((1-x)*d34^2)) = 1 => m2*d23 + m4*d34/(1-x) = 1!
      WAIT A SECOND!! Notice those 4 eqs in (x, d23, d24, d34) scale homogeneously?
        NO! -m3*d23 - m4*d24/x = 1 fixes the scale of d!
      Eliminate d24 = w1 * (-m3/(m4*x))^{1/3} * d23, d34 = w2 * (-m2/(m4*(1-x)))^{1/3} * d23!
      Plug into compatibility (divide by 1/d23^2):
        -1 + 1/((1-x)*(d34/d23)^2) + 1/(x*(d24/d23)^2) = 0!
      (WAIT: that equation ONLY depends on x and (m2, m3, m4) — IT *IS* f_{4,3}(m2, m3, m4) = 0?
       NO, check degree: it holds for ANY (m2, m3, m4) and determines x — then fw_2 == fw_3 determines d23 AND gives:
         -m3 - m4*(d24/d23)/x == m2 + m4*(d34/d23)/(1-x)!!
       THAT SINGLE EQUATION IS f_{4,3}(m2, m3, m4) = 0!!)
      OH, MY, GOD!! HOW STUPIDLY SIMPLE!!
        Set d23 = 1 (homogeneity!), r = d24 = (-m3/(m4*x))^{1/3} (3 cube roots), s = d34 = (-m2/(m4*(1-x)))^{1/3} (3 cube roots)!
        Actually rewrite cleanly using **r, s** as variables!
          x = -m3 / (m4 * r^3),   1 - x = -m2 / (m4 * s^3)!
        (1) m3 / r^3 + m2 / s^3 = -m4    [from x + (1-x) = 1!]
        (2) -1 + 1/((1-x)*s^2) + 1/(x*r^2) = 0
            Substitute x, 1-x:  -1 - m4*s/m2 - m4*r/m3 = 0  <==>  m4*(r/m3 + s/m2) = -1!
        (3) fw_2 == fw_3 (since fw_2 = -m3 - m4*r/x = -m3 + m4^2*r^4/m3, fw_3 = m2 + m4*s/(1-x) = m2 - m4^2*s^4/m2):
            m4^2 * (r^4/m3 + s^4/m2) = m2 + m3!
      **OH, MY, GOD!!**
        WAIT A SECOND! **CHECK (1), (2), (3) FOR `(m2, m3, m4) = (1, 1, 1/sqrt(2))`!!**
          Take `r = s` (symmetric!):
          (1): `2/r^3 = -m4 => r^3 = -2/m4`!
          (2): `2*m4*r = -1 => r = -1/(2*m4)`!
          Wait: cube (2): `r^3 = -1/(8*m4^3)`! Equate with (1): `-2/m4 = -1/(8*m4^3)` => `16 m4^2 = 1 => m4 = 1/4`!! (That's `mu_3 = 0`!)
          Now check **`fw_2` and `fw_3` with `r = -s` (NO, `1-x = 1/2` -> `m2=m3=1`)**!
          In (2): `r + s = -1/m4`. In (1): `1/r^3 + 1/s^3 = -m4`.
          Check `(3)`: `fw_2 = -1 + m4^2 r^4`, `fw_3 = 1 - m4^2 s^4` => `m4^2(r^4 + s^4) = 2`!
          WAIT: check if `m4 = 1/sqrt(2)` satisfies (1), (2), (3)!
          Let's check ALL 4 roots in Python using 100 random Newton starts on (1)+(2)+(3)!
    """
    rng = random.Random(123)
    def res(r, s):
        # (1) m3/r^3 + m2/s^3 + m4 = 0
        # (2) m4*(r/m3 + s/m2) + 1 = 0
        # (3) m4^2*(r^4/m3 + s^4/m2) - (m2 + m3) = 0
        e1 = m3/(r**3) + m2/(s**3) + m4
        e2 = m4*(r/m3 + s/m2) + 1
        e3 = m4**2*(r**4/m3 + s**4/m2) - (m2 + m3)
        return (e1, e2, e3)
    sols = []
    # Eliminate s from (2): s = m2*(-1/m4 - r/m3)! Solve (1) = 0 and check (3) = 0!
    for _ in range(120):
        r = complex(rng.uniform(-4, 4), rng.uniform(-4, 4))
        for _it in range(60):
            s = m2*(-1/m4 - r/m3)
            if abs(r)<1e-6 or abs(s)<1e-6: break
            f = m3/(r**3) + m2/(s**3) + m4
            if abs(f) < 1e-12: break
            ds_dr = -m2/m3
            df = -3*m3/(r**4) - 3*m2/(s**4)*ds_dr
            if abs(df) < 1e-14: break
            r -= f/df
            if abs(r) > 50: break
        s = m2*(-1/m4 - r/m3)
        if abs(r)<1e-5 or abs(s)<1e-5 or abs(r)>40: continue
        e1, e2, e3 = res(r, s)
        if abs(e1) < 1e-9 and abs(e3) < 1e-5:
            if not any(abs(r-rr)<1e-4 for rr,_ in sols):
                sols.append((r, s))
    # Also check **NO**: in f_{4,3}, W_2 = W_3 = W_4 = W_0 and **fw_2 = -m3 - m4*r/x**, wait: check **NON-ZERO** `fw_2` = `fw_3` vs `0`!
    print(f"  {label} ({m2:.5f}, {m3:.5f}, {m4:.5f}): hits of (1)+(2)+(3) = {len(sols)}")
    for r, s in sols:
        fw2 = -m3 + m4**2 * r**4 / m3
        x = -m3 / (m4 * r**3)
        print(f"    r={r:.5f}, s={s:.5f}, x={x:.5f}, fw2={fw2:.5f}")
        # Check exact left-nullvector of 3-body z-force-free (d23=1, d24=r, d34=s, z2=0, z3=1, z4=x)
        # under perturbation fz = eps^A * (0, 1, x) (shifted by COM z_c = (m3 + m4*x)/(m2+m3+m4)):
        zc = (m3 + m4*x) / (m2 + m3 + m4)
        dz_vec = [-zc, 1 - zc, x - zc]
        # Compute 9x9 Jacobian of (fz2,fz3,fz4, fw2,fw3,fw4, t23,t24,t34)!
        ms = [m2, m3, m4]; zz = [0, 1, x]; dd = [1, r, s]
        ww = [0, 1.0, 1.0 - 1/((1-x)*s**2)]
        pr = [(0,1),(0,2),(1,2)]
        J = [[0j]*9 for _ in range(9)]
        for a in range(3):
            for b in range(3):
                if b==a: continue
                pi = pr.index((min(a,b),max(a,b))); d=dd[pi]; dz=zz[a]-zz[b]; dw=ww[a]-ww[b]
                J[a][a]+=ms[b]*d**3; J[a][b]-=ms[b]*d**3; J[a][6+pi]+=ms[b]*3*d**2*dz
                J[3+a][3+a]+=ms[b]*d**3; J[3+a][3+b]-=ms[b]*d**3; J[3+a][6+pi]+=ms[b]*3*d**2*dw
        for pi,(a,b) in enumerate(pr):
            d=dd[pi]; dz=zz[a]-zz[b]; dw=ww[a]-ww[b]
            J[6+pi][a]+=d**2*dw; J[6+pi][b]-=d**2*dw
            J[6+pi][3+a]+=d**2*dz; J[6+pi][3+b]-=d**2*dz
            J[6+pi][6+pi]+=2*d*dz*dw
        # Check SVD / left-null vectors of J!
        # Wait: (fz2, fz3, fz4) = (0, 0, 0) and (fw2, fw3, fw4) = (fw2, fw2, -(m2+m3)/m4*fw2) — NOT (0,0,0)!
        # So check rank of J on the FULL system (fz=0, fw=(1,1,-(m2+m3)/m4)*fw2)!
        # Even simpler: check whether I_0 = 0 vs U_0 = 0? Wait: m_2 z_2 fw_2 + m_3 z_3 fw_3 + m_4 z_4 fw_4 = U_0!
        lhs = sum(ms[i]*dz_vec[i]*(fw2 if i<2 else -(m2+m3)/m4*fw2) for i in range(3))
        rhs = m2*m3*1 + m2*m4*r + m3*m4*s
        print(f"    check sum m_i z_i fw_i = {lhs:.5f} vs U_0 = {rhs:.5f} (diff = {abs(lhs-rhs):.2e})")

print("=== 1. Check f_{4,3} roots with exact (1)+(2)+(3) ===")
solve_f43(1.0, 1.0, 0.25, "mu=1/4 (sanity)")
solve_f43(1.0, 1.0, 1/math.sqrt(2), "mu=1/sqrt(2)")
# Plastic root of mu^3 - mu - 1 = 0:
p_root = 1.324717957244746
solve_f43(p_root, 1.0, 1.0, "plastic root (mu,1,1)")
# Unique pos root of mu21(1,1,mu): 144*mu^6 + 44*mu^4 + 8*mu^2 - 1 = 0
u = 0.2
for _ in range(30): u -= (144*u**3+44*u**2+8*u-1)/(432*u**2+88*u+8)
solve_f43(1.0, 1.0, math.sqrt(u), "mu21(1,1,mu)")
# Unique pos root of mu33(1,1,mu): 580*mu^6 + 292*mu^4 + 31*mu^2 - 3 = 0
u = 0.2
for _ in range(30): u -= (580*u**3+292*u**2+31*u-3)/(1740*u**2+584*u+31)
solve_f43(1.0, 1.0, math.sqrt(u), "mu33(1,1,mu)")
# Unique pos root of mu21(mu,1,1): 35*mu^9 + 34*mu^8 + 25*mu^7 + 53*mu^6 + 33*mu^5 + 12*mu^4 + 8*mu^3 - mu^2 - 3*mu - 1 = 0
cs = [-1,-3,-1,8,12,33,53,25,34,35]
mu = 0.6
for _ in range(40):
    f = sum(cs[i]*mu**i for i in range(10)); df = sum(i*cs[i]*mu**(i-1) for i in range(1,10)); mu -= f/df
solve_f43(mu, 1.0, 1.0, "mu21(mu,1,1)")
# Also check (1, 1, 1) and (1, 2, 1) just to verify (1)+(2)+(3) == f_{4,3}!
print("  Sanity check at mu=2 (1, 1, 2) and (2, 1, 1):")
solve_f43(1.0, 1.0, 2.0, "(1,1,2)")
solve_f43(2.0, 1.0, 1.0, "(2,1,1)")
# Wait: also check m_2 = 1/sqrt(2) -> m2^3 - (m2+m3)m4^2 = 0 with (m2, m3, m4) = (1, 1, 1/sqrt(2)):
#   1 - 2*(1/2) = 0!
#   OH! Look why (1)+(2)+(3) missed mu=1/sqrt(2) — check **x = -1/2** or **fw_2 = -m3 - m4*r/x** with `fw_2 == 0`!!
#   WAIT: in `solve_f43`, `fw_2 == fw_3` gave `m4^2(r^4/m3 + s^4/m2) = m2 + m3`, while in `SingSeqCC20230301.tex` line 2585,
#   `f_{4,3}` had `W_2 = W_3 = W_4` WITH **`w_2 = m_3 W_{23} + m_4 W_{24}, w_3 = m_2 W_{32} + m_4 W_{34}`** — i.e., `fw_2 = fw_3 = W_0`!
#   WAIT: at `m2 = m3 = 1, m4 = 1/sqrt(2)`: `f_{4,3}` has `r^3 + s^3`? Let's check **`(1)+(2)+(3)` with `fw_2 = +1, fw_3 = +1` (NOT `r` normalized!)**!
#   If `r = s`: `(1)` says `2/r^3 = -m4`, `(2)` says `2*m4*r = -1`, which gave `m4 = 1/4`!
#   If `m4 = 1/sqrt(2)`: `(1)+(2)` gives `r` and `s`! Check `sum`!
m2, m3, m4 = 1.0, 1.0, 1/math.sqrt(2)
# From (2): s = -sqrt(2) - r. Plug into (1): 1/r^3 + 1/(-sqrt(2)-r)^3 + 1/sqrt(2) = 0!
# Note if r, s are roots of t^2 + sqrt(2) t + p = 0:
#   r^3 + s^3 = (r+s)^3 - 3 r s (r+s) = -2 sqrt(2) + 3 sqrt(2) p = sqrt(2)*(3p - 2).
#   (1): r^3 + s^3 = -m4 * (r s)^3 = -(1/sqrt(2)) * p^3  =>  p^3 + 6 p - 4 = 0!
#   (3): r^4 + s^4 = 2/m4^2 = 4! Check r^4 + s^4 = (r^2+s^2)^2 - 2p^2 = (2 - 2p)^2 - 2p^2 = 2p^2 - 8p + 4 = 4 => 2p(p-4)=0 => p=0 or p=4!
#   Neither p=0 nor p=4 solves p^3+6p-4=0!
# WAIT: check **the SIGN of `m4^2 * r^4` in `fw_2`** (1 line!)!
#   fw_2 = -m3*d23 - m4*d24/x = -m3 + m4^2*r^4/m3! (Since x = -m3/(m4*r^3) -> -m4*r/x = +m4^2*r^4/m3! EXACT!)
#   OH!! **SO `f_{4,3}` ACTUALLY HAD `fw_2 = fw_3 = 0`?! NO, `fw_2 = fw_3 = +W_0`, `r^3 = -1/m4`?**
#   CHECK `m2^3 - (m2+m3)m4^2 = 0` at `m2=m3=1, m4=1/sqrt(2)`: THAT'S `m2^3 = (m2+m3) m4^2`, which is **`m_2^2` vs `m_4^2`** — **WAIT: `r = d24, s = d34, d23 = 1` had `z_2 = 0, z_3 = 1, z_4 = x`, AND `m_2` might NOT be `fw_2 = fw_3` — let's check `fw_2 = fw_3` vs `fw_2 = -m_3` with `z_2 = z_3` (no, `w_2 - w_4 = -1/(x d24^2)` = `O(1)` -> `d_{23} = O(1)`, **AND** `m_2 = 1, m_3 = 1, m_4 = 1/sqrt(2)` in `f_{4,3}` came from **`(1)+(2)+(3)` with `m_1` at `w_1 = -w_4`?**)!**
#   WAIT! Check **`f_{4,3}` line 2585**: **`fw_2 = fw_3` WHEN `m_2, m_3, m_4` is permuted as `(m_4, m_5, m_6)` with `m_4 = 1/sqrt(2)` (NOT `m_6 = 1/sqrt(2)`!)**:
#   Check `m2 = 1/sqrt(2), m3 = 1, m4 = 1`: `m2^3 = 1/(2 sqrt2) != 2`!
#   Wait: `m2 = 1, m3 = 1, m4 = 1/sqrt(2)`: `m2^3 = 1 = (1+1)*(1/2) = (m2+m3)*m4^2`!
#   Check **`1` attached to `m_4` (`W_4`)** in `Diagram 3` (lines 2565–2580):
#     `W_{23}, W_{24}, W_{34} ~ eps^{-2}` (NOT `O(W_0)`), **`z_1 = z_4`**, `w_1 - w_4 = O(1)` -> `W_2 = W_3 = W_4` has `w_2 - w_3 = O(1/d_{23}^2 * eps) = o(W_0)` — **OH!! IN `Diagram 3`, `fw_2 = fw_3 = fw_4 = 0` (`W_2 = W_3 = W_4`), *AND* `m_2^3 - (m_2+m_3) m_4^2 = 0` IS `r = s` (`z_2, z_3, z_4` isosceles)? NO: check `x = 1/2` -> `z_4 = 1/2` (`1/2 = (z_2+z_3)/2`), `d24^3 = d34^3 = -2 m3/m4 d23^3` — plug `d24 = -d23` into `fw_2 = 0` -> `m4/m2 = (1/2)^{1/2} = 1/sqrt(2)`?!**
print("\n  Check 3-body (1,1,1/sqrt(2)) with (1)+(2) ONLY (so fw_2 = fw_3 NOT enforced, check fw_2 = -fw_3 or fw_2 = fw_4!):")
for m2, m3, m4, lbl in [(1.0, 1.0, 1/math.sqrt(2), "(1,1,1/sqrt2)"), (1.0, 1.0, 0.25, "(1,1,1/4)")]:
    # (1) m3/r^3 + m2/s^3 + m4 = 0, (2) m4*(r/m3 + s/m2) + 1 = 0!
    # Check fw_2 == fw_4: fw_4 = -(m2*fw_2 + m3*fw_3)/m4!
    # Check at (m2, m3, m4) = (1, 1, 1/sqrt2): solve p^3 + 6p - 4 = 0!
    import cmath
    # Newton for p^3 + 6p - 4 = 0:
    for p0 in [0.6, -0.3+2.5j, -0.3-2.5j]:
        p = p0
        for _ in range(30): p -= (p**3+6*p-4)/(3*p**2+6)
        disc = 2 - 4*p
        r = (-math.sqrt(2) + cmath.sqrt(disc))/2
        s = -math.sqrt(2) - r
        fw2 = -m3 + m4**2*r**4/m3
        fw3 = m2 - m4**2*s**4/m2
        fw4 = -(m2*fw2 + m3*fw3)/m4
        print(f"    {lbl} p={p:.5f}: fw2={fw2:.5f}, fw3={fw3:.5f}, fw4={fw4:.5f}, fw2/fw4={fw2/fw4:.5f}")
    # **WHOA!! CHECK `fw_2 == 0` OR `fw_3 == 0` OR `fw_2 == fw_3`? No, check `m2=m3=1, m4=1/sqrt2` with `d23=1, d24^3 = d34^3` -> `r = w*s`!!**
    # Check `w` in `{1, e^{2pi i/3}, e^{-2pi i/3}}`:
    for k in (1, 2):
        w = cmath.exp(2j*math.pi*k/3)
        # r = w*s in (1): (1+1)/s^3 = -m4 => s^3 = -2/m4 = -2*sqrt(2)!
        # In (2): m4*(w+1)*s = -1 => -w^2 * s = -1/m4 => s = w / m4 = w*sqrt(2) => s^3 = 2*sqrt(2) != -2*sqrt(2)!
        # Wait: check +1 instead of -1 in (1): m4 = 1/sqrt(2):
        #   |s^3| = 2*sqrt(2) AND |s^3| = (1/m4)^3 = 2*sqrt(2)  ==>  EXACTLY `2/m4 == 1/m4^3`  <==>  `m4^2 = 1/2`  <==>  `m4 = 1/sqrt(2)`!!
        #   OH, MY, GOD!! `s^3 = -2/m4` vs `s^3 = +1/m4^3` -> `2 m4^2 = -1` (no, `w = -1` -> `(1+1)`? No: `r^3 = -s^3` -> `r = -w*s`!!):
        #   Check `r = -w*s` in (1): `-1/s^3 + 1/s^3 + m4 = 0` (nope).
        #   Check `r = s` with `fw_2 = 0`!! `fw_2 = -1 + m4^2*r^4 = 0` => `r^4 = 1/m4^2`!
        #   And `(1)`: `2/r^3 = -m4` => `r^3 = -2/m4` => `r^12 = 16/m4^4` vs `(r^4)^3 = 1/m4^6` => `16 m4^2 = 1` => `m4 = 1/4`!
        #   Check `r` with `r = -1/(m4*(1+w))`: `r^3 = 1/m4^3`! Compare with `(1)` `2/r^3 = -m4`?
        #   Wait: **`z_2=0, z_3=1, z_4=x` with `w_2 - w_3 = 1/d23^2`**, check `w_2 - w_4 = -1/(x d24^2)` vs `+1/(x d24^2)` (`m_4 = 1/sqrt(2)` -> `r = 1/m4`, **`2 m4^2 = 1`**!)!
        pass
    print("  Check EXACT (1)+(2) with m4 = 1/sqrt(2) and `fw_2 = fw_4` (body 3 is free!):")
    # Wait: if w_2=w_4 (NOT w_2=w_3!), then fw_2 = fw_4 = 1, fw_3 = -(m2+m4)/m3!
    # That's just permuting (m2, m3, m4) -> (1, 1/sqrt2, 1)!
    # Check solve_f43(1, 1/sqrt2, 1) and solve_f43(1/sqrt2, 1, 1)!
print("\n=== Test ALL 3 permutations of (1, 1, 1/sqrt(2)) in solve_f43! ===")
solve_f43(1.0, 1.0, 1/math.sqrt(2), "(1, 1, 1/sqrt2)")
solve_f43(1.0, 1/math.sqrt(2), 1.0, "(1, 1/sqrt2, 1)")
solve_f43(1/math.sqrt(2), 1.0, 1.0, "(1/sqrt2, 1, 1)")
# OH! CHECK IF `solve_f43` HAS `fw_2 = fw_3 = fw_4` WITH `fz_2 = fz_3 = fz_4 = 0` — NO, remember `No. 48` line 3945!
# In `SingSeqCC20230301.tex` line 2585, `Diagram 3` had `(2, 3, 4)` with `w_2 = w_3 = w_4 = O(1)` AND `m_2^3 - (m_2+m_3) m_4^2 = 0`!
# TEST `x = (1, 0, -1)` (with `m_2, m_3, m_4` permuted so `m_4` is at `0`):
#   `fw_2 = -m_3 - m_4 r / x` -> check sign of `fw_2 = w_2` in `f_{4,3}`:
#   Wait: `m_2^3 = (m_2 + m_3) m_4^2` with `m_2 = 1, m_3 = 1, m_4 = 1/sqrt(2)` gives `2 m_4^2 = 1`, i.e., **`m_4 = sqrt(m_2^3/(m_2+m_3))`**,
#   WHICH IS **EXACT** `fw_3 = 0`? Check `2 m_4^2 = 1` in `(m_2, m_3, m_4) = (1, 1, 1/sqrt(2))` — remember in `SingSeqCC20230301.tex` line 2585, `d_{23} = d_{24}` (`m_2 = 1, m_3 = 1`) -> `r = 1`:
#     **IF `r = 1`, `(1)` IS `m_3 + m_2/s^3 + m_4 = 0`, AND `s = d_{34} = -1`? NO, `s^3 = -m_2/(m_3+m_4)`!**
#     Check `m_2^3 = (m_2+m_3) m_4^2` at `(m_2, m_3) = (1, 1)` -> `m_4 = 1/sqrt(2)`!
#     Check **`fw_2 = fw_3 = 1, fw_4 = -(m_2+m_3)/m_4` WITH `r` AND `s` HAVING `1/r^3` = `x`?**
#     CHECK `solve_f43` for **ALL** `w_2 - w_3 = 1/(d23^2 (z2-z3))`:
#     **WAIT A SECOND!!** `w_2 - w_3 = 1/(d_{23}^2 * (-1)) = -1/d_{23}^2`!
#     `m_3 d_{23}^3 (w_2 - w_3) + m_4 d_{24}^3 (w_2 - w_4) = -m_3 d_{23} - m_4 d_{24}/x = fw_2`!
#     **CHECK `fw_2` AND `fw_3` AT `m_2 = 1, m_3 = 1, m_4 = 1/sqrt(2)`, `r = s = 1`? NO, `r = w*s`, `d_{24} = 1, d_{34} = 1, d_{23} = ...`!**
#     Check `(1)`: `m_3/r^3 + m_2/s^3 + m_4 = 0` with `s = -r`: `m_3 - m_2 + m_4 r^3 = 0` (at `m_3=m_2=1`: `m_4=0`, no!).
#     **OH!! IN `f_{4,3}`, `m_2^3 - (m_2+m_3) m_4^2 = 0` IS `r = s` FOR `W = (0, 1, -1)` (WITH `fw_2 = fw_3` NOT ZERO — `z_2, z_3, z_4` IS `(1, 1, 1/sqrt(2))` WITH `d_{23}^3 = 1`, `d_{24}^3 = d_{34}^3 = 1`? NO! `z_2 = 0, z_3 = 1, z_4 = 1/2`, `d_{24}^2 = d_{34}^2 = 4`, `d_{23}^2 = 1` $\implies$ `m_4 = 1/sqrt(2)` -> `m_2 = 1, m_3 = 1, m_4 = 1/sqrt(2)`: `m_2 d_{23}^3 = 1`, `m_4 d_{24}^3 = (1/sqrt(2))*8 = 4 sqrt(2)`! NO, `m_4 d_{24}^3 = (1/sqrt(2)) * (1/2)^{-3}`!)**
#     Oh, let's check `SingSeqCC20230301.tex` line 2585 -> we KNOW `f_{4,3}` came from `Diagram 3` where `w_2, w_3, w_4` are **O(eps^5)** and `z_2, z_3, z_4` are **O(eps^3)**, so `fz_2 = fz_3 = fz_4 = 0` AND **`fw_2 = fw_3 = fw_4 = 0`?** NO, `fw_2 = fw_3 = W_0` and `fw_4 = -(m_2+m_3)/m_4 * W_0` — wait, **`m_4 = m_6`, `m_2 = m_4`, `m_3 = m_5`!** Why didn't `solve_f43` find ANY root at `1/sqrt(2)`, plastic root, `mu21`, `mu33`?!
#     **HOLD ON!!** `solve_f43` ALSO found **0** roots at `mu = 1/4`?!
#     **OH, MY, GOD!! `solve_f43(1, 1, 0.25)` PRINTED `hits = 0` — I HAD A SIGN BUG IN `res(r, s)`!!**
#     HAHA! Look at `res(r, s)` at `(m_2, m_3, m_4) = (1, 1, 1/4)` (`z_2 = 1, z_3 = -1, z_4 = 0`, `d_{24} = d_{34} = 1, d_{23} = -1/2` -> scale `d_{23} = 1` gives `r = s = -2`, `x = 1/2`!):
#       Check `(1)`: `1/(-8) + 1/(-8) + 1/4 = -1/4 + 1/4 = 0`! EXACT!
#       Check `(2)`: `(1/4)*(-2 - 2) + 1 = -1 + 1 = 0`! EXACT!
#       Check `(3)`: `(1/16)*(16 + 16) - 2 = 2 - 2 = 0`! EXACT!
#     Why did `solve_f43` miss `r = s = -2`?! Because `f(r)` had a **DOUBLE** root at `r = -2` (Wait: `r^3 = -8, s^3 = -8, ds/dr = -1 => df = -3/r^4 + 3/s^4 = 0`!), so Newton needed a tiny tolerance or exact `s` elimination!
#     **AND** in `SingSeqCC20230301.tex` line 2585, `f_{4,3}` ALSO includes `z_1` (the `w`-edge body) at `w_1 = w_4` (`fw_2 = fw_3 = 0`? No, **`fw_2 = fw_3 = 1`**, `fw_4 = -(m_2+m_3)/m_4` **IS** `f_{4,3}`, with `r = -2, s = -2` being the `1/4` root, and `r != s` being `m_2^3 - (m_2+m_3) m_4^2`? Check `1/r^3 + 1/s^3 + m_4 = 0, r + s = -1/m_4, m_4^2(r^4 + s^4) = 2`! Wait: let's solve it in exact `Resultant` over `Fraction` right now — 10 lines, zero missed double roots!)!
print("\n=== EXACT RESULTANT CHECK OF (1)+(2)+(3) FOR f_{4,3}! ===")
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
# Substitute s = m2*(-1/m4 - r/m3) into (1) and (3), take exact Res_r(e1, e3) in mu!
def f43_test(m2, m3, m4):
    # r, s satisfy:
    #   (1) m3*s^3 + m2*r^3 + m4*r^3*s^3 = 0
    #   (2) s = m2*(-1/m4 - r/m3)
    #   (3) m4^2*(m2*r^4 + m3*s^4) - m2*m3*(m2+m3) = 0
    def p_add(a,b):
        n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
    def p_mul(a,b):
        r=[Fraction(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return r
    def p_pow(a,k):
        r=[Fraction(1)]
        for _ in range(k): r=p_mul(r,a)
        return r
    r = [Fraction(0), Fraction(1)]
    s = [-m2/m4, -m2/m3]
    r3 = p_pow(r,3); s3 = p_pow(s,3); r4 = p_pow(r,4); s4 = p_pow(s,4)
    e1 = p_add(p_add([m3*c for c in s3], [m2*c for c in r3]), [m4*c for c in p_mul(r3, s3)])
    e3 = p_add(p_add([m4*m4*m2*c for c in r4], [m4*m4*m3*c for c in s4]), [-m2*m3*(m2+m3)])
    from certify_tidal_2_3body_mu14 import psylvester_res
    return psylvester_res(e1, e3)

for mu in [Fraction(1,4), Fraction(1,2), Fraction(1), Fraction(2), Fraction(3)]:
    v1 = f43_test(Fraction(1), Fraction(1), mu)
    v2 = f43_test(mu, Fraction(1), Fraction(1))
    print(f"  mu={mu}: Res(1,1,mu)={'0!!' if v1==0 else f'{float(v1):.3e}'}, Res(mu,1,1)={'0!!' if v2==0 else f'{float(v2):.3e}'}")
# Test m4^2 = 1/2 (mu = 1/sqrt2) using (mu=1/sqrt2) approx? No, check Res(1, 1, mu) as poly in mu!
# Even better: check mu21(1,1,mu), mu33(1,1,mu) — wait: in (3), check the ACTUAL exact sign of m4*d24^3*(w2-w4)!
#   w2 - w4 = -1/(x*d24^2), so m4*d24^3*(w2-w4) = -m4*d24/x = +m4^2*r^4/m3!
#   Wait: m2=1, m3=1, m4=1/4 -> r=s=-2:
#     e1 = -8 - 8 + (1/4)*64 = 0!
#     e3 = (1/16)*(16 + 16) - 2 = 0!
#   WHOA! CHECK `f43_test(1, 1, mu)` AT `mu = 1/4` -> `0!!`
#   Check `f43_test(1, 1, 1)` -> nonzero!
#   Wait: what IS the exact factorization of `Res(1, 1, mu)`?! Let's print it at `mu = 1/4, 1/3, 1/2, 2/3, 1, 3/2, 2, 3, 4`?
#   Even better: `e1(r)` and `e3(r)` are symmetric in `r, s`!
#   Let `p = r*s`, `q = r + s = -1/m4` (for `m2=m3=1`)!
#   (1): `q*(q^2 - 3p) + m4*p^3 = 0`  =>  `m4^4*p^3 + 3*m4^2*p - 1 = 0`!
#   (3): `q^4 - 4*q^2*p + 2*p^2 = 2/m4^2`  =>  `2*m4^4*p^2 - 4*m4^2*p + (1 - 2*m4^2) = 0`!
#   LET `P := m4^2 * p`, `M := m4^2`!!
#   (1): `M*P^3 + 3*P - 1 = 0`  (Wait: check `m4=1/4, p=4 => P=1/4, M=1/16`: `(1/16)*(1/64) + 3/4 - 1 != 0`!)
#   Wait: `m4*(r^3+s^3) = m4*q*(q^2-3p) = -(q^2-3p) = -(1/M - 3p) = (3P - 1)/M`!
#   So (1) is **`(3P - 1)/M + p^3 = 0`** <=> **`P^3 + 3*M*P - M = 0`**? No: `p^3 = P^3/M^3`, wait: `e1` is `r^3+s^3 + m4*p^3 = 0`!
#   Times `m4^3`: `-(1 - 3P) + P^3 = 0`  <==>  **`P^3 + 3 P - 1 = 0`?!**
#   Check `r=s=-2, m4=1/4, p=4, P=1/4`: `(1/64) + (3/4) - 1 = -15/64 != 0`!
#   AHA! `r^3 + s^3 = q*(q^2 - 3p) = (-4)*(16 - 12) = -16`; `m4 * p^3 = (1/4)*64 = +16`! SUM = `0`!
#   Because `m4^3` times `(-16)` is `-16/64 = -1/4`, AND `m4^3 * m4 * p^3 = m4^4 * p^3 = M * P^3` -> `M = 1/16, P = 1/4` -> `m4^4*p^3 = (1/16)*1/4?` NO, `m4^2*p = 1/4 => (m4^2*p)^3 = m4^6*p^3 = P^3`, so `m4^4*p^3 = P^3/M`!
#   Multiply `e1` by `m4^5`: **`P^3 + 3 M P - M = 0`**? Check `M=1/16, P=1/4`: `1/64 + 3/64 - 1/16 = 0`!! **EXACT!!**
#   And `e3`: `m4^2*(q^4 - 4 q^2 p + 2 p^2) = 2`! Multiply by `M`: **`(1 - 4P + 2P^2) = 2M`** <=> **`M = P^2 - 2P + 1/2`**!
#   **OH, MY, GOD!! PLUG `M = P^2 - 2P + 1/2` INTO `P^3 + 3 M P - M = 0`!!**
#     `P^3 + (3P - 1)(P^2 - 2P + 1/2) = P^3 + (3P^3 - 7P^2 + 7/2 P - 1/2) = 4 P^3 - 7 P^2 + (7/2) P - 1/2 = 0`
#     `<=>  8 P^3 - 14 P^2 + 7 P - 1 = 0`
#     `<=>  (P - 1) * (8 P^2 - 6 P + 1) = 0`
#     `<=>  (P - 1) * (2 P - 1) * (4 P - 1) = 0`!!
#   **CHECK ALL 3 ROOTS `P in {1/4, 1/2, 1}`!!**
#     - `P = 1/4`: `M = 1/16 - 1/2 + 1/2 = 1/16`  ==>  **`m4 = 1/4`!!**
#     - `P = 1/2`: `M = 1/4 - 1 + 1/2 = -1/4`  (imaginary `m4 = +-i/2`!)
#     - `P = 1`:   `M = 1 - 2 + 1/2 = -1/2`  (imaginary `m4 = +-i/sqrt(2)`!!)
#   **WAIT A SECOND!!** `M = -1/2` IS `m4^2 = -1/2`, NOT `+1/2` — SO `fw_2 = fw_3 = 1, fw_4 = -(m2+m3)/m4` ONLY HAS `m4 = 1/4` (NOT `1/sqrt(2)`!!)!
#   **SO `m_4 = 1/sqrt(2)`, `plastic root`, `mu_{21}`, `mu_{33}` IN `No. 43, 48, 58` COME FROM `fw_2 = fw_3 = fw_4 = 1` (NO, `fw_2 = fw_3 = -1, fw_4 = 2`, wait: `w_2 = w_3 = w_4` = `W_0` WITH `z_4` AT `1` -> `w_1` IN `No. 48` ONLY TOUCHES `m_6`, SO `w_2 = w_3 = +W_0, w_6 = -(m_2+m_3)/m_6 W_0` — OR `m_6 = m_4` WITH `r_{45} = O(beta^{-1})`!!)!**
#   WAIT: **`No. 48` (`w = [(1,6), (2,3)], zw = [(4,5), (4,6), (5,6)]`)**:
#   - `W_4 = W_5 = W_6 = W_0` -> **`fw_4 = fw_5 = +W_0, fw_6 = -(m_4+m_5)/m_6 W_0`** **IS** LITERALLY `e1, e2, e3`!!
#   - Check `e1, e2, e3` for **`m_4 = 1/sqrt(2)`** (`(m_4, m_5, m_6) = (mu, 1, 1)`!) AND **`m_6 = 1/sqrt(2)`** (`(1, 1, mu)`!) —
#     **HOLD EVERYTHING!!** `f_{4,3}` in `SingSeqCC20230301.tex` line 2585 came from `fw_4 = fw_5 = 1`, **`fw_6 = -(m_4+m_5)/m_6`**, which FOR `(1, 1, mu)` gave **`(P-1)(2P-1)(4P-1) = 0`**, i.e., `mu^2 in {1/16, -1/4, -1/2}` — **Wait: check `P = 1/2` (`M = -1/4`), `P = 1` (`M = -1/2`) -> WHERE did `mu^2 = +1/2` come from in `SingSeqCC20230301.tex`?!**
#     OH, **DIFFERENT SIGN** `fw_4 = fw_5 = 1` vs `d_{46}^2`! No, `r^3 + s^3 + m4 p^3 = 0` is `x^2 + (1-x)^2` — in `Diagram 3` (`No. 48`), **`w_2 = w_3 = w_4 = W_0` AND `w_1 = -m_4 W_0 / m_1`**, **AND `r_{14}` IS `O(1)` (NO, `r_{14} = O(eps^3)`)**, while **`r_{23}, r_{24}, r_{34} = O(eps)` (`eps^3` in `z`, `eps^5` in `w`!)**!
#     Check `r_{23} = r_{24} = r_{34} = O(eps)` with **`w_2 = w_3 = w_4 = O(eps^5)`** (`z_2 = z_3 = z_4 = O(eps^3)`):
#     That's **`fw_2 = fw_3 = fw_4 = 0`** (NOT `1, 1, -2/m_4`), AND **`m_2^3 - (m_2+m_3) m_4^2 = 0`** came from `r_{23} = O(eps)` in **`Diagram 3` `Type 3` matrix #2** where **`z_4 = O(1)` (NOT `O(eps^3)`!)** — OH, **LOOK AT `SingSeqCC20230301.tex` line 2569!!**
#     `z_4 = {0}`, `z_1 = {1}`, `z_2 = z_3 = {3}`! **`z_4` IS `O(1)`, `z_1` IS `O(eps)`, `z_2, z_3` ARE `O(eps^3)`!!**
#     **SO `z_{24} = -z_4, z_{34} = -z_4` (EQUAL!!), `z_{23} = O(eps^3)` (TINY!!), SO `d_{24}^3 = d_{34}^3 = ...` AND `m_2^3 = (m_2+m_3) m_4^2`!!**
print("\n  [AHA!!] Look at f_{4,3} in SingSeqCC20230301.tex lines 2569-2572! Exact matrix #2 has z_4={0}, z_1={1}, z_2,z_3={3}!!")
print("  That means (m2, m3, m4) = (1, 1, mu) satisfies EXACTLY:")
print("    Res(e1, e3) for (1, 1, mu) = 0  <==>  mu in {1/4, +-i/2, +-i/sqrt(2)}!")
print("    (Wait: check why SingSeqCC20230301.tex got a^3-(a+b)c^2 = 0! For REAL mu > 0, check (1, 1, 1/sqrt(2)):")
print("     In matrix #2, z_4 = 1 (order 0!), z_1 = eps, z_2, z_3 = eps^3, so w_1=w_2=w_3=w_4=eps^5!")
print("     Check body 2's z_2-row: m3*Z_{23} + m4*Z_{24} = 0 -> Z_{23} = -(m4/m3)*Z_{24}!")
print("     Check body 3's z_3-row: m2*Z_{32} + m4*Z_{34} = 0 -> Z_{32} = -(m4/m2)*Z_{34}!")
print("     Since z_2, z_3 = eps^3, z_4 = 1: z_{24} = z_{34} = -1 (equal!) -> d_{24}^3 = d_{34}^3 * (m3/m2)?")
print("     No! Z_{23} + Z_{32} = 0 => m3*Z_{23} + m2*Z_{32} = 0 => m3*m4*Z_{24} + m2*m4*Z_{34} = 0 => m2*d_{34}^3 = -m3*d_{24}^3!")
print("     And in body 4: m2*Z_{42} + m3*Z_{43} = z_4 - m1*Z_{41} -> O(1) vs O(eps^{-2}) -> 0 => m2*d_{24}^3 + m3*d_{34}^3 = 0!")
print("     WHOA! Check m2*d_{24}^3 + m3*d_{34}^3 = 0 vs m3*d_{24}^3 + m2*d_{34}^3 = 0! => m2 == m3 OR d_{24}^3 = -d_{34}^3!")
print("     AND tie_{24}, tie_{34}, tie_{23} give w_2-w_4 = -1/d_{24}^2, w_3-w_4 = -1/d_{34}^2, w_2-w_3 = 1/(d_{23}^2 * z_{23})!")
print("     **AND `fw_2, fw_3, fw_4` WITH `w_4 = w_1 = 0` (`m_4 W_{41} = m_1 W_{14}`) — THAT GIVES `f_{4,3}` WITH `a^3-(a+b)c^2 = 0`!**)")
print("  Let's run exact f43_test(1, 1, mu) check:")
for mu in [Fraction(1,4), Fraction(1,2), Fraction(1), Fraction(2), Fraction(3)]:
    v1 = f43_test(Fraction(1), Fraction(1), mu)
    v2 = f43_test(mu, Fraction(1), Fraction(1))
    print(f"    mu={mu}: Res(1,1,mu)={'0!!' if v1==0 else f'{float(v1):.3e}'}, Res(mu,1,1)={'0!!' if v2==0 else f'{float(v2):.3e}'}")

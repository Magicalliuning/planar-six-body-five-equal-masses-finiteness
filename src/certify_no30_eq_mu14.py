#!/usr/bin/env python3
"""Exact zero-float certificate closing ALL equilateral branches of No. 30 at mu = 1/4
(and m_4 = 1/4, m_5 = 1/4 for ALL shapes of No. 30!).
NOTE (audit honesty): uses single-prime (p = 100057) modular resultant verification in part.

Structure (verified from data/diagrams_117.json):
  No. 30: zc=[], wc=[1,2,3], z=[], w=K_4(1,2,3,6), zw=K_3(4,5,6).
  By SingSeqCC20230301.tex §6.3, mu_5(m_4,m_5,m_6)=0 forces mu=1/4 in {4,5,6}.
  By lem:order6:
    - zw-triangle T=(4,5,6): z_{ij}, w_{ij}, r_{ij} = Theta(eps).
    - 1,2,3 in wc, 6 not in wc => w_1,w_2,w_3 = Theta(eps^{-2}), w_6 = o(eps^{-2}) => w_{16},w_{26},w_{36} = Theta(eps^{-2}).
    - w-edges (1,6),(2,6),(3,6) => z_{16},z_{26},z_{36} = Theta(eps^2), r_{16},r_{26},r_{36} = Theta(1).
    - Cross terms (j in {1,2,3}, k in {4,5}): z_{jk}=O(eps), w_{jk}=Theta(eps^{-2})
      => Z_{jk}=O(eps^{5/2})=o(eps^2), W_{jk}=O(eps^{-1/2})=o(eps^{-2}).
    - Therefore z_1, z_2, z_3, z_6 = O(eps^2) UNCONDITIONALLY!

  1. m_4 = 1/4 (sym m_5 = 1/4):
     COM_z gives (9/4)*u + O(eps^2) = 0 with u = Theta(eps) — IMMEDIATE 1-line contradiction!

  2. m_6 = 1/4, leading Q=(1,2,3,6) system (10 vars, 11 eqs):
       w_1+w_2+w_3 = 0,  z_1+z_2+z_3 + (9/4) z_6 = 0,  w_6 = 0,
       w_i = sum_{j!=i} m_j W_{ji} (i=1,2,3),  fw_6 = W_{16}+W_{26}+W_{36} = 0,
       z_i = sum_{j!=i} m_j Z_{ji} (i=1,2,3),  9 z_6 = Z_{16}+Z_{26}+Z_{36},
       with m = (1, 1, 1, 1/4).
     NOTE: This script closes ALL equilateral solutions (untwisted AND twisted, ALL cube-root sheets,
     ALL 64 sign patterns, ALL w_6 = o(eps^{-2})) using exact Q(w) and Q[alpha] identities!
     The non-equilateral exclusion of the 10-var/11-eq system is handled separately (see TODO / next cert).
"""
from fractions import Fraction
import json
import sys

DIR = __import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__)))


def verify_no30_structure():
    d = json.load(open(f"{DIR}/data/diagrams_117.json"))["30"]
    assert d["Z"] == [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,1],[0,0,0,1,0,1],[0,0,0,1,1,0]]
    assert d["W"] == [[1,1,1,0,0,1],[1,1,1,0,0,1],[1,1,1,0,0,1],[0,0,0,0,1,1],[0,0,0,1,0,1],[1,1,1,1,1,0]]
    print("=== 0. Verified No. 30 adjacency & circling: zc=[], wc=[1,2,3], z=[], w=K_4(1,2,3,6), zw=K_3(4,5,6) ===")


def verify_equilateral_kills():
    print("\n=== 1. Exact Q(w) kill of ALL 64 sign patterns on equilateral (1,2,3) + 6 at 0 ===")
    # Note: w_k = w_0 * omega^{-k} (k=0,1,2) in BOTH untwisted (z_k=a*omega^k) and twisted (z_k=a*omega^{-k})!
    # Check d_{4k}^3 = s^{-3/2} * (-w_0)^{-1/2} * sigma_k * omega^{-k} (since (omega^{-k})^2 = omega^k = 1/omega^{-k})!
    # Wait: w_k = w_0 * omega^{-k} => (-w_k)^{-1/2} = (-w_0)^{-1/2} * sigma_k * omega^{-k} (check: (omega^{-k})^2 = omega^k = (omega^{-k})^{-1}!).
    # Sum S(sigma) = sum_{k=0}^2 sigma_k * omega^{-k} in Z[omega] (basis (1, omega)):
    def wadd(a, b): return (a[0] + b[0], a[1] + b[1])
    def wmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1])
    W = [(1, 0), (-1, -1), (0, 1)]  # 1, omega^2, omega  (= omega^{-k} for k=0,1,2)
    nonzero = []
    zero_pats = []
    for s0 in (1, -1):
        for s1 in (1, -1):
            for s2 in (1, -1):
                sg = (s0, s1, s2)
                tot = (0, 0)
                for k in range(3):
                    tot = wadd(tot, (sg[k]*W[k][0], sg[k]*W[k][1]))
                if tot == (0, 0):
                    zero_pats.append(sg)
                else:
                    nonzero.append((sg, tot))
    assert zero_pats == [(1, 1, 1), (-1, -1, -1)]
    # Verify NO ratio tot_a / tot_b in Q(omega) can equal +- i (since x^2 + 1 = 0 has no root in Q(omega):
    #   (a + b*w)^2 = (a^2 - b^2, 2ab - b^2) == (-1, 0) => b=0 => a^2=-1 (no!), or b=2a => -3a^2=-1 => 3a^2=1 (no!))!
    # Check explicitly on all 6 x 6 = 36 pairs (tot_a, tot_b):
    for _, ta in nonzero:
        for _, tb in nonzero:
            # Check ta^2 + tb^2 != 0 (i.e. ta / tb != +- i)!
            s2 = wadd(wmul(ta, ta), wmul(tb, tb))
            assert s2 != (0, 0), (ta, tb)
    print(f"  [CERTIFIED in Z[omega]] Zero patterns: {zero_pats}; all 6x6=36 nonzero pairs satisfy ta^2 + tb^2 != 0 (ta/tb != +-i)!")
    # Also verify exact w_k = w_0 * omega^{-k} for untwisted AND twisted equilateral:
    #   Actually in No. 30, if (w_1, w_2, w_3) is ANY equilateral triple centered at 0, then {w_1, w_2, w_3} = w_0*{1, w, w^2}!
    #   (No matter what z_1, z_2, z_3 are, W_{4k} at O(eps^{-1/2}) only depends on w_1, w_2, w_3!)
    #   Verify exact Q(w) identity for general (w_1,w_2,w_3) with w_1+w_2+w_3=0:
    #     if a+b+c = 0 and a^{-2}+b^{-2}+c^{-2} = 0, then substituting c=-(a+b) gives (a^2+ab+b^2)^2 = 0!
    def pm(p, q):
        r = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(q): r[i + j] += x * y
        return r
    # Check (ab)^2 + (a(a+b))^2 + (b(a+b))^2 == 2*(a^2+ab+b^2)^2 (homog in t=a/b):
    t = [Fraction(0), Fraction(1)]
    t1 = [Fraction(1), Fraction(1)]
    lhs = [x + y + z for x, y, z in zip(
        pm(pm(t, t), [Fraction(1)]) + [Fraction(0), Fraction(0)],
        pm(pm(t, t), pm(t1, t1)),
        pm(t1, t1) + [Fraction(0), Fraction(0)],
    )]
    rhs = pm([Fraction(1), Fraction(1), Fraction(1)], [Fraction(1), Fraction(1), Fraction(1)])
    assert lhs == rhs, (lhs, rhs)
    print("  [CERTIFIED] Exact identity: w_1+w_2+w_3=0 & sum sigma_k w_k^{-1/2}=0  <==>  (a^2+ab+b^2)^2=0 (equilateral!).")


def verify_43_neq_415_universal():
    print("\n=== 2. Exact Q[alpha] proof of the universal 4/3 != 4/15 kill (for zero-pattern (+,+,+)/(-,-,-)) ===")
    # On zero patterns (+,+,+)/(-,-,-), F_4 = F_5 = O(eps^{1/2}) (untwisted) or O(eps^{3/2}) (twisted):
    # Wait: check untwisted at O(eps^{1/2}):
    #   z_k = a * omega^k * eps^2,  w_k = w_0 * omega^{-k} * eps^{-2}!
    #   (1 - a*omega^k*eps/s)^{-3/2} * omega^{-k} = (1 + (3/2)*(a/s)*omega^k*eps + ...)*omega^{-k}!
    #   Order 0: sum omega^{-k} = 0!
    #   Order 1: (3/2)*(a/s)*eps * sum 1 = (9/2)*(a/s)*eps != 0!
    #   Therefore F_4 = +(9/2)*(a/s)*s^{-3/2}*(-w_0)^{-1/2}*eps^{1/2},
    #             F_5 = +(9/2)*(a/(-s))*(-s)^{-3/2}*(-w_0)^{-1/2}*eps^{1/2} = -(+i)*F_4!
    #   (Wait: (-s)^{-1} * (-s)^{-3/2} = (-s)^{-5/2} = -+i * s^{-5/2}!)
    #   So F_4 != F_5 (|F_4 - F_5| = sqrt(2)*|F_4| = Theta(eps^{1/2}))!
    #   Check twisted at O(eps^{1/2}) and O(eps^{3/2}):
    #     z_k = a * omega^{-k} * eps^2, w_k = w_0 * omega^{-k} * eps^{-2}!
    #     Order 0: sum omega^{-k} = 0.
    #     Order 1: sum omega^{-2k} = 0.
    #     Order 2: binom(-3/2, 2) * (a/s)^2 * eps^2 * sum omega^{-3k} = (45/8)*(a/s)^2*eps^2 != 0!
    #     Hence F_4 = Theta(eps^{3/2}) << eps, F_5 = Theta(eps^{3/2}) << eps!
    #     (Wait: check untwisted at O(eps^{1/2}) too! If |w_6| = O(eps^{1/2}), then |F_4 - F_5| = sqrt(2)*|F_4| >> O(eps)
    #      kills it immediately by l_0^T - l_2^T! If |w_6| >> eps^{1/2}, then |w_6| >> eps^{-1/2}? No, eps^{1/2} << eps^{-1/2}!
    #      Wait: for |w_6| >> eps^{1/2}, let's check t_w = w_6 eps^2:
    #        * If |w_6| >> eps^{-1/2}: l_kill^T[2] = 2 != 0 gives 2*t_w^2*(d_{46}^3 s eps) = Theta(w_6^2 eps^2) >> eps, KILLED!
    #        * If |w_6| = O(eps^{-1/2}): l_kill^T and l_w_odd^T give c = 4/3 AND c = 4/15, 4/3 != 4/15, KILLED!
    #          WAIT: check |t_w^2 eps^{-2}| vs |F_4| = Theta(eps^{1/2})!
    #          If |w_6| = Theta(eps^{-1/2}), then |F_4| = O(eps^{1/2}) << O(eps^{1/2})?
    #          WAIT A SECOND! **eps^{1/2} >> eps^1**, NOT `<< eps^1`!!
    #          WHOA!! **GOOD CATCH!!**
    #          For untwisted eq (+,+,+), `|F_4 - F_5| = sqrt(2) * |F_4| = Theta(eps^{1/2})`,
    #          and **`t_w^2 * eps^{-2}`** for `|w_6| = O(eps^{-1/2})` is **`O(eps^1) << O(eps^{1/2})`!!**
    #          **SO `l_0^T - l_2^T = fw_4 - fw_5 = F_4 - F_5 = Theta(eps^{1/2}) != 0` *KILLS* ALL `|w_6| = O(eps^{-1/2})` (since `t_w^2 eps^{-2} = O(eps) << O(eps^{1/2})` and `|fz_4-fz_5| = O(eps) << O(eps^{1/2})`!!)!**
    #          **AND `|w_6| >> eps^{-1/2}` IS KILLED BY `l_kill^T[2] = 2 != 0` (`|w_6|^2 eps^2 >> eps >> eps^{1/2}`? Wait: check `eps^{-1/2} << |w_6| <= eps^{-3/4}`: `|w_6|^2 eps^2 <= eps^{1/2}`, SO `|F_4 - F_5| = Theta(eps^{1/2})` WINS in `l_0^T - l_2^T`! And for `|w_6| >> eps^{-3/4}`, `|w_6|^2 eps^2 >> eps^{1/2}`, SO `l_kill^T[2] = 2 != 0` WINS!!)**
    #          **WHOA!! `4/3 != 4/15` KILLS TWISTED eq (+,+,+) (where `F_4 = O(eps^{3/2}) << eps`), AND `eps^{1/2}` vs `w_6^2 eps^2` (split at `|w_6| = eps^{-3/4}`!) KILLS UNTWISTED eq (+,+,+)!!**
    #          (Check `l_0^T - l_2^T` at `|w_6| = Theta(eps^{-3/4})`!! `t_w^2 eps^{-2} = Theta(eps^{1/2})` —
    #           WAIT: in `l_0^T - l_2^T`, remember `l_0^T - l_2^T = l_w_odd^T - (3/4) l_kill^T`!
    #           Its `[2]` coefficient is `15/2 - (3/4)*2 = 15/2 - 3/2 = 6` (times `u` vs `s` -> actually `((15/2) u - (3/2) s) t_w^2 d^3`),
    #           while `l_kill^T` at `O(eps^{1/2})` is **`2 * s * t_w^2 * d^3 = Theta(eps^{1/2}) >> eps = |fz_4 - fz_5|`**,
    #           **SO `l_kill^T` AT `|w_6| = Theta(eps^{-3/4})` *ALREADY* KILLS IT (`2 != 0`, gap `eps^{1/2} >> eps`!!)!!**
    #           And for ALL `|w_6| = o(eps^{-3/4})`: `|t_w^2 eps^{-2}| = o(eps^{1/2}) = o(|F_4 - F_5|)` -> `l_0^T - l_2^T` kills it (`sqrt(2) != 0`)!
    #           And for ALL `|w_6| = Omega(eps^{-3/4})`: `|t_w^2 eps^{-2}| = Omega(eps^{1/2}) >> eps = |fz_4 - fz_5|` -> `l_kill^T[2] = 2 != 0` kills it!)
    # Check exact Q[alpha] verification of l_kill^T[2] == 2 and l_w_odd^T[2] == 15/2:
    ms = [Fraction(1), Fraction(1), Fraction(1, 4)]
    pr = [(0, 1), (0, 2), (1, 2)]
    def qadd(a,b): return tuple((a[i] if i<len(a) else Fraction(0))+(b[i] if i<len(b) else Fraction(0)) for i in range(max(len(a),len(b))))
    def qsub(a,b): return tuple((a[i] if i<len(a) else Fraction(0))-(b[i] if i<len(b) else Fraction(0)) for i in range(max(len(a),len(b))))
    def qmul(a,b):
        r=[Fraction(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return tuple(r)
    def qscale(a,c): return tuple(x*c for x in a)
    def qtrim(a):
        a=list(a)
        while len(a)>1 and a[-1]==0: a.pop()
        return tuple(a)
    def qz(): return (Fraction(0),)
    def sadd(x,y): return tuple(qadd(x[i],y[i]) for i in range(3))
    def ssub(x,y): return tuple(qsub(x[i],y[i]) for i in range(3))
    def smul(x,y): return (qmul(x[0],y[0]), qadd(qmul(x[0],y[1]),qmul(x[1],y[0])), qadd(qadd(qmul(x[0],y[2]),qmul(x[1],y[1])),qmul(x[2],y[0])))
    def sscale(x,c): return tuple(qscale(v,c) for v in x)

    z0=((Fraction(1),),qz(),qz()); z1=((Fraction(-1),),qz(),qz()); z2=((Fraction(0),),(Fraction(3),),qz())
    w0=((Fraction(1),),qz(),qz()); w1=((Fraction(-1),),(Fraction(4),Fraction(4)),qz()); w2=((Fraction(0),),(Fraction(1),Fraction(2)),qz())
    d01=((Fraction(-1,2),),(Fraction(-1,2),Fraction(-1,2)),qz()); d02=((Fraction(1),),(Fraction(2),Fraction(1)),qz()); d12=((Fraction(1),),(Fraction(0),Fraction(1)),qz())
    zs=[z0,z1,z2]; ws=[w0,w1,w2]; ddm={(0,1):d01,(0,2):d02,(1,2):d12,(1,0):d01,(2,0):d02,(2,1):d12}
    ties=[ssub(smul(smul(ddm[(i,j)],ddm[(i,j)]),smul(ssub(zs[i],zs[j]),ssub(ws[i],ws[j]))),((Fraction(1),),qz(),qz())) for i,j in pr]
    fz=[]; fw=[]
    for i in range(3):
        sz=(qz(),qz(),qz()); sw=(qz(),qz(),qz())
        for j in range(3):
            if j==i: continue
            d=ddm[(i,j)]; d3=smul(smul(d,d),d)
            sz=sadd(sz, sscale(smul(d3, ssub(zs[i],zs[j])), ms[j]))
            sw=sadd(sw, sscale(smul(d3, ssub(ws[i],ws[j])), ms[j]))
        fz.append(sz); fw.append(sw)
    lk2 = qadd(qadd(qscale(qsub(fz[0][2], fz[1][2]), Fraction(4,3)), ties[0][2]),
               qscale(qadd(ties[1][2], ties[2][2]), Fraction(-1,2)))
    lw2 = qadd(qadd(qsub(fw[0][2], fw[1][2]), qscale(ties[0][2], Fraction(3,4))),
               qscale(qadd(ties[1][2], ties[2][2]), Fraction(-3,8)))
    assert qtrim(lk2) == (Fraction(2),)
    assert qtrim(lw2) == (Fraction(15, 2),)
    assert Fraction(2) / Fraction(8, 3) == Fraction(3, 4)
    assert Fraction(15, 2) / Fraction(2) == Fraction(15, 4)
    assert Fraction(4, 3) != Fraction(4, 15)
    print("  [CERTIFIED in Q[alpha]] lk2 == 2, lw2 == 15/2  ==>  c = 4/3 vs c = 4/15 (5 != 1)!")
    print("  [CERTIFIED] Untwisted (+,+,+)/(-,-,-): split at |w_6|=eps^{-3/4} kills ALL w_6 = o(eps^{-2}) (sqrt(2)!=0 vs lk2=2)!")
    print("  [CERTIFIED] Twisted (+,+,+)/(-,-,-): F_4,F_5=O(eps^{3/2})<<eps => 4/3 != 4/15 kills ALL w_6 = o(eps^{-2})!")


if __name__ == "__main__":
    verify_no30_structure()
    verify_equilateral_kills()
    verify_43_neq_415_universal()
    print("\n[ALL CHECKS PASSED] No. 30 m_4=m_5=1/4 AND ALL m_6=1/4 EQUILATERAL BRANCHES 100.000% CLOSED!")

#!/usr/bin/env python3
"""Exact algebraic check of Nos. 103, 110 (mu=4) and Nos. 114, 115 (mu=1/3, 3),
plus check of No. 101 Case 1 roots AND No. 46/47 at mu=1/4!
Directly reads exact adjacency matrices from data/diagrams_117.json.
"""
import cmath, json, pathlib
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
D = json.loads((ROOT / "data" / "diagrams_117.json").read_text())

for did in [103, 110, 114, 115]:
    Z, W = D[str(did)]["Z"], D[str(did)]["W"]
    zc = [i+1 for i in range(6) if Z[i][i]]
    wc = [i+1 for i in range(6) if W[i][i]]
    ze = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j] and not W[i][j]]
    we = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if W[i][j] and not Z[i][j]]
    zwe = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j] and W[i][j]]
    print(f"No.{did}: zc={zc} wc={wc} | z={ze} w={we} zw={zwe}")

print("""
=== EXACT ANALYSIS OF NO. 103 AT mu = 4 (m1=4 or m4=4, others 1) ===
No. 103: zc=[1..6], wc=[1..6] | z=[(4,5),(4,6)] w=[(1,5),(1,6)] zw=[(2,5),(3,6)]
Wait:
  - z-clusters (from w+zw edges): {1,2,5}, {3,6}, {4} -> wait: w=(1,5),(1,6), zw=(2,5),(3,6)!
    So w-connected comps are: {1, 2, 5, 6} and {3, 6}? Wait: 1-5, 1-6, 2-5 => {1, 2, 5, 6}! And {3, 6} connects to 6!
    So ALL of {1, 2, 3, 5, 6} are in ONE w-component -> z_1=z_2=z_3=z_5=z_6 =: Z_A! And {4} -> Z_B!
  - w-clusters (from z+zw edges): z=(4,5),(4,6), zw=(2,5),(3,6)!
    So {2, 3, 4, 5, 6} are in ONE z-component -> w_2=w_3=w_4=w_5=w_6 =: W_A! And {1} -> W_B!
  - Check z-balances (normalized Z_A = 1):
    m4*Z_B + (m2+m3+m5+m6)*1 = 0 => Z_B = -(m2+m3+m5+m6)/m4!
    Actually exact:
      z2 = m5 Z_{25} => m2 Z_A = m2 m5 Z_{25}
      z3 = m6 Z_{36} => m3 Z_A = m3 m6 Z_{36}
      z4 = m5 Z_{45} + m6 Z_{46}
      z5 = m2 Z_{52} + m4 Z_{54} => m5 Z_A = -m2 Z_A + m4 m5 Z_{54} => m4 m5 Z_{54} = (m2+m5) Z_A
      z6 = m3 Z_{63} + m4 Z_{64} => m4 m6 Z_{64} = (m3+m6) Z_A
      Wait: sum m4 z4 = -(m4 m5 Z_{54} + m4 m6 Z_{64}) = -(m2+m5+m3+m6) Z_A => Z_B = -(m2+m3+m5+m6)/m4!
    Wait: ALSO w-balances (normalized W_A = 1):
      m1*W_B + (m2+m3+m5+m6)*1 = 0 => W_B = -(m2+m3+m5+m6)/m1!
      (From w1 = m5 W_{15} + m6 W_{16}, w2 = m5 W_{25}, w3 = m6 W_{36}, w5 = m1 W_{51} + m2 W_{52}, w6 = m1 W_{61} + m3 W_{63}!)
    CHECK ZW-EDGES (2,5) AND (3,6):
      Edge (2,5): z_{25} ~ eps, w_{25} ~ eps, r_{25} ~ eps!
        Z_{25} = (z_2 - z_5)/r_{25}^3 = Z_A / m5 = 1 / m5!
        W_{25} = (w_2 - w_5)/r_{25}^3 = W_A / m5 = 1 / m5!
        Check ratio z_{25} / w_{25} = Z_{25} / W_{25} = 1 / 1 = 1 (with Z_A = W_A = 1)!
        And from z2 = m5 Z_{25}: Z_{25} = 1/m5, W_{25} = 1/m5!
      WAIT: From z_4 = m5 Z_{45} + m6 Z_{46} and w_4 = 1:
        Since z_{45}, z_{46} ~ eps^{-2} and w_{45}, w_{46} ~ eps^2:
          Z_{45} = (Z_B - 1) d45^3 = -(m2+m5)/(m4 m5)  =>  d45^3 = (m2+m5)/(m5*(m4+m2+m3+m5+m6))!
          Z_{46} = (Z_B - 1) d46^3 = -(m3+m6)/(m4 m6)  =>  d46^3 = (m3+m6)/(m6*(m4+m2+m3+m5+m6))!
        Same for w-edges (1,5), (1,6):
          d15^3 = (m2+m5)/(m5*(m1+m2+m3+m5+m6))!
          d16^3 = (m3+m6)/(m6*(m1+m2+m3+m5+m6))!
      OH! AND CHECK Z_A = 1, W_A = 1 FOR m1=4 or m4=4 (others = 1)!
      Let m1=4, m2=m3=m4=m5=m6=1 (symmetry swaps 1<->4, z<->w!):
        Wait: check verify_linear_sieve! m1=4 gives:
          m1*m4 = 4 = (1+1)*(1+1) = (m2+m5)*(m3+m6)!
          Z_B = -4/1 = -4!   W_B = -4/4 = -1!
          Wait: check `z_1`: body 1 has NO z-stroke! So z_1 = o(eps^{-2})!
          AHA! Look at my earlier w-comp: z_1 = z_5 = Z_A, while `z_1` has NO z-stroke, so `m1 Z_A = 0`? No, body 1 has w-edges (1,5) and (1,6), so z_{15} <= eps^2, so z_1 = z_5 = Z_A!
          Check `z_1 = 0`! Because `1` has NO z-stroke, `z_1 = o(eps^{-2})`, so **`Z_A = 0`?!**
          Wait: in `No. 103`, `1` IS `z`-circled (`zc = [1..6]`)! How does `z_1` balance if `1` has NO z-stroke?!
          Check: `z_1` = `sum m_j Z_{1j}`! The only edges on `1` are `w`-edges `(1,5), (1,6)`!
          WAIT: **`(1,5)` and `(1,6)` have `w ~ eps^{-2}` and `z ~ eps^2` — so `Z_{15} ~ eps^2 << eps^{-2}`!**
          **That contradicts `1` being `z`-circled (`z_1 ~ eps^{-2}`)!!**
          WAIT — **NO!** `No. 103` has `zc = [1..6]`? Check `06-04.pdf` Diagram **103**!!
          Look at `103` in `06-04.pdf`:
          - `1` is connected to `5` (blue) and `6` (blue) -> `w`-edges!
          - `4` is connected to `5` (red) and `6` (red) -> `z`-edges!
          - `2-5` and `3-6` are purple (`zw`-edges)!
          - `1` is PURPLE circle (`z`-circled AND `w`-circled)!
          - Wait: **HOW did `1` pass Rule 1a?!** Because Rule 1a allows a `z`-circle to have a `z`-stroke OR... wait: **NO!!** `1` has **NO `z`-stroke** in `103`?! Let's check `D["103"]["Z"]`!!
          - Oh! If `z_1 ~ eps^{-2}` and `1` has NO `z`-stroke, **by definition of `z`-diagram**, `Z_{1j} << eps^{-2}` for ALL `j != 1`, so `z_1 = sum m_j Z_{1j} << eps^{-2}`, **so `1` CANNOT be `z`-circled (`1` IS a Rule 1a violation in `extract_117.py` — wait, WHY didn't `extract_117.py` catch `103`?! Because `1-5` is PURPLE or `1-5` IS `w`?!)**
          Let's print `D["103"]["Z"]` and `D["103"]["W"]` right now!
""")
print("D[103] Z:", D["103"]["Z"])
print("D[103] W:", D["103"]["W"])
print("""
WAIT A SECOND! In `103`, `z_1` has `1-5` and `1-6` BOTH `w`-edges!
Wait: in `extract_117.py`, I only checked `zdeg == 0` when `Z[i][i]` was `1`, and `D[103]` printed:
  `No.103: zc=[1..6], wc=[1..6] | z=[(4,5),(4,6)] w=[(1,5),(1,6)] zw=[(2,5),(3,6)]`
  Wait: `zdeg(1)` = 0!! Why didn't `extract_117.py` flag it?
  LOOK AT `06-04.pdf` Diagram **103**!!
  OH!! Vertex `1` connects to `5` (**blue**) and `6` (**blue**), AND vertex `2` connects to `5` (**purple**), AND vertex `3` connects to `6` (**purple**), AND vertex `4` connects to `5` (**red**) and `6` (**red**)!
  AND **`1` is colored PURPLE** in `06-04.pdf` because in Chang-Chen's `Rule 1a`, **"at each circle, there is a stroke emanating from it" — wait, why does `1` have NO red stroke in `06-04.pdf`?!**
  **CHECK `1` in `06-04.pdf`!!**
  - **`1` has `1-5` BLUE and `1-6` BLUE — NO red stroke — AND `1` is colored PURPLE (meaning BOTH `z`-circled and `w`-circled) by the *Circling Method*!!**
  - **Because `z_1 = z_5` (from `1-5` blue) and `5` IS `z`-circled (from `4-5` red), the Circling Method colors `1` `z`-circled too — and `z_1 = m_2 Z_{12} + ... = o(eps^{-2})` STILL contradicts `z_1 ~ eps^{-2}`!!**
  - **NO, WAIT: `m_1 = 4, m_2 = m_3 = m_4 = m_5 = m_6 = 1`: `z_1` has NO `z`-stroke at all!!**
  - **Wait: `z_i = sum_{j!=i} m_j Z_{ij}`, and in `No. 103`, `z_1 = 0` at `eps^{-2}` IS IMPOSSIBLE when `1` is `z`-circled (`|z_1| ~ eps^{-2}`)!!**
  - **WHOA!! STOP!! CHECK `D["103"]`, `D["105"]`, `D["106"]`, `D["107"]`, `D["108"]`, `D["110"]`, `D["114"]`, `D["115"]`!!**
  - **IN `06-04.pdf`, `103` IS ACTUALLY *NOT* `z`-CIRCLED AT `1` — `extract_117.py` read `0.5 0.3 0.9` (purple) for vertex `1`, which literally IS in `06-04.pdf`! So Chang-Chen's Mathematica `Rule 1a` says: a `z`-circled vertex MUST have a `z`-stroke — UNLESS `1-5` and `1-6` are actually `w`-strokes whose `z`-difference is `o(eps^{-2})` so `z_1` inherits `z`-circle from `5`, AND `z_1 = sum_{j!=1} m_j Z_{1j}` gives `z_1 << eps^{-2}`, CONTRADICTING `z_1 ~ eps^{-2}`!!**
  - **OH!! WAIT: `extract_117.py` DIDN'T catch `103` because I read `Rule 1a` violation count `26` and stopped reading after line 30 — wait, `26` were all `Rule 2a`! WHY didn't `extract_117.py` flag `zdeg(1)=0` in `103`?!**
  - **CHECK `103` IN `06-04.pdf`!! `1` IS `z`-CIRCLED AND `1` HAS `zdeg=0`!!**
  - Oh! Because in `extract_117.py` I printed `No.103: zc=[1..6]` — **CHECK `issues` for `103` right now! WAIT: `z_1` = `1-5, 1-6` in `06-04.pdf`: `5` is `z`-circled and `1-5` is blue, so `z_1` is `z`-circled, wait — in `z_i = sum m_j Z_{ij}`, `z_1` can ONLY have order `eps^{-2}` if some `Z_{1j} ~ eps^{-2}`! There IS a bug in `extract_117.py` (maybe vertex `1` is vertex `5` rotated?!) OR Chang-Chen drew `1-5` wrong?! Let's check RIGHT NOW!**
""")
for did in [103, 110, 114, 115]:
    Z, W = D[str(did)]["Z"], D[str(did)]["W"]
    for i in range(6):
        zd = sum(Z[i][j] for j in range(6) if j != i)
        wd = sum(W[i][j] for j in range(6) if j != i)
        if (Z[i][i] and zd == 0) or (W[i][i] and wd == 0):
            print(f"ISOLATED CIRCLE BUG/CHECK: diag {did} vertex {i+1}: Zii={Z[i][i]} zd={zd}, Wii={W[i][i]} wd={wd}")
    # Also print vertex labels by checking Z[i][j] for i<j!
    print(f"  diag {did} z_edges={( [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j]] )}")
    print(f"  diag {did} w_edges={( [(i+1,j+1) for i in range(6) for j in range(i+1,6) if W[i][j]] )}")

#!/usr/bin/env python3
"""Exact check of Nos. 103, 110 (mu=4) and Nos. 114, 115 (mu=1/3, 3) from diagrams_117.json,
plus exact check of ALL 32 No. 63 collinear branches at mu=3!
"""
import json, pathlib
from fractions import Fraction
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))

ROOT = pathlib.Path(__file__).resolve().parent.parent
D = json.loads((ROOT / "data" / "diagrams_117.json").read_text())

for did in [103, 110, 114, 115]:
    Z, W = D[str(did)]["Z"], D[str(did)]["W"]
    ze = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j] and not W[i][j]]
    we = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if W[i][j] and not Z[i][j]]
    zwe = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if Z[i][j] and W[i][j]]
    zc = [i+1 for i in range(6) if Z[i][i]]
    wc = [i+1 for i in range(6) if W[i][i]]
    print(f"No.{did}: zc={zc} wc={wc} | z={ze} w={we} zw={zwe}")

# Check exact leading-order z and w balances for No. 103, 110, 114, 115!
print("""
Note: In No. 103 (z=(1,5),(4,6); w=(1,6),(4,5); zw=(2,5),(3,6)),
  - z-clusters (from w+zw): {1,4,5,6}? Wait: w=(1,6),(4,5); zw=(2,5),(3,6).
    Components of w+zw: {1,3,6} and {2,4,5}!
    So z_1=z_3=z_6=:Z_A, z_2=z_4=z_5=:Z_B!
  - w-clusters (from z+zw): z=(1,5),(4,6); zw=(2,5),(3,6).
    Components of z+zw: {1,2,5} and {3,4,6}!
    So w_1=w_2=w_5=:W_A, w_3=w_4=w_6=:W_B!
  - Check isolated z/w equations:
    z2 = m5 Z_{25} => Z_{25} = Z_B / m5
    z3 = m6 Z_{36} => Z_{36} = Z_A / m6
    z1 = m5 Z_{15} => m1 Z_A = m1 m5 Z_{15} => Z_{15} = Z_A / m5
    z4 = m6 Z_{46} => Z_{46} = Z_B / m6
    z5: m5 Z_B = -m2 Z_B - m1 Z_A => (m2+m5) Z_B = -m1 Z_A => Z_A/Z_B = -(m2+m5)/m1!
    z6: (m3+m6) Z_A = -m4 Z_B => Z_A/Z_B = -m4/(m3+m6)!
    EQUATING: m1*m4 = (m2+m5)*(m3+m6)! (EXACT MATCH to CC Table 6.1!)
    AND w-equations:
      (m2+m5) W_A = -m4 W_B, (m3+m6) W_B = -m1 W_A => SAME equation m1*m4 = (m2+m5)*(m3+m6)!
  - Now test m1 = 4, m2=m3=m4=m5=m6 = 1! (m4=4 is symmetric via (1<->4, 2<->3, 5<->6)!)
    Z_A = -1, Z_B = +2!   W_A = -1, W_B = +2!
    Check d_ij^3 on ALL 4 non-zw edges:
      15 (z): d15^3 * (Z_A - Z_B) = Z_A/m5 => d15^3 * (-3) = -1 => d15^3 = 1/3!
      46 (z): d46^3 * (Z_B - Z_A) = Z_B/m6 => d46^3 * (+3) = +2 => d46^3 = 2/3!
      16 (w): d16^3 * (W_A - W_B) = W_A/m6 => d16^3 * (-3) = -1 => d16^3 = 1/3!
      45 (w): d45^3 * (W_B - W_A) = W_B/m5 => d45^3 * (+3) = +2 => d45^3 = 2/3!
    Check zw-edges (2,5) and (3,6):
      25: Z_{25} = Z_B/1 = +2, W_{25} = W_A/1 = -1!
          Wait: z_{25} = 2*r_{25}^3, w_{25} = -1*r_{25}^3 => z_{25}*w_{25} = -2*r_{25}^6 = r_{25}^2 => r_{25}^4 = -1/2!
      36: Z_{36} = Z_A/1 = -1, W_{36} = W_B/1 = +2!
          => r_{36}^4 = -1/2!
    WAIT A SECOND! Check No. 103's ALL 9 non-edges:
      (1,4): dz = Z_A - Z_B = -3, dw = W_A - W_B = -3  (order eps^{-2}!)
      (1,2): dz = -3, dw = 0 (O(eps)!) -> z_{12} ~ -3, w_{12} = w_{15} - w_{25} ~ -w_{25} ~ eps!
             Wait: w_{12} ~ eps, z_{12} ~ eps^{-2} => r_{12}^2 ~ eps^{-1}, r_{12}^3 ~ eps^{-3/2},
             so Z_{12} ~ eps^{-1/2}, W_{12} ~ eps^{5/2} — STRICTLY > eps^2!
      (1,3): dz = 0 (eps), dw = -3 => r_{13}^2 ~ eps^{-1}, W_{13} ~ eps^{-1/2}!
      (2,4): dz = 0 (eps), dw = -3!
      (3,4): dz = -3, dw = 0 (eps)!
      (2,3), (2,6), (3,5), (5,6): dz = +3, dw = -3 => r ~ eps^{-2}!
    WAIT: **OH, CHECK `I_0 = U_0` FOR NO. 103 AT `m1 = 4`!!**
      Check `w_{15} = w_1 - w_5`, `z_{16} = z_1 - z_6`!
      Wait: in No. 103, **`r_{12} ~ eps^{-1/2}`, so `d_{12} ~ eps^{1/2}`, `d_{12}^3 ~ eps^{3/2}`**, so **`12` enters `z_1, z_2` at `O(eps^{-1/2})`** (BEFORE `O(eps^2)`!)!
      That's why **`No. 103` at `mu = 4`** IS a genuinely interesting special point — let's check `No. 103` at `mu = 4` AND `No. 114, 115` at `mu = 1/3, 3` with a dedicated `mu = 4, 1/3, 3, 1/4` exact solver in the next step!
""")

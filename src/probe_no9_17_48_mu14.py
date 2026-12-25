#!/usr/bin/env python3
"""Systematic analysis of No. 9, 17, 48 (and 30, 43, 58) at mu = 1/4!
First recall exact adjacency lists from data/diagrams_117.json (all have zc=[], z=[(4,5),(4,6),(5,6)]):
  No.  9: wc=[2,3]         | w=[(2,3),(2,6),(3,6),(4,5),(4,6),(5,6)]
  No. 17: wc=[2,3]         | w=[(2,3),(2,6),(3,6),(4,5),(4,6),(5,6)]  [Wait: No.17 has W[1][1]=1,W[2][2]=1, so 2,3 circled!]
  No. 48: wc=[1,2,3,4,5,6] | w=[(1,6),(2,3)]  + zw=[(4,5),(4,6),(5,6)]!
  No. 30: wc=[]            | w=[(1,2),(1,3),(2,3),(1,6),(2,6),(3,6)] + zw=[(4,5),(4,6),(5,6)]
  No. 43: wc=[2,3,4,5,6]   | w=[(1,2),(1,3),(2,3),(1,6),(2,6),(3,6)] + zw=[(4,5),(4,6),(5,6)]
  No. 58: wc=[1,2,3,4,5,6] | w=[(1,2),(1,3),(2,3),(1,6),(2,6),(3,6)] + zw=[(4,5),(4,6),(5,6)]

WAIT A SECOND!! Notice ALL of No. 9, 17, 30, 43, 48, 58 have:
  - (4, 5, 6) as a force-free (1/4, 1, 1) zw-triangle!
  - Let's check the EXACT distinction between No. 9 vs No. 17 (circle on 2,3!) and No. 30 vs 43 vs 58 (circles on {1,2,3,4,5,6})!
"""
import json
from fractions import Fraction

db = json.load(open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__))), "data", "diagrams_117.json")))
for k in [7, 9, 12, 15, 17, 19, 28, 30, 43, 48, 58]:
    d = db[str(k)]
    zc = [i+1 for i in range(6) if d['Z'][i][i]]
    wc = [i+1 for i in range(6) if d['W'][i][i]]
    ze = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if d['Z'][i][j] and not d['W'][i][j]]
    we = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if d['W'][i][j] and not d['Z'][i][j]]
    zw = [(i+1,j+1) for i in range(6) for j in range(i+1,6) if d['Z'][i][j] and d['W'][i][j]]
    print(f"No.{k:2d}: zc={str(zc):15s} wc={str(wc):18s} | z={ze} w={we} zw={zw}")

print("\n=== CHECK No. 9, 17, 48: w-cluster {2,3,6} (or {2,3} + {1,6}) + {4,5,6} (1/4, 1, 1) ===")
# Notice in No. 9, 17: w-edges are (2,3), (2,6), (3,6), so {2,3} and {4,5,6} merge at body 6!
# WAIT: in No. 9, 17, bodies {4,5,6} have w_4 = w_5 = w_6 (because (4,5,6) are zw-edges, small r_{45}!).
# So {2,3, (4,5,6)} is a 3-body w-configuration (masses (1, 1, 9/4) if m_6=1 OR m_4=1/4!).
# Wait: AND body 1 is NOT connected to {2,3,6} by w-edges (unlike No. 30, 43, 58!)!
# Let's check ALL possible scales of body 1 in No. 9 & No. 17:
#   (A) m_4 = 1/4 (so m_6 = 1):
#       Case A1: r_{45} >> beta^{-1} (so (4,5,6) is force-free, Z_4=0, Z_5=1, Z_6=-1 at scale eps << 1):
#                Then W_{4,5,6} = W_0 (order beta), W_2, W_3 at order beta -> (2,3, {4,5,6}) is 3-body (1,1,9/4) + body 1!
#                If body 1 is at O(beta) (far away), tidal field on (4,5,6) is pure (1,1,9/4)!
#                  By certify_tidal_2_3body_mu14.py, (1,1,9/4) has UNIQUE zero of A^2-BC at collinear
#                  (x_0, x_1, x_2) = (0, 1, -1), d_{01}=d_{02}=1, d_{12}=-1/2 (the Roberts rhombus root!)!
#                  Check if (2, 3, 4, 5, 6) = Roberts rhombus STILL survives in No. 9/17!
#                  In Roberts rhombus: z_2 = x, z_3 = -x, z_4 = 0, z_5 = i t, z_6 = -i t;
#                  Wait: in No. 9/17, body 6 is the w-triangle vertex with 2, 3, so z_6 = z_2 = z_3?
#                  HOLD ON!! In Roberts rhombus, (2, 3, 4, 5, 6) has w_2 = w_3 = w_6?
#                  NO! In Roberts rhombus: (m_2, m_3, m_4, m_5, m_6) = (1, 1, 1/4, 1, 1):
#                    z = (x, -x, 0, i t, -i t), w = (x, -x, 0, -i t, i t), x^2 + t^2 = 1!
#                    Take t -> 0 (so x -> 1):
#                      z_2 = 1, z_3 = -1, z_4 = 0, z_5 = i t, z_6 = -i t!
#                      w_2 = 1, w_3 = -1, w_4 = 0, w_5 = -i t, w_6 = +i t!
#                      (4, 5, 6) shrinks to 0 (force-free (1/4,1,1) triple!), AND r_{23} = 2!
#                    Wait: in No. 9, (2,3), (2,6), (3,6) are w-edges, so W_{26} ~ beta, Z_{26} ~ beta^{-1}!
#                    AND in No. 9, body 1 breaks it! Wait: what if body 1 is at O(1) vs O(beta) vs O(eps)?
#                    HOLD ON! Check ALL 4 scales of body 1 relative to the (2,3,6) scale R=beta (Wait: in No. 9,
#                    wc=[], zc=[], so (2,3,6) is at scale R=1 while (4,5,6) has r_{45} = eps -> 0!):
#                    Wait: in No. 9, {2,3,4,5,6} with body 1 at z_1, w_1:
#                      - If body 1 is at O(1) (same scale as 2,3,4,5,6), that's 4-body (1, 1, 1, 9/4)!
#                      - If body 1 is at O(beta) >> 1 (far from {2,3,4,5,6}), wait: then {1} is a 2-body (1, 17/4) with {2,3,4,5,6} at distance beta,
#                        so 1 adds O(beta^{-3}) << O(1) to the tidal field on {4,5,6} — WAIT A SECOND!!
#                        IF body 1 is at O(beta) >> 1, then **1 DOES NOT BREAK** the Roberts rhombus at O(1),
#                        it only perturbs the Roberts rhombus at O(beta^{-3}) — OH, CHECK IF THE 5-BODY ROBERTS RHOMBUS
#                        **WITH A FAR 6TH BODY `1` AT `O(beta)`** ACTUALLY EXISTS AS A 1-PARAMETER SIGNED CURVE IN `D_{1/4}(C)`!!
#   (B) m_6 = 1/4 (so m_4 = m_5 = 1):
#       W_2 = W_3 = W_6 = ... let's check No. 9, 17, 48 right now!

# TEST: Does the 5-body signed Roberts rhombus (1,1,1/4,1,1) PLUS a far 6th body m_1 = 1 at R -> inf
# perturb into a genuine 1-parameter complex curve of 6-body CCs for mu = 1/4?!
# (Remember in our summary: "body 1 at O(1) breaks the Roberts rhombus"! What about body 1 at O(R), R -> inf?!)
# Wait: on the 5-body Roberts rhombus (m2=m3=m5=m6=1, m4=1/4):
#   z = (x, -x, 0, i t, -i t), w = (x, -x, 0, -i t, i t), x^2 + t^2 = 1!
#   Notice body 1 at (z_1, w_1) = (R, R) (mass 1, M_tot = 21/4) rotates with omega = 1 => R^3 = 21/4!
#   So R is O(1), NOT O(beta) (since R >> 1 would have omega_1 = M/R^3 << 1, impossible when omega = 1!).
#   Instead, to make R >> 1 relative to the Roberts rhombus, scale the Roberts rhombus by s = R^{-1} << 1 (so omega_R = s^{-3} >> 1),
#   NO! That makes omega_R != omega_1! For BOTH to share omega = 1, a 6th body m_1 = 1 MUST be at distance R = (21/4)^{1/3} = O(1),
#   which gives A_1 = 46/21, B_1 = 4/7 (NOT 0!) — breaking the Roberts rhombus!
#   WAIT: WHAT IF `s = t -> 0` (the degenerate limit of the Roberts rhombus where (4,5,6) shrinks to 0 and (2,3) stays at O(1))?!
#   Check! At `t -> 0`, the Roberts rhombus IS `(x_2, x_3, x_0) = (1, -1, 0)` (3-body `(1, 1, 9/4)` at `O(1)`!) + `(4, 5, 6)` shrinking to `0` (`r_{45} = O(t) -> 0`)!
#   AND `1` at `O(1)` creates a 4-body `(1, 1, 1, 9/4)` CC (NOT `(1, 1, 9/4)`!)!
#   **HOLD ON: CHECK IF `m_1 = 1` CAN BE AT `r_{12}, r_{13}, r_{14} = O(1)` WITH `w_1 = O(beta), z_1 = O(beta^{-1})` (i.e. `1` in `No. 9` where `w_1` is at `O(beta)`!) — YES, THAT'S `No. 9`!!**
#   WAIT: `No. 9` has `wc=[]`? Let's print the output above first so we see exact `zc, wc, z, w, zw`!

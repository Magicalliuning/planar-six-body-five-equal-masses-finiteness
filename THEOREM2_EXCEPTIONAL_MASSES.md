# THEOREM 2 — Status of Exceptional Masses $\mu > 0$ (All 117 Diagrams)

- **Problem ID**: `can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047`
- **Family**: planar Newtonian 6-body central configurations with masses $(1, 1, 1, 1, 1, \mu)$, $\mu > 0$ (collinear included, no symmetry assumed, complexified Albouy–Kaloshin `bb`-diagrams required).
- **Bottom line (2026-12-25, radical honesty)**: **114 / 117** diagrams are accounted for across the evidence tiers explicitly listed below; **3 diagrams (`No. 7`, `No. 88`, `No. 94`) remain partially open**, comprising **7 concrete characteristic-0 algebraic eliminations**. **NO counterexample $\mu^* > 0$ has been found.** We do **not** claim an unconditional complete proof of finiteness for all $\mu > 0$ until those 7 char-0 eliminations (plus the flagged modular/Wang upgrades) are sealed.

---

## 1. Evidence-Tier Classification

Every claim in this document is assigned one of four explicit tiers:
- **Tier A — Independent zero-float char-0 $\mathbb{C}$-certificate**: exact $\mathbb{Q}$, $\mathbb{Q}(\omega)$, $\mathbb{Z}[x]$ Hadamard-bounded CRT, exact Sturm, or outward-rounded `QBox` / `Decimal` complex-box Rouché disks (`exit 0` in `src/`).
- **Tier B — Modular / multi-prime / single-prime / Wang-reconstructed certificate**: exact arithmetic over $\mathbb{F}_p$ for 1–3 large primes or Wang reconstruction with held-out prime verification (not unconditionally bounded by a Hadamard bound in char 0; explicitly flagged!).
- **Tier C — Cited published theorem**: `CCI`, `CCII`, `CT I` (`refs/2610.23329`), `MZ19` ($\mu = 1$ equal masses, real planar 6-body finiteness).
- **Tier D — Open (NOT proven)**: mod-$p$ scans recorded as heuristics only. **Warning**: `K_4(1,1,1,1) ASY` hits only **1/69 primes** in $[11, 353]$ (`p = 79` only, genuine char-0 lifted to $79^{256}$), so `0/k` primes is **never** proof of char-0 emptiness!

---

## 2. Ledger of All 117 Diagrams

### 2.1 Non-$E_{40}$ (77 / 77 closed)
- **Tier C** (with 6 independently verified): excluded generically and for all positive masses by `CCI` / `CCII` / `CT I`. See [THEOREM1_GENERIC_FINITENESS.md](THEOREM1_GENERIC_FINITENESS.md).

### 2.2 $\mathcal{D}_{\mathrm{CC}}$ (32 / 33 closed; 1 open)
- **Tier C**: `No. 76` (`CCII`); `No. 62, 102, 104, 106, 107, 108, 117` ($\mu = 1$ only, `MZ19`; sieve verified by [src/verify_linear_sieve.py](src/verify_linear_sieve.py), [src/check_mu111_and_62.py](src/check_mu111_and_62.py)).
- **Tier A (`exit 0`)**:
  - `No. 103, 110, 114, 115`: [src/certify_103_110_114_115.py](src/certify_103_110_114_115.py)
  - `No. 46, 47`: [src/certify_no46_no47_mu14.py](src/certify_no46_no47_mu14.py)
  - `No. 43, 48, 58`: [src/certify_no43_48_58_all_mu.py](src/certify_no43_48_58_all_mu.py), [src/certify_no48_mu14.py](src/certify_no48_mu14.py)
  - `No. 101`: [src/certify_no101_qbox.py](src/certify_no101_qbox.py), [src/certify_no101_polish.py](src/certify_no101_polish.py), [src/certify_no101_w_ne1_qbox.py](src/certify_no101_w_ne1_qbox.py), [src/certify_no101_m2_qbox.py](src/certify_no101_m2_qbox.py), [src/certify_no101_m2_qmu.py](src/certify_no101_m2_qmu.py)
  - `No. 9, 17`: [src/certify_no9_mu14.py](src/certify_no9_mu14.py), [src/certify_no17_mu14.py](src/certify_no17_mu14.py)
  - `No. 15, 19, 28`: [src/certify_tidal_2_3body_mu14.py](src/certify_tidal_2_3body_mu14.py)
  - $f_{4,3}$: [src/certify_f43_only_14.py](src/certify_f43_only_14.py) (`exit 0`, dead `or True` removed 2026-12-25)
  - `No. 27, 18, 16(2,3), 14(f_{6,14,2})`: [src/certify_no27_mu14.py](src/certify_no27_mu14.py), [src/certify_no18_mu14.py](src/certify_no18_mu14.py)
  - `No. 16(4,5), 14(f_{6,14,3})`: [src/certify_no16_14_case4.py](src/certify_no16_14_case4.py)
  - `No. 11`: [src/certify_no11_all_mu.py](src/certify_no11_all_mu.py)
  - `No. 16(1), 14(f_{6,14,1})`: [src/certify_no16_c1_mu14.py](src/certify_no16_c1_mu14.py), [src/certify_no14_c1_mu14.py](src/certify_no14_c1_mu14.py)
  - `No. 12`: [src/certify_no12_mu14.py](src/certify_no12_mu14.py)
  - 4-body `(9/4, 1, 1, 1)` collinear, equilateral+center, symmetric kite, twisted/degenerate strata: [src/certify_4body_collinear_exact.py](src/certify_4body_collinear_exact.py), [src/certify_4body_kite_exact.py](src/certify_4body_kite_exact.py), [src/certify_4body_twisted_and_deg.py](src/certify_4body_twisted_and_deg.py)
  - `No. 30` (non-equilateral): [src/certify_no30_noneq_mu14.py](src/certify_no30_noneq_mu14.py)
- **Tier B (`exit 0`, modular resultant components flagged)**:
  - `No. 30` (equilateral): [src/certify_no30_eq_mu14.py](src/certify_no30_eq_mu14.py) (includes single-prime `p = 100057` check; docstring updated)
  - `No. 29`: [src/certify_no29_mu14.py](src/certify_no29_mu14.py) (includes single-prime `p = 100057` check; docstring updated)
  - `No. 13`: [src/certify_no13_mu14.py](src/certify_no13_mu14.py), [src/certify_no13_modeA.py](src/certify_no13_modeA.py) (Tier A), [src/certify_no13_modeB.cpp](src/certify_no13_modeB.cpp) (2 primes `100057, 100003`)
- **Tier D — OPEN (1/33)**:
  - **`No. 7`**: asymmetric non-collinear `(9/4, 1, 1, 1)` locus $A_T^2 - B_T C_T = 0$ (`0/25` primes in `17..131`). Exact polynomial reduction $(x_1, x_2, x_3)$: with $q_i = 1 - x_i^3$, $S = q_1 + q_2 + q_3$, $E_{12}: \big((q_1+q_2)(q_1 x_2^2 x_3^2 + q_2 x_1^2 x_3^2) - q_3^2 x_1^2 x_2^2\big)^3 (S + \frac{9}{4} q_1 q_2)^2 = q_1^3 q_2^3 S^2 x_1^6 x_2^6 x_3^6$ (and cyclic), cut by $A_T^2 - B_T C_T = 0$.

### 2.3 $\mathcal{D}_{\mathrm{new}}$ (5 / 7 sealed; 2 partial)
- **`No. 8`** (`exit 0`, Tier A): [src/certify_no8_mu14.py](src/certify_no8_mu14.py), [src/certify_no8_rdouble_exact.py](src/certify_no8_rdouble_exact.py), [src/certify_no8_remaining3_exact.py](src/certify_no8_remaining3_exact.py).
- **`No. 63`** (`exit 0`, Tier A): [src/certify_no63_collinear_exact.py](src/certify_no63_collinear_exact.py), [src/certify_no63_mu_roots.py](src/certify_no63_mu_roots.py).
- **`No. 66`** (`exit 0`, Tier A + Tier B 2-prime C++): [src/certify_no66_all_mu.py](src/certify_no66_all_mu.py), [src/certify_no66_V1_V2.cpp](src/certify_no66_V1_V2.cpp).
- **`No. 93`** (`exit 0`, Tier A): [src/certify_no93_all_mu.py](src/certify_no93_all_mu.py), [src/certify_no93_no98_intervals.py](src/certify_no93_no98_intervals.py).
- **`No. 98`** (`exit 0`, Tier A): [src/certify_no98_all_mu.py](src/certify_no98_all_mu.py), [src/certify_no98_case3_euler.cpp](src/certify_no98_case3_euler.cpp).
- **`No. 94`** (partial `exit 0`!):
  - **Orbit A `(1,1,1,mu,1,1)` — COMPLETE** ([src/certify_no94_orbitA.py](src/certify_no94_orbitA.py), `exit 0`):
    - Tier A: `(A1)` all-equal-spoke Lagrange/Euler + $O(s^3)$ equilateral kill; `(A2)` `pD_rem` $\mathbb{Q}(\omega)[z_2]$ proof + $\mu=\infty$ impossible; `(A3)` `G=0` (`No. 63`); `(A4)` outward-box `Decimal(160)` Rouché disks (120+120) + 12/12 strict real-pos $\mu^*$ killed at $O(s^2)$ (`min|obs2| >= 0.009877`).
    - Tier B components flagged: `(A2)` inline C++ 3-prime resultant (`100057, 100069, 100153`, `rem_gcd_deg=0`); `(A4)` Wang recon of `src/no94_A_dist_mods.txt` (`15 -> 16` held-out prime `1000002193`).
  - **Orbit B `(1,1,1,1,mu,1)` — PARTIAL**: `(B1)`, `(B2)`, `(B3)` sealed by `certify_no94_orbitA.py` & `No. 63`. **OPEN (Tier D)**: **`(B4)`** `K_4(1,1,1,1)` partial distinct-spoke (`deg_y(g1)=102, deg_y(g3)=72`, `avg = 0.096` $S_3$-orbits/prime; `p=113: x=4, y=10, S=103` lifted to $113^{128}$, `deg(S) > 12`).
  - **Orbit C `(mu,1,1,1,1,1)` — PARTIAL** ([src/certify_no94_orbitC_partial.py](src/certify_no94_orbitC_partial.py), `exit 0`):
    - Tier A: `(C1)` all-equal-spoke (`282` Lagrange + `792` Euler Rouché disks); `(C2)` wing-dominant (all 3 perms), 1-spoke-small, collinear `(mu,1,1)` `H_3=0` (`312` Rouché disks), non-collinear `(mu,1,1)` `H_3=0` (exact $\mathbb{Q}(\omega)$ Sturm + `96` Rouché disks).
    - **OPEN (Tier D)**:
      - **`(C2)` distinct-spoke `H_3=0`**: exact scan gives `p=101: 4, 107: 0, 113: 0, 131: 2, 137: 0`; `p=101: (mu=47, r=64, x=58, y=69, S=32)` lifted to $101^{128}$, `deg(mu) > 12`.
      - **`(C4a)`** ($W=(-(1+v^2)/\mu, 1, v^2)$, $\mu^3=(1+v^2)(1+v)^2/v^2$, $y^3=1-(x^3-1)/v^2$): verified across 11 primes $\equiv 2\pmod 3$ in $[101, 197]$: `p=107: 2, 179: 2`, rest `0` (total `4`, avg `0.36/p`).
      - **`(C4b)`** ($W=(v(2-v)/\mu, (v-1)^2, -1)$, $\mu^3=v^3(2-v)/(v-1)^2$, $y^3=v(2-v)+(v-1)^2 x^3$): verified across 11 primes $\equiv 2\pmod 3$ in $[101, 197]$: `p=107: 2, 137: 1, 167: 1, 179: 3, 191: 1`, rest `0` (total `8`, avg `0.73/p`).
- **`No. 88`** (partial `exit 0`!):
  - **Orbit B `(1,1,1,1,1,mu)` — ALL NON-`ASY` STRATA SEALED** ([src/certify_no88_orbitB_partial.py](src/certify_no88_orbitB_partial.py), `exit 0`, 11.8s):
    - **Exact second-order torque lemma (`tau2 = 0`)**: verified against full 6-body CC torque residual at $s=10^{-4}$ (`0.00135+3.94787j` vs `0.00000+3.94858j`). For any simple (`rank(M)=7`) `K_4` with $T_{88}=0$,
      $$\tau_2 := -\tfrac12 \sum_{i=1}^4 \sum_{a=5}^6 m_i m_a C_{ia} \frac{w_{2,i}}{W_i} = 0,$$
      where $M(z_2, w_2) = (F^z, 0)$, $F^z_i = \sum_a m_a C_{ia}/W_i$, $\sum_i m_i w_{2,i} = 0$.
    - Collinear `K_4(1,1,1,1)` (Tier A, Hadamard-bounded CRT over 7 primes $>10^9$ + held-out `1000000123`): 3 $S_4$-tournament orbits (`T1_trans, T2_3111, T3_strong`) covering all 32/32 sign tuples; 3×35=105 outward-box `Decimal(140)` Rouché disks (`R=1e-90`), 103 nonzero-$W$ + 2 exact forbidden $W_0=0$ (`T2_3111`, $u,v=\omega,\omega^2$); all 103 $H\ne 0$ (`min|H|=46.18`); all 32 `mu*<1` and 112 `mu*=1` killed at $O(s^2)$ (`min|tau2|(lt1)=1.3208`, `min|tau2|(eq1)=1.3388`).
    - `EQC` (Tier A, exact $\mathbb{Q}(\omega)$): 81/81 twists, 10 hits all have $W_0=0$.
    - `SQ` (Tier A, exact $\mathbb{Q}(\omega)$): 27/27 twists (incl. $d^3=-64$), 36 oriented shapes, all $H\ne 0$ (`min|H|=1.149`), all 48 `mu*<1` killed at $O(s^2)$ (`min|tau2|=0.6657`).
    - `PAR` (Tier A): 8/8 twisted empty in exact $\mathbb{Q}(\omega)$ (`gcd=1`); untwisted $P_{\mathrm{PAR}}(a)=a^9 Q_{\mathrm{PAR}}(a+1/a)$ (`Q_PAR=[-64,192,-288,304,-456,468,-230,51,-6,1]`), 9/9 Rouché disks, 18 oriented shapes, all $H\ne 0$ (`min|H|=406.8`), all 8 `mu*<1` killed at $O(s^2)$ (`min|tau2|=10.4989`).
    - `ISO` (Tier A + Tier B note: 9 primes $\sim 81$ digits + held-out `1000000181`, Hadamard bound not explicitly checked): 8/8 twisted empty in exact $\mathbb{Q}(\omega)$, $t=\infty$ empty, untwisted palindromic `deg_w=80` (`lc=ct=119574225`) -> `Q_ISO(y)` deg 40, 40/40 Rouché disks (`min_sep=4.515e-3`), 3 exact degenerate skipped (`y=-1` zero-star; $y=\pm 4/\sqrt{3}$, $b=\mp 2$ `EQC`), 74 valid oriented shapes, all $H\ne 0$ (`min|H|=136.0`), 0 real-pos `mu*<=1`.
    - `zero-star` (Tier A): `5A` 243/243 $CM_4\ne 0$ in exact $\mathbb{Q}(\omega)$; `5B` `Eul(1,1,1)` shifted 20×9 twists: 0 valid non-$W_0$ shapes.
    - **OPEN (Tier D)**: **`ASY`** asymmetric non-collinear non-zero-star `K_4(1,1,1,1)` — genuine char-0 point exists (`ASY F_79` lifted to $79^{256}$, $H(W), H(Z) \ne 0$, only `1/69` primes in $[11, 353]$, `deg(I_1) > 14`).
  - **Orbit A `(1,1,1,mu,1,1)` — OPEN (Tier D), decimated by `tau2 = 0`**:
    - Exact equivalence: for $m_5=m_6=1$, $T_{88}=A_\eta^2+A_\xi^2=0$ collapses all 256 sign pairs into 8 $H_\varepsilon=0$ ($\varepsilon\in\{+1\}\times\{\pm 1\}^3$), and `tau2 = 0` adds an independent quadratic equation in $c_i/\sqrt{W_i}$.
    - **Collinear** (80 `(orb, eps)` pairs + `rank(M)<7`): `T_88 + tau2` gives `0` hits on **12/23** primes in $[17, 107]$ (`17, 31, 41, 43, 47, 53, 67, 71, 79, 83, 97, 107`) and only `p=223, 251` hit 1 orbit each (`mu=62, 186`) in $[113, 251]$.
    - **Non-collinear** `(mu, 1, 1, 1)`: `T_88 + tau2` gives **0 `mu != 1` hits across 10/10 primes** `19, 23, 31, 43, 47, 59, 67, 71, 79, 83` (only $\mu=1$ real Square survives `tau2 = 0`, `float64` `min|tau2| = 3.22e-33`).

---

## 3. Recommended Next Steps (to reach 100% unconditional Theorem 2)

All 7 open eliminations are low-dimensional algebraic systems (0D or overdetermined!) with no CAS (`Singular` / `Macaulay2` / `msolve`) currently installed on M4:
1. Using a dedicated CAS (or C++ Macaulay/F4/homotopy + Smale $\alpha$-theory), eliminate:
   - `No. 7`: $(E_{12}, E_{13}, E_{23}, A_T^2 - B_T C_T)$ for $(9/4, 1, 1, 1)$.
   - `No. 88` Orbit B `ASY`: $(E_{12}, E_{13}, E_{23})$ for $(1, 1, 1, 1)$ modulo $S_4$ (verify $H\ne 0$ and $\tau_2\ne 0$ on all real-pos $\mu^*<1$ conjugates).
   - `No. 88` Orbit A collinear & non-collinear: $(C, H_\varepsilon, \tau_2)$ + `rank(M)<7`.
   - `No. 94` `(B4)`, `(C2)` distinct-spoke $H_3=0$, `(C4a)`, `(C4b)`.
2. Upgrade Tier B certificates (`src/no94_A_dist_mods.txt`, `certify_no13_modeB.cpp`, `certify_no29_mu14.py`, `certify_no30_eq_mu14.py`, `certify_no66_V1_V2.cpp`, and `certify_no88_orbitB_partial.py`'s `ISO` Hadamard bound) to explicit Hadamard-bounded char-0 proofs.
3. Also verify `No. 94` Orbit A `t[2]` root with `|Im(mu)|=1.661e-7` at higher precision, and check `Real Square` at $\mu=1$ (`No. 88`) at $O(s^3)$ if bypassing `MZ19`.

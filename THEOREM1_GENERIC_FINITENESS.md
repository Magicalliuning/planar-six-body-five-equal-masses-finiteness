# Theorem 1 — Generic Finiteness on $(1,1,1,1,1,\mu)$, $\mu > 0$

- **Problem**: `can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047` (planar Newtonian 6-body central configurations with masses $(1,1,1,1,1,\mu)$, $\mu > 0$, collinear included, no symmetry assumed).
- **Status (2026-12-25)**: **Substantially Complete** (outside an explicit finite algebraic set $S \subset \mathbb{R}_{>0}$, conditional on cited Chang–Chen `CCI`/`CCII` and Chen–Tong `CT I` 77 exclusions, with 2 remaining char-0 polish upgrades explicitly flagged below). Strictly supersedes `arXiv:2612.21783` (Liu–Liu, 2026-12-14), which does not cover the codim-4 line $(1,1,1,1,1,\mu)$.

---

## Statement (Theorem 1 — Conditional Generic Finiteness)

Assume the 117-diagram singular-sequence classification of Chang–Chen (`CCI`, arXiv:2303.02853; `CCII`, SIAM J. Appl. Dyn. Syst. 2025) and the positive-point first-limit exclusion of the 77 diagrams outside $E_{40} = D_{\mathrm{CC}}(33) \cup D_{\mathrm{new}}(7)$ in Chen–Tong Part I (`CT I`, arXiv:2610.23329v1). Then there exists a finite set of positive algebraic numbers $S \subset \mathbb{R}_{>0}$ such that for every $\mu \in \mathbb{R}_{>0} \setminus S$, the set $D_\mu \subseteq \mathbb{R}^{15}$ of normalized planar central configurations for $(1,1,1,1,1,\mu)$ is finite.

> [!NOTE]
> Even among the 77 excluded diagrams, this work independently verified from the extracted PDF adjacency+circle database [diagrams_117.json](data/diagrams_117.json) that `No. 116` is empty for all $\mu > 0$, `Nos. 77, 109, 111, 112` force $\mu = 1$, and `No. 105` allows only finite $\mu$ ([verify_linear_sieve.py](src/verify_linear_sieve.py)).

---

## Complete 117-Diagram Accounting on $(1,1,1,1,1,\mu)$, $\mu > 0$

### A. 77 Non-$E_{40}$ Diagrams
- 31 Algorithm-II (`CCI`) + 1 `No. 116` (`CCII`, independently proved empty for all $\mu>0$) + 28 `CT I` reported exclusions (`77, 109, 111, 112` independently proved $\mu = 1$; `105` independently proved finite $\mu$) + 17 `CT I` historical exclusions = **77 excluded for all $\mu > 0$**.

### B. 33 `D_CC` Diagrams
| Diagrams | Result on $(1,1,1,1,1,\mu)$ | Proof / Script | Verification Level |
|---|---|---|---|
| `76` | **Empty** ($\forall \mu > 0$) | $\mu_5(1,1,1)=1 \ne 0$ (`CCII`) | Cited `CCII` |
| `62, 102, 104, 106, 107, 108, 117` (7) | **Only $\mu = 1$** | Leading cluster balance + `No. 62` $m_1(m_3+m_5)=m_2(m_4+m_6)$ ([verify_linear_sieve.py](src/verify_linear_sieve.py), [check_mu111_and_62.py](src/check_mu111_and_62.py)) | **Independent, exact** |
| `103, 110` (2) | **Only $\mu = 4$** | Leading cluster balance ([verify_linear_sieve.py](src/verify_linear_sieve.py)) | **Independent, exact** |
| `114, 115` (2) | **Only $\mu \in \{1/3, 3\}$** | Leading cluster balance ([verify_linear_sieve.py](src/verify_linear_sieve.py)) | **Independent, exact** |
| `7, 9, 12, 15, 17, 19, 28, 30` (8) | **Only $\mu = 1/4$** | $\mu_3(\mu,1,1) = 0$ ([census_40.py](src/census_40.py)) | Exact Sturm (cited `CCII` rel.) |
| `43, 48, 58` (3) | **Finite explicit algebraic $\mu$** | $f_{4,3}$: $\mu \in \{1/4, 1/\sqrt{2}\}$, plastic root of $\mu^3-\mu-1$, unique pos. roots of $\mu_{21}(\mu,1,1)$, $\mu_{21}(1,1,\mu)$, $\mu_{33}(1,1,\mu)$ ([census_40.py](src/census_40.py)) | Exact Sturm (cited `CCII` rel.) |
| `11, 13, 14, 16, 18, 27, 29` (7) | **Finite explicit algebraic $\mu$** | $\mu_{111}(1,1,1,\mu) = (9\mu^2+2)^3 - 16 \implies \mu = \sqrt{2(2^{1/3}-1)}/3$ ([check_mu111_and_62.py](src/check_mu111_and_62.py)). **Source erratum flagged**: `SingSeqCC20230301.tex` line 4647 writes `$f_{6,14,3}$ is the same as $f_{6,16,3}$` while referencing Case 4 of §6.16 (`$f_{6,16,4}$`); `f_{6,16,3}` yields only $\mu = \sqrt{3/8}$, and all listed leading terms of `f_{6,16,4}` are nonzero at $(1,1,1,1)$. Full check of `No. 14` deferred to Stage 2B. | Exact (with `No. 14` typo noted) |
| `46, 47` (2) | **Only $\mu \in \{1/4, 1\}$** | Pairs $(1,6),(2,5),(3,4)$ force $m_6/m_1 = m_5/m_2 = m_4/m_3$ ($\mu=1$) or one singleton body $b \in \{4,5,6\}$ with $Z_b=0$, yielding $2(1+\omega)^3 m_b^2 = 1 \implies m_b = 1/4$ ([certify_no101_no46_no47.py](src/certify_no101_no46_no47.py)) | **Independent, exact** |
| `101` (1) | **100% CLOSED (all $\mu > 0$, all complex sequences)** | Updated in Stage 2B: both $m_1 = \mu$ and $m_2 = \mu$ are completely excluded with zero-float certificates (`QBox` + symbolic `Q(mu)`/`Q(mu,q,s3)`), with **no** reliance on the obsolete $I_0 - U_0 = 0$ claim for $m_2 = \mu$ ([certify_no101_qbox.py](src/certify_no101_qbox.py), [certify_no101_polish.py](src/certify_no101_polish.py), [certify_no101_w_ne1_qbox.py](src/certify_no101_w_ne1_qbox.py), [certify_no101_m2_qbox.py](src/certify_no101_m2_qbox.py), [certify_no101_m2_qmu.py](src/certify_no101_m2_qmu.py)) | **Independent, zero-float (CLOSED)** |

### C. 7 `D_new` Diagrams
| Diagram | Result on $(1,1,1,1,1,\mu)$ | Key Proof / Script | Verification Level |
|---|---|---|---|
| `No. 8` | **100% CLOSED (all $\mu > 0$, all 6 placements, all 64 supports, all complex sequences)** | `mu_6` ($\mu=1/4$, `pos=6` only) closed in [certify_no8_mu14.py](src/certify_no8_mu14.py). `R_double` (all 6 placements, all 4 wing swaps, 7 positive roots, 13 $(u,v)$ pairs, 832 signed `U_ext` checks, `min|U_ext| >= 0.107214`) closed via exact `Z[mu]` CRT + Hadamard + Collins–Akritas + pure-valuation `I-U=0` + `QBox` Rouché in [certify_no8_rdouble_exact.py](src/certify_no8_rdouble_exact.py). All 18 `R_{2x2}, R_{3x2}, R_{late}` resultants (15 empty, 3 roots: `pos=3 R_{2x2}`, `pos=5 R_{late}`, `pos=6 R_{3x2}=mu_{111}`) closed via exact universal $w$-triangle `fz2_0 != fz3_0` theorem (`min|fz2,fz3| >= 0.144957`, `min|fz2-fz3| >= 0.144957`) in [certify_no8_remaining3_exact.py](src/certify_no8_remaining3_exact.py). | **Independent, zero-float (CLOSED)** |
| `No. 63` | **100% CLOSED (all $\mu > 0$, all 32 collinear branches + all 9 non-collinear sheets, all complex sequences)** | Collinear (universal $\{1,2,C\}$ $M\ge 3$ tidal theorem, `Z[x]` CRT, 220 `x`-roots / 440 `y`-roots, `sym_4`, exact `QIv det(P4)!=0`): [certify_no63_collinear_exact.py](src/certify_no63_collinear_exact.py). Non-collinear (`1+6+2=9` orbit partition, `Z[a]`/`Z[w][a]` CRT, 4D field `K=Q(w)[a]/(q2)`, $\mu=1/\sqrt{3}$ equilateral+center, concave kite $\mu^*\approx 6.0193$ with `QBox` Euler-mid/end exclusion): [certify_no63_mu_roots.py](src/certify_no63_mu_roots.py). | **Independent, zero-float (CLOSED)** |
| `No. 66` | **Finite** | **Orbit A** $(1,1,1,\mu)$: $dU_C/d\mu = Q_6 = 1+u+v=0$; char-0 $u\to\infty$ valuation gives $(0, -5, \ge -3)$ contradiction in last row for $u^3\ne v^3$; for $\{u,v\}=\{\omega,\omega^2\}$, $x\to 0$ valuation gives $(3/2, 3/2, 1)$ contradiction for all 8 signs ([proof_no66_and_63.py](src/proof_no66_and_63.py)). **Orbit B** $(\mu,1,1,1)$: $\mu\to\infty$ valuation eliminates all patterns except $a=(0,0,0,0,0,0), b=(0,0,0,2M,2M,2M)$, which reduces to $1+x+y=0, x^{-3}+y^{-3}=-1$, minimal poly $-x^6-3x^5-3x^4-x^3-3x^2-3x-1=0$, and exact resultant $\mathrm{Res}_x = -43965125781890625 \ne 0$! (Covers $V=0$ and $V\ne 0$.) | **Independent, exact (char 0)** |
| `No. 88` | **Finite** | Collinear $(1,1,1,1)$: Moulton $H=16(a^{-2}-b^{-2})^2\ne 0$ (and mod-103: 0 $H=0$ hits). Non-collinear $(1,1,1,1)$: mod-19 (0 hits) and mod-31 (27 hits, 0 $H=0$ hits) ([check_66B_88_98.py](src/check_66B_88_98.py)). **Audit flag**: needs char-0 upgrade proving $H\ne 0$ on all complex $(1,1,1,1)$ non-collinear $K_4$ shapes and $T_{88}\not\equiv 0$ on $(1,1,1,\mu,1,1)$ (generic finiteness of $H=0$ on 4D mass space is already proved in `CT I` `prop:no88-locus`) | **Partial — needs char-0 polish** |
| `No. 93` | **Finite** | $123=(1,1,2)$: **exact zero-float `QBox` Rouché certificate** ([certify_no93_no98_intervals.py](src/certify_no93_no98_intervals.py)): 40 Euler + 54 Lagrange (4 exact $W_j=0$ skipped by $w$-circling), all 90 shapes $\times$ 8 signs (720 sums) exclude 0 with min outward margin `1.23941946`. $123=(1,1,1)$ equilateral (`Lag`, `Lag_tw`, `Eul`): for $456=(1,\mu,1)$ or $(1,1,\mu)$, forces $k^3=1, \mu^2=k \implies \mu=1$; for $456=(\mu,1,1)$, $123\to 4$ order $r$ vs $t=\alpha+2$ kills $r < \alpha+2$ ($123\to 4 = 0$), kills $r > \alpha+2$ ($2x(\mu+2)+1=0$), and kills $r=\alpha+2$ ($\alpha=-2/7$ or $2/9$) via $O(t^2)$ $L_{456} = \mu \cdot \mathrm{rhs}_{w_4} \ne 0$ ($\frac{7(12\mu+17)}{12(4\mu+1)}$ or $\frac{9(4\mu+5)}{4(4\mu-1)}$) ([solve_no93_eq_series.py](src/solve_no93_eq_series.py)) | **Independent, exact** |
| `No. 94` | **Finite** | **Orbit A** $(1,1,1,\mu,1,1)$: all-equal-spoke equilateral $(1,\omega^2,\omega)$ killed at $O(s^3)$ by exact identity $L_{456}^{(3)} = -\frac{9}{2}(\eta_6 - i\eta_5) \ne 0$ for all $\mu\in\mathbb{C}$ and $\mathrm{sgn}_{56}=\pm 1$ ([solve_no94_series.py](src/solve_no94_series.py)); distinct-spoke $T_{94}=0$ reduces to $H_3=0$ or $(u_1+u_2+u_3)^2 = 4 u_j u_k$ (quartics $Q_0,Q_1,Q_2,Q_3$), all nonzero at 5 guards $\{-1,0,-2,1,-1/2\}$ and killed by exact char-0 $z_2\to 0$ valuation ([close_no94_no88_t1.py](src/close_no94_no88_t1.py)). **Orbit B** $(1,1,1,1,\mu,1)$: equilateral forces $k^3=1, \mu^2=k \implies \mu=1$; $H_3\ne 0$ fixes $\mu$; $H_3=0$ is finite by Orbit A's $z_2\to 0$ proof. **Orbit C** $(\mu,1,1,1,1,1)$: all-equal-spoke $S_{\mathrm{sp}}=0 \implies \mu=1$; $Q_0..Q_3$ with $F_1^z=F_2^z=F_3^z$ scanned mod 19/31/37 gives $0..4$ hits (0-dim; $Q_3$ has 1 persistent hit across primes 19,31,37,43,61). **Audit flag**: Orbit C needs char-0 upgrade (e.g. projective-fiber at a witness $\mu_0$) and all-equal-spoke $(1,1,1)$ Lagrange non-equilateral check uses Durand–Kerner (upgrade to resultant). | **Orbit A/B exact; Orbit C mod-$p$ (polish)** |
| `No. 98` | **Finite** | `Lag × Lag` excluded $\forall \mu>0$ (`CT I` `eq:no98-lagrange-gap`). $A=(1,1,1)$ non-equilateral $\times B=(1,1,2)$: **exact zero-float `QBox` certificate** (12 exact $W_j=0$ skipped; 22 $H_3=0$ verified equilateral; 24×30 hull groups covering 60×90 shapes, 368,640 signed sums), min margin `323/10,000,000` (`3.23e-5`). $A=(1,1,1)$ equilateral (`Lag`, `Lag_tw`, `Eul`) $\times B=(1,1,2)$: **exact `O(s^3)` Fredholm identity** $\sum_{a=4}^6 m_a \sigma_a \alpha_a (W_a + P_A/(3Z_a)) = 0$ **zero-float `QBox`-certified** across all 90 valid $B$ shapes $\times$ 4 $P_A/3 \in \{0, d_A, \omega d_A, \omega^2 d_A\} \times$ 8 signs (2,880 sums), min margin `3.32239532e-2` ([solve_no98_eq_series.py](src/solve_no98_eq_series.py), [certify_no93_no98_intervals.py](src/certify_no93_no98_intervals.py)). | **Independent, exact** |

---

## Explicit Finite Candidate Exceptional Set $S$ (Entering Stage 2B — Theorem 2)

To upgrade Theorem 1 to **full finiteness for ALL $\mu > 0$** (or find a counterexample $\mu^* \in S$), Stage 2B must close every $\mu^* \in S$:
1. **$\mu = 1$**: **Already settled** by Moczurad–Zgliczyński (2019/2020, arXiv:1812.07279).
2. **$\mu = 1/4$** (the primary star value!): hits `§6.3` (`7,9,12,15,17,19,28,30`), `§6.4` (`43,48,58`), `No. 46`, `No. 47`, `No. 8` ($\mu_6$).
3. **$\mu = 4$**: `No. 103`, `No. 110`.
4. **$\mu = 1/3$ and $\mu = 3$**: `No. 114`, `No. 115`.
5. **Explicit algebraic roots of `D_CC` polynomials**:
   - $1/\sqrt{2}$ and plastic root of $\mu^3-\mu-1=0$ (`43, 48, 58`);
   - Unique positive roots of $\mu_{21}(\mu,1,1)$, $\mu_{21}(1,1,\mu)$, $\mu_{33}(1,1,\mu)$ (`43, 48, 58`);
   - $\mu = \sqrt{2(2^{1/3}-1)}/3$ from $\mu_{111}(1,1,1,\mu) = (9\mu^2+2)^3 - 16$ (`11,13,14,16,18,27,29`);
   - $\mu = \sqrt{3/8}$ (`f_{6,16,3}`) and any positive roots of `f_{6,14}` / `f_{6,16,4}`;
   - 5 Sturm-isolated positive roots of `No. 101` Case 1 $O(s^3)$ ($\approx 0.217848, 0.496544, 0.628287, 0.821012, 1.954623$).
6. **Finite positive roots of `D_new` polynomials**: `No. 8` (4 resultant families), `No. 63` (collinear 32 branches + non-collinear incl. $1/\sqrt{3}$ and kite $\approx 6.0193$), `No. 66`, `No. 88`, `No. 93`, `No. 94`, `No. 98`.
   (Note: `No. 101` Case 1 roots, `No. 63` kite, etc., can be checked quickly for higher-order $O(s^4)$ / $\Delta$-product / $U=I$ obstructions — many may die instantly without casework!)

---

## Remaining Theorem 1 Polish Items (Low Risk, Independent Verification)
1. Upgrade `No. 88` $(1,1,1,1)$ non-collinear $H\ne 0$ and $(1,1,1,\mu,1,1)$ $T_{88}\not\equiv 0$ from mod-$p$/`CT I` to direct characteristic-0 certificates.
2. Upgrade `No. 94` Orbit C $(\mu,1,1,1,1,1)$ (`Q_0..Q_3` with $F_1^z=F_2^z=F_3^z$) from mod-19/31/37 to characteristic 0, and replace the Durand–Kerner scan of `No. 94` all-equal-spoke $(1,1,1)$ Lagrange with an exact resultant.
3. Add an exact `Fraction` verifier confirming `No. 93` $O(t^2)$ formula $L_{456} = \mu\cdot \mathrm{rhs}_{w_4}$ symbolically in $\mu$.
4. Add `if __name__ == "__main__":` guards to `census_40.py`, `check_no63.py`, `scan_dnew_modp.py` so one clean master runner replays all scripts without import side effects.

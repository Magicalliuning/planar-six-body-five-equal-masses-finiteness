# Planar Six-Body Central Configurations with Five Equal Masses $(1, 1, 1, 1, 1, \mu)$

**Author:** Liuning Peng (ORCID: [0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782))

Certified computational-algebraic research suite addressing finiteness of planar Newtonian six-body central configurations for the one-parameter mass family $(m_1, m_2, m_3, m_4, m_5, m_6) = (1, 1, 1, 1, 1, \mu)$, $\mu > 0$ (collinear included, no symmetry assumed, complexified Albouy–Kaloshin `bb`-diagrams).

## Scope & Honest Completion Status

We do **not** claim an unconditional complete proof of finiteness for all $\mu > 0$ yet. The following ledger describes the original 117-diagram assessment. The [December 27 update](#december-27-update) revisits three diagrams and retains the qualifications on the other cases.

1. **Theorem 1 — Generic Finiteness (substantially complete):** See [THEOREM1_GENERIC_FINITENESS.md](THEOREM1_GENERIC_FINITENESS.md). Conditional on the cited 77 exclusions outside $E_{40}$ (`CCI`, `CCII`, `CT I`), there is an explicit finite set of positive algebraic masses $S \subset \mathbb{R}_{>0}$ such that the normalized central configurations for $(1, 1, 1, 1, 1, \mu)$ are finite for all $\mu \in \mathbb{R}_{>0} \setminus S$. Strictly covers a codimension-4 mass line not covered by Liu–Liu (`arXiv:2612.21783`).
2. **Theorem 2 — All $\mu > 0$ (114 / 117 diagrams accounted for; 3 partial):** See [THEOREM2_EXCEPTIONAL_MASSES.md](THEOREM2_EXCEPTIONAL_MASSES.md) for the explicit evidence-tier ledger (Tier A: zero-float characteristic-0 certificates; Tier B: modular/multi-prime/Wang components explicitly flagged; Tier C: cited theorems; Tier D: open).
   - **New exact second-order torque obstruction lemma (`tau2 = 0`) for `No. 88`**, closing all non-`ASY` strata of `No. 88 Orbit B` over $\mathbb{C}$ (`src/certify_no88_orbitB_partial.py`, exit 0).
   - **Zero-float closures** of `No. 8`, `No. 63`, `No. 93`, `No. 98`, `No. 101`, `No. 94 Orbit A` (with flagged Tier B modular/Wang steps), and `No. 88 Orbit B` non-`ASY` strata (`collinear`, `EQC`, `SQ`, `PAR`, `ISO`, `zero-star`).
   - **No counterexample $\mu^* > 0$ found.**
3. **Remaining Open Items (7 characteristic-0 eliminations):**
   - `No. 7` (`D_CC`): asymmetric non-collinear `(9/4, 1, 1, 1)` locus $A_T^2 - B_T C_T = 0$.
   - `No. 88 Orbit B ASY`: asymmetric non-collinear non-zero-star `K_4(1,1,1,1)`.
   - `No. 88 Orbit A`: collinear (80 `(orb, eps)` pairs + `rank(M)<7`) and non-collinear `(mu,1,1,1)` cut by `T_88 + tau2`.
   - `No. 94`: `(B4)`, `(C2)` distinct-spoke `H_3 = 0`, `(C4a)`, `(C4b)`.
   - Plus upgrading the explicitly flagged Tier B modular/Wang components (`No. 13`, `No. 29`, `No. 30 eq`, `No. 66`, `No. 94 (A2)/(A4)`, and `No. 88 ISO` Hadamard bound) to unconditional char-0 bounds.

See [DEDUP_CHECK.md](DEDUP_CHECK.md) for the prior-literature deduplication record.

## Reproducibility & Quick Checks

All scripts use portable paths relative to the repository root (Python 3 standard library + optional `g++ -O3` for C++ resultant helpers).

```bash
python3 -m py_compile src/*.py
python3 src/verify_linear_sieve.py
python3 src/certify_f43_only_14.py
python3 src/certify_no93_all_mu.py
python3 src/certify_no88_orbitB_partial.py
```

Verify file integrity:

```bash
shasum -a 256 -c SHA256SUMS.txt
```

## License

Original code and documentation are released under the MIT License (see [LICENSE](LICENSE)). Third-party reference papers are cited but not redistributed.

*AI assistance disclosure:* Computational proof scripts and documentation were developed with substantial AI assistance; independent human peer review is not claimed.

## December 27 update

The [2026-12-27 release](closure_20261227/) includes arguments and exact computations for three diagrams. These results have no Lean formalization and leave the overall finiteness question open.

- **`No. 7` (`D_CC`) & `No. 94` (`B4`, `C2`, `C4a`, `C4b`):** `CLOSED` in characteristic 0 (height bounds, holdout primes, exact integer substitutions, division-free integer products, and tamper tests). The full offline package (reported size 1.77 GB) is omitted from Git. Its [4,262-entry file manifest](closure_20261227/j9_no7_no94/SHA256SUMS) has SHA-256 `0ddc4c49f70247a9eaf961ecff05e92cca91f574e48442c1b1e86ec59645a708`.
- **`No. 88` (`Orbit B ASY`, `Orbit A collinear`, `Orbit A non-collinear`):** Excluded for all fixed $\mu > 0$ in the **positive real pointed-limit** sense (including rank-drop linearizations; real square obstruction is $\tau_4 \ne 0$). The [offline manifest](closure_20261227/j9_no88/SHA256SUMS) records the SHA-256 of `j9_no88_verified.tar.gz` (107,185,802 bytes, omitted from Git) as `84da1876204180eb14529a835279c076537c3d27532cb2a1d3a0e5b379f032f3`. **Honest boundary:** the pure complex non-real ideal for `Orbit A` distinct-spoke configurations is **not** proved empty.

Read the [No. 7 and No. 94 report](closure_20261227/j9_no7_no94/RESULT.md) and [No. 88 report](closure_20261227/j9_no88/RESULT.md) for the precise hypotheses. The embedded `SHA256SUMS` files describe the full offline packages. Historical replay commands need the missing data and their original Linux environment. The published `replay.sh` reads the activated environment from `VIRTUAL_ENV` and accepts an absolute `REPLAY_ROOT` containing the package. The staged third-party dependencies retain their own licenses.

Check the files distributed in this update with `(cd closure_20261227 && shasum -a 256 -c SHA256SUMS.txt)`.

# Six bodies with five equal masses · a valuation reduction in Lean

**Partial result, 29 December 2026.** The [platform question](https://lefttosolve.com/physics/p/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047) is still unresolved by this work. The parameter μ is fixed and positive, with no exception for μ = 1. Collinear configurations and all labels are retained.

## What the proofs establish

* [Scale](Scale.lean) gives mutually inverse maps on labelled squared-distance vectors between inertia one and force coefficient one. They use the virial identity. No angular speed is held fixed across the configurations.
* [Seven](Seven.lean) defines P on the 15 edges by multiplying a squared distance by the six squared distances disjoint from its edge. Write Δ for the product of all 15. The incidence identities are Δ(P(d)) = Δ(d)⁷ and P(P(d))ₑ = Δ(d)³ dₑ⁴. They imply injectivity on positive vectors.
* [Pole](Pole.lean) and [Bridge](Bridge.lean) replace the curve selection step by a complex ultrapower. In `Six.pole_iff`, infinitely many distance vectors are equivalent to a sequence of physical unit-force data and a valuation ring containing the complex constants and Δ⁻¹ but missing some Pₑ. If Δ takes infinitely many values, choose a valuation excluding Δ. Otherwise choose one excluding a varying Pₑ. The converse uses constancy of finite-valued sequences in the ultrapower.
* [Energy](Energy.lean) proves the strict real lower bound (5(2+μ))³ < (5+μ)c³ for c = I = U. The pointwise remainder comes from (r−a)²(r+2a) with a³ = 5+μ. Three disjoint differences cannot be nonzero and mutually orthogonal in the plane.
* [Algebraic](Algebraic.lean) derives two complex force rows, the inverse-distance relations, constant energy and simultaneous valuation conditions from an infinite physical family. [Reduction](Reduction.lean) gives the exact equivalence `Six.exact_reduction` and the one-way test `Six.sufficient`. To finish by this test one must exclude `Six.AlgebraicPole μ` for every μ > 0. The valuation need not have rank one. No transfer of the diagram classification to arbitrary value groups, exclusion of all diagrams, or converse from arbitrary complex data to physical configurations is asserted.

## Sources and verification

[Statement.lean](Statement.lean) retains the definitions from [OMA statement, PR #347857 by @raidwaleed](https://github.com/lefttosolve2/open-math-agents/blob/a22746d7cba922b44ec60dc61dd6c4e57474505f/statements/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.lean) with its theorem stub removed. The target is restated verbatim as a proposition. The seven-edge construction and global valuation selection are motivated by [Chen–Tong](https://arxiv.org/abs/2610.23329) and [Dr.Jo, §1](https://zenodo.org/records/25166170). This work does not verify the latter paper in full. [Speed.lean](Speed.lean) adapts @jobiweiss's [PR #397903](https://github.com/lefttosolve2/open-math-agents/pull/397903) at `af4a12e6554caa42884aa2d518ad7f362dc090db` under Apache-2.0. Its angular-speed result was recompiled from source. Only the energy and algebraic branches use that result. Liuning Peng's research project, with Lean development and checks assisted by OpenAI Codex (GPT-6).

Use Lean 4.33.1 and the Mathlib revision in [lakefile.toml](lakefile.toml), taken from the [formal-conjectures manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/lake-manifest.json). With Lake, run `lake update`, `lake exe cache get`, then `lake build`. The recorded check used a fresh output directory and a prebuilt Mathlib dependency path. With that path already set, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Statement Scale Seven Pole Speed Bridge Energy Algebraic Reduction; do
  lean -j1 -o "$m.olean" "$m.lean" || exit 1
done
```

[CHECK.txt](CHECK.txt) gives the checked source hashes and axiom reports. This is an author-side check, independent of platform acceptance.

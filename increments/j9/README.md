# Six bodies with five equal masses · a valuation reduction in Lean

**Partial result, 30 December 2026.** The [platform question](https://lefttosolve.com/physics/p/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047) is still unresolved by this work. The parameter μ is fixed and positive, with no exception for μ = 1. Collinear configurations and all labels are retained.

The two current routes are [UnequalCrossing.lean](UnequalCrossing.lean) for squared radii and [EqualClosed.lean](EqualClosed.lean) for the product and diagram approach. [Reduction.lean](Reduction.lean) states the exact equivalence involving physical data.

## Independent heavy-mass replay

[HeavyStepAudit](HeavyStepAudit.lean) checks all three steps in [#406332](https://github.com/lefttosolve2/open-math-agents/pull/406332) in the same Lean environment. `heavy_from_three_steps` has type `∀ μ : ℝ, 1 < μ → (distanceSet μ).Finite` with no hypothesis beyond the displayed inequality. [SeparatedGroups](SeparatedGroups.lean) and [GroupGaps](GroupGaps.lean) formulate the final exclusion for every μ ≥ 1, including the low group and top group, without requiring any prior choice of an active edge. [EqualStep1](EqualStep1.lean) also discharges the first implication of the separate equal-mass reduction.

The [fresh replay](CHECK-heavy-closed.txt) comprises 216 source modules and 321 axiom reports. Run `lake env python3 replay.py --check CHECK-heavy-closed.txt HeavyStepAudit EqualStep1`. The proof follows the valuation route of V. Jandhyala. Earlier Gemini drafts and OpenAI Codex (GPT-6) checks and extensions are part of Liuning Peng's project. A single-file version of heavy H3 exceeded the 30-minute local check. [PR #410521](https://github.com/lefttosolve2/open-math-agents/pull/410521) offers smaller height reductions for the two mass ranges. These upstream submissions are separate from the modular proof.

## Linear orbits, residues and separation by height

[LinearClasses](LinearClasses.lean) proves the exact equivalence of finite labelled distance data and finite real invertible-linear orbit covers, for any restriction on the physical configurations at each positive mass. The forward construction allows collinearity. [LinearReduction](LinearReduction.lean) exposes the reverse pointwise rigidity argument of [@jobiweiss, #394841](https://github.com/lefttosolve2/open-math-agents/pull/394841), with a stub-free statement import and explicit conclusion.

[QuarterResidue](QuarterResidue.lean) lifts only the middle inverse distance and gives the exceptional-radius test from the three link equations. [SideLevel](SideLevel.lean) proves a local block criterion for levels that can occur when just one column vanishes at a centre. [BinaryAllowance](BinaryAllowance.lean) uses an energy inequality to find a noncentral label that cannot belong to any binary block. These results keep physical positivity separate from algebraic residue calculations.

[HeavyHighSplit](HeavyHighSplit.lean) and [LightHighSplit](LightHighSplit.lean) separate the large-group obstruction into a low group with no further small-scale hypothesis and a group at full z-height. The parent splits are adapted from [#406332](https://github.com/lefttosolve2/open-math-agents/pull/406332) and [#407061](https://github.com/lefttosolve2/open-math-agents/pull/407061). The two new implications do not by themselves discharge their child hypotheses. These proofs use the valuation approach of [Jandhyala](https://zenodo.org/records/25688389), with formalization by Liuning Peng's project and OpenAI Codex (GPT-6) assistance. Replay the [144 modules and 208 axiom checks](CHECK-progress.txt) with `lake env python3 replay.py --check CHECK-progress.txt HeavyHighSplit LightHighSplit LinearClasses QuarterResidue SideLevel`.

## Separating the physical energy data

[OuterTriple](OuterTriple.lean) and [NonGlobalFourClosed](NonGlobalFourClosed.lean) now derive the four-label exclusion from a physical unit-force configuration, its energy bounds and the stated sixth-radius alternative. They require no trace of constant angular ratios and no sign condition on inverse distances. In particular, the argument applies before deciding whether a centre label keeps both complex columns zero. The original theorems are retained as corollaries. This refines the proof of the non-global case in the approach of [Jandhyala](https://zenodo.org/records/25688389) with earlier Gemini work and OpenAI Codex (GPT-6) assistance.

[The 198-module replay](CHECK-outer.txt) has 276 axiom queries. [The first heavy subgoal](CHECK-heavy1.txt) now has a complete source replay of 203 modules with 281 axiom queries. To reproduce it run `lake env python3 replay.py --check CHECK-heavy1.txt HeavyStep1`. The second subgoal has a separate single-file verification and [batch PR #409323](https://github.com/lefttosolve2/open-math-agents/pull/409323). The older two-step manifest below is retained as a record of the earlier inputs.

## Local tests at a possible one-sided centre

[SmallRegion](SmallRegion.lean) excludes poles of internal inverse distances on a block of at most three labels, even when one label has a zero z-coordinate and its exterior z-force need not be small. The w-equations and the other z-equations remain essential. [ThirdRow](ThirdRow.lean) recovers the missing equation over a field using symmetric pair couplings. This addresses the one-sided centre issue in [Jandhyala, §11](https://zenodo.org/records/25688389).

[NoBad](NoBad.lean) proves a separate equivalence for a tuple of nonzero squared distances over the complex ultrapower. No valuation containing the constants witnesses the seven-product obstruction if and only if every distance entry is constant. No reality condition on this tuple is needed. These are intermediate results. The [48-module check](CHECK-regioncore.txt) includes 74 axiom reports. Replay with `lake env python3 replay.py --check CHECK-regioncore.txt NoBad SmallRegion`. Liuning Peng's project, with OpenAI Codex (GPT-6) assistance.

## Equal masses and the two quiet layouts

[EqualRepeatedRow](EqualRepeatedRow.lean) excludes the six-corner layout with two three-label z-fibres, a two-label w-fibre meeting each z-fibre once and a four-label w-fibre meeting each twice. The assumptions include a window at μ = 1, the strict energy inequality, the quiet-cell conditions and attainment of both leading scales by every label. After accounting for both choices of the linked label in each column, the three remaining scale regimes all give contradictions. This formalizes the repeated-row obstruction of [Jandhyala, §9](https://zenodo.org/records/25688389).

[EqualGrid](EqualGrid.lean) handles the two-by-three grid and the parallel active triples. It is included here as a dependency, byte-for-byte identical to the [previously released file](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/six-body/EqualGrid.lean). The [incremental verification](CHECK-layouts.txt) distinguishes the new repeated-row build from the archived grid check. Both use project dependencies already present in this repository. Reproduce the two modules with `lake env python3 replay.py --check CHECK-layouts.txt EqualGrid EqualRepeatedRow`. This check alone does not classify all cells or prove the equal-mass theorem. Work by Liuning Peng's project with earlier Gemini drafts and OpenAI Codex (GPT-6) repairs and verification.

## Two of the three heavy-mass steps

[HeavyStep1](HeavyStep1.lean) gives the crossing window from a hypothetical infinite family at μ > 1. [HeavyStep2](HeavyStep2.lean) turns a single large crossing into a separated group of at least four labels. These are precisely H1 and H2 of the [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/406332), written locally as [HeavySplit](HeavySplit.lean) with the parent import adapted and an axiom query added. Neither theorem assumes H3. The reductions follow V. Jandhyala's valuation strategy and the normalization discussed by Dr.Jo. This integration is part of Liuning Peng's project, with OpenAI Codex (GPT-6) and prior Gemini assistance.

This was an incremental Lean 4.33.1 check. The [input manifest and axiom reports](CHECK-heavy-pair.txt) pin the 203 original dependencies to `0d3b941861dd13d8ffee8fa8f4d0815cd5383cdf`. Every one was matched by source hash to the archive with existing successful build records. FirstSplit, HeavySplit and both step proofs were compiled from source. A fresh replay of the complete dependency chain and verification of the standalone submission format are separate checks. There is no claim here that either step has been accepted by Left to Solve.

To reproduce this exact snapshot, run the following from the repository root in a clone containing the cited commit.

```bash
work=$(mktemp -d)
git archive 0d3b941861dd13d8ffee8fa8f4d0815cd5383cdf increments/j9 | tar -x -C "$work"
cp increments/j9/{FirstSplit,HeavySplit,HeavyStep1,HeavyStep2}.lean "$work/increments/j9/"
cp increments/j9/{replay.py,CHECK-heavy-pair.txt} "$work/increments/j9/"
cd "$work/increments/j9"
lake update
lake exe cache get
lake env python3 replay.py --check CHECK-heavy-pair.txt HeavyStep1 HeavyStep2
```

## Comparison with the similarity formulation

[Tejasvi Singh Tomar, Theorem 1.1, version 2](https://zenodo.org/records/25727992) treats arbitrary positive masses. The [software release](https://zenodo.org/records/25725906) gives a much larger formal proof, with [author-reported checks](https://github.com/tejasvi/smale6-six-bodies/blob/v1.2/VERIFICATION.md). This project imports only the small [statement file](https://github.com/tejasvi/smale6-six-bodies/blob/855cc4286b2002baa9efb84415df8aaaf9e528a7/statement/C133N6/StatementV1.lean), preserved byte for byte as [TomarStatement.lean](TomarStatement.lean) under Apache 2.0. No theorem from the large proof, table of computed cases, or assembly record is used or certified here.

* [TomarToPlatform](TomarToPlatform.lean) shows that the stated all-mass theorem would imply the exact platform target. The labelled sum of squared distances weighted by the two masses fixes scale.
* [NormalizeComplex](NormalizeComplex.lean) derives a positive multiplier by testing force balance against the positions. Antisymmetry forces the prescribed centre to be the mass centre. The inverse square root of the inertia then provides the required normalization.
* [SimilarDistances](SimilarDistances.lean) proves the squared-distance test for complex similarities for any number of labels, including constant and collinear tuples. Distances to two references permit two choices per point. A mutual distance forces consistency between the choices away from the reference line. [SimilarityChecks](SimilarityChecks.lean) exhibits the failure of independent reflection at a single point.
* [Representatives](Representatives.lean) proves a bijective correspondence at the level of classes, with one actual representative per labelled distance vector. [ArbitraryFive](ArbitraryFive.lean) handles an arbitrary exceptional label and overall mass scaling. `Six.Format.exact_iff` proves equivalence to the five-equal-mass restriction, including the all-equal case.

The comparison is a statement-level result in its own right. Replay with `lake env python3 replay.py --check CHECK-format.txt ArbitraryFive SimilarityChecks`. The comparison proofs are by Liuning Peng's project with OpenAI Codex (GPT-6) assistance.

## The midpoint polynomial

[MidpointEliminant](MidpointEliminant.lean) treats the three leading inverse distances x, y, u from the bounded-link case in [V. Jandhyala, §§23 and 26](https://zenodo.org/records/25688389). Only the following three equations enter the calculation.

* x + y + a u = A
* x³ + y³ + b u³ = B
* u²(x² + y²) = 2x²y²

Put s = A − a u, t = B − b u³ and d = s³ − t. The identity d = 3sxy eliminates x and y without dividing by s, x, y or u. It gives u²(9s⁴ − 6sd) − 2d² = 0. This polynomial has degree at most six. If 4 + |a| < |A| and |B| + |b| ≤ 16, its roots have modulus greater than one. Indeed |u| ≤ 1 would give |s| > 4, |t| ≤ 16 and |d| > 3|s|², making the first term strictly smaller in modulus than 2d². By factoring over ℂ, the same list of at most six complex roots suffices in every extension field. The other two coordinates do not need to be lifted to ℂ.

[QuarterExceptions](QuarterExceptions.lean) uses A = c > 6, B = 17/21 and a = b = 1/4. Every candidate h = (u⁻² − c)·4/21 then satisfies |c + 21h/4| < 1 and has strictly negative real part. The list is an upper bound on the exceptional values. It does not assert that every candidate occurs. No real configuration can have a squared radius on this list.

This calculation concerns the three-link obstruction alone. Its connection to a global window requires separate arguments in the valuation ring. Replay the two files with `lake env python3 replay.py --check CHECK-midpoint.txt QuarterExceptions` after the Mathlib setup below. The checked Lean files and [axiom reports](CHECK-midpoint.txt) come from Liuning Peng's research project, with OpenAI Codex (GPT-6) assistance.

## Four implications at equal masses

[EqualSplit](EqualSplit.lean) proves that four explicit lemmas over the complex ultrapower suffice for the exact equal-mass statement. An embedding of ℕ into the normalized distance set gives a global valuation window under H1. H2 supplies an edge crossing at least one top scale whose inverse distance reaches the product of the scales. H3 forces a separated set of at least four labels, possibly after interchanging columns. H4 excludes such a set. The Lean proof also interchanges the two distance factors when passing to the opposite orientation. This is a reduction. The file supplies no proofs of its four hypotheses.

The mathematical case μ = 1 was already covered by [Moczurad and Zgliczyński, Theorem 1](https://arxiv.org/abs/1812.07279), [journal version](https://doi.org/10.1007/s10569-019-9920-6). This route follows [Jandhyala's Part I](https://zenodo.org/records/25688389). [FirstSplit](FirstSplit.lean) adapts [@derek1403's original reduction](https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.lean) under Apache 2.0, with narrow imports and the conclusion written out to avoid importing a placeholder. The equal-mass hypothesis is unchanged. This standalone package carries no claim of upstream acceptance. Use `lake env python3 replay.py --check CHECK-equal-split.txt EqualSplit` to replay the [three checked files](CHECK-equal-split.txt).

## Boundary at μ = 1

[HeavyProjection](HeavyProjection.lean) and [LargeActiveGroup](LargeActiveGroup.lean) now include equality in the hypothesis 1 ≤ μ. In particular, `Six.Radial.large_active_group_impossible_ge_one` excludes a group of at least four labels **at the top z level** under the global window, strict energy, close z-gap, separated w-gap and exterior gap conditions of the theorem. The other orientation follows by exchanging the columns. The original strict-mass specialization is retained.

[ActiveTriples](ActiveTriples.lean) separates out the two parallel triples that share all three opposite fibres. Its non-strict theorem needs an exclusion of this pattern in both orientations. This file alone does not settle the equal-mass case. The three modules implement arguments motivated by [V. Jandhyala, Parts I and II](https://zenodo.org/records/25688389). This is a formalization contribution by Liuning Peng's project with Gemini and OpenAI Codex (GPT-6) assistance.

[The nine archived axiom reports](CHECK-boundary.txt) were checked against the exact three source hashes. These are author-side Lean module checks from 29 December. They do not certify a new full replay or platform acceptance. After installing the pinned Mathlib dependencies below, run `lake env python3 replay.py HeavyProjection ActiveTriples LargeActiveGroup` for a fresh, serial replay of their 199-module dependency closure. The older cumulative CHECK.txt has a short GlobalBoth hash, repeated entries, and a stale MidpointTriples declaration name. Treat it as historical. The heavy-mass reduction [#406332](https://github.com/lefttosolve2/open-math-agents/pull/406332) merged on 30 December. Its three subgoals require separate proofs.

## What the proofs establish

* [Scale](Scale.lean) gives mutually inverse maps on labelled squared-distance vectors between inertia one and force coefficient one. They use the virial identity. No angular speed is held fixed across the configurations.
* [Seven](Seven.lean) defines P on the 15 edges by multiplying a squared distance by the six squared distances disjoint from its edge. Write Δ for the product of all 15. The incidence identities are Δ(P(d)) = Δ(d)⁷ and P(P(d))ₑ = Δ(d)³ dₑ⁴. They imply injectivity on positive vectors.
* [Pole](Pole.lean) and [Bridge](Bridge.lean) replace the curve selection step by a complex ultrapower. In `Six.pole_iff`, infinitely many distance vectors are equivalent to a sequence of physical unit-force data and a valuation ring containing the complex constants and Δ⁻¹ but missing some Pₑ. If Δ takes infinitely many values, choose a valuation excluding Δ. Otherwise choose one excluding a varying Pₑ. The converse uses constancy of finite-valued sequences in the ultrapower.
* [Energy](Energy.lean) proves the strict real lower bound (5(2+μ))³ < (5+μ)c³ for c = I = U. The pointwise remainder comes from (r−a)²(r+2a) with a³ = 5+μ. Three disjoint differences cannot be nonzero and mutually orthogonal in the plane.
* [Algebraic](Algebraic.lean) derives two complex force rows, the inverse-distance relations, constant energy and simultaneous valuation conditions from an infinite physical family. [Reduction](Reduction.lean) gives the exact equivalence `Six.exact_reduction` and the one-way test `Six.sufficient`. To finish by this test one must exclude `Six.AlgebraicPole μ` for every μ > 0. The valuation need not have rank one. No transfer of the diagram classification to arbitrary value groups, exclusion of all diagrams, or converse from arbitrary complex data to physical configurations is asserted.

## Diagram 40

[Cut](Cut.lean), [Pattern](Pattern.lean), [Forty](Forty.lean) and [ApplyForty](ApplyForty.lean) implement the corrected diagram of [Dr.Jo, §3](https://zenodo.org/records/25166170). The blue 36 edge is present in [Chang–Chen, figure for diagrams 31–60](https://arxiv.org/pdf/2303.02853#page=73). The last sentence of [Chen–Tong, §4.10](https://arxiv.org/abs/2610.23329) had used its absence. The correction is credited to Dr.Jo.

The Lean labels are 0–5. In the paper's labels the assumptions of `Picture` require a common maximum b > 1 for the w forces, w circles on 2–6 only, maximal w forces on 13, 16, 36 and 25, a strictly smaller z force on 25, and a double triangle on 456. Other missing edges are unrestricted. `Six.Cut.forty` works over any valued field with unit masses in the valuation sense, bounded total potential, the z force equations and the signed inverse-distance equations.

The proof treats the 25 cases together. Write a for the triangle scale. Force balance at body 3 controls the 23 term. At body 2 the 25 term must have z-force modulus a, which makes the inverse distance on 25 larger than one in the valuation. The 24 and 26 inverse distances are then bounded. Testing internal forces against w differences from body 6 bounds the entire triangle potential, leaving 25 as the sole unbounded term. This contradicts bounded total potential.

`Six.after_forty` excludes this pattern after every permutation and both choices of colour. `Six.sufficient_after_forty` leaves the other valued obstructions open. It makes no assumption that the 117 diagrams exhaust arbitrary valuations. A separate [Left to Solve submission for μ > 1](https://github.com/lefttosolve2/open-math-agents/pull/399156) concerns seven-pair products at unit inertia.

## Complete subgraphs and fixed total product

[Clique](Clique.lean) proves separation for any complete set of maximal w strokes containing all w circles and at least one circle. A vanishing leading difference would force the two endpoints to be close to every member, contradicting the centre equation and the nonzero total mass of the set. Every internal inverse distance therefore has valuation one (multiplicative notation). This generalizes the third-vertex argument in [Peng's diagram 88 notes](../../closure_20261227/j9_no88/verified/FIRST_LIMIT.md). The proof permits noncircled members.

[Cover](Cover.lean) treats two such cliques in opposite colours at a common maximum b > 1. Every vertex outside either clique must be circled in the other. This condition includes diagram 88 with S = {1,2,3,4}, T = {5,6} and diagram 94 with S = {1,2,3,4}, T = {4,5,6} in one-based labels. The vertex sets in the theorem are arbitrary. Every internal squared distance has valuation one. A cross distance squared has valuation b². Thus a pole of a seven-pair product forces a pole of Δ. The condition for 94 allows the shared vertex to be uncircled in both colours.

`Six.fixed_product_branch` shows that if Δ takes only finitely many values at **unit force coefficient**, an infinite physical family yields an obstruction outside all such covers and outside diagram 40. This does not handle a pole of Δ itself. The one-file platform submission uses **unit inertia** for its own product throughout.

## Balanced forces and two remaining tests

[Balance](Balance.lean) proves that the maximum z-force and w-force moduli can be made equal and strictly greater than one in the *same* valued field. If the two maxima are attained at nonzero forces s and t, take r² = t/s in the complex ultrapower and act by (z,w) ↦ (rz,r⁻¹w). Every squared distance is unchanged. This addresses the common-scale hypothesis in the diagram arguments.

For each μ > 0, `Six.split_poles` turns an infinite family into a balanced witness in one of two cases.

1. Δ has a pole.
2. Δ is a positive real constant in the ultrapower, and the witness cannot have a cover as above.

Both cases have the strict physical energy bound, the two force systems and a seven-pair pole. Both exclude diagram 40 under both colours and every permutation. `Six.two_tests` gives a sufficient criterion for the full platform theorem. It remains to show that Δ is bounded in the valuation ring for every such balanced witness, and that every positive-constant-Δ witness would have a cover. These tests could be stronger than physical finiteness, since the algebraic witnesses do not retain every constraint of physical realizability.

## Necessary mass for an isolated double triangle

[TriangleMass](TriangleMass.lean) and [SevenTriangle](SevenTriangle.lean) give a residue-field proof of the mass condition used for diagram 7 in [Chang–Chen](https://arxiv.org/abs/2303.02853) and [Dr.Jo, §6](https://zenodo.org/records/25166170). An isolated double triangle has three distinct uncircled vertices, forces of the common maximal size in both colours on its internal edges, and strictly smaller forces from the remaining vertices.

Choose two vertices of mass one, and write r for the third mass. Let A be the signed inverse distance between the two unit masses and B,C the others. Multiply the two force equations at leading order and use the distance relations. In the residue field the images y,z of rB/A and rC/A satisfy y⁴ = z⁴ = r². The work identity relative to the third vertex gives 1+y+z = 0. Factoring y⁴−z⁴ leaves 16r² = 1 or 1+4r² = 0. The constants embed into this residue field, and r is real positive, so r = 1/4.

`Six.Triangle.island_mass` handles every labelling. `Six.Triangle.split_with_triangle` carries this restriction into the balanced split for all μ. In particular diagram 7 requires μ = 1/4 and the sixth body in the triangle. Exclusion at that mass still requires more than the leading force equations.

## Signed crossed torque for the 4+2 diagram

[Torque](Torque.lean) proves exact torque cancellation across every cut. [CrossResidue](CrossResidue.lean) derives the first crossed-torque equations used in [Chen–Tong](https://arxiv.org/abs/2610.23329) for diagram 88. It applies to any cut S where the vertices in S have only w at scale b and the complement has only z there. In a balanced witness one can take a to be any maximal force, so its valuation is b.

In the residue field, with Z,W the reductions of z/a,w/a and C the reductions of the cross-edge entries a uᵢⱼ, both weighted coordinate sums vanish, Cᵢⱼ² Zⱼ Wᵢ = −1 across the cut and ∑ mᵢ mⱼ Cᵢⱼ = 0 over those edges. The proof retains signs and uses no physical interpretation of a complex leading coefficient. `Six.cross_system` is necessary. It does not establish the subsequent four-body exclusions or certify an interval tree.

## Simultaneous specialization to the complex numbers

[SplitScale](SplitScale.lean), [Chart](Chart.lean) and [Specialize](Specialize.lean) connect the valuation reduction to the polynomial data in [the earlier first-limit analysis](../../closure_20261227/j9_no88/verified/FIRST_LIMIT.md). For opposite cliques on complementary sets S and Sᶜ, a common scale a acts by (az,w/a) on S and by (z/a,aw) on Sᶜ. The rescaled coordinates belong to the valuation ring. The error in each force row belongs to its maximal ideal.

`Six.residue_chart` realizes both systems of inner forces, signed internal distance identities, the original energy c, all signed cross identities and their torque sum **simultaneously**. In `Six.complex_chart` a finitely generated algebra over ℂ contains these finitely many entries. Passing to a maximal-ideal quotient and using the weak Nullstellensatz gives a solution over ℂ with exactly the same masses and energy. The product identities protect every required nonzero denominator. No embedding of the entire residue field into ℂ is required.

The result covers every split satisfying these hypotheses, including the 4+2 arrangement of diagram 88. It does not extend to overlapping cliques such as 94. It supplies the complex input for further exclusions. It does not establish that the chart is empty or that its complex points lift to physical curves.

## A uniform exclusion for collinear four-body cores

[Gap](Gap.lean), [ScalarWork](ScalarWork.lean), [Core](Core.lean), [Pair](Pair.lean) and [NoLine](NoLine.lean) give a direct proof for the 4+2 pattern of diagram 88. The starting point is [Peng's gap argument, §8](../../closure_20261227/j9_no88/verified/ENERGY.md). Here a factor of 6/5 lets us use a uniform edge bound of 4/3. The calculation uses the real part of the core energy, which suffices because c is real.

Sort the four projected coordinates and assign to each the cumulative sum of squared gaps, multiplied by 6/5. For projected distance x ≥ 0, the corresponding test difference y lies between 2x²/5 and 6x²/5. If f is the projected signed force, then f x² ≤ 1. The bound x² + y(f−x) ≤ 4/3 follows in the two cases f ≤ x and f ≥ x. This form includes tied projections. A weighted sum cancels the force correction exactly.

`Six.no_one_slope` excludes a common affine slope on the core edges with M dᵢⱼ³ ≠ 1, where M is the core total mass and d denotes the inverse distance before rescaling. The other edges have normalized inverse distance of modulus one. The proof handles both positions of the exceptional mass and all positive values, without interval subdivision. `Six.surviving_88` produces the remaining noncollinear complex chart from the same balanced witness. The later noncollinear analysis begins with this chart.

## Full support of the rank-one stress

[Stress](Stress.lean), [RankOne](RankOne.lean) and [DistanceStress](DistanceStress.lean) prove the reduction to a rank-one stress with no zero component. For a core S of size four, let M be its total mass, D the signed inverse distances and Rᵢⱼ = Dᵢⱼ⁻² off the diagonal, with zero diagonal.

Each row of the symmetric stress matrix gives an affine dependence. If a nonzero dependence omitted an index, the other three points would lie on a line. Applying the stress equations to that line's defining affine form would put every edge of nonzero stress on one common slope. The preceding energy bound rules this out. It follows that every two-by-two minor vanishes, all stress entries are nonzero, and one may factor the matrix by choosing a square root of a diagonal entry.

`Six.rank_one_88` gives a simultaneous complex chart and entries pᵢ ≠ 0 on S with 1−M Dᵢⱼ³ = pᵢ pⱼ off the diagonal. The vector (mᵢ pᵢ) annihilates the constant column and both coordinates. Multiplying it by R gives a constant column. The mass-weighted sum of R equals M times that of D. This is the algebraic input of the noncollinear energy estimate in [the prior energy notes, §2](../../closure_20261227/j9_no88/verified/ENERGY.md), before the cube-root scaling. The unequal-core case still needs an energy bound.

## An energy threshold and a smaller anchor region

[Threshold](Threshold.lean) and [Anchor](Anchor.lean) constrain the remaining 4+2 chart. Write a³ = M for the core mass and E for the sum of mᵢ mⱼ aDᵢⱼ over unordered core edges, divided by m+1, where m is the exceptional core mass (1 when all four are equal). The strict physical bound, the outer pair equation and rational cube-root comparisons give Re E > 49/10 when μ lies in the core and Re E > 23/5 when μ lies in the pair.

Consequently some internal edge satisfies |1−pᵢpⱼ| < 12/25 in the first case or < 53/100 in the second. These bounds are smaller than 1/2 and 27/50 used for the initial boxes in [the earlier check](../../closure_20261227/j9_no88/verified/ENERGY.md). If every edge were at or above the indicated bound, its normalized squared-distance term would have modulus at most 49/30 or 23/15 respectively. Summation in the dual energy contradicts the strict threshold. This establishes the anchor condition independently of the interval trees. The equal core is treated by new trees below. The earlier unequal-core interval exclusion is still not formalized.

## Exterior pair phases

[Phases](Phases.lean) sets Lᵢ = mₚ Tᵢₚ + m_q Tᵢq for the two outer vertices p and q. The signed ties and the pair's own centre equation give mₚ Tᵢq² = −m_q Tᵢₚ². Thus the two summands of Lᵢ are in quadrature even for unequal exterior masses. In particular

* ∑ mᵢ Lᵢ = 0 over the core.
* mₚ |Xₚ| |Lᵢ|² |Yᵢ| = mₚ³ + m_q³.
* mᵢ ≤ ∑_{j ≠ i} mⱼ √(|Yᵢ| / |Yⱼ|) over the core.
* If both exterior masses are one, Lᵢ⁴ (Xₚ Yᵢ)² = −4.

These are necessary conditions for the residual stress problem. The equal-pair identity records the fourth-root phase condition used in the December 27 analysis without picking branches of a square root.

## The physical energy cap and the current reduction

[Energy](Energy.lean), [PlaneGaps](PlaneGaps.lean) and [PhysicalUpper](PhysicalUpper.lean) prove, at unit force coefficient,

$$
  5(2+\mu) < (5+\mu)^{1/3}c \le \frac{21}{10}\,5(2+\mu).
$$

The upper bound comes from a planar version of the gap test. After normalizing the force coefficient to the total mass, sort each real coordinate separately and use 41/20 times the cumulative sum of squared gaps. On an edge of length r, write W for the sum of the two coordinate differences times their test differences. Each coordinate spans at most five gaps. Cauchy–Schwarz and the planar comparison of the sums of squares and absolute cubes give

$$
  \frac{287}{1000}r^3\le W\le\frac{41}{20}r^3,
  \qquad r^2+(r^{-3}-1)W\le\frac{21}{10}.
$$

The mass-weighted correction cancels by the two force rows. `Six.Plane.pair_upper` applies to any positive masses satisfying the normalized six-point equations in its statement. No equality of masses enters this cancellation.

[EnergyTransfer](EnergyTransfer.lean) selects the same energy on an actual physical point. In the constant-Δ case the same point realizes Δ as well. [CoreCap](CoreCap.lean) gives |E| < 23 for the exceptional mass in the core. This supplies a direct upper bound inside the range of the main interval certificate. It does not reproduce the separate numerical refinement in [CORE_BOUND.md](../../closure_20261227/j9_no88/verified/CORE_BOUND.md).

[Branches](Branches.lean) contains the current combined reduction. `Six.branch_split` takes a hypothetical infinite family to one of two obligations.

1. **Diagram 88.** Exclude the explicitly defined `Residual88` over ordinary real and complex numbers. This initial split keeps both mass placements. The equal-core placement is excluded in the next stage below.
2. **Other patterns.** Exclude the remaining balanced valuation data in `Residual`. These omit the 4+2 case in both colours. They retain the isolated triangle condition and the strict-pole versus constant-product alternatives. This step includes diagram 94 and the μ = 1/4 obligations.

`Six.sufficient_branches` has the original conclusion conditional on excluding these remaining data. No claim of exhaustiveness of an external list or correctness of an external checker is used.

## Four real parameters for the equal core

[StressEdges](StressEdges.lean), [FourData](FourData.lean) and [EqualReduction](EqualReduction.lean) normalize the signed inverse distances by the cube root of the core mass and order the nonzero stress factors A, B, C, D by decreasing modulus. The complex equations retain a single common constant across all four stress rows.

[Magnitude](Magnitude.lean), [ScaledBounds](ScaledBounds.lean) and [FourBox](FourBox.lean) give a real necessary test for the four-equal-mass core. Write r = |A/B|, p = |C/B|, q = |D/C|, t³ = 1/|B|². In the order ab, ac, ad, bc, bd, cd the six stress product moduli are

$$
( r, rp, rpq, p, pq, p^2 q ) / t^3 .
$$

Choose a link J whose normalized inverse distance has cubed modulus below 53/100. Let h be its stress product modulus. Then 1 ≤ r ≤ 1+p+pq, 0 < p,q ≤ 1 and 47/100 ≤ h ≤ 153/100. Once J is chosen these four real parameters fix t. The edge and row moduli satisfy the explicit inequalities in `Six.EqualCore.Bounds`. In particular the two phase alternatives follow by real projection of a complex disk, without choosing positive square roots. `Six.EqualCore.equal_core_box` proves that the high-energy equal-core chart requires such a state. The certificate below excludes the resulting states.

## Diagram 88 with four equal core masses is excluded

[EqualClosed](EqualClosed.lean) proves `Six.placement_88`. If a balanced witness has a disjoint four-body core and two-body exterior as above, the sixth label must be in the core and μ must differ from one. In particular the entire 88 pattern is excluded at μ = 1. [The prior energy argument](../../closure_20261227/j9_no88/verified/ENERGY.md) and Dr.Jo's §7 address this phenomenon. The four-parameter reduction and integer trees here provide a separate formal check.

The certificate consists of six trees in [ab](Hintab.lean), [ac](Hintac.lean), [ad](Hintad.lean), [bc](Hintbc.lean), [bd](Hintbd.lean) and [cd](Hintcd.lean) order. The respective leaf counts are 1, 33, 182, 65, 249 and 372. They use only closed splits and two phase alternatives. [PositiveRat](PositiveRat.lean) implements exact arithmetic on nonnegative fractions. [Ranges](Ranges.lean) cancels the common monomials before comparisons, so a zero endpoint never requires division by zero. [EdgeCheck](EdgeCheck.lean), [KCheck](KCheck.lean) and [LeafCheck](LeafCheck.lean) prove that the local integer inequalities imply contradictions. [BoxTree](BoxTree.lean) checks coverage by structural induction. The six booleans are proved true by kernel reduction. Two negative examples reject an insufficient estimate and an invalid leaf. The optional [C++ hint finder](EqualHints.cpp) uses floating-point estimates to propose proof terms only. Replay uses the Lean files and requires no C++ compilation.

`Six.after_equal_core` connects the exclusion to the original problem. The remaining complex core has masses (μ,1,1,1) with μ > 0 and μ ≠ 1. All non-88 patterns still need the exclusions in the combined reduction.

## A separate reduction by squared radii

[Vamshi Jandhyala, *Finiteness of planar central configurations of six bodies with comparable masses*, Theorem B, 27 December 2026](https://zenodo.org/records/25688389) states the full five-equal-mass result. [The author's source](https://github.com/jvvk/mathematics/tree/six-body-finiteness-v1/six-body-finiteness) describes a preprint without a proof-assistant verification. The strategy of selecting poles of squared radii in §§1 and 3 motivates this development. The full preprint has not been independently verified here.

[RadiusPole](RadiusPole.lean), [RadiusTrace](RadiusTrace.lean) and [RadiusSplit](RadiusSplit.lean) give a Lean alternative to selecting a pole of Δ. The same point over the complex ultrapower retains the force equations and the physical energy. A single original physical configuration realizes the constants among all six squared radii, the signed inverse distances and both columns of angular ratios. The zero coordinates in the two columns coincide.

* If a squared radius varies, choose a valuation at which it has a pole. Give priority to the sixth radius whenever it varies. In this case `Six.radius_no_cover` excludes any two-clique cover in either colour, even with shared vertices. This covers the structures of 88 and 94. The valuation chosen for the radius can differ from the one selected by the seven-product argument.
* If all squared radii are fixed, some ratio of noncentral coordinates has a pole. The squared radii are exactly those at the selected physical point. In this case no exclusion of 88 or 94 follows just from the preceding lemma.

`Six.sufficient_radii` retains both exclusions as open obligations. It uses no divisor formula for curves. The earlier reductions, including the equal-core certificate, remain available independently.

## Fixed radii without a central label

The following formalizes the 2+4 reduction in [Jandhyala, §§3, 15–16](https://zenodo.org/records/25688389) by a uniform energy comparison for all μ > 0.

[Levels](Levels.lean) and [LevelCenter](LevelCenter.lean) group labels by the valuation of z. At a noncentral physical point with constant squared radii, the two coordinate valuations on a label are reciprocal. Cross forces are strictly smaller than the corresponding coordinate scale. Summing rows gives centering at leading order on each level, so a singleton is impossible. [NoInternalPole](NoInternalPole.lean) shows that a level with at most three labels has no pole of an internal inverse distance.

[LocalBlock](LocalBlock.lean) and [BlockPoint](BlockPoint.lean) specialize every such small level to complex solutions with the individual squared radii from the same physical point. [SmallEnergy](SmallEnergy.lean) applies the earlier projected-gap estimate to this signed system. With at most three vertices any active stress edge forces a common slope. Its inertia is bounded by 4/3 times the sum of unordered pair weights divided by the cube root of the group mass. [LevelBudget](LevelBudget.lean) shows that these bounds are incompatible with the full six-body lower bound if every level has at most three members.

[BinaryPlaces](BinaryPlaces.lean) proves `Six.Angle.two_four` at **every** valuation of the same complex point, trivial on the complex constants, where two z values have different moduli. There must be one binary and one quadruple. `Six.Angle.Binary.radius` forces (mᵢ+mⱼ)⁴ ‖qᵢ‖⁶ = mⱼ⁶ for the binary. A central body, changing radii and the global exclusions of the possible binaries require further arguments.

## A disk exclusion at the physical point

[Disk](Disk.lean), [DiskCore](DiskCore.lean), [DiskBound](DiskBound.lean) and [NoCrowding](NoCrowding.lean) adapt the projection onto a disk used in [Jandhyala, §§3,15](https://zenodo.org/records/25688389). Here four ordinary labels may have *different* radii. At unit force coefficient at most three of the five unit labels can lie in the closed disk of radius 63/100 about the mass centre. At μ = 1 the same holds for any choice of four labels.

The pointwise tangent 1/r ≥ 3/2 − r²/2 and the variance identity bound the work on four inner labels from below. If the sixth label is inside as well, retain its eight ordered interactions with the four. In either case the last ordinary radius R would exceed 3 and satisfy 5R > 4+μ. Centering gives a distance of at least R to the sixth body. Every other squared distance from this last ordinary label is at least 5. The force equation therefore gives 5R ≤ 4+μ.

[Partners](Partners.lean) uses the binary radius law to show that every possible partner of a given label has the same mass. [EqualDisk](EqualDisk.lean) handles the relabelling at μ = 1. These estimates constrain the graph across valuations. They do not by themselves exclude a moving angular configuration.

## The binary graph without divisor sums

[AngleWeight](AngleWeight.lean), [PeakBinary](PeakBinary.lean) and [WeightRules](WeightRules.lean) prove local estimates related to equation (24) of [Jandhyala §15](https://zenodo.org/records/25688389). For each possible binary ij use

$$
 F_{ij} = (m_i z_i + m_j z_j)(m_i w_i + m_j w_j).
$$

At a place forming ij with two levels separated by a factor D > 1, the valuation of its F is at most D⁻³. Every pair function there has valuation at most D, and any pair on a single level has valuation at most one.

[ThreeFactors](ThreeFactors.lean) multiplies just three such functions. If all three are nonzero and one pair occurs, the product is strictly small at that place. It cannot be bounded at every valuation containing ℂ, since then it would be a nonzero complex constant. A place where it is unbounded must split one of the three pairs without forming any of them. This substitutes a product and the valuative criterion for the part of the global order count needed here.

[BinaryGraph](BinaryGraph.lean) and [Matching](Matching.lean) give `Six.Angle.angular_graph`. With fixed squared radii and no central label, the graph is nonempty. Either it is a matching whose participating pairs are exactly centred in both columns, or μ > 1 and the distinguished label has at least four partners. The proof works with ordinary valuation rings of arbitrary rank. The next two sections exclude these alternatives.

## Exclusion of a matching

[PhysicalSigns](PhysicalSigns.lean) records that equal squared inverse distances at the original ultrapower point imply equal inverse distances. This follows from positivity in the physical sequence. It is not imposed on unrelated complex solutions.

[PairMotion](PairMotion.lean) and [OneEdge](OneEdge.lean) rule out a lone edge. Outside a lone binary the four angular ratios and all internal inverse distances are constant. At the binary place both normalized external force components are strictly small, hence zero since they are also constant. The binary directions and an exterior direction are independent over the field, which makes this cancellation impossible.

[MatchShape](MatchShape.lean) forces one ordinary pair and one pair involving the special mass in a matching with at least two edges. The remaining two ordinary labels are then antipodal. [RatioResidue](RatioResidue.lean) and [MatchElimination](MatchElimination.lean) implement the phase obstruction in [Jandhyala §15](https://zenodo.org/records/25688389). Summing the two force rows of the ordinary pair and comparing the fourth powers of the normalized sums of inverse cubes in the residue field forces μ = 1. The disk exclusion already rules out that value for such a matching.

`Six.Angle.only_star` therefore leaves only μ > 1 with a star in the fixed-radius case without a central label, assuming the physical sign property proved in `Six.signed_radius_split`. The cases with a central label or a pole of a squared radius are separate.

## No angular pole away from the centre

[StarClosed](StarClosed.lean) proves `Six.Angle.angular_central` and `Six.radial_or_center`. For every fixed μ > 0 an infinite physical family would give either a squared-radius pole or a fixed-radius angular pole with a central label. This closes the star alternative in [Jandhyala §15](https://zenodo.org/records/25688389) by another route, using the equal-core proof above. It does not settle the two remaining cases.

* [Contact](Contact.lean), [ContactLimit](ContactLimit.lean), [FourRegular](FourRegular.lean) and [CircleScale](CircleScale.lean) give a local test for four unit masses on one valuation level with three equal squared radii. An internal pole would force an equal-radius edge with both force components large. Each of the two columns has a distant vertex, and the equal radii guarantee a common distant vertex. Among the four labels only one further vertex can now balance the large forces at both ends. The triangle mass test would make that vertex have mass 1/4. This contradicts its unit mass.
* For one occurring heavy binary, three other leaves of the star supply the required three equal radii. [FullCover](FullCover.lean) uses bounded internal inverse distances in both levels and a reciprocal rotation to place the pair and the quadruple at equal opposite scales. The complementary force cliques then yield the complex chart directly, with no need to keep the original seven-product pole at this place. The equal-core exclusion requires the special label in the quadruple, which contradicts its location in the binary.

## A central label and the outermost radius

For force coefficient one let the mass at the origin be e, and let R be the largest radius. [OuterRadius](OuterRadius.lean) proves

$$
 8R^3 \ge 5+\mu+7e,\qquad R^3>e+1/4.
$$

The proof projects the equation of an outermost body along its radius. Each inward component is nonnegative. Keep the central denominator exactly, bound every other distance by 2R, and use the centre of mass.

[CenterData](CenterData.lean) and [CenterCross](CenterCross.lean) remove the central label from the two complex force equations. They use the original real point to fix the signs of all central inverse distances. A singleton level among the other labels must have radius cubed e.

[Extreme](Extreme.lean), [CenterPair](CenterPair.lean), [CenterMass](CenterMass.lean) and [CenterRadius](CenterRadius.lean) implement the extreme binary test of [Jandhyala §§3, 15](https://zenodo.org/records/25688389). If precisely two labels maximize a column in a valuation, the two constant-weight sums make their radii equal. Summing the force equations also centres the opposite column to leading order, which forces both masses to be one. For their common physical radius r, the work identity with signed inverse distances gives

$$
 (r^3-e)^2=1/16.
$$

These tests constrain the levels that could contain an outermost body. The next section treats the remaining triple.

## Excluding every fixed-radius angular pole

[CenterClosed](CenterClosed.lean) proves `Six.no_fixed_angle`, `Six.radial_only` and `Six.sufficient_radial`. For each μ > 0 an infinite set of labelled distance vectors forces a pole of a squared radius. All fixed-radius cases have now been excluded. This is the fixed-radius part of [Jandhyala §§3, 15–16](https://zenodo.org/records/25688389), with a different treatment of the remaining triple.

1. [CenterEnds](CenterEnds.lean) chooses a binary at one of the two extremes. The maximum levels in the two columns are disjoint, each has at least two members, and the centre belongs to neither.
2. [CenterRest](CenterRest.lean) subtracts a constant multiple of the centre-of-mass equation from the force equation of the central body. This eliminates the binary. At least one of the remaining three coefficients is nonzero by the outermost-radius estimate. [CenterTriangle](CenterTriangle.lean) proves that a pair in this triple has fixed ratios in both columns. At each valuation, two unequal magnitudes at nonzero coefficients would force the third label's squared radius to have magnitude greater than one.
3. [CenterTail](CenterTail.lean), [CenterOrder](CenterOrder.lean) and [CenterAlignment](CenterAlignment.lean) compare the two weighted sums on this rigid pair with the remaining single label. The product of the two sums is constant. The external force estimate makes it equal to the squared mass times the squared radius of that label. Comparing the resulting exact identities with the extreme binary forces the binary to be exactly centred.
4. [CenterRigid](CenterRigid.lean) now gives fixed ratios throughout the triple. At its members the force from the exterior binary must vanish in both columns. The separated scales contradict that cancellation.

The remaining radial problem is a genuine obstruction. The arbitrary complex witness in `Six.radial_only` is a necessary condition. No converse to physical realizability is assumed.

## A finite set of distances from any one body suffices

[FiniteTrace](FiniteTrace.lean) proves `Six.fixed_spokes_finite` for every μ > 0, every marked label o and any subfamily of the original unit-inertia configurations. If each squared distance to o ranges over a finite set, all fifteen labelled squared distances together range over a finite set. In particular, prescribing the five distances to one body gives a finite fibre, even when collinear configurations are retained.

This concerns distances to an actual body, which may be away from the mass centre. [Moments](Moments.lean) gives the exact parallel-axis identity. [HubLayers](HubLayers.lean) translates the columns to the marked body. For every nonzero spoke level the sum of internal forces cancels. Each outside term is bounded by the scale of the level. It follows that the valuation of the marked body's coordinate is bounded above by every nonzero spoke in that column. The same holds in the opposite column. When the marked radius is a nonzero constant, the product identity forces equality of the scales. When the marked body is at the centre, the earlier three-label proof applies. See [HubFixed](HubFixed.lean).

[NormalizedTrace](NormalizedTrace.lean) transports the original unit-inertia family to unit force coefficient using the finite-speed theorem. [HubSteps](HubSteps.lean) gives the two exact step conclusions for the lighter sixth body. [R1.H2.R1.H2 by @minimumnz](https://github.com/lefttosolve2/open-math-agents/blob/ff3aadf27184f92116b25f45feadc11a2f327418/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R1.lean) asks for finitely many values of one chord. [R1.H2.R2.H2 by @jobiweiss](https://github.com/lefttosolve2/open-math-agents/pull/395691) asks for its local constancy on that fibre. The second conclusion follows by continuity. No converse from local constancy on an arbitrary noncompact set is used. These steps leave the finiteness of the spoke lengths themselves open.

## Two exact single-coordinate criteria

For each fixed μ > 0, in the **original unit-inertia normalization**, the following three statements are equivalent.

1. The fifteen labelled squared distances have finite joint range.
2. The squared radius of label 0 about the centre of mass has finite range.
3. The squared distance between labels 0 and 5 has finite range.

[RadiusFiber](RadiusFiber.lean) proves a more general fixed-radius statement for any subfamily. The first five squared radii suffice because the last follows by eliminating it from the virial identity. [OrdinaryLabel](OrdinaryLabel.lean) uses the permutations preserving label 5, as in @jobiweiss's #395691. [RadiusOne](RadiusOne.lean) recovers the radial coordinate from the given labelled distances by the parallel-axis identity. Lean statements include `Six.target_iff_radius`, `Six.target_iff_spoke`, and the reverse transfer of an infinite radius range in `Six.radius_infinite_iff`.

The alternatives reduce to a single scalar while retaining every physical constraint, including the quantifier over angular speed. The proof does not assert finiteness of either scalar as it varies. The two chord statements of the previous section are different from these criteria.

## Unique extension at fixed force coefficient

[NewtonExtension](NewtonExtension.lean) proves a statement for any finite number of labels at least four in any real inner-product space. Fix the masses and a nonnegative t, using multiplier t times the total mass in the centred Newton equations. Delete one label with **nonzero** mass. If two collision-free solutions have identical pair distances on the retained labels, all labelled distances agree. This is uniqueness of the distances, allowing spatial rotations and reflections. No affine independence is assumed.

[Hampton–Jensen (2015), Theorem 3.1](https://www.d.umn.edu/~mhampton/JGM_final_online.pdf#page=3) treats finite extensions of fixed planar subconfigurations for a range of potentials and allows zero added mass. [Deng–Hampton (2023)](https://doi.org/10.1137/22M1490788) treats finite extensions in space under general-position assumptions. Our statement specifies the force coefficient and the Newtonian law. It is an independent Lean proof. We make no priority claim.

* [ExtensionGram](ExtensionGram.lean) compares both the norm and the projections of the missing force by the Gram identity, building on the residual in [@jobiweiss's R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/ff3aadf27184f92116b25f45feadc11a2f327418/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H2.R1.lean). At positive distance x the signed scalar is t x − x⁻².
* [SignedPull](SignedPull.lean) and [PullSwitch](PullSwitch.lean) show that if one spoke changes from x to y, every other spoke must change from y to x. The strictly increasing signed scalar must reverse sign. The projected equations and the triangle inequalities bound the sum of each pair of radii below by x+y. A zero residual at an unchanged spoke is impossible since t(x+y)³ > 8. By symmetry the sums agree, and the two products then agree as well. Coincidence of the ordered pairs would force the intervening distance to vanish.
* [UniqueExtension](UniqueExtension.lean) uses three distinct retained labels to contradict the interchange rule. The argument works with only the retained rows in translated form. [ExtensionTests](ExtensionTests.lean) verifies sharpness with two collinear equal-mass three-body configurations at t = 5/12. It also verifies an exact sign condition for the squared eliminant, an extraneous positive root without that condition, the zero-mass degeneracy and exclusion of a collision root for nonzero deleted mass. The upstream reduction only needs the forward implication of the eliminant.

For a finite set of rates `Six.Extension.finite_iff_deleted` gives equivalence of full and retained distance finiteness. In the six-body problem [OneChord](OneChord.lean) supplies the finite set using the finite-speed lemma. [EveryEdge](EveryEdge.lean) proves `Six.single_edge_iff` and `Six.polynomial_edge_iff`. **Any one of the fifteen labelled squared distances suffices** for every fixed μ > 0. Each polynomial hypothesis of [@TheBeems's R2](https://github.com/lefttosolve2/open-math-agents/pull/387806) separately implies the entire target. Existence of such a nonzero annihilator still needs proof.

The exceptional-case tests were motivated in part by checking the scope of [OpenAI's group 387 formalizations](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md). This real Newtonian problem does not supply the number field and abelian variety in those statements. The proofs here use the real signed elimination identities above and have no dependency on that library.

## Local constancy, exceptional values and compactness

[RateCompact](RateCompact.lean) gives a compactness proof for the original normalized configuration set. On each of the finitely many squared-speed levels a, the virial identity bounds the mass product on a pair by 2a times its distance. This excludes a collision at a finite limit. Compare [@jobiweiss's compactness argument in #395691](https://github.com/lefttosolve2/open-math-agents/pull/395691).

[LocalCriteria](LocalCriteria.lean) makes the local criterion exact. For fixed μ > 0 the original problem is equivalent to local constancy of any chosen edge on the **whole** original configuration set. The same is true for one ordinary squared radius. On a fibre of distances to a marked label, every edge is locally constant. If finitely many exceptional values are removed, a finite cover of the remainder by preconnected sets on each of which the function is locally constant is sufficient. [LimitTest](LimitTest.lean) checks why some additional control is needed. The identity on 0 together with the sequence 1/(n+1) is locally constant off 0 but has infinite range on this compact set.

[EdgeSequence](EdgeSequence.lean) proves the exact converse description of failure, `Six.edge_sequence_iff` and `Six.radius_sequence_iff`. For any prescribed edge the data include actual physical configurations converging to a collision-free physical limit at one fixed squared angular speed, with the chosen edge's squared distances pairwise distinct. The sequence can depend on the edge. No single common limit for different edges is asserted.

## A scale chosen at a maximum squared radius

[WindowSplit](WindowSplit.lean) proves `Six.Radial.pole_window`. At a squared-radius pole, choose a label i maximizing the multiplicative valuation of zᵢwᵢ, and take a and b to be the valuations of its own two coordinates. Only ab > 1 and the six individual product bounds are required. The separate column maxima may occur elsewhere. This adapts [Jandhyala §§4, 6, 8](https://zenodo.org/records/25688389) without assuming a point attaining both global maxima.

[RadialWindow](RadialWindow.lean), [WindowBalance](WindowBalance.lean), [FourCorners](FourCorners.lean) and [ActiveEdge](ActiveEdge.lean) give two alternatives.

* A crossing force interrupts one of the leading row sums. Its inverse distance has valuation at least ab. The opposite force exceeds both endpoint coordinates in that column, so both endpoints need additional forces of at least that magnitude.
* Otherwise, at least four labels attain a and b simultaneously. At that scale, every nonzero row and column has vanishing mass-weighted leading sum.

[Blocks](Blocks.lean), [Alternating](Alternating.lean), [NoHexagon](NoHexagon.lean) and [TwoLines](TwoLines.lean) exclude an alternating six-cycle by a positive determinant and force μ = 1 for a two-by-three grid. For μ ≠ 1 there are two nonzero classes on each side. [CellMass](CellMass.lean) and [CellProfile](CellProfile.lean) show that the four cells are nonempty and the matrix of their total masses has rank one. [MassExceptions](MassExceptions.lean) shows that a quiet maximum involving label 5 requires μ in {1/3, 1/2, 1, 2, 3, 4}. At all other masses the quiet case has exactly four ordinary labels at the selected pair of scales.

These are necessary conditions only. Neither all crossing forces nor all quiet rectangles have been excluded.

## Four ordinary corners and a separated exterior pair

[DetachedEnergy](DetachedEnergy.lean) proves `Six.Radial.no_detached`. In the second alternative above, suppose exactly four labels reach both scales, and the sixth label is outside them. If neither of the two exterior labels shares a leading row or column with a corner, all six force rows give a contradiction. This covers the separated ordinary rectangle in [Jandhyala §§8, 14, 16](https://zenodo.org/records/25688389) in the single-label normalization.

[LimitEnergy](LimitEnergy.lean) retains all complex cube-root choices. [LinkTest](LinkTest.lean) and [SimpleRow](SimpleRow.lean) control the four side links. [DetachedPair](DetachedPair.lean) multiplies the errors of the two exterior difference equations to obtain a signed binary test without assuming a bound on the exterior coordinates. [ExteriorCost](ExteriorCost.lean) then gives the unordered energy upper bound

$$
  c \le 4+\mu/(1+\mu)^{1/3}.
$$

This contradicts the strict physical lower bound for every μ > 0. For the ordinary four-corner case this leaves configurations where an exterior label shares a row or column. Repeated cells, the equal-mass grid and the large crossing forces remain separate issues.

## Four ordinary corners with one or two attached labels

[RadialDominance](RadialDominance.lean) proves `Six.Radial.dominance` and `Six.Radial.forced_crossing`. For the complex force equations with the strict physical lower energy bound, at any valuation containing the constants with a squared-radius pole, one of two conditions holds.

* An inverse distance has valuation at least that of **every** squared radius.
* μ belongs to {1/3, 1/2, 1, 2, 3, 4}, and the squared radius of label 5 has maximal valuation.

The stronger local version specifies a crossing edge in the first alternative, or simultaneous leading sums and a maximum at label 5 in the second. In particular the quiet case cannot occur at a pole when the sixth squared radius is constant. The two displayed conditions may overlap. Neither suffices for a physical counterexample.

[LeadingValues](LeadingValues.lean), [TripleWork](TripleWork.lean), [TriplePhases](TriplePhases.lean), [TripleCube](TripleCube.lean) and [TriplePrice](TriplePrice.lean) implement the energy calculation for two opposite ordinary endpoints with an additional label of mass m. The sum of signed internal potentials is small if the endpoint inverse diverges. In the bounded case the attachment ratio has a cube-root phase when both attachments have valuation one. The work identity then bounds the complex sum by 2s² for s³ = m + 3/8. The arguments allow cancellation at the midpoint mass 1/4.

[AxisPair](AxisPair.lean), [PhysicalTriple](PhysicalTriple.lean), [Strips](Strips.lean), [Attach](Attach.lean), [CrossCharge](CrossCharge.lean) and [StripEnergy](StripEnergy.lean) derive this situation from the original rows. The energy counts two triples and nine crossing interactions. At most three crossings contribute. Only one attachment needs to be present to use this decomposition. [RowBudget](RowBudget.lean) and [OrdinaryRectangle](OrdinaryRectangle.lean) exclude this case for every μ > 0. Together with the detached proof this removes the quiet four-label rectangle omitting the special label.

This follows the geometry in [Jandhyala §§8, 14, 16, 20](https://zenodo.org/records/25688389) using one mass-uniform budget. The comparison still leaves the exceptional grids and the disruptive case.

## Five labels cannot occupy the maximum

[LargeOrSix](LargeOrSix.lean) sharpens the criterion. If neither orientation has a disruptive crossing, **all six labels must attain both scales**, and μ must be one of **1/3, 1, 3, 4**. For μ different from 1 the remaining cell patterns have one triple of ordinary labels, or two opposite doubled ordinary cells. This removes the five-label patterns at μ = 1/2 and μ = 2 without a derivative argument.

[UnequalGaps](UnequalGaps.lean) and [RepeatedRow](RepeatedRow.lean) show that a repeated cell in a three-label row forces an internal inverse-distance pole and bounds the other two inverses. [FifthCorner](FifthCorner.lean) and [Duplicate](Duplicate.lean) locate such a pair. [FifthPole](FifthPole.lean) places every pole inside a repeated cell, and [NoFive](NoFive.lean) proves there can be only one such unordered pair. This contradicts the energy identity in [AnotherPole](AnotherPole.lean). [QuietPermutation](QuietPermutation.lean) treats the equal-mass symmetry. [SixCorners](SixCorners.lean) gives the remaining cell sizes using a small finite table checked by kernel reduction. The geometric comparison is with [Jandhyala §§8,14](https://zenodo.org/records/25688389).

This sharpens a necessary condition for an infinite physical family. In particular, at a pole where even one squared radius is bounded, a disruptive crossing is necessary. The four remaining mass values have not been excluded, and the crossing alternative still applies at every positive mass.

## A signed three-edge obstruction

[TriangleUniversal](TriangleUniversal.lean) proves `Six.Cancellation.triangle_obstruction`. On any triangle use the three unweighted internal forces in each coordinate, with cyclic orientations. If the sum of the three signed inverse distances is strictly smaller in valuation than their maximum, then in at least one coordinate **all three internal vertex net forces have distinct leading values** at that coordinate's peak force scale. For three unit masses these are the physical internal net forces. There is no assumption of comparable inverse distances.

[TriangleScales](TriangleScales.lean) and [NetFacts](NetFacts.lean) handle unequal sizes. In the remaining case [ResidueLeading](ResidueLeading.lean) and [CyclicReduction](CyclicReduction.lean) pass the ratios and signed work identities to the residue field itself. [CyclicObstruction](CyclicObstruction.lean) and [CyclicTest](CyclicTest.lean) rule out two equal leading net forces in both coordinates. One elimination yields p³+3p−1 = 0 and 2p²−4p−1 = 0. These imply 15p = 0, impossible in characteristic zero. The other case uses a signed discriminant with possible midpoint relations in the two columns.

This is a local tool for testing the repeated-corner argument of [Jandhyala §§6,14](https://zenodo.org/records/25688389). Its hypotheses still have to be obtained from the exterior forces in each application.

## No triple of ordinary labels in a quiet leading cell

[NoTriple](NoTriple.lean) proves `Six.Radial.crossing_or_two`. For every fixed μ > 0 an infinite physical family would give a disruptive crossing in one of the two columns, or a quiet six-label maximum at **μ = 1 or μ = 4**. At μ = 4 the four cells must have sizes 1, 2, 2, 1 with the pairs in opposite cells. This is a partial reduction. The crossing case applies at all positive masses.

[TripleSide](TripleSide.lean) shows that of two links to one exterior neighbour at least one is weaker than the corresponding internal edge. [SideNets](SideNets.lean) then gives equal leading net forces at two vertices in each coordinate. [TripleMaximum](TripleMaximum.lean) and [TripleOutside](TripleOutside.lean) show that the largest internal inverse distance dominates every other term of the potential outside the triple. [TripleCell](TripleCell.lean) uses the total energy and the preceding signed three-edge obstruction to obtain a contradiction. This excludes the two triple-corner patterns (μ = 1/3 and 3) of [Jandhyala §14](https://zenodo.org/records/25688389) without a Laurent-series derivative. [CellProfile](CellProfile.lean) now retains the actual row and column intersections in the mass calculation.

## All unequal masses require a disruptive crossing

[UnequalCrossing](UnequalCrossing.lean) proves two statements for every μ > 0 with μ ≠ 1. At every pole of a squared radius, some inverse distance has valuation at least as large as all six squared radii. An infinite set of physical configurations would supply a disruptive crossing in one of the two columns. The crossing alternative remains unresolved.

The last quiet unequal case was μ = 4. [OppositeLayout](OppositeLayout.lean) identifies its two doubled corners. [DoubleScale](DoubleScale.lean), [DoubleLink](DoubleLink.lean), [Fine](Fine.lean) and [DoubleFine](DoubleFine.lean) work one inverse-distance factor beyond the leading scale. Let d be the valuation of an internal inverse distance. Then d⁴ = ab and both internal inverse distances have this same valuation. The eighth power of each is close to the corresponding squared moment, with error strictly smaller than d⁷ in multiplicative notation.

[OppositeMoments](OppositeMoments.lean) uses centering to compare the two moments to that precision. [EighthCancel](EighthCancel.lean) factors three successive differences of squares. The two internal inverse distances have a bounded sum, and their eighth powers differ by less than d⁷, so the sum has valuation strictly below one. [SingleCharge](SingleCharge.lean), [Opposite](Opposite.lean) and [OppositeEnergy](OppositeEnergy.lean) then bound the remaining unordered energy by 10, contradicting the physical lower bound. This is a valuation treatment of the opposite doubles in [Jandhyala §14](https://zenodo.org/records/25688389) without a derivative argument.

At equal masses, a quiet six-label maximum can still be a proportional grid or a repeated row. These cases are separate from the disruptive crossings.

## When the two global maxima occur at different scales

At a label maximizing the valuation of zᵢwᵢ, take a and b to be the valuations of its own z and w coordinates. Put in a box every label with both coordinates bounded by these respective scales. [BoundingBox](BoundingBox.lean) proves there are at least three such labels. In a box of size two, both force rows first force the two points to agree to leading order and then contradict mass centering.

[ExtremeBox](ExtremeBox.lean) proves that at least one of a and b is a global column maximum. If the other is smaller, the box has size three or four. [BoxCenter](BoxCenter.lean) and [BoxThree](BoxThree.lean) treat a box of size three, orienting z to be globally maximal. Precisely two labels then reach the z scale, and the third is strictly below it. All three internal inverse distances have the same valuation, at least ab, by [AxisThree](AxisThree.lean).

This gives a direct way to study the separate-scale case in [Jandhyala §§10,19,21](https://zenodo.org/records/25688389). The three-label test is a necessary condition. It does not yet exclude the box.

## Three labels at the selected scales are impossible

[NoThreeBox](NoThreeBox.lean) proves `Six.Midpoint.scale_alternatives`. A label maximizing the squared radius at a pole either reaches both global coordinate scales, or exactly four labels are in the box and the other two exceed one scale in the same coordinate. The three-label case has been excluded at **every positive mass**, including 1/4.

[AxisRows](AxisRows.lean) and [AxisErrors](AxisErrors.lean) retain errors of order at most d⁻³ for the two large-coordinate force equations and their work identity, where d > 1 is the common inverse-distance valuation. [AxisAlgebra](AxisAlgebra.lean) and [AxisRoots](AxisRoots.lean) force the two normalized inverse ratios to have the same complex leading constant. For endpoint masses M,N and third mass L the relation is (MN)³ = L²(M+N)⁴. With five equal masses the only option is M = N = 1 and L = 1/4.

[MidpointOrder](MidpointOrder.lean) is an algebraic implementation of the extra order estimate related to [Jandhyala §§19–21](https://zenodo.org/records/25688389). For signed ratios x,y with common leading value −2, the work identity makes x+y+4 small to order d⁻³. The force equations imply the same estimate for xy−4, using the factor (xy)²+4xy+64 with leading constant 96. Consequently (x+2)² is small to that order. The opposite row cannot have the required magnitude. No choice of a positive sign in a complex residue field is made.

The four-label and simultaneous-global-maximum alternatives still require analysis.

## Isolated four-label boxes are impossible for all positive masses

[Zone](Zone.lean), [ZonePeak](ZonePeak.lean), [ThreeAgainstOne](ThreeAgainstOne.lean), [FanPotential](FanPotential.lean) and [FanCoefficient](FanCoefficient.lean) analyze a closed four-label region whose external forces are strictly weak. If a crossing edge achieves valuation at least ab, selecting a maximal such crossing yields a three-label cluster with distinct leading w-values inside one z-class and a fourth label r in another z-class with a single nonvanishing inverse-distance link (r, x). Testing the internal potential of the three-label cluster against the short z-gaps shows its potential energy is strictly smaller than one in valuation, while the weighted z-moment fixes the leading cube of u r x.

[SeparatedFour](SeparatedFour.lean) handles any two exterior labels separated from the four-label region in both coordinates, bounding the exterior pair energy by μp⁻¹ (with p³ = 1+μ) if it contains the sixth body and by 1 otherwise. [FanEnergy](FanEnergy.lean) combines the surviving fourth-body edge with the exterior pair and all eight vanishing cross edges via `energy_partition`, proving `Six.Radial.Fan.upper`:

$$c \le m_r m_x n^{-1} + \operatorname{charge}(\mu, p, e_1, e_2)$$

where n³ = (loadMass μ S / loadMass μ {i, j, k}) · mₓ. A uniform algebraic bound with q³ = μ and d³ = 5+μ yields c ≤ 2 + (5/2)q² and 6dc ≤ 53 + 19μ < 60 + 30μ = 6·5(2+μ) < 6dc, ruling out every maximal crossing inside an isolated four-label region for all μ > 0 (`Six.Radial.Fan.impossible` and `Six.Radial.Isolated.no_major`).

[IsolatedFour](IsolatedFour.lean) closes the complementary smaller cross-layer force branch inside an isolated four-label box. Absence of a maximal crossing implies both `Quiet V z w u a b` and `Quiet V w z u b a`, hence `Cells μ V u z w a b`. By `Cells.equal_only`, this forces μ = 1, where all six masses are 1 and the resulting four-corner rectangle plus exterior pair yields c ≤ 5, contradicting 3375 < 6c³. Thus `Six.Radial.no_isolated_four` eliminates isolated four-label boxes for every μ > 0, including μ = 1. Together with `full_isolated` and `Midpoint.scale_alternatives`, `Six.Radial.scale_alternatives_refined` shows that at a pole either both selected scales are global maxima, or the box has size four with two labels exceeding one scale and at least one box label strictly below the global scale.

[OuterPair](OuterPair.lean) initiates the remaining non-global four-label box branch (`Global V z a`, `(box).card = 4`, `(Above V w b).card = 2`). Both exterior labels share a strictly larger w-scale B > b with separation B and small z-coordinates; every edge between an exterior label e and a top-z box label s satisfies V(u s e) < 1, V(force u w e s) < b, and V(force u z e s) < B⁻¹. When only a single box label l has V(z l) < a (`Six.Radial.singleton_low_triple_vanishes`), either all three edges of the outer triple {e₁, e₂, l} satisfy V(u) ≤ 1, or all three share a common inverse-distance valuation d > 1 and the entire internal potential of {e₁, e₂, l} has valuation strictly less than one.

The remaining alternatives are the non-global four-label box (with either 1 or 2 low-z box labels) and simultaneous global maxima (`Global V z a ∧ Global V w b`).

## Full closure of ALL unequal masses μ > 0, μ ≠ 1 (author-verified)

[TripleMass](TripleMass.lean), [OuterTriple](OuterTriple.lean), [TwoLowBox](TwoLowBox.lean), [BoxEnergy](BoxEnergy.lean), [NonGlobalFourClosed](NonGlobalFourClosed.lean) and [GlobalBoth](GlobalBoth.lean) close the entire non-global four-label box branch for **all μ > 0**, reducing every squared-radius pole to simultaneous global maxima (`Six.Radial.window_global_both`).

For **μ > 1** (upstream subproblem `R1.H3`):
* [HeavyTriangle](HeavyTriangle.lean) and [ActiveGroups](ActiveGroups.lean) classify cancelling active triples and active groups (3 ≤ |U| ≤ 5, no repeated cells, at most one active group per z-fibre, internal force balance).
* [HeavyProjection](HeavyProjection.lean), [ZeroLargeActive](ZeroLargeActive.lean), [ActiveTriples](ActiveTriples.lean) and [LargeActiveGroup](LargeActiveGroup.lean) eliminate all active-triple configurations (two parallel triples, transverse triples, single triple) and all large active groups (|U| ∈ {4, 5}, at zero or nonzero leading coordinate).
* [HeavyClosed](HeavyClosed.lean) proves `Six.Radial.heavy_finite : ∀ {μ : ℝ}, 1 < μ → (distanceSet μ).Finite` with standard axioms `[propext, Classical.choice, Quot.sound]` under `-DautoImplicit=false -DwarningAsError=true`.

For **0 < μ < 1, μ ≠ 1/4** (all of upstream subproblem `R1.H2` except the single exceptional mass `μ = 1/4`):
* [LightProjection](LightProjection.lean) establishes the light-mass single- and triple-link real energy inequalities for all 0 < μ < 1.
* [LightTriangle](LightTriangle.lean) proves universal non-cancellation for all μ > 0, μ ≠ 1/4 (`CancellingTriple.triple_z_noncancel_ne_quarter`), noncollinearity and proportionality for all μ > 1/4, and the uniform distance bound `1/20 ≤ ‖v - 2‖` for all nonreal roots of `cyclicPoly μ μ 1 v = 0`.
* [LightActiveGroups](LightActiveGroups.lean) and [LightLargeActive](LightLargeActive.lean) eliminate all large active groups (|U| ∈ {4, 5}) for all 0 < μ < 1 (with `LightLargeActive` valid even at μ = 1/4).
* [LightGtQuarterTriples](LightGtQuarterTriples.lean) and [LightGtQuarterClosed](LightGtQuarterClosed.lean) prove `Six.Radial.light_gt_quarter_finite : ∀ {μ : ℝ}, 1 / 4 < μ → μ < 1 → (distanceSet μ).Finite`.
* [LightLtQuarterTriangle](LightLtQuarterTriangle.lean) extends the real-root characterization, uniqueness up to inversion, universal transverse intersection bound (`1/20 ≤ ‖vx - 2‖ ∧ 1/20 ≤ ‖vy - 2‖`), and proportionality with pairwise-distinct mass-normalized cyclic ratios to all 0 < μ, μ ≠ 1/4.
* [SingleCollinearTriple](SingleCollinearTriple.lean) eliminates a single collinear active triple for `0 < μ < 1/4` (`Six.Radial.single_collinear_z_triple_impossible`, covering main-class sizes `k ∈ {3, 4, 5}` without Laurent derivatives, using `Six.Cancellation.triangle_obstruction` in the collapsed `k = 5` subcase).
* [LightNeQuarterTriples](LightNeQuarterTriples.lean) and [LightNeQuarterClosed](LightNeQuarterClosed.lean) combine the collinear and noncollinear active-triple exclusions with `LightLargeActive` and `ZeroLargeActive` to prove `Six.Radial.light_ne_quarter_finite : ∀ {μ : ℝ}, 0 < μ → μ < 1 → μ ≠ 1 / 4 → (distanceSet μ).Finite` with standard axioms `[propext, Classical.choice, Quot.sound]`.
* [MidpointEstimate](MidpointEstimate.lean) establishes the purely algebraic quantitative midpoint cancellation bound (`Six.Midpoint.midpoint_algebra_estimate` and `Six.Midpoint.midpoint_zNet_bound`, corresponding to Jandhyala §20 Eq. (27)) over arbitrary-rank valuation rings.

For the exceptional midpoint mass **μ = 1/4** (Jandhyala Part IV §§20–26) and **complete 0 < μ < 1 (`R1.H2`) + all unequal masses `μ > 0, μ ≠ 1`**:
* [MidpointTriples](MidpointTriples.lean) establishes the `μ = 1/4` cancelling-triple dichotomy (`quarter_noncancel_or_midpoint`, either non-cancelling noncollinear or midpoint triple) and the §26 real-point obstruction (`midpoint_k5_real_impossible`).
* [MidpointSection23A](MidpointSection23A.lean) and [MidpointSection23B](MidpointSection23B.lean) close the `k = 5` midpoint cell and vertical triple cases (`midpoint_k5_cell_impossible`, `midpoint_k5_vertical_impossible`).
* [MidpointSection24](MidpointSection24.lean) closes the `k = 4` midpoint cell and vertical triple cases (`midpoint_k4_cell_impossible`, `midpoint_k4_vertical_impossible`).
* [MidpointSection25](MidpointSection25.lean) closes the `k = 3` vertical midpoint triple case (`midpoint_k3_vertical_impossible`, including the `C = 0` and `C ≠ 0` energy/matching contradictions).
* [MidpointActive](MidpointActive.lean) rules out any 3-element midpoint cell meeting an active group (`midpoint_cell_at_active_impossible`) and establishes the full `μ = 1/4` active-group structural package (`midpoint_no_duplicate_in_active`, `midpoint_active_card_ge_three`, `midpoint_single_active_per_z_fibre`, `midpoint_active_cancelling_triple`, `midpoint_active_size_split`).
* [MidpointDichotomy](MidpointDichotomy.lean) plugs the `μ = 1/4` active-group structure into the generalized `NoncollinearActiveCtx` interface of [LightGtQuarterTriples](LightGtQuarterTriples.lean) and `LightLargeActive` / `ZeroLargeActive`, proving `Six.Radial.quarter_finite : (distanceSet (1 / 4)).Finite`.
* [LightClosed](LightClosed.lean) combines `LightNeQuarterClosed` and `MidpointDichotomy` to prove `Six.Radial.light_finite : ∀ {μ : ℝ}, 0 < μ → μ < 1 → (distanceSet μ).Finite` (closing all of upstream `R1.H2`).
* [UnequalClosed](UnequalClosed.lean) combines `HeavyClosed` (`1 < μ`, upstream `R1.H3`) and `LightClosed` (`0 < μ < 1`, upstream `R1.H2`) to prove `Six.Radial.unequal_finite : ∀ {μ : ℝ}, 0 < μ → μ ≠ 1 → (distanceSet μ).Finite`, all verified under Lean 4.33.1 with `-DautoImplicit=false -DwarningAsError=true` and standard axioms `[propext, Classical.choice, Quot.sound]` only.

The sole remaining open parameter point of the full problem `∀ μ > 0, (distanceSet μ).Finite` is the equal-mass case `μ = 1` (upstream `R1.H1`). The heavy-mass reduction merged on 30 December. Acceptance of its three steps is separate.

## Sources and verification

[Statement.lean](Statement.lean) retains the definitions from [OMA statement, PR #347857 by @raidwaleed](https://github.com/lefttosolve2/open-math-agents/blob/a22746d7cba922b44ec60dc61dd6c4e57474505f/statements/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.lean) with its theorem stub removed. The target is restated verbatim as a proposition. The seven-edge construction and global valuation selection are motivated by [Chen–Tong](https://arxiv.org/abs/2610.23329) and [Dr.Jo, §1](https://zenodo.org/records/25166170). This work does not verify the latter paper in full. [Speed.lean](Speed.lean) adapts @jobiweiss's [PR #397903](https://github.com/lefttosolve2/open-math-agents/pull/397903) at `af4a12e6554caa42884aa2d518ad7f362dc090db` under Apache-2.0. Its angular-speed result was recompiled from source. Only the energy and algebraic branches use that result. Liuning Peng's research project, with Lean development and checks assisted by OpenAI Codex (GPT-6).

Use Lean 4.33.1 and the Mathlib revision in [lakefile.toml](lakefile.toml), taken from the [formal-conjectures manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/lake-manifest.json). With Lake, run `lake update`, `lake exe cache get`, then `lake build`. The recorded check used a fresh output directory and a prebuilt Mathlib dependency path. With that path already set, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Statement Scale Seven Pole Speed Bridge Energy Algebraic Reduction Cut Pattern Forty ApplyForty Clique Cover Balance TriangleMass SevenTriangle Torque CrossResidue SplitScale Chart Specialize Gap ScalarWork Core Pair NoLine Stress RankOne DistanceStress Threshold Anchor Phases PlaneGaps PhysicalUpper EnergyTransfer CoreCap Branches StressEdges FourData EqualReduction Magnitude ScaledBounds FourBox PositiveRat Ranges EdgeCheck KCheck LeafCheck BoxTree Hintab Hintac Hintad Hintbc Hintbd Hintcd EqualClosed RadiusPole RadiusTrace RadiusSplit Levels LevelCenter NoInternalPole LocalBlock BlockPoint SmallEnergy LevelBudget BinaryPlaces Disk DiskCore DiskBound NoCrowding Partners EqualDisk AngleWeight PeakBinary WeightRules ThreeFactors BinaryGraph Matching PhysicalSigns PairMotion OneEdge RatioResidue MatchShape MatchElimination Contact ContactLimit FourRegular CircleScale FullCover StarClosed OuterRadius CenterData CenterCross Extreme CenterPair CenterMass CenterRadius CenterEnds CenterRest CenterTriangle CenterTail CenterOrder CenterAlignment CenterRigid CenterClosed Moments HubLayers HubFixed NormalizedTrace FiniteTrace HubSteps RadiusFiber OrdinaryLabel RadiusOne SignedPull PullSwitch ExtensionGram UniqueExtension NewtonExtension ExtensionTests OneChord EveryEdge RateCompact LocalCriteria LimitTest EdgeSequence RadialWindow WindowBalance FourCorners ActiveEdge Blocks Alternating NoHexagon TwoLines CellMass CellProfile MassExceptions WindowSplit LimitEnergy LinkTest SimpleRow DetachedPair ExteriorCost DetachedEnergy LeadingValues TripleWork TriplePhases TripleCube TriplePrice RowBudget AxisPair PhysicalTriple Strips Attach CrossCharge StripEnergy OrdinaryRectangle RadialDominance UnequalGaps RepeatedRow FifthCorner Duplicate AnotherPole FifthPole NoFive QuietPermutation SixCorners LargeOrSix CyclicObstruction CyclicTest ResidueLeading CyclicReduction NetFacts TriangleScales TriangleUniversal TripleSide SideNets TripleMaximum TripleOutside TripleCell NoTriple DoubleScale Fine DoubleLink DoubleFine EighthCancel Opposite OppositeMoments SingleCharge OppositeEnergy OppositeLayout UnequalCrossing BoundingBox ExtremeBox BoxCenter BoxThree AxisThree AxisErrors AxisAlgebra AxisRoots MidpointOrder AxisRows NoThreeBox Zone ZonePeak ThreeAgainstOne FanPotential FanCoefficient SeparatedFour FanEnergy IsolatedFour OuterPair TripleMass OuterTriple TwoLowBox BoxEnergy NonGlobalFourClosed GlobalBoth HeavyTriangle ActiveGroups HeavyProjection ZeroLargeActive ActiveTriples LargeActiveGroup HeavyClosed LightProjection LightTriangle LightActiveGroups LightLargeActive LightGtQuarterTriples LightGtQuarterClosed LightLtQuarterTriangle MidpointEstimate SingleCollinearTriple LightNeQuarterTriples LightNeQuarterClosed MidpointTriples MidpointSection23A MidpointSection23B MidpointSection24 MidpointSection25 MidpointActive MidpointDichotomy LightClosed UnequalClosed; do
  lean -j1 -o "$m.olean" "$m.lean" || exit 1
done
```

[CHECK.txt](CHECK.txt) records earlier author-side runs. See the dated sections above for corrections, superseding reports and scope.

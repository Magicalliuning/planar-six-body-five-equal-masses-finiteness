import LightNeQuarterClosed
import MidpointDichotomy
/-! Close the ENTIRE light-sixth-mass branch `0 < μ < 1` (upstream `R1.H2`):
for every real `μ` with `0 < μ < 1`, the set `distanceSet μ` of labelled squared-distance
vectors of normalised planar 6-body central configurations with masses `(1, 1, 1, 1, 1, μ)`
is finite.

Combines:
* `Six.Radial.light_ne_quarter_finite` (`0 < μ < 1, μ ≠ 1/4`, `LightNeQuarterClosed.lean`), and
* `Six.Radial.quarter_finite` (`μ = 1/4`, `MidpointDichotomy.lean`).

Combined with `Six.Radial.heavy_finite` (`1 < μ`, `HeavyClosed.lean`), this closes ALL
unequal-mass cases `μ > 0, μ ≠ 1` of the planar 6-body five-equal-masses finiteness problem! -/
namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

/-- Main theorem for `0 < μ < 1`: for every fixed real `μ ∈ (0, 1)`, there are only finitely
many labelled squared-distance vectors of normalised planar 6-body central configurations
with masses `(1, 1, 1, 1, 1, μ)`. -/
theorem light_finite {μ : ℝ} (hμ : 0 < μ) (hlt : μ < 1) : (distanceSet μ).Finite := by
  by_cases hq : μ = 1 / 4
  · subst hq; exact quarter_finite
  · exact light_ne_quarter_finite hμ hlt hq

end Six.Radial
#print axioms Six.Radial.light_finite

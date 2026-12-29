import HeavyClosed
import LightClosed
/-! Close ALL unequal-mass cases `μ > 0, μ ≠ 1` of the planar 6-body central configuration
finiteness problem with five equal masses `(1, 1, 1, 1, 1, μ)`:
for every real `μ > 0` with `μ ≠ 1`, the set `distanceSet μ` of labelled squared-distance
vectors of normalised planar 6-body central configurations is finite.

Combines:
* `Six.Radial.heavy_finite` (`1 < μ`, upstream `R1.H3`, `HeavyClosed.lean`), and
* `Six.Radial.light_finite` (`0 < μ < 1`, upstream `R1.H2`, including `μ = 1/4`, `LightClosed.lean`).

The sole remaining case of the full problem `∀ μ > 0, (distanceSet μ).Finite` is the
equal-mass point `μ = 1` (upstream `R1.H1`). -/
namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

/-- Main unified unequal-mass theorem: for every positive real `μ ≠ 1`, there are only
finitely many labelled squared-distance vectors of normalised planar 6-body central
configurations with masses `(1, 1, 1, 1, 1, μ)`. -/
theorem unequal_finite {μ : ℝ} (hμ : 0 < μ) (hne : μ ≠ 1) : (distanceSet μ).Finite := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact light_finite hμ hlt
  · exact heavy_finite hgt

end Six.Radial
#print axioms Six.Radial.unequal_finite

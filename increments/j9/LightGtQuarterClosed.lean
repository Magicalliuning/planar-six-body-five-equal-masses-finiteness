import GlobalBoth
import LightGtQuarterTriples
import LightLargeActive
import ZeroLargeActive
import UnequalCrossing
/-! Close the entire light-above-quarter branch `1/4 < μ < 1` (part of upstream `R1.H2`):
for every real `μ` with `1/4 < μ < 1`, the set `distanceSet μ` of labelled squared-distance
vectors of normalised planar 6-body central configurations with masses
`(1, 1, 1, 1, 1, μ)` is finite. -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

private lemma light_gt_quarter_large_active_impossible {μ c : ℝ} {z w : Point} {u : Edges}
    {V : ValuationSubring K} {a b d : V.ValueGroup} {i₁ j₁ : I} {U : Finset I}
    (hquarter : 1 / 4 < μ) (hlt : μ < 1) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (H : Window μ c u z w V a b)
    (G₁ : Global V z a) (G₂ : Global V w b)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (hU : ActiveGroup V z w b (delta d b) U) (hU4 : 4 ≤ U.card) : False := by
  have hm : 0 < μ := by linarith
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀⟩ := hne
  have hδa : delta d b < a := delta_lt_a H M.large
  have hw_sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b :=
    fun p hp q hq pq => light_no_duplicate_in_active M H hquarter.ne' G₁ G₂ hU hp hq pq
  rcases lt_or_eq_of_le (G₁ r₀) with hlt_r | heq
  · have hU_low : ∀ p ∈ U, V.valuation (z p) < a := fun p hp => by
      have h1 : V.valuation (z p - z r₀) < a := (hU.close hp hr₀).trans_lt hδa
      have hadd : z p = (z p - z r₀) + z r₀ := by ring
      rw [hadd]
      exact V.valuation.map_add_lt h1 hlt_r
    exact zero_large_active_impossible hquarter.ne' H G₂ hU4 hw_sep hU_low
  · have hU_top : ∀ p ∈ U, V.valuation (z p) = a := fun p hp => by
      have h1 : V.valuation (z p - z r₀) < V.valuation (z r₀) :=
        ((hU.close hp hr₀).trans_lt hδa).trans_eq heq.symm
      have hadd : z p = (z p - z r₀) + z r₀ := by ring
      rw [hadd]
      exact (V.valuation.map_add_eq_of_lt_right h1).trans heq
    exact light_large_active_group_impossible hm hlt hc strict H G₁ G₂ M.large hU4 hr₀
      (fun p hp q hq => hU.close hp hq) hw_sep hU_top
      (fun q hq' _ => (hU.out_gt hr₀ hq').trans_eq (V.valuation.map_sub_swap ..))

/-- Main theorem for `1/4 < μ < 1`: for every fixed real `μ` with `1/4 < μ < 1`,
there are only finitely many labelled squared-distance vectors of normalised planar
6-body central configurations with masses `(1, 1, 1, 1, 1, μ)`. -/
theorem light_gt_quarter_finite {μ : ℝ} (hq : 1 / 4 < μ) (hlt : μ < 1) :
    (distanceSet μ).Finite := by
  by_contra hi
  have hinf : (distanceSet μ).Infinite := hi
  have hm : 0 < μ := by linarith
  obtain ⟨q, z, w, u, V, a, b, F, _, H, h5, _, _, D⟩ :=
    unequal_crossing hm hlt.ne hinf
  obtain ⟨gz, gw⟩ := window_global_both F H h5
  obtain ⟨d, ⟨i₁, j₁, hM⟩, hbig⟩ :=
    light_gt_quarter_disrupted_forces_large_active H F.lower hq hlt gz gw D
  rcases hbig with ⟨U, hU, hU4⟩ | ⟨U, hU, hU4⟩
  · rcases hM with M | M
    · exact light_gt_quarter_large_active_impossible hq hlt F.positive F.lower H gz gw M hU hU4
    · obtain ⟨p, hp, r, hr, hw⟩ := hU.2
      have M' := M.swap_of_cross H.swap hw (hU.close hp hr)
      exact light_gt_quarter_large_active_impossible hq hlt F.positive F.lower H gz gw M' hU hU4
  · rcases hM with M | M
    · obtain ⟨p, hp, r, hr, hz⟩ := hU.2
      have M' := M.swap_of_cross H hz (hU.close hp hr)
      exact light_gt_quarter_large_active_impossible hq hlt F.positive F.lower H.swap gw gz M' hU hU4
    · exact light_gt_quarter_large_active_impossible hq hlt F.positive F.lower H.swap gw gz M hU hU4

end
end Six.Radial
#print axioms Six.Radial.light_gt_quarter_finite

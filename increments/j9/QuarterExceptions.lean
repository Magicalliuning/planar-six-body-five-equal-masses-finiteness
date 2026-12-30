import MidpointEliminant

/-! At mass 1/4 the energy and cubic sum on the three links are c
and 17/21. These explicit finite sets contain the only possible
exceptional leading values of the sixth squared radius. Membership
is a necessary condition, with no assertion of realizability. -/
namespace Six.Eliminant
open Polynomial
noncomputable section

def links (c : ℝ) : Finset ℂ :=
  (poly c (17/21) (1/4) (1/4)).roots.toFinset

def radius (c : ℝ) (r : ℂ) : ℂ := ((c:ℂ) - (r^2)⁻¹) / (-(21/4))

def exceptions (c : ℝ) : Finset ℂ := (links c).image (radius c)

theorem few (c : ℝ) : (exceptions c).card ≤ 6 :=
  (Finset.card_image_le).trans (card_le ..)

variable {c : ℝ} {r z : ℂ}

lemma first_bound (hc : 6 < c) : 4 + ‖(1/4:ℂ)‖ < ‖(c:ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < c),
    show ‖(1/4:ℂ)‖ = 1/4 by norm_num]
  linarith

lemma third_bound : ‖(17/21:ℂ)‖ + ‖(1/4:ℂ)‖ ≤ 16 := by norm_num

lemma link_large (hc : 6 < c) (h : r ∈ links c) : 1 < ‖r‖ :=
  root_large (first_bound hc) third_bound
    ((mem_roots (nonzero (first_bound hc) third_bound)).mp (Multiset.mem_toFinset.mp h))

theorem inside (hc : 6 < c) (hz : z ∈ exceptions c) : ‖(c:ℂ) + (21/4)*z‖ < 1 := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
  have eq : (c:ℂ) + (21/4)*radius c r = (r^2)⁻¹ := by unfold radius; ring
  rw [eq,norm_inv,norm_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (link_large hc hr) (by decide : 2 ≠ 0))

theorem left_half_plane (hc : 6 < c) (hz : z ∈ exceptions c) : z.re < 0 := by
  have lt := (Complex.re_le_norm _).trans_lt (inside hc hz)
  norm_num [Complex.mul_re] at lt
  linarith only [hc,lt]

theorem avoids_nonnegative (hc : 6 < c) {h : ℝ} (hn : 0 ≤ h) :
    (h:ℂ) ∉ exceptions c := by
  intro he
  exact hn.not_gt (by simpa only [Complex.ofReal_re] using left_half_plane hc he)

end
end Six.Eliminant
#print axioms Six.Eliminant.few
#print axioms Six.Eliminant.inside
#print axioms Six.Eliminant.left_half_plane
#print axioms Six.Eliminant.avoids_nonnegative

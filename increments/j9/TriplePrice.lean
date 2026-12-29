import TripleCube
/-! Uniform energy bound for the ordinary-endpoint triple, including
vanishing signed contributions and the resonant centre mass. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
namespace Tri
variable {m : ℝ} {d e U p q : K}

lemma pre_bound {z r A : ℂ} {s : ℝ} (hm : 0 < m) (hz : z^3 = 1) (hr : r^2 = 2+2*z^2)
    (ha : A^3 = (2+(m:ℂ)*r^3)^2/8) (cap : m+1/4 ≤ s^3) : ‖A‖ ≤ 2*s^2 := by
  have z1 : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,hz,norm_one,one_pow]
  have r2 : ‖r‖ ≤ 2 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 2 ≠ 0)).mp
    rw [← norm_pow,hr]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow,z1]
    norm_num
  have hi : ‖2+(m:ℂ)*r^3‖ ≤ 8*s^3 := by
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r2 3) hm.le
    norm_num
    linarith only [u,cap]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← norm_pow,ha,norm_div,norm_pow,show ‖(8:ℂ)‖ = 8 by norm_num]
  have q := pow_le_pow_left₀ (norm_nonneg _) hi 2
  linarith only [q]

theorem Data.price (h : Data V m d e U p q) {s : ℝ}
    (sp : 3/8 ≤ s^3) (cap : m+1/4 ≤ s^3) :
    Estimate V (total m U p q) (2*s^2) := by
  rcases lt_or_ge 1 (V.valuation U) with gt|hu
  · exact (Estimate.small (h.collapse gt)).mono (by positivity)
  rcases (h.le hu).lt_or_eq with lt|eq
  · apply (h.lone hu lt).mono
    apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by decide : 3 ≠ 0)).mp
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/8) sp 2
    linarith only [q]
  obtain ⟨z,r,hz,hr,tot⟩ := h.energy_cube hu eq
  obtain ⟨A,ha,hA⟩ := tot.root3
  exact ⟨A,hA,pre_bound h.pos hz hr ha cap⟩

end Tri
end
end Six.Radial
#print axioms Six.Radial.Tri.Data.price

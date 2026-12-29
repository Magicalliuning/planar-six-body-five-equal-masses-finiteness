import Threshold
/-! A necessary short normalized inverse distance. We use the real part
of the dual energy, not an assumption on the phases of its summands. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {μ c : ℝ} {x y p : I → ℂ} {D T : I → I → ℂ}

private lemma square_bound {a L θ : ℝ} (ha : 0 < a) (hl : 0 < L)
    (hp : 0 < θ) (ht : 1 ≤ L^3 * θ^2) {d : ℂ}
    (he : θ ≤ ‖(a : ℂ)^3 * d^3‖) : ((d^2)⁻¹).re ≤ a^2*L := by
  rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at he
  have hh : 1 ≤ (a^2*L*‖d‖^2)^3 := by
    calc
      _ ≤ L^3*θ^2 := ht
      _ ≤ L^3*(a^3 * ‖d‖^3)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le he _) (by positivity)
      _ = _ := by ring
  have H : 1 ≤ a^2*L*‖d‖^2 := by
    apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [one_pow]
  have ne : d ≠ 0 := by intro h; simp [h] at H; exact one_pos.not_ge H
  apply (Complex.re_le_norm _).trans
  rw [norm_inv,norm_pow,← one_div]
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr ne) 2)).mpr H

theorem short_inverse {m : I → ℝ} (hm : ∀ i, 0 < m i)
    (diag : ∀ i, D i i = 0) (st : CoreStress S m x y D p) {a L θ : ℝ} (ha : 0 < a)
    (ha3 : a^3 = total S m) (hl : 0 < L) (hp : 0 < θ) (ht : 1 ≤ L^3 * θ^2)
    (large : L * weight S m < a * (pairSum S m D).re) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖1-p i*p j‖ < θ := by
  by_contra! h
  have le : (pairSum S m (squareArray D)).re ≤ a^2*L * weight S m := by
    unfold pairSum weight
    simp_rw [Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    by_cases ij : i = j
    · subst j; simp [squareArray,diag]
    rw [if_neg ij,mul_comm (a^2*L)]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (hm i) (hm j)).le
    apply square_bound ha hl hp ht
    have he := h i hi j hj ij
    rw [← st.stress_eq.2.1 i hi j hj ij,sub_sub_cancel] at he
    rwa [← Complex.ofReal_pow,ha3]
  rw [st.energy,Complex.re_ofReal_mul,← ha3] at le
  nlinarith only [le,mul_lt_mul_of_pos_left large (pow_pos ha 2)]

theorem anchor_88 (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (st : CoreStress S (mass μ) x y D p) :
    (total S (mass μ) = μ + 3 ∧
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖1-p i*p j‖ < 12/25) ∨
    (total S (mass μ) = 4 ∧
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖1-p i*p j‖ < 53/100) := by
  have pos : 0 < total S (mass μ) := by
    rcases mass_assignments_88 S card μ with ⟨a,_⟩ | ⟨a,_⟩ <;> rw [a] <;> positivity
  obtain ⟨a,ha,ha3⟩ := positive_cube_root pos
  rcases chart_threshold hm card h hc strict ha ha3 with ⟨eq,w,high⟩ | ⟨eq,w,high⟩
  · refine .inl ⟨eq,short_inverse (mass_pos hm) h.diag st ha ha3
      (by norm_num : (0:ℝ) < 49/30) (by norm_num) (by norm_num) ?_⟩
    rw [w]; linarith only [high]
  · refine .inr ⟨eq,short_inverse (mass_pos hm) h.diag st ha ha3
      (by norm_num : (0:ℝ) < 23/15) (by norm_num) (by norm_num) ?_⟩
    rw [w]; linarith only [high]

end
end Six
#print axioms Six.anchor_88

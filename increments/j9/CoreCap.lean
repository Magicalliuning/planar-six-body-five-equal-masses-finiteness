import EnergyTransfer
/-! Carry the six-body upper bound to the complex four-body energy,
with the exceptional mass in the core. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {μ c : ℝ} {x y : I → ℂ} {D T : I → I → ℂ}

lemma outer_modulus {m : I → ℝ} {e : ℂ}
    (h : Chart (fun i => (m i : ℂ)) e S x y D T) (hm : ∀ i, 0 < m i)
    (card : S.card = 4) {b : ℝ} (bp : 0 < b) (hb : b^3 = total Sᶜ m) :
    b * ‖pairSum Sᶜ m D‖ = weight Sᶜ m := by
  have cc : Sᶜ.card = 2 := by rw [Finset.card_compl,card]; decide
  obtain ⟨p,q,pq,ext⟩ := Finset.card_eq_two.mp cc
  have Eq := h.outer_cube hm pq ext hb
  have n : ‖(b : ℂ) * D p q‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,Eq,norm_one,one_pow]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp] at n
  unfold pairSum weight
  simp only [ext,Finset.sum_pair pq,h.diag,h.symm q p,mul_zero,add_zero,zero_add,
    ite_true,if_neg pq,if_neg pq.symm,mul_comm (m q) (m p),← add_mul]
  rw [← Complex.ofReal_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (add_pos (mul_pos (hm p) (hm q)) (mul_pos (hm p) (hm q))),mul_left_comm,n,mul_one,add_mul]

theorem core_cap (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (bound : EnergyCap μ c) (core : total S (mass μ) = μ + 3)
    {a : ℝ} (ap : 0 < a) (ha : a^3 = total S (mass μ)) :
    a * ‖pairSum S (mass μ) D‖ < 2 * (μ+1) * 23 := by
  have ext : total Sᶜ (mass μ) = 2 ∧ weight Sᶜ (mass μ) = 2 := by
    rcases mass_assignments_88 S card μ with ⟨_,_,p,q⟩|⟨m,_,p,q⟩
    · exact ⟨p,q⟩
    · constructor <;> linarith
  obtain ⟨t,tp,ht⟩ := positive_cube_root (show 0 < 5+μ by positivity)
  obtain ⟨b,bp,hb⟩ := positive_cube_root (show (0:ℝ) < 2 by norm_num)
  have pair := (outer_modulus h (mass_pos hm) card bp (hb.trans ext.1.symm)).trans ext.2
  have at' : a ≤ t := by
    apply (pow_le_pow_iff_left₀ ap.le tp.le (by decide : 3 ≠ 0)).mp
    rw [ha,core,ht]; linarith
  have ab : a ≤ (5/3 + (μ+1)/10)*b := by
    apply (pow_le_pow_iff_left₀ ap.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [ha,core,mul_pow,hb]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have pair' := mul_le_mul_of_nonneg_right ab (norm_nonneg (pairSum Sᶜ (mass μ) D))
  rw [mul_assoc,pair] at pair'
  have upper := (mul_le_mul_of_nonneg_right at' hc.le).trans (bound t tp ht)
  have ne := norm_sub_le (2 * (c : ℂ)) (pairSum Sᶜ (mass μ) D)
  rw [← h.add_energy,add_sub_cancel_right,h.add_energy,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hc,Complex.norm_ofNat] at ne
  linarith only [mul_le_mul_of_nonneg_left ne ap.le, pair',upper,hm]

end
end Six
#print axioms Six.core_cap

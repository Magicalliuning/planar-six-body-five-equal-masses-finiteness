import Core

namespace Six
open Cut Gap
noncomputable section

variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {D T : I → I → ℂ} {e : ℂ}

lemma Chart.add_energy (h : Chart (fun i => (m i : ℂ)) e S x y D T) :
    pairSum S m D + pairSum Sᶜ m D = 2 * e := by
  rw [← h.energy,← Finset.sum_add_sum_compl S]
  unfold pairSum
  simp_rw [Complex.ofReal_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_sum_compl S]
    have van : (∑ j ∈ Sᶜ, (m i : ℂ) * m j * D i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [h.split i j (fun hs => (Finset.mem_compl.mp hj) (hs.mp hi)),mul_zero]
    rw [van,add_zero]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_sum_compl S]
    have van : (∑ j ∈ S, (m i : ℂ) * m j * D i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [h.split i j (fun hs => (Finset.mem_compl.mp hi) (hs.mpr hj)),mul_zero]
    rw [van,zero_add]

lemma Chart.outer_cube (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (hm : ∀ i, 0 < m i) {p q : I} (pq : p ≠ q) (ext : Sᶜ = {p,q})
    {b : ℝ} (hb : b ^ 3 = total Sᶜ m) : ((b : ℂ) * D p q)^3 = 1 := by
  have hp : p ∈ Sᶜ := by simp [ext]
  have hq : q ∈ Sᶜ := by simp [ext]
  have eq := (h.other x h.xrow).net h.symm hb 1 p hp
  simp only [ext, Finset.sum_pair pq, one_mul, sub_self, mul_zero, zero_add] at eq
  have ne : x p - x q ≠ 0 := by
    intro e
    have d := h.dist p q (iff_of_false (Finset.mem_compl.mp hp) (Finset.mem_compl.mp hq)) pq
    rw [e,zero_mul,mul_zero] at d
    exact zero_ne_one d
  have qnz := Complex.ofReal_ne_zero.mpr (hm q).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ne)).resolve_left qnz)

theorem pair_bound (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) {b : ℝ} (hb : b ^ 3 = total Sᶜ m) :
    b * (pairSum Sᶜ m D).re ≤ weight Sᶜ m := by
  have c : Sᶜ.card = 2 := by rw [Finset.card_compl,card]; decide
  obtain ⟨p,q,pq,ext⟩ := Finset.card_eq_two.mp c
  have Eq := h.outer_cube hm pq ext hb
  have n : ‖(b : ℂ) * D p q‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,Eq,norm_one,one_pow]
  have le := (Complex.re_le_norm _).trans_eq n
  rw [Complex.re_ofReal_mul] at le
  have t := mul_le_mul_of_nonneg_left le (mul_pos (hm p) (hm q)).le
  unfold pairSum weight
  simp only [ext,Finset.sum_pair pq,h.diag,h.symm q p,mul_zero,add_zero,zero_add,
    Complex.add_re,Complex.re_ofReal_mul,ite_true,if_neg pq,if_neg pq.symm]
  linarith only [t]

end
end Six
#print axioms Six.pair_bound

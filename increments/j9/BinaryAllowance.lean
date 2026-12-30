import BinaryPlaces
/-! One-sided centre, following the issue raised in §11 of
V. Jandhyala, Zenodo 25688389. For five equal masses a single
pointwise estimate supplies a label that cannot belong to ANY
binary block, even if each label chooses a different valuation. -/
namespace Six.Angle
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ t : ℝ} {q : Config} {o i j : I} {S : Finset I}

lemma binary_polynomial (hm : 0 < μ) (ij : i ≠ j) :
    (5+μ)*(mass μ i)^3*(mass μ j)^6 < (2+μ)^3*(mass μ i+mass μ j)^4 := by
  unfold mass
  split_ifs with hi hj hj
  · apply sub_pos.mp; ring_nf; positivity
  · apply sub_pos.mp; ring_nf; positivity
  · apply sub_pos.mp; ring_nf; positivity
  · exact (ij ((by decide : ∀ i j : Fin 6, ¬i.val < 5 → ¬j.val < 5 → i = j) i j (by assumption) (by assumption))).elim

theorem binary_charge (hm : 0 < μ) (tp : 0 < t) (ht : t^3 = 5+μ)
    (ij : i ≠ j) (h : Local μ q {i,j}) : t * (mass μ i*‖q i‖^2) < 2+μ := by
  have hp := mass_pos hm i
  have hq := mass_pos hm j
  have prod := pair_distance hm ij h
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  apply lt_of_mul_lt_mul_right _ (pow_pos (add_pos hp hq) 4).le
  rw [mul_pow t,ht,mul_pow]
  calc
    _ = (5+μ)*(mass μ i)^3*((mass μ i+mass μ j)^4 * (‖q i‖^2)^3) := by ring
    _ < _ := by rw [prod]; exact binary_polynomial hm ij

theorem no_binary_partner (hm : 0 < μ) (phys : UnitForce μ q) (zero : q o = 0) :
    ∃ i, i ≠ o ∧ ∀ j, i ≠ j → ¬ Local μ q {i,j} := by
  obtain ⟨t,tp,ht⟩ := positive_cube_root (show 0 < 5+μ by positivity)
  by_contra! all
  have le : ∑ i ∈ Finset.univ.erase o, t*(mass μ i*‖q i‖^2) ≤
      ∑ _i ∈ Finset.univ.erase o, (2+μ) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨j,ij,h⟩ := all i (Finset.mem_erase.mp hi).1
    exact (binary_charge hm tp ht ij h).le
  rw [← Finset.mul_sum,Finset.sum_erase_eq_sub (Finset.mem_univ _),zero,norm_zero,
    zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _),nsmul_eq_mul] at le
  have high := strict_energy hm phys tp ht
  rw [inertia,mul_comm _ t] at high
  apply high.not_ge
  simpa [I] using le

theorem no_local_partition (hm : 0 < μ) (phys : UnitForce μ q)
    (hS : Local μ q S) (hT : Local μ q Sᶜ) (sz : S.card = 3) : False := by
  have st : Sᶜ.card = 3 := by rw [Finset.card_compl,sz]; decide
  obtain ⟨t,tp,ht⟩ := positive_cube_root (show 0 < 5+μ by positivity)
  have le := add_le_add (hS.level_budget hm (by omega) sz.le tp ht)
    (hT.level_budget hm (by omega) st.le tp ht)
  rw [← mul_add,portion,portion,Finset.sum_add_sum_compl,Finset.sum_add_sum_compl] at le
  have gt := strict_energy hm phys tp ht
  rw [mul_comm (inertia μ q) t] at gt
  exact gt.not_ge (le.trans (budget_total hm).le)

end
end Six.Angle
#print axioms Six.Angle.binary_charge
#print axioms Six.Angle.no_binary_partner
#print axioms Six.Angle.no_local_partition

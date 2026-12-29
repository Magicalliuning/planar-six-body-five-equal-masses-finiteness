import CenterData
/-! Between different nonzero levels, both components of every force
are strictly smaller than the respective coordinates at either end. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma Centered.cross_inv (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o)
    (hj : j ≠ o) (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (u i j) < 1 := by
  have nw : V.valuation (w i) ≠ V.valuation (w j) := by
    rw [D.rev hv,D.rev hv]; exact inv_injective.ne ne
  have big : 1 < V.valuation (z i - z j) * V.valuation (w i - w j) := by
    rw [unequal_diff ne,unequal_diff nw]
    rcases lt_or_gt_of_ne ne with h|h
    · exact (D.unit hv hi).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (h.trans_le (le_max_right ..)) (le_max_left ..) zero_le
        ((D.swap.pos hv hi).trans_le (le_max_left ..)))
    · exact (D.unit hv hj).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (h.trans_le (le_max_left ..)) (le_max_right ..) zero_le
        ((D.swap.pos hv hj).trans_le (le_max_right ..)))
  have e := congrArg V.valuation (D.E.dist i j (by rintro rfl; contradiction))
  rw [map_mul,map_pow,map_mul,map_one] at e
  by_contra! ge
  exact big.not_ge ((le_mul_of_one_le_left zero_le (one_le_pow₀ ge)).trans_eq e)

lemma Centered.cross_force (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o)
    (hj : j ≠ o) (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (force u z i j) < V.valuation (z i) := by
  have nw : V.valuation (w i) ≠ V.valuation (w j) := by
    rw [D.rev hv,D.rev hv]; exact inv_injective.ne ne
  have L : Laws (m μ) z w u := cut_laws D.E (Equiv.refl _)
  have e := congrArg V.valuation (L.work i j (by rintro rfl; contradiction))
  rw [map_mul,unequal_diff nw] at e
  apply lt_of_mul_lt_mul_right _ (D.swap.pos hv hi).le
  rw [D.unit hv hi]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le)
    (e.trans_lt (D.cross_inv hv hi hj ne))

lemma Centered.external (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o)
    (diff : ∀ j ∈ S, j ≠ o ∧ V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (∑ j ∈ S, m μ j * force u z i j) < V.valuation (z i) := by
  apply smallSum (D.pos hv hi)
  intro j hj
  rw [map_mul,mval hv D.hm,one_mul]
  exact D.cross_force hv hi (diff j hj).1 (diff j hj).2

lemma Centered.singleton (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o)
    (alone : ∀ j, j ≠ o → j ≠ i → V.valuation (z i) ≠ V.valuation (z j)) :
    ‖q i‖^3 = mass μ o := by
  have h := D.off_row i
  rw [← Finset.sum_erase_add _ _ (show i ∈ Finset.univ.erase o by simp [hi])] at h
  simp only [force,sub_self,mul_zero,add_zero] at h
  have small := D.external hv hi (S := (Finset.univ.erase o).erase i) (by
    intro j hj
    simp only [Finset.mem_erase] at hj
    exact ⟨hj.2.1,alone j hj.2.1 hj.1⟩)
  have zero : coeff μ q o i = 0 := by
    by_contra ne
    unfold force at small
    rw [h,map_mul,const_val hv ne,one_mul] at small
    exact lt_irrefl _ small
  unfold coeff invCube at zero
  rw [inv_pow,← div_eq_mul_inv] at zero
  exact ((div_eq_one_iff_eq (pow_pos (D.away hi) 3).ne').mp
    (sub_eq_zero.mp zero).symm).symm

end
end Six.Center
#print axioms Six.Center.Centered.singleton

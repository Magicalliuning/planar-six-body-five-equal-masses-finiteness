import ExtensionGram
/-! Uniqueness of the labelled distances of an extension at fixed
force coefficient. Three retained labels are enough, with no assumption
on their affine span or on the dimension of the ambient space. -/
namespace Six.Extension
noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o i j k : ι} {m : ι → ℝ} {t : ℝ} {q r : ι → E}

lemma Completion.compare (C : Completion m t o q r) (hi : i ≠ o) (hj : j ≠ o) (ij : i ≠ j) :
    Compare t ‖q o-q i‖ ‖r o-r i‖ ‖q o-q j‖ ‖r o-r j‖ ‖q j-q i‖ := by
  refine ⟨norm_sub_pos_iff.mpr (C.left.ne hj.symm),norm_sub_pos_iff.mpr (C.right.ne hj.symm),
    norm_sub_pos_iff.mpr (C.left.ne ij.symm),C.magnitude hj,?_,?_,C.scalar hi hj,?_⟩
  · have e := abs_norm_sub_norm_le (q o-q i) (q o-q j)
    rw [sub_sub_sub_cancel_left] at e
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) e 2)
  · have e := abs_norm_sub_norm_le (r o-r i) (r o-r j)
    rw [sub_sub_sub_cancel_left,← C.same j hj i hi] at e
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) e 2)
  · rw [norm_sub_rev (q j)]
    exact C.scalar hj hi

lemma Completion.at_anchor (C : Completion m t o q r)
    (hi : i ≠ o) (hj : j ≠ o) (hk : k ≠ o) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ‖q o-q i‖ = ‖r o-r i‖ := by
  by_contra ne
  have h := switched C.rate (norm_sub_pos_iff.mpr (C.left.ne hi.symm))
    (norm_sub_pos_iff.mpr (C.right.ne hi.symm)) ne (C.magnitude hi)
  have a := C.compare hi hj ij
  have b := C.compare hi hk ik
  have d := C.compare hj hk jk
  have at_j := h.propagate C.rate a
  have x := h.interchange C.rate a
  have y := h.interchange C.rate b
  have z := at_j.interchange C.rate d
  exact ne (x.2.symm.trans (z.1.symm.trans y.1))

theorem Completion.unique (C : Completion m t o q r) (n : 4 ≤ Fintype.card ι) :
    ∀ i j, ‖q i-q j‖ = ‖r i-r j‖ := by
  have all (i) (hi : i ≠ o) : ‖q o-q i‖ = ‖r o-r i‖ := by
    have many : 1 < ((Finset.univ.erase o).erase i).card := by
      rw [Finset.card_erase_of_mem (by simp [hi]),
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
    obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp many
    simp only [Finset.mem_erase] at hj hk
    exact C.at_anchor hi hj.2.1 hk.2.1 hj.1.symm hk.1.symm jk
  intro i j
  by_cases hi : i = o
  · subst i
    by_cases hj : j = o
    · simp [hj]
    · exact all j hj
  by_cases hj : j = o
  · subst j; rw [norm_sub_rev (q i),norm_sub_rev (r i),all i hi]
  exact C.same i hi j hj

end
end Six.Extension
#print axioms Six.Extension.Completion.unique

import UniqueExtension
/-! Restore the Newtonian equations with mass centre zero. The
multiplier is t times the total mass, so a fixed t means a fixed
physical multiplier when the masses are fixed. -/
namespace Six.Extension
noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o i j k : ι} {m : ι → ℝ} {t : ℝ} {q r : ι → E}

def Newton (m : ι → ℝ) (t : ℝ) (q : ι → E) : Prop :=
  Function.Injective q ∧ (∑ j, m j • q j = 0) ∧
    ∀ i, ∑ j, (m j / ‖q j-q i‖^3) • (q j-q i) = -(t * ∑ j, m j) • q i

omit [DecidableEq ι] in
lemma Newton.balance (B : Newton m t q) (o : ι) : Balance m t o q := by
  intro i _
  unfold row
  simp_rw [sub_smul,Finset.sum_sub_distrib,mul_smul]
  rw [B.2.2 i,← Finset.smul_sum]
  simp_rw [smul_sub,Finset.sum_sub_distrib]
  rw [B.2.1,← Finset.sum_smul,zero_sub,smul_neg,neg_smul,mul_smul,sub_self]

theorem unique_of_fixed (n : 4 ≤ Fintype.card ι) (ht : 0 ≤ t) (hm : m o ≠ 0)
    (B : Newton m t q) (C : Newton m t r) (H : Inside o q r) :
    ∀ i j, ‖q i-q j‖ = ‖r i-r j‖ :=
  Completion.unique ⟨ht,hm,B.1,C.1,B.balance _,C.balance _,H⟩ n

def matrix (q : ι → E) : ι → ι → ℝ := fun i j => ‖q i-q j‖

def delete (o : ι) (d : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => if i = o ∨ j = o then 0 else d i j

lemma recover (n : 4 ≤ Fintype.card ι) (ht : 0 ≤ t) (hm : m o ≠ 0)
    (B : Newton m t q) (C : Newton m t r) (h : delete o (matrix q) = delete o (matrix r)) :
    matrix q = matrix r := by
  have inside : Inside o q r := by
    intro i hi j hj
    simpa only [delete,matrix,if_neg (not_or.mpr ⟨hi,hj⟩)] using congrFun (congrFun h i) j
  exact funext fun i => funext fun j => unique_of_fixed n ht hm B C inside i j

/-- One dimension-free reduction for any family whose rates belong to
a prescribed finite set. No symmetry of the retained masses is required. -/
theorem finite_iff_deleted {T : Set ℝ} {S : Set (ι → E)}
    (n : 4 ≤ Fintype.card ι) (hm : m o ≠ 0) (fin : T.Finite)
    (rates : ∀ q ∈ S, ∃ t ∈ T, 0 ≤ t ∧ Newton m t q) :
    (matrix '' S).Finite ↔ (delete o '' (matrix '' S)).Finite := by
  refine ⟨fun h => h.image _,fun h => ?_⟩
  let A (t : ℝ) := matrix '' {q | q ∈ S ∧ 0 ≤ t ∧ Newton m t q}
  have each (t : ℝ) : (A t).Finite := by
    have sub : delete o '' A t ⊆ delete o '' (matrix '' S) := by
      rintro _ ⟨_,⟨q,⟨hq,_⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨q,hq,rfl⟩,rfl⟩
    apply (h.subset sub).of_finite_image
    rintro _ ⟨q,⟨_,ht,B⟩,rfl⟩ _ ⟨r,⟨_,_,C⟩,rfl⟩
    exact recover n ht hm B C
  apply (fin.biUnion fun t _ => each t).subset
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨t,hT,ht,B⟩ := rates q hq
  exact Set.mem_iUnion₂.mpr ⟨t,hT,q,⟨hq,ht,B⟩,rfl⟩

end
end Six.Extension
#print axioms Six.Extension.unique_of_fixed
#print axioms Six.Extension.finite_iff_deleted

import PullSwitch
/-! Compare two completions in an arbitrary real inner-product space.
The force residual of @jobiweiss (R2.H2.R1) is used at every retained
label. Its scalar products retain sign information in addition to its norm. -/
namespace Six.Extension
noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o i j k : ι} {m : ι → ℝ} {t : ℝ} {q r : ι → E}

def Inside (o : ι) (q r : ι → E) : Prop :=
  ∀ i, i ≠ o → ∀ j, j ≠ o → ‖q i-q j‖ = ‖r i-r j‖

def row (m : ι → ℝ) (t : ℝ) (q : ι → E) (i j : ι) : E :=
  (m j / ‖q j-q i‖^3 - t*m j) • (q j-q i)

def field (m : ι → ℝ) (t : ℝ) (o : ι) (q : ι → E) (i : ι) :=
  ∑ j ∈ Finset.univ.erase o, row m t q i j

def Balance (m : ι → ℝ) (t : ℝ) (o : ι) (q : ι → E) :=
  ∀ i, i ≠ o → ∑ j, row m t q i j = 0

lemma Balance.pull_field (B : Balance m t o q) (hi : i ≠ o) :
    field m t o q i = (m o * pull t ‖q o-q i‖) • (q o-q i) := by
  have h := B i hi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)] at h
  unfold field
  rw [eq_neg_of_add_eq_zero_left h,row,← neg_smul,pull]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma Inside.gram (H : Inside o q r) (hi : i ≠ o) (hj : j ≠ o) (hk : k ≠ o) :
    inner ℝ (q j-q i) (q k-q i) = inner ℝ (r j-r i) (r k-r i) := by
  have d := norm_sub_sq_real (q j-q i) (q k-q i)
  have e := norm_sub_sq_real (r j-r i) (r k-r i)
  rw [sub_sub_sub_cancel_right,H j hj k hk,H j hj i hi,H k hk i hi] at d
  rw [sub_sub_sub_cancel_right] at e
  linarith only [d,e]

lemma Inside.proj (H : Inside o q r) (m : ι → ℝ) (t : ℝ) (hi : i ≠ o) (hj : j ≠ o) :
    inner ℝ (field m t o q i) (q j-q i) = inner ℝ (field m t o r i) (r j-r i) := by
  rw [field,field,sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro k hk
  have ko := (Finset.mem_erase.mp hk).1
  rw [row,row,real_inner_smul_left,real_inner_smul_left,H k ko i hi,H.gram hi ko hj]

lemma Inside.work (H : Inside o q r) (m : ι → ℝ) (t : ℝ) (hi : i ≠ o) :
    ‖field m t o q i‖^2 = ‖field m t o r i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; unfold field
  conv => rhs; rhs; unfold field
  rw [inner_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jo := (Finset.mem_erase.mp hj).1
  rw [row,row,real_inner_smul_right,real_inner_smul_right,H j jo i hi,H.proj m t hi jo]

structure Completion (m : ι → ℝ) (t : ℝ) (o : ι) (q r : ι → E) : Prop where
  rate : 0 ≤ t
  mass : m o ≠ 0
  left : Function.Injective q
  right : Function.Injective r
  first : Balance m t o q
  second : Balance m t o r
  same : Inside o q r

lemma Completion.magnitude (C : Completion m t o q r) (hi : i ≠ o) :
    signed t ‖q o-q i‖ ^ 2 = signed t ‖r o-r i‖ ^ 2 := by
  have h := C.same.work m t hi
  rw [C.first.pull_field hi,C.second.pull_field hi,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,mul_pow,mul_pow,
    mul_assoc,mul_assoc] at h
  rw [signed,signed,mul_pow,mul_pow]
  exact mul_left_cancel₀ (pow_ne_zero _ C.mass) h

lemma Completion.scalar (C : Completion m t o q r) (hi : i ≠ o) (hj : j ≠ o) :
    pull t ‖q o-q i‖ * (‖q o-q i‖^2 + ‖q j-q i‖^2 - ‖q o-q j‖^2) =
    pull t ‖r o-r i‖ * (‖r o-r i‖^2 + ‖q j-q i‖^2 - ‖r o-r j‖^2) := by
  have h := C.same.proj m t hi hj
  rw [C.first.pull_field hi,C.second.pull_field hi,
    real_inner_smul_left,real_inner_smul_left,mul_assoc,mul_assoc] at h
  have e := mul_left_cancel₀ C.mass h
  have a := norm_sub_sq_real (q o-q i) (q j-q i)
  have b := norm_sub_sq_real (r o-r i) (r j-r i)
  rw [sub_sub_sub_cancel_right] at a b
  rw [← C.same j hj i hi] at b
  linear_combination 2*e - pull t ‖q o-q i‖*a + pull t ‖r o-r i‖*b

end
end Six.Extension
#print axioms Six.Extension.Completion.magnitude
#print axioms Six.Extension.Completion.scalar

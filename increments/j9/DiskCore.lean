import Disk
namespace Six.Disk
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

structure FourIn (q : Config) (S : Finset (Fin 6)) : Prop where
  card : S.card = 4
  light : (5 : Fin 6) ∉ S
  small : ∀ i ∈ S, ‖q i‖ ≤ s

variable {S : Finset (Fin 6)} {μ : ℝ} {q : Config}

lemma FourIn.one (g : FourIn q S) (μ : ℝ) {i} (hi : i ∈ S) : mass μ i = 1 := by
  have ne : i ≠ 5 := by rintro rfl; exact g.light hi
  exact if_pos ((by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i ne)

lemma last_mass (μ : ℝ) : mass μ 5 = μ := by simp [mass]

lemma tangent {r : ℝ} (hp : 0 < r) : 3/2-r^2/2 ≤ 1/r := by
  rw [le_div_iff₀ hp]
  linarith only [mul_nonneg (sq_nonneg (r-1)) (by linarith : 0 ≤ r+2)]

def moment (q : Config) (S : Finset (Fin 6)) := ‖∑ i ∈ S, q i‖

lemma variance (q : Config) (S : Finset (Fin 6)) :
    ∑ i ∈ S, ∑ j ∈ S, ‖q i - q j‖^2 =
      2 * S.card * (∑ i ∈ S, ‖q i‖^2) - 2 * (moment q S)^2 := by
  have row (i : Fin 6) :
      ∑ j ∈ S, ‖q i-q j‖^2 = S.card * ‖q i‖^2 -
        2*inner ℝ (q i) (∑ j ∈ S,q j) + ∑ j ∈ S, ‖q j‖^2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← inner_sum]
  simp_rw [row]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,← sum_inner,real_inner_self_eq_norm_sq,moment]
  ring

lemma FourIn.sum_sq (g : FourIn q S) : (∑ i ∈ S, ‖q i‖^2) ≤ 4*s^2 := by
  calc
    _ ≤ ∑ _i ∈ S, s^2 :=
      Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (g.small i hi) _
    _ = _ := by rw [Finset.sum_const,g.card,nsmul_eq_mul]; norm_num

lemma FourIn.potential (g : FourIn q S) (hi : Function.Injective q) (μ : ℝ) :
    18 - 16*s^2 + moment q S ^2 ≤ ∑ i ∈ S, ∑ j ∈ S, edge μ q i j := by
  let base := fun i j : Fin 6 => if i = j then (0:ℝ) else 3/2
  have row (i) (h : i ∈ S) : ∑ j ∈ S, base i j = 9/2 := by
    have f (j) : base i j = 3/2 - (if i = j then 3/2 else (0:ℝ)) := by
      unfold base; split <;> norm_num
    simp_rw [f]
    rw [Finset.sum_sub_distrib,Finset.sum_const,g.card,Finset.sum_ite_eq_of_mem _ i _ h]
    norm_num
  have baseval : ∑ i ∈ S, ∑ j ∈ S, base i j = 18 := by
    rw [Finset.sum_congr rfl row,Finset.sum_const,g.card]; norm_num
  have sum : (∑ i ∈ S, ∑ j ∈ S, (base i j - ‖q i-q j‖^2/2)) ≤
      ∑ i ∈ S, ∑ j ∈ S, edge μ q i j := by
    refine Finset.sum_le_sum fun i h => Finset.sum_le_sum fun j hj => ?_
    rw [edge_inside (g.small i h) (g.small j hj),g.one μ h,g.one μ hj,mul_one]
    by_cases e : i = j
    · subst j; simp [base]
    rw [show base i j = 3/2 from if_neg e]
    exact tangent (norm_sub_pos_iff.mpr (hi.ne e))
  simp_rw [Finset.sum_sub_distrib,← Finset.sum_div] at sum
  rw [baseval,variance,g.card] at sum
  norm_num at sum
  linarith only [sum,g.sum_sq]

lemma FourIn.outer (g : FourIn q S) : ∃ i : Fin 6, i ≠ 5 ∧ Sᶜ = {i,5} := by
  have hi : Sᶜ.card = 2 := by rw [Finset.card_compl,g.card]; decide
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp hi
  have mem := Finset.mem_compl.mpr g.light
  rw [e,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨j,ne.symm,by rwa [Finset.pair_comm j]⟩
  · exact ⟨i,ne,e⟩

lemma FourIn.moment_le (g : FourIn q S) : moment q S ≤ 4*s := by
  unfold moment
  apply (norm_sum_le S q).trans
  exact (Finset.sum_le_sum g.small).trans_eq (by rw [Finset.sum_const,g.card,nsmul_eq_mul]; norm_num)

end
end Six.Disk
#print axioms Six.Disk.FourIn.potential

import Scale

/-! A real disk estimate motivated by the physical projection argument of
V. Jandhyala, Zenodo 25688389, §§3,15. We use the rational radius 63/100
and a pointwise lower tangent for reciprocal distance. -/
namespace Six.Disk
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def s : ℝ := 63/100
lemma sp : 0 < s := by norm_num [s]

def coefficient (x : Vec2) := if ‖x‖ ≤ s then (1:ℝ) else s/‖x‖
def clip (x : Vec2) := coefficient x • x

lemma coeff_pos (x : Vec2) : 0 ≤ coefficient x := by
  unfold coefficient
  split
  · norm_num
  · exact div_nonneg sp.le (norm_nonneg _)

lemma scale_min (x : Vec2) : coefficient x * ‖x‖ = min ‖x‖ s := by
  unfold coefficient
  split
  next h => rw [one_mul,min_eq_left h]
  next h => rw [div_mul_cancel₀ _ (sp.trans (lt_of_not_ge h)).ne',min_eq_right (le_of_not_ge h)]

lemma clip_on {x : Vec2} (h : ‖x‖ ≤ s) : clip x = x := by simp [clip,coefficient,h]

lemma clip_energy (x : Vec2) : inner ℝ (clip x) x = min ‖x‖ s * ‖x‖ := by
  rw [clip,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,scale_min]

lemma clip_nonneg (x y : Vec2) : 0 ≤ inner ℝ (clip x - clip y) (x-y) := by
  have hx : inner ℝ (clip x) y ≤ min ‖x‖ s * ‖y‖ := by
    rw [clip,real_inner_smul_left,← scale_min,mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (coeff_pos x)
  have hy : inner ℝ (clip y) x ≤ min ‖y‖ s * ‖x‖ := by
    rw [clip,real_inner_smul_left,← scale_min,mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (coeff_pos y)
  have mono : 0 ≤ (min ‖x‖ s - min ‖y‖ s) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (min_le_min h le_rfl))
        (sub_nonpos.mpr h)
    exact mul_nonneg (sub_nonneg.mpr (min_le_min h le_rfl)) (sub_nonneg.mpr h)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,clip_energy,clip_energy]
  linarith only [hx,hy,mono]

def edge (μ : ℝ) (q : Config) (i j : Fin 6) : ℝ :=
  mass μ i * mass μ j / ‖q i-q j‖^3 * inner ℝ (clip (q i) - clip (q j)) (q i-q j)

def cost (μ : ℝ) (q : Config) (i : Fin 6) :=
  mass μ i * (min ‖q i‖ s * ‖q i‖)

variable {μ : ℝ} {q : Config}

lemma edge_pos (hm : 0 < μ) (i j : Fin 6) : 0 ≤ edge μ q i j :=
  mul_nonneg (div_nonneg (mul_pos (mass_pos hm i) (mass_pos hm j)).le
    (pow_nonneg (norm_nonneg _) _)) (clip_nonneg ..)

lemma edge_inside {i j : Fin 6} (hi : ‖q i‖ ≤ s) (hj : ‖q j‖ ≤ s) :
    edge μ q i j = mass μ i * mass μ j / ‖q i-q j‖ := by
  rw [edge,clip_on hi,clip_on hj,real_inner_self_eq_norm_sq]
  by_cases h : ‖q i-q j‖ = 0
  · simp [h]
  field_simp

theorem disk_work (h : UnitForce μ q) :
    ∑ i, ∑ j, edge μ q i j = 2 * ∑ i, cost μ q i := by
  let f := fun i j => mass μ i * inner ℝ (clip (q i))
    ((mass μ j / ‖q j-q i‖^3) • (q j-q i))
  have sum : ∑ i, ∑ j, f i j = -(∑ i, cost μ q i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [← Finset.mul_sum,← inner_sum,h.2.2 i,real_inner_smul_right,clip_energy,cost]
    ring
  have pair (i j) : edge μ q i j = -(f i j + f j i) := by
    unfold f edge
    rw [inner_sub_left,real_inner_smul_right,real_inner_smul_right,norm_sub_rev (q j),
        ← neg_sub (q i) (q j),inner_neg_right]
    ring
  simp_rw [pair,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i),sum]
  ring

lemma disk_subset (hm : 0 < μ) (h : UnitForce μ q) (S : Finset (Fin 6)) :
    ∑ i ∈ S, ∑ j ∈ S, edge μ q i j ≤ 2 * ∑ i, cost μ q i := by
  rw [← disk_work h]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => edge_pos hm i j)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => Finset.sum_nonneg fun j _ => edge_pos hm i j

end
end Six.Disk
#print axioms Six.Disk.disk_work

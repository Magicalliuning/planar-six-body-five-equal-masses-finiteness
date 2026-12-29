import DiskCore
namespace Six.Disk
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset (Fin 6)} {μ : ℝ} {q : Config} {i : Fin 6}

lemma FourIn.light_last (_g : FourIn q S) (ne : i ≠ 5) (μ : ℝ) :
    mass μ i = 1 := by
  exact if_pos ((by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i ne)

lemma FourIn.cost_le (g : FourIn q S) (hm : 0 < μ) (ne : i ≠ 5) (ext : Sᶜ = {i,5}) :
    ∑ j, cost μ q j ≤ 4*s^2 + s*(‖q i‖ + μ*‖q 5‖) := by
  rw [← Finset.sum_add_sum_compl S,ext,Finset.sum_pair ne]
  have t : (∑ j ∈ S, cost μ q j) ≤ 4*s^2 := by
    apply le_trans _ g.sum_sq
    apply Finset.sum_le_sum
    intro j hj
    rw [cost,g.one μ hj,min_eq_left (g.small j hj),one_mul,sq]
  have a : cost μ q i ≤ s * ‖q i‖ := by
    rw [cost,g.light_last ne μ,one_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg _)
  have b : cost μ q 5 ≤ μ * (s * ‖q 5‖) := by
    rw [cost,last_mass]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg _)) hm.le
  linarith only [t,a,b]

lemma FourIn.outer_sum (g : FourIn q S) (h : UnitForce μ q)
    (ne : i ≠ 5) (ext : Sᶜ = {i,5}) : ‖q i + μ • q 5‖ = moment q S := by
  have z := h.2.1
  rw [← Finset.sum_add_sum_compl S,ext,Finset.sum_pair ne,g.light_last ne μ,one_smul,
    last_mass] at z
  have e := eq_neg_of_add_eq_zero_left z
  have t : (∑ j ∈ S, mass μ j • q j) = ∑ j ∈ S, q j :=
    Finset.sum_congr rfl fun j hj => by rw [g.one μ hj,one_smul]
  rw [t] at e
  unfold moment
  rw [e,norm_neg]

lemma FourIn.extra (g : FourIn q S) (hm : 0 < μ) (h : UnitForce μ q)
    (small : ‖q 5‖ ≤ s) :
    (∑ i ∈ S, ∑ j ∈ S, edge μ q i j) + 6*μ ≤ 2 * ∑ i, cost μ q i := by
  have bounds (j : Fin 6) (hj : j ∈ S) :
      3/4 * μ ≤ edge μ q j 5 ∧ 3/4 * μ ≤ edge μ q 5 j := by
    have ne : j ≠ 5 := by rintro rfl; exact g.light hj
    have dp := norm_sub_pos_iff.mpr (h.1.ne ne)
    have up : ‖q j - q 5‖ ≤ s + s := (norm_sub_le ..).trans (add_le_add (g.small j hj) small)
    have t : 3/4 * μ ≤ μ / ‖q j-q 5‖ := by
      rw [le_div_iff₀ dp]
      unfold s at up
      nlinarith only [mul_le_mul_of_nonneg_left up hm.le,hm]
    rw [edge_inside (g.small j hj) small,edge_inside small (g.small j hj),g.one μ hj,last_mass,
      norm_sub_rev (q 5),one_mul,mul_one]
    exact ⟨t,t⟩
  have sum₁ : (3:ℝ)*μ ≤ ∑ j ∈ S, edge μ q j 5 := by
    have t := Finset.sum_le_sum fun j hj => (bounds j hj).1
    rw [Finset.sum_const,g.card,nsmul_eq_mul] at t
    norm_num at t
    linarith
  have sum₂ : (3:ℝ)*μ ≤ ∑ j ∈ S, edge μ q 5 j := by
    have t := Finset.sum_le_sum fun j hj => (bounds j hj).2
    rw [Finset.sum_const,g.card,nsmul_eq_mul] at t
    norm_num at t
    linarith
  have t := disk_subset hm h (insert 5 S)
  simp only [Finset.sum_insert g.light,Finset.sum_add_distrib] at t
  linarith only [t,sum₁,sum₂,edge_pos (q := q) hm 5 5]

lemma FourIn.radius_large (g : FourIn q S) (hm : 0 < μ) (h : UnitForce μ q)
    (ne : i ≠ 5) (ext : Sᶜ = {i,5}) :
    3 < ‖q i‖ ∧ 4+μ < 5 * ‖q i‖ := by
  have le := g.cost_le hm ne ext
  have e := g.potential h.1 μ
  have aux := norm_sub_norm_le (μ • q 5) (-q i)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm,norm_neg,sub_neg_eq_add,add_comm,
    g.outer_sum h ne ext] at aux
  have H := e.trans (disk_subset hm h S)
  have r : 3 < ‖q i‖ := by
    unfold s at le H
    linarith only [H,le,aux,sq_nonneg (moment q S - 63/100)]
  refine ⟨r,?_⟩
  rcases le_total ‖q 5‖ s with hi|hi
  · have t := g.extra hm h hi
    unfold s at hi e le
    linarith only [t,e,le,mul_le_mul_of_nonneg_left hi hm.le,hm,sq_nonneg (moment q S)]
  · have ub := g.moment_le
    unfold s at hi ub
    linarith only [aux,ub,mul_le_mul_of_nonneg_left hi hm.le,r]

end
end Six.Disk
#print axioms Six.Disk.FourIn.radius_large

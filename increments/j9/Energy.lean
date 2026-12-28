import Scale

/-! Strict physical bound in Dr.Jo §1. We use a pointwise tangent inequality,
and the vanishing of the Gram determinant of three planar differences. -/
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ} {q : Config}

private lemma gram (x y z : Vec2) :
    inner ℝ x x * inner ℝ y y * inner ℝ z z +
    2 * inner ℝ x y * inner ℝ x z * inner ℝ y z =
    inner ℝ x x * inner ℝ y z ^ 2 + inner ℝ y y * inner ℝ x z ^ 2 +
    inner ℝ z z * inner ℝ x y ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

lemma some_unequal (hi : Function.Injective q) (a : ℝ) :
    ∃ i j, i ≠ j ∧ ‖q j - q i‖ ≠ a := by
  by_contra! h
  have orth (i j k l : Fin 6) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
      inner ℝ (q i - q j) (q k - q l) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have t (u v : Fin 6) (hne : u ≠ v) :
        a ^ 2 = ‖q u‖ ^ 2 - 2 * inner ℝ (q u) (q v) + ‖q v‖ ^ 2 := by
      rw [← norm_sub_sq_real, h v u hne.symm]
    linarith only [t i k hik, t i l hil, t j k hjk, t j l hjl]
  have H := gram (q 0 - q 1) (q 2 - q 3) (q 4 - q 5)
  rw [orth 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
      orth 0 1 4 5 (by decide) (by decide) (by decide) (by decide),
      orth 2 3 4 5 (by decide) (by decide) (by decide) (by decide)] at H
  have nz (i j : Fin 6) (hne : i ≠ j) : ‖q i - q j‖ ≠ 0 := (norm_sub_pos_iff.mpr (hi.ne hne)).ne'
  simp [nz 0 1 (by decide), nz 2 3 (by decide), nz 4 5 (by decide)] at H

lemma sum_mass (μ : ℝ) : ∑ i, mass μ i = 5 + μ := by
  norm_num [Fin.sum_univ_succ, mass]
  ring

lemma pair_inertia (hc : ∑ i, mass μ i • q i = 0) :
    ∑ i, ∑ j, mass μ i * mass μ j * ‖q j - q i‖ ^ 2 =
    2 * (5 + μ) * inertia μ q := by
  have row (i : Fin 6) :
      ∑ j, mass μ i * mass μ j * ‖q j - q i‖ ^ 2 =
      mass μ i * inertia μ q + (5 + μ) * (mass μ i * ‖q i‖ ^ 2) := by
    have z : ∑ j, mass μ j * inner ℝ (q j) (q i) = 0 := by
      simp_rw [← real_inner_smul_left, ← sum_inner, hc, inner_zero_left]
    calc
      _ = ∑ j, (mass μ i * (mass μ j * ‖q j‖ ^ 2) -
          2 * mass μ i * (mass μ j * inner ℝ (q j) (q i)) +
          mass μ j * (mass μ i * ‖q i‖ ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.sum_mul, sum_mass, z, mul_zero, sub_zero]
        rfl
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_mass]
  unfold inertia
  ring

private lemma edge_bound {a r m : ℝ} (ha : 0 < a) (hr : 0 < r) (hm : 0 < m) (hne : r ≠ a) :
    3 * a ^ 2 * m < m * r ^ 2 + 2 * a ^ 3 * (m / r) := by
  apply lt_of_mul_lt_mul_right _ hr.le
  rw [add_mul, mul_assoc (2 * a^3), div_mul_cancel₀ _ hr.ne']
  have h := mul_pos (mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (show 0 < r + 2 * a by positivity)
  linarith only [h]

lemma strict_energy (hm : 0 < μ) (hq : UnitForce μ q) {a : ℝ} (ha : 0 < a)
    (ha3 : a ^ 3 = 5 + μ) : 5 * (2 + μ) < inertia μ q * a := by
  let M := fun i j => mass μ i * mass μ j
  let r := fun i j => ‖q j - q i‖
  let A := fun i j => if i = j then 0 else M i j
  let B := fun i j => M i j * r i j ^ 2 + 2 * a ^ 3 * (M i j / r i j)
  have ma (i j : Fin 6) : 0 < M i j := mul_pos (mass_pos hm i) (mass_pos hm j)
  have strict (i j) (ne : i ≠ j) (neq : r i j ≠ a) : 3 * a^2 * A i j < B i j := by
    rw [show A i j = M i j from if_neg ne]
    exact edge_bound ha (norm_sub_pos_iff.mpr (hq.1.ne ne.symm)) (ma i j) neq
  have weak (i j) : 3 * a^2 * A i j ≤ B i j := by
    by_cases e : i = j
    · subst j
      simp [A, B, r]
    by_cases h : r i j = a
    · rw [show A i j = M i j from if_neg e]
      unfold B
      rw [h]
      apply le_of_eq
      field_simp
      ring
    exact (strict i j e h).le
  have gt : 3 * a^2 * (∑ i, ∑ j, A i j) < ∑ i, ∑ j, B i j := by
    simp_rw [Finset.mul_sum]
    obtain ⟨i,j,ne,neq⟩ := some_unequal hq.1 a
    refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => weak u v)
      ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ => weak i v)
        ⟨j, Finset.mem_univ _, strict i j ne neq⟩⟩
  have asum : ∑ i, ∑ j, A i j = 10 * (2 + μ) := by
    have row (i : Fin 6) : ∑ j, A i j = mass μ i * (5 + μ) - mass μ i * mass μ i := by
      have hh (j : Fin 6) : A i j = M i j - (if i = j then M i j else 0) := by
        unfold A
        split <;> simp
      simp_rw [hh]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ _)]
      unfold M
      rw [← Finset.mul_sum, sum_mass]
    simp_rw [row]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mass]
    norm_num [Fin.sum_univ_succ, mass]
    ring
  have usum : ∑ i, ∑ j, M i j / r i j = 2 * inertia μ q := by
    have h := virial hq.2.2
    unfold potential at h
    simp_rw [len_dist] at h
    unfold M r
    linarith only [h]
  have bsum : ∑ i, ∑ j, B i j = 6 * a ^ 3 * inertia μ q := by
    unfold B
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [usum, show ∑ i, ∑ j, M i j * r i j ^ 2 = _ from pair_inertia hq.2.1, ha3]
    ring
  rw [asum, bsum] at gt
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6 * a ^ 2 by positivity)
  linarith only [gt]

theorem energy_cube (hm : 0 < μ) (hq : UnitForce μ q) :
    (5 * (2 + μ)) ^ 3 < (5 + μ) * inertia μ q ^ 3 := by
  let a := (5 + μ) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have ha3 : a ^ 3 = 5 + μ := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have h := pow_lt_pow_left₀ (strict_energy hm hq ha ha3) (by positivity) (by decide : 3 ≠ 0)
  rw [mul_pow (inertia μ q), ha3, mul_comm (inertia μ q ^ 3)] at h
  exact h

end
end Six
#print axioms Six.energy_cube

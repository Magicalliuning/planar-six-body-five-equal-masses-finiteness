-- @jobiweiss, PR 394841, Apache 2.0.
-- https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R3.lean
-- Modified the statement import, spelled out the original conclusion
-- and exposed the pointwise rigidity lemma for restricted families.
import Statement
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R3 of Can six bodies with five equal masses rotate rigidly in infinitely many shapes?
-- Credit: @jobiweiss
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

-- Transport the equilibrium equations before pairing with the new positions.
private theorem work {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q) :
    ∃ W : ℝ, ∀ (r : Fin 6 → Vec2) (A : Vec2 ≃ₗ[ℝ] Vec2), (∀ i, A (q i) = r i) →
      (∑ i, mass μ i * ‖r i‖ ^ 2) = 1 →
      (∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖ ^ 3 * ‖r j - r i‖ ^ 2) = W := by
  obtain ⟨ω, _, hω⟩ := hq.2.2.2
  refine ⟨2 * ω ^ 2, ?_⟩
  intro r A hA hr
  let T := fun i j => mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
    inner ℝ (r j - r i) (r i)
  have row (i : Fin 6) : ∑ j, T i j = -(ω ^ 2) * (mass μ i * ‖r i‖ ^ 2) := by
    have force : ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (r j - r i) =
        -(ω ^ 2) • r i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simpa [map_sum, hA] using congrArg A (hω i)
    calc
      _ = mass μ i * inner ℝ (∑ j, (mass μ j / ‖q j - q i‖ ^ 3) • (r j - r i)) (r i) := by
        rw [sum_inner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [T]
        rw [real_inner_smul_left]
        ring
      _ = _ := by rw [force, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have total : ∑ i, ∑ j, T i j = -(ω ^ 2) := by
    simp_rw [row]
    rw [← Finset.mul_sum, hr, mul_one]
  have pair (i j : Fin 6) : mass μ i * mass μ j / ‖q j - q i‖ ^ 3 * ‖r j - r i‖ ^ 2 =
      -(T i j + T j i) := by
    dsimp [T]
    rw [norm_sub_rev (q i) (q j), norm_sub_sq_real, inner_sub_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (r i) (r j)]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [total, Finset.sum_comm, total]
  ring

private theorem strict {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hab : a < b) :
    0 < m / a ^ 3 * b ^ 2 - m / a ^ 3 * a ^ 2 +
      (m / b ^ 3 * a ^ 2 - m / b ^ 3 * b ^ 2) := by
  have h := mul_pos (mul_pos hm (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide : 2 ≠ 0))))
    (sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos ha 3)
      (pow_lt_pow_left₀ hab ha.le (by decide))))
  calc
    _ < m * (b ^ 2 - a ^ 2) * (1 / a ^ 3 - 1 / b ^ 3) := h
    _ = _ := by ring

theorem rigid {μ : ℝ} (hμ : 0 < μ) {q r : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (hr : IsCentralConfig μ r)
    (A : Vec2 ≃ₗ[ℝ] Vec2) (hA : ∀ i, A (q i) = r i) :
    squaredDistanceVector q = squaredDistanceVector r := by
  obtain ⟨u, hu⟩ := work hq
  obtain ⟨v, hv⟩ := work hr
  let C := fun (x y : Fin 6 → Vec2) i j =>
    mass μ i * mass μ j / ‖x j - x i‖ ^ 3 * ‖y j - y i‖ ^ 2
  let F := fun i j => C q r i j - C q q i j + (C r q i j - C r r i j)
  have zero : ∑ i, ∑ j, F i j = 0 := by
    dsimp [F, C]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hu r A hA hr.2.2.1, hu q (LinearEquiv.refl ℝ _) (fun _ => rfl) hq.2.2.1,
      hv q A.symm (fun i => by rw [← hA i, A.symm_apply_apply]) hq.2.2.1,
      hv r (LinearEquiv.refl ℝ _) (fun _ => rfl) hr.2.2.1]
    ring
  have mp (i : Fin 6) : 0 < mass μ i := by unfold mass; split <;> simp [hμ]
  have pos (i j : Fin 6) (hne : ‖q j - q i‖ ≠ ‖r j - r i‖) : 0 < F i j := by
    have hji : j ≠ i := by intro e; subst j; simp at hne
    have hm := mul_pos (mp i) (mp j)
    rcases lt_or_gt_of_ne hne with h | h
    · exact strict hm (norm_sub_pos_iff.mpr (hq.1.ne hji)) h
    · dsimp [F, C]
      rw [add_comm]
      exact strict hm (norm_sub_pos_iff.mpr (hr.1.ne hji)) h
  have nn (i j : Fin 6) : 0 ≤ F i j := by
    by_cases h : ‖q j - q i‖ = ‖r j - r i‖
    · simp [F, C, h]
    exact (pos i j h).le
  have rows := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => nn i j))).mp zero
  funext p
  let i := p.val.2
  let j := p.val.1
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp
    (rows i (Finset.mem_univ _)) j (Finset.mem_univ _)
  have eq : ‖q j - q i‖ = ‖r j - r i‖ := by
    by_contra h
    exact (pos i j h).ne' z
  exact congrArg (fun x : ℝ => x ^ 2) eq

def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
    ∀ q, IsCentralConfig μ q → q 5 = 0 →
      ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
    ∀ q, IsCentralConfig μ q → q 5 ≠ 0 →
      ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i

theorem main : H1 → H2 → ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  intro h₁ h₂ μ hμ
  obtain ⟨S, hs, hS⟩ := h₁ μ hμ
  obtain ⟨T, ht, hT⟩ := h₂ μ hμ
  let D := fun x : Fin 6 → Vec2 => {d : PairIdx → ℝ | ∃ q, IsCentralConfig μ q ∧
    d = squaredDistanceVector q ∧ ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i}
  have one (x : Fin 6 → Vec2) : (D x).Subsingleton := by
    rintro _ ⟨q, hq, rfl, A, ha⟩ _ ⟨r, hr, rfl, B, hb⟩
    apply rigid hμ hq hr (A.symm.trans B)
    intro i
    simp [← ha i, hb]
  have fin : (⋃ x ∈ S ∪ T, D x).Finite :=
    (hs.union ht).biUnion fun x _ => (one x).finite
  apply fin.subset
  rintro d ⟨q, hq, hd⟩
  by_cases h : q 5 = 0
  · obtain ⟨x, hx, A, ha⟩ := hS q hq h
    exact Set.mem_biUnion (Or.inl hx : x ∈ S ∪ T) ⟨q, hq, hd, A, ha⟩
  · obtain ⟨x, hx, A, ha⟩ := hT q hq h
    exact Set.mem_biUnion (Or.inr hx : x ∈ S ∪ T) ⟨q, hq, hd, A, ha⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3
#print axioms OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.rigid
#print axioms OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.main

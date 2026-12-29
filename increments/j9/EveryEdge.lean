import OneChord
/-! Any one of the fifteen labelled edges is enough. Each of the
two polynomial hypotheses of @TheBeems (#387806) gives a separate
equivalent form of the original target. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Polynomial

def values (μ : ℝ) (f : Config → ℝ) := {x | ∃ q, IsCentralConfig μ q ∧ f q = x}

theorem single_edge_iff (hm : 0 < μ) (i j : I) (ne : i ≠ j) :
    (distanceSet μ).Finite ↔ (values μ (fun q => ‖q i-q j‖^2)).Finite := by
  constructor
  · intro h
    apply (h.image (fun d => len d j i ^ 2)).subset
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,by simp only [len_dist]⟩
  · intro h
    have pullback (π : Equiv.Perm I) (p : π 5 = 5) :
        (values μ (fun q => ‖q (π i)-q (π j)‖^2)).Finite := by
      apply h.subset
      rintro _ ⟨q,hq,rfl⟩
      exact ⟨_,relabel_ordinary hq π p,rfl⟩
    by_cases ei : i = 5
    · have jn : j ≠ 5 := fun e => ne (ei.trans e.symm)
      have p : Equiv.swap (0:I) j 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) jn.symm
      have U := pullback _ p
      rw [ei,p,Equiv.swap_apply_right] at U
      simp_rw [show ∀ q : Config, ‖q 5-q 0‖ = ‖q 0-q 5‖ from fun _ => norm_sub_rev ..] at U
      exact (one_spoke_iff hm).mpr U
    by_cases ej : j = 5
    · have p : Equiv.swap (0:I) i 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ei)
      have U := pullback _ p
      rw [ej,p,Equiv.swap_apply_right] at U
      exact (one_spoke_iff hm).mpr U
    obtain ⟨π,p,p0,p1⟩ := move_ordinary_pair ei ej ne
    have fixed : π.symm 5 = 5 := π.symm_apply_eq.mpr p.symm
    have U := pullback _ fixed
    rw [← p0,← p1,π.symm_apply_apply,π.symm_apply_apply] at U
    exact (one_chord_iff hm).mpr U

theorem finite_polynomial {f : Config → ℝ} : (values μ f).Finite ↔
    ∃ P : Polynomial ℝ, P ≠ 0 ∧ ∀ q, IsCentralConfig μ q → P.eval (f q) = 0 := by
  classical
  constructor
  · intro h
    refine ⟨∏ r ∈ h.toFinset, (X - C r), Finset.prod_ne_zero_iff.mpr ?_,?_⟩
    · exact fun r _ => (monic_X_sub_C r).ne_zero
    · intro q hq
      have mem : f q ∈ h.toFinset := h.mem_toFinset.mpr ⟨q,hq,rfl⟩
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero mem (by simp)
  · rintro ⟨p,pn,h⟩
    apply (p.roots.toFinset.finite_toSet).subset
    rintro _ ⟨q,hq,rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots pn).mpr (h q hq))

theorem polynomial_edge_iff (hm : 0 < μ) (i j : I) (ne : i ≠ j) :
    (distanceSet μ).Finite ↔ ∃ P : Polynomial ℝ, P ≠ 0 ∧
      ∀ q, IsCentralConfig μ q → P.eval (‖q i-q j‖ ^ 2) = 0 :=
  (single_edge_iff hm i j ne).trans finite_polynomial

theorem target_iff_chord : (∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) ↔
    ∀ μ : ℝ, 0 < μ → ∃ P : Polynomial ℝ, P ≠ 0 ∧
      ∀ q, IsCentralConfig μ q → P.eval (‖q 0-q 1‖ ^ 2) = 0 :=
  ⟨fun h _ hm => (polynomial_edge_iff hm 0 1 (by decide)).mp (h _ hm),
   fun h _ hm => (polynomial_edge_iff hm 0 1 (by decide)).mpr (h _ hm)⟩

theorem target_iff_special : (∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) ↔
    ∀ μ : ℝ, 0 < μ → ∃ P : Polynomial ℝ, P ≠ 0 ∧
      ∀ q, IsCentralConfig μ q → P.eval (‖q 0-q 5‖ ^ 2) = 0 :=
  ⟨fun h _ hm => (polynomial_edge_iff hm 0 5 (by decide)).mp (h _ hm),
   fun h _ hm => (polynomial_edge_iff hm 0 5 (by decide)).mpr (h _ hm)⟩

end
end Six
#print axioms Six.single_edge_iff
#print axioms Six.polynomial_edge_iff
#print axioms Six.target_iff_chord
#print axioms Six.target_iff_special

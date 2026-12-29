import NonGlobalFourClosed
import TwoLowBox
/-! Combine `scale_alternatives_singleton_low` and `no_non_global_four`
(in both `z` and `w` orientations via planar reflection) to conclude
`Global V z a ∧ Global V w b` for every window and every `μ > 0`. -/
namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

private def reflect2 : Vec2 →ₗ[ℝ] Vec2 where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by
    ext i; fin_cases i
    · simp
    · simp; ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp

private lemma reflect2_norm (x : Vec2) : ‖reflect2 x‖ = ‖x‖ := by
  have hsq : ‖reflect2 x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [reflect2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [hsq, norm_nonneg (reflect2 x), norm_nonneg x]

private lemma reflect2_involutive (x : Vec2) : reflect2 (reflect2 x) = x := by
  ext i; fin_cases i <;> simp [reflect2]

private lemma reflect2_injective : Function.Injective reflect2 :=
  (Function.LeftInverse.injective reflect2_involutive)

private lemma planar_reflect_pos (x : Vec2) :
    planar Complex.I (reflect2 x) = planar (-Complex.I) x := by
  simp [planar, reflect2]

private lemma planar_reflect_neg (x : Vec2) :
    planar (-Complex.I) (reflect2 x) = planar Complex.I x := by
  simp [planar, reflect2]

private lemma inertia_reflect (μ : ℝ) (q : Config) :
    inertia μ (fun i => reflect2 (q i)) = inertia μ q := by
  unfold inertia
  exact Finset.sum_congr rfl fun i _ => by rw [reflect2_norm]

private lemma family_swap {μ : ℝ} {q : Config} {z w : Point} {u : Edges}
    (F : FamilyPoint μ q z w u) :
    FamilyPoint μ (fun i => reflect2 (q i)) w z u := by
  have hq' : UnitForce μ (fun i => reflect2 (q i)) := by
    refine ⟨reflect2_injective.comp F.physical.1, ?_, ?_⟩
    · have := congrArg reflect2 F.physical.2.1
      simpa only [map_sum, map_smul, map_zero] using this
    · intro i
      have := congrArg reflect2 (F.physical.2.2 i)
      simp only [map_sum, map_smul, map_sub] at this
      refine (Finset.sum_congr rfl fun j _ => ?_).trans this
      rw [← map_sub, reflect2_norm]
  have htr' : evals (fun i => reflect2 (q i)) w z u := by
    refine ⟨fun i => (F.trace.1 i).symm,
      fun i r h => by rw [reflect2_norm]; exact F.trace.2.1 i r (by rwa [mul_comm]),
      fun i j r h => by
        rw [← map_sub, reflect2_norm]
        exact F.trace.2.2.1 i j r h,
      fun i j r h => by
        rw [planar_reflect_pos, planar_reflect_pos]
        exact F.trace.2.2.2.2 i j r h,
      fun i j r h => by
        rw [planar_reflect_neg, planar_reflect_neg]
        exact F.trace.2.2.2.1 i j r h⟩
  have hin := inertia_reflect μ q
  exact ⟨hq', hin.symm ▸ F.eqs.swap, htr', hin.symm ▸ F.positive,
    hin.symm ▸ F.lower, hin.symm ▸ F.upper⟩

theorem window_global_both {μ : ℝ} {q : Config} {z w : Point} {u : Edges}
    {V : ValuationSubring K} {a b : V.ValueGroup}
    (F : FamilyPoint μ q z w u)
    (H : Window μ (inertia μ q) u z w V a b)
    (h5 : z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ)) :
    Global V z a ∧ Global V w b := by
  rcases scale_alternatives_singleton_low H F.positive F.lower with
    h | ⟨n, ⟨gz, cw, l, hl, zl, full⟩ | ⟨gw, cz, l, hl, wl, full⟩⟩
  · exact h
  · exact (no_non_global_four F H gz h5 n cw hl zl full).elim
  · have h5' : w 5 * z 5 ∉ V ∨ w 5 * z 5 = constC ((‖reflect2 (q 5)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, reflect2_norm]; exact h5
    have hwin' : Window μ (inertia μ (fun i => reflect2 (q i))) u w z V b a := by
      rw [inertia_reflect]; exact H.swap
    exact (no_non_global_four (family_swap F) hwin' gw h5'
      (by rwa [box_swap]) cz (by rwa [box_swap]) wl
      (fun s hs sl => full s (by rwa [box_swap] at hs) sl)).elim

end
end Six.Radial
#print axioms Six.Radial.window_global_both

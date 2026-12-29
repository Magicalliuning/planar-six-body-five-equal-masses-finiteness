import FiniteTrace
/-! Exact conclusions of the fixed-spoke steps of @minimumnz
(R1.H2.R1.H2) and @jobiweiss (R1.H2.R2.H2). The preceding result
also applies to collinear configurations, to μ ≥ 1 and to any hub. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Filter Topology

theorem chord_values :
    ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ r : Fin 6 → ℝ, ∃ C : Set ℝ, C.Finite ∧
      ∀ q : Fin 6 → Vec2, IsCentralConfig μ q →
        (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
        (∀ i, ‖q i - q 5‖ ^ 2 = r i) → ‖q 0 - q 1‖ ^ 2 ∈ C := by
  intro μ hm _ r
  exact ⟨_,pinned_chord hm 5 r,fun q hq _ h => ⟨q,hq,h,rfl⟩⟩

lemma local_of_finite {S : Set Config} {f : Config → ℝ}
    (hf : Continuous f) (h : (f '' S).Finite) (q : Config) :
    ∀ᶠ r in 𝓝[S] q, f r = f q := by
  have cl : IsClosed ((f '' S) \ {f q}) := (h.sdiff).isClosed
  have near : ∀ᶠ y in 𝓝 (f q), y ∉ ((f '' S) \ {f q}) :=
    cl.isOpen_compl.mem_nhds (by simp)
  have lim : Tendsto f (𝓝[S] q) (𝓝 (f q)) := hf.continuousWithinAt
  filter_upwards [lim.eventually near,self_mem_nhdsWithin] with r hn hr
  by_contra ne
  exact hn ⟨⟨r,hr,rfl⟩,ne⟩

theorem chord_locally_constant :
    ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ v : Fin 6 → ℝ,
      let S := {q | IsCentralConfig μ q ∧
        (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) ∧
        ∀ i, ‖q i - q 5‖ ^ 2 = v i}
      ∀ q ∈ S, ∀ᶠ r in 𝓝[S] q, ‖r 0 - r 1‖ ^ 2 = ‖q 0 - q 1‖ ^ 2 := by
  intro μ hm lt v S q _
  obtain ⟨C,hC,h⟩ := chord_values μ hm lt v
  apply local_of_finite (f := fun r => ‖r 0-r 1‖^2) (by fun_prop)
  exact hC.subset (by rintro _ ⟨r,⟨hr,h₁,h₂⟩,rfl⟩; exact h r hr h₁ h₂)

end
end Six
#print axioms Six.chord_values
#print axioms Six.chord_locally_constant

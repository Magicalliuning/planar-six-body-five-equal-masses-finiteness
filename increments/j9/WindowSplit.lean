import MassExceptions
/-! A single-label maximum at any radius pole. Two possibilities
remain. A crossing force is large, or both leading sums vanish and the
occupied cells obey a short list of constraints on the masses. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def Disrupted (V : ValuationSubring K) (u : Edges) (z w : Point) (a b : V.ValueGroup) :=
  ∃ i j, Active V u z w a b i j ∧ a*b ≤ V.valuation (u i j) ∧
    V.valuation (z i-z j) < a ∧
    max (V.valuation (w i)) (V.valuation (w j)) < V.valuation (force u w i j) ∧
    (∃ k, k ≠ i ∧ k ≠ j ∧ V.valuation (force u w i j) ≤ V.valuation (force u w i k)) ∧
    (∃ l, l ≠ j ∧ l ≠ i ∧ V.valuation (force u w i j) ≤ V.valuation (force u w j l))

structure Cells (μ : ℝ) (V : ValuationSubring K) (u : Edges) (z w : Point)
    (a b : V.ValueGroup) : Prop where
  left : Quiet V z w u a b
  right : Quiet V w z u b a
  rows : Centred μ V z w a b
  cols : Centred μ V w z b a
  four : 4 ≤ (corners V z w a b).card
  short : Few (corners V z w a b) (group V z w a b) ∨
    Few (corners V w z b a) (group V w z b a)
  grid : μ ≠ 1 → ∀ i ∈ corners V z w a b, ∃ A B C D, Profile μ (corners V z w a b) i A B C D
  special : 5 ∈ corners V z w a b → Exceptional μ
  usual : ¬Exceptional μ → 5 ∉ corners V z w a b ∧ (corners V z w a b).card = 4

lemma Window.disrupt (H : Window μ c u z w V a b) (n : ¬Quiet V z w u a b) :
    Disrupted V u z w a b := by
  obtain ⟨i,j,g⟩ := fails_quiet.mp n
  exact ⟨i,j,g,g.inverse H,g.tiny H,g.strong H,g.neighbors H⟩

theorem Window.split (H : Window μ c u z w V a b) :
    Disrupted V u z w a b ∨ Disrupted V u w z b a ∨ Cells μ V u z w a b := by
  by_cases p : Quiet V z w u a b
  · by_cases q : Quiet V w z u b a
    · have C := H.centred p
      have D := H.swap.centred q
      have special (h5 : (5:I) ∈ corners V z w a b) : Exceptional μ := by
        by_cases one : μ = 1
        · exact .inr (.inr (.inl one))
        obtain ⟨_,_,_,_,P⟩ := H.profile C D one h5
        exact P.special H.hm
      refine .inr (.inr ⟨p,q,C,D,H.four C D,H.short_side C D,
        fun ne _ hi => H.profile C D ne hi,special,?_⟩)
      intro reg
      have miss : (5:I) ∉ corners V z w a b := fun h5 => reg (special h5)
      have ne : μ ≠ 1 := fun e => reg (.inr (.inr (.inl e)))
      obtain ⟨i,hi⟩ := H.corner
      obtain ⟨_,_,_,_,P⟩ := H.profile C D ne hi
      exact ⟨miss,P.ordinary_four miss⟩
    exact .inr (.inl (H.swap.disrupt q))
  exact .inl (H.disrupt p)

theorem pole_window (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, ∃ (V : ValuationSubring K) (a b : V.ValueGroup),
      FamilyPoint μ q z w u ∧ PhysicalSigns u ∧
      Window μ (inertia μ q) u z w V a b ∧
      (z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖^2 : ℝ) : ℂ)) ∧
      ¬Covered V z w u ∧ ¬Covered V w z u ∧
      (Disrupted V u z w a b ∨ Disrupted V u w z b a ∨ Cells μ V u z w a b) := by
  obtain ⟨q,z,w,u,F,hs,V,hv,⟨i,p⟩,special,h₁,h₂⟩ := radial_only hm hi
  obtain ⟨a,b,H⟩ := window_exists hm hv F.eqs p
  exact ⟨q,z,w,u,V,a,b,F,hs,H,special,h₁,h₂,H.split⟩

end
end Six.Radial
#print axioms Six.Radial.Window.split
#print axioms Six.Radial.pole_window

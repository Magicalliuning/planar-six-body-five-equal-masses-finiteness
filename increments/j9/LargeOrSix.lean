import SixCorners
/-! Every quiet maximum has six corner labels. In particular, a pole
with one bounded squared radius cannot be quiet, even in the remaining
four mass cases. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def AllSix (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :=
  ∀ i, V.valuation (z i) = a ∧ V.valuation (w i) = b

theorem Window.all_or_disrupted (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) :
    Disrupted V u z w a b ∨ Disrupted V u w z b a ∨
    (Cells μ V u z w a b ∧ Remaining μ ∧ AllSix V z w a b) := by
  refine H.split.imp_right fun g => g.imp_right fun C =>
    ⟨C,C.remaining H hc strict,fun i => corner_iff.mp ?_⟩
  rw [C.all H hc strict]
  exact Finset.mem_univ _

theorem new_dominance (hm : 0 < μ) (hv : underC V) (E : Equations μ c u z w)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) (p : z i*w i ∉ V) :
    (∃ k l, k ≠ l ∧ ∀ j, V.valuation (z j*w j) ≤ V.valuation (u k l)) ∨
    (Remaining μ ∧ ∀ j, V.valuation (z j*w j) = V.valuation (z i*w i)) := by
  obtain ⟨a,b,H⟩ := window_exists hm hv E p
  have all (j) : V.valuation (z j*w j) ≤ a*b := by rw [map_mul]; exact H.bound j
  rcases H.all_or_disrupted hc strict with ⟨k,l,g,t,_⟩|⟨k,l,g,t,_⟩|⟨_,e,h⟩
  · exact .inl ⟨k,l,g.distinct H,fun j => (all j).trans t⟩
  · rw [mul_comm b] at t
    exact .inl ⟨k,l,g.distinct H.swap,fun j => (all j).trans t⟩
  · exact .inr ⟨e,fun j => by rw [map_mul,map_mul,(h j).1,(h j).2,(h i).1,(h i).2]⟩

theorem any_counterexample (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, ∃ (V : ValuationSubring K) (a b : V.ValueGroup),
      FamilyPoint μ q z w u ∧ PhysicalSigns u ∧
      Window μ (inertia μ q) u z w V a b ∧
      (z 5*w 5 ∉ V ∨ z 5*w 5 = constC ((‖q 5‖^2 : ℝ) : ℂ)) ∧
      ¬Covered V z w u ∧ ¬Covered V w z u ∧
      (Disrupted V u z w a b ∨ Disrupted V u w z b a ∨
        (Cells μ V u z w a b ∧ Remaining μ ∧ AllSix V z w a b)) := by
  obtain ⟨q,z,w,u,V,a,b,F,hs,H,h₅,g,g',_⟩ := pole_window hm hi
  exact ⟨q,z,w,u,V,a,b,F,hs,H,h₅,g,g',H.all_or_disrupted F.positive F.lower⟩

end
end Six.Radial
#print axioms Six.Radial.new_dominance
#print axioms Six.Radial.any_counterexample

import OrdinaryRectangle
/-! At a quiet maximum the special label itself attains the maximum
squared radius, including at equal masses. Outside six named values,
some inverse distance dominates every unbounded squared radius. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma two_if_missing (C : Centred μ V z w a b) (H : Window μ c u z w V a b)
    (ns : (5:I) ∉ corners V z w a b) :
    Few (corners V z w a b) (group V z w a b) := by
  by_contra wide
  obtain ⟨i,hi⟩ := H.corner
  exact ns (by rw [((C.partition H).binary wide hi).2]; simp)

theorem Cells.special_max (C : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) :
    V.valuation (z 5*w 5) = a*b := by
  have h : (5:I) ∈ corners V z w a b := by
    by_contra ns
    obtain ⟨i,hi⟩ := H.corner
    obtain ⟨_,_,_,_,P⟩ := H.profile_of_few C.rows C.cols (two_if_missing C.rows H ns)
      (two_if_missing C.cols H.swap (by rwa [corners_swap V z w])) hi
    exact no_ordinary_rectangle H C (P.ordinary_four ns) ns hc strict
  rw [map_mul,(corner_iff.mp h).1,(corner_iff.mp h).2]

theorem Window.alternatives (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) :
    Disrupted V u z w a b ∨ Disrupted V u w z b a ∨
      (Cells μ V u z w a b ∧ Exceptional μ ∧ V.valuation (z 5*w 5) = a*b) :=
  H.split.imp_right (fun h => h.imp_right fun C =>
    ⟨C,C.exceptional H hc strict,C.special_max H hc strict⟩)

theorem dominance (hm : 0 < μ) (hv : underC V) (E : Equations μ c u z w)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3)
    (p : z i*w i ∉ V) :
    (∃ k l, k ≠ l ∧ ∀ j, V.valuation (z j*w j) ≤ V.valuation (u k l)) ∨
    (Exceptional μ ∧ ∀ j, V.valuation (z j*w j) ≤ V.valuation (z 5*w 5)) := by
  obtain ⟨a,b,H⟩ := window_exists hm hv E p
  have all (j) : V.valuation (z j*w j) ≤ a*b := by rw [map_mul]; exact H.bound j
  rcases H.alternatives hc strict with ⟨k,l,g,t,_⟩|⟨k,l,g,t,_⟩|⟨_,e,eq⟩
  · exact .inl ⟨k,l,g.distinct H,fun j => (all j).trans t⟩
  · rw [mul_comm b] at t
    exact .inl ⟨k,l,g.distinct H.swap,fun j => (all j).trans t⟩
  · exact .inr ⟨e,fun j => (all j).trans_eq eq.symm⟩

theorem forced_crossing (hm : 0 < μ) (hi : (distanceSet μ).Infinite)
    (ne : ¬Exceptional μ) :
    ∃ q z w u, ∃ (V : ValuationSubring K) (a b : V.ValueGroup),
      FamilyPoint μ q z w u ∧ PhysicalSigns u ∧
      Window μ (inertia μ q) u z w V a b ∧
      (z 5*w 5 ∉ V ∨ z 5*w 5 = constC ((‖q 5‖^2 : ℝ) : ℂ)) ∧
      ¬Covered V z w u ∧ ¬Covered V w z u ∧
      (Disrupted V u z w a b ∨ Disrupted V u w z b a) := by
  obtain ⟨q,z,w,u,V,a,b,F,hs,H,h₅,g,g',alt⟩ := pole_window hm hi
  refine ⟨q,z,w,u,V,a,b,F,hs,H,h₅,g,g',?_⟩
  exact alt.imp_right fun h =>
    h.resolve_right fun C => ne (C.exceptional H F.positive F.lower)

end
end Six.Radial
#print axioms Six.Radial.Cells.special_max
#print axioms Six.Radial.dominance
#print axioms Six.Radial.forced_crossing

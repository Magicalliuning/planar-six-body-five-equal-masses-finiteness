import HubSteps
/-! A fixed-radius family has finite labelled shape set, even when
other predicates are imposed. It suffices to control the five ordinary
squared radii, since the total moment is fixed. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma FamilyPoint.levels {μ : ℝ} {q : Config} {z w : Point} {u : Edges}
    (F : FamilyPoint μ q z w u) (hm : 0 < μ) (hs : PhysicalSigns u)
    (r : radii q z w) (hv : underC V) (hi : q i ≠ 0) (hj : q j ≠ 0) :
    V.valuation (z i) = V.valuation (z j) := by
  by_cases off : ∀ a, q a ≠ 0
  · by_contra ne
    obtain ⟨a,b,B⟩ := two_four hm F r off hv ne
    have s : Setting μ q z w u := ⟨hm,F,r,off⟩
    exact s.graph.elim (no_matching s hs ⟨a,b,V,hv,B⟩) (fun star => s.no_star star.2)
  push Not at off
  obtain ⟨o,ho⟩ := off
  have D := Center.of_point hm F r ho
  have hio : i ≠ o := by rintro rfl; contradiction
  have hjo : j ≠ o := by rintro rfl; contradiction
  exact le_antisymm (le_of_not_gt (Center.no_separation D hv hjo hio))
    (le_of_not_gt (Center.no_separation D hv hio hjo))

lemma FamilyPoint.fixed_of_radii (F : FamilyPoint μ q z w u) (hm : 0 < μ)
    (hs : PhysicalSigns u) (f : ∀ i, i ≠ 5 → Fixed (z i*w i)) (i j : I) :
    Fixed ((z i-z j)*(w i-w j)) := by
  have all (k : I) : Fixed (z k*w k) := by
    by_cases e : k = 5
    · rw [e]; exact F.eqs.last_fixed hm f
    · exact f k e
  have r : radii q z w := fun k => radii_of_fixed F.trace (all k)
  by_cases hi : q i = 0
  · have e := (center_iff F.trace r i).mpr hi
    rw [e,(F.trace.1 i).mp e,zero_sub,zero_sub,neg_mul_neg]
    exact all j
  by_cases hj : q j = 0
  · have e := (center_iff F.trace r j).mpr hj
    rw [e,(F.trace.1 j).mp e,sub_zero,sub_zero]
    exact all i
  have zi := mt (center_iff F.trace r i).mp hi
  have zj := mt (center_iff F.trace r j).mp hj
  have ratio (k l : I) (hk : q k ≠ 0) (hl : q l ≠ 0) : Fixed (z k/z l) := by
    rw [fixed_iff_bounded]
    intro v hv
    rw [← v.valuation_le_one_iff,v.valuation.map_div,
      div_le_one₀ (v.valuation.pos_iff.mpr (mt (center_iff F.trace r l).mp hl))]
    exact (F.levels hm hs r hv hk hl).le
  have id : (z i-z j)*(w i-w j) = (z i*w i + z j*w j) -
      ((z i/z j)*(z j*w j) + (z j/z i)*(z i*w i)) := by field_simp; ring
  rw [id]
  exact fix_sub (fix_add (all i) (all j))
    (fix_add (fix_mul (ratio _ _ hi hj) (all j)) (fix_mul (ratio _ _ hj hi) (all i)))

theorem fixed_radii_finite (hm : 0 < μ) (P : Config → Prop)
    (fin : ∀ i : I, i ≠ 5 → {r | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q i‖^2 = r}.Finite) :
    (restrictedDistances μ P).Finite := by
  apply finite_of_trace hm P
  intro Q hq hp q F s
  apply F.fixed_of_radii hm (invdist_signs _)
  intro i hi
  rw [norm_lift hq,s]
  exact fix_mul (show Fixed (constC (inertia μ q)) from ⟨_,rfl⟩)
    (finite_constantR (fin i hi) (f := fun n => ‖Q n i‖^2)
      (fun n => ⟨_,hq n,hp n,rfl⟩))

end
end Six
#print axioms Six.FamilyPoint.fixed_of_radii
#print axioms Six.fixed_radii_finite

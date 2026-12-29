import BinaryGraph
/-! At a matching the two mass-weighted sums on each participating edge
are identically zero in the field, not just small at its binary places. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {i j : I}

lemma Setting.isolated_zero (s : Setting μ q z w u) (mt : Matching z)
    (e : Edge z i j) : weightFn μ z w i j = 0 := by
  by_contra nz
  obtain ⟨V,hv,ni,_,_,sep⟩ := s.escape e (a := i) (b := j) (c := i) (d := j)
    (mul_ne_zero (mul_ne_zero nz nz) nz)
  have ne := sep.elim id (fun h => h.elim id id)
  rcases s.split hv ne with ⟨k,B⟩ | ⟨k,B⟩
  · have eq := mt i k j ⟨V,hv,B⟩ e
    exact ni (eq ▸ B)
  · have eq := mt j k i ⟨V,hv,B⟩ e.symm
    exact ni (eq ▸ B.symm)

theorem Setting.isolated (s : Setting μ q z w u) (mt : Matching z) (e : Edge z i j) :
    lin μ z i j = 0 ∧ lin μ w i j = 0 := by
  have eq := e.alignment s.hm s.F s.rad s.off
  have z₀ : z j ≠ 0 := fun h => s.off j ((center_iff s.F.trace s.rad j).mp h)
  have w₀ : w i ≠ 0 := fun h => s.off i ((center_iff s.F.trace s.rad i).mp ((s.F.trace.1 i).mpr h))
  have m₀ (l : I) : m μ l ≠ 0 :=
    (map_ne_zero constC).mpr (Complex.ofReal_ne_zero.mpr (mass_pos s.hm l).ne')
  rcases mul_eq_zero.mp (s.isolated_zero mt e) with hz|hw
  · rw [hz,zero_mul] at eq
    exact ⟨hz,(mul_eq_zero.mp eq.symm).resolve_right (mul_ne_zero (m₀ _) z₀)⟩
  · rw [hw,zero_mul] at eq
    exact ⟨(mul_eq_zero.mp eq).resolve_right (mul_ne_zero (m₀ _) w₀),hw⟩

/-- All members outside the graph have constant ratios. -/
lemma Setting.ratio_fixed (s : Setting μ q z w u) (hi : ∀ a, ¬ Edge z i a)
    (hj : ∀ a, ¬ Edge z j a) : Fixed (z i / z j) ∧ Fixed (w i / w j) := by
  have eq (V : ValuationSubring K) (hv : underC V) : V.valuation (z i) = V.valuation (z j) := by
    by_contra ne
    rcases s.split hv ne with ⟨a,B⟩|⟨a,B⟩
    · exact hi a ⟨V,hv,B⟩
    · exact hj a ⟨V,hv,B⟩
  constructor
  · apply (fixed_iff_bounded _).mpr
    intro V hv
    rw [← V.valuation_le_one_iff,V.valuation.map_div,eq V hv,
      div_self (s.units hv |>.left j).ne']
  · apply (fixed_iff_bounded _).mpr
    intro V hv
    have t := s.units hv
    rw [← V.valuation_le_one_iff,V.valuation.map_div,t.rev,t.rev,eq V hv,
      div_self (inv_ne_zero (t.left j).ne')]

theorem angular_graph (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (A : AngularCase q z w) (off : ∀ k, q k ≠ 0) :
    (∃ i j, Edge z i j) ∧
    ((Matching z ∧ ∀ i j, Edge z i j → lin μ z i j = 0 ∧ lin μ w i j = 0) ∨
      (1 < μ ∧ Star z)) := by
  let s : Setting μ q z w u := ⟨hm,F,A.1,off⟩
  obtain ⟨v,hv,_,a,b,_,_,lt⟩ := A.2
  obtain ⟨i,j,B⟩ := two_four hm F A.1 off hv lt.ne
  exact ⟨⟨i,j,v,hv,B⟩,s.graph.imp_left fun h => ⟨h,fun _ _ => s.isolated h⟩⟩

end
end Six.Angle
#print axioms Six.Angle.angular_graph

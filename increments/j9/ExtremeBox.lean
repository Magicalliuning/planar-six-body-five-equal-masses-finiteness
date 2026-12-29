import BoundingBox
/-! Every nonempty collection above a coordinate threshold contains
at least two labels by the mass-centre equation. Thus at least one
selected scale is a global coordinate maximum. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def Above (V : ValuationSubring K) (z : Point) (a : V.ValueGroup) :=
  Finset.univ.filter fun i => a < V.valuation (z i)

@[simp] lemma above_iff : i ∈ Above V z a ↔ a < V.valuation (z i) := by simp [Above]

def Global (V : ValuationSubring K) (z : Point) (a : V.ValueGroup) :=
  ∀ i, V.valuation (z i) ≤ a

lemma above_two (hm : 0 < μ) (hv : underC V) (E : Equations μ c u z w)
    (n : ¬Global V z a) : 2 ≤ (Above V z a).card := by
  unfold Global at n
  push Not at n
  obtain ⟨i,hi⟩ := n
  by_contra! le
  have single : (Above V z a).card ≤ 1 := by omega
  have sm : V.valuation (∑ t ∈ Finset.univ.erase i, m μ t*z t) ≤ a := by
    apply V.valuation.map_sum_le
    intro j hj
    rw [map_mul,mval hv hm,one_mul]
    exact le_of_not_gt fun h => (Finset.mem_erase.mp hj).1
      (Finset.card_le_one.mp single j (above_iff.mpr h) i (above_iff.mpr hi))
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),E.left.1,zero_sub,
    V.valuation.map_neg,map_mul,mval hv hm,one_mul] at sm
  exact hi.not_ge sm

lemma Window.cover_box (H : Window μ c u z w V a b) :
    (box V z w a b).card + ((Above V z a).card+(Above V w b).card) = 6 := by
  have e : Above V z a ∪ Above V w b = (box V z w a b)ᶜ := by
    ext i
    simp only [Finset.mem_union,above_iff,Finset.mem_compl,box_mem]
    exact (not_and_or.trans (or_congr not_le not_le)).symm
  have dis : Disjoint (Above V z a) (Above V w b) :=
    Finset.disjoint_left.mpr fun _ x y =>
      (above_iff.mp y).not_ge (H.cross_cap (above_iff.mp x)).le
  rw [← Finset.card_union_of_disjoint dis,e,Finset.card_add_card_compl]
  decide

theorem Window.global (H : Window μ c u z w V a b) :
    Global V z a ∨ Global V w b := by
  by_contra! bad
  have p := above_two H.hm H.hv H.E bad.1
  have q := above_two H.hm H.hv H.E.swap bad.2
  have c := H.cover_box
  have n := H.box_three
  omega

lemma Window.outside_small (H : Window μ c u z w V a b)
    (G : Global V z a) (hi : V.valuation (z i) = a) (out : j ∉ box V z w a b) :
    V.valuation (force u z i j) < a ∧ V.valuation (force u w i j) < b := by
  have high : b < V.valuation (w j) := lt_of_not_ge fun q =>
    out (box_mem.mpr ⟨G _,q⟩)
  have wz := H.swap.cross_cap high
  have low : V.valuation (w i) ≤ b := H.swap.cap hi
  have dz : a ≤ V.valuation (z i-z j) :=
    ((V.valuation.map_sub_eq_of_lt_left (wz.trans_eq hi.symm)).trans hi).ge
  have dw : b ≤ V.valuation (w i-w j) :=
    high.le.trans_eq (V.valuation.map_sub_eq_of_lt_right (low.trans_lt high)).symm
  refine ⟨(H.far_force dz dw).trans ?_,(H.swap.far_force dw dz).trans ?_⟩
  · apply lt_of_mul_lt_mul_right _ H.bp.le
    rw [inv_mul_cancel₀ H.bp.ne']; exact H.large
  · apply lt_of_mul_lt_mul_left _ H.ap.le
    rw [mul_inv_cancel₀ H.ap.ne']; exact H.large

lemma Window.high_here (H : Window μ c u z w V a b)
    (hi : V.valuation (z i) = a) : i ∈ box V z w a b :=
  box_mem.mpr ⟨hi.le,H.swap.cap hi⟩

theorem Window.balanced_or_small (H : Window μ c u z w V a b) :
    (Global V z a ∧ Global V w b) ∨
    ((box V z w a b).card = 3 ∨ (box V z w a b).card = 4) := by
  have n := H.box_three
  have c := H.cover_box
  by_cases both : Global V z a ∧ Global V w b
  · exact .inl both
  right
  rcases not_and_or.mp both with h|h
  · have t := above_two H.hm H.hv H.E h
    omega
  · have t := above_two H.hm H.hv H.E.swap h
    omega

end
end Six.Radial
#print axioms Six.Radial.Window.global
#print axioms Six.Radial.Window.balanced_or_small

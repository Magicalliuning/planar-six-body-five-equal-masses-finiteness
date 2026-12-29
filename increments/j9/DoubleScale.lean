import NoTriple
/-! Opposite doubled cells. Each internal edge has exactly the
coordinate force scale in both columns, and its inverse distance has
fourth power equal in valuation to the maximal squared radius. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

lemma DoubleRow.faint (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (lt : V.valuation (force u z i j) < a) :
    V.valuation (w i-w k) ≤ a⁻¹ := by
  have sole : Solo V u z a i k := by
    intro l _ lk
    by_cases e : l = j
    · rwa [e]
    · exact g.low Q H.ap e lk
  have ne := gap_ne H.ap g.far
  have peak := sole.error H.E H.hm H.hv H.ap ne
  have e := V.valuation.map_sub_eq_of_lt_left
    (peak.trans_eq (corner_iff.mp g.first).1.symm)
  rw [sub_sub_cancel,map_mul,mval H.hv H.hm,one_mul,(corner_iff.mp g.first).1] at e
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  apply le_of_mul_le_mul_left _ H.ap
  rw [mul_inv_cancel₀ H.ap.ne',← e,← map_mul,L.work i k ne]
  exact g.link H Q

theorem DoubleRow.strong (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) : V.valuation (force u z i j) = a := by
  apply (g.bounded H Q).eq_of_not_lt
  intro lt
  have s := V.valuation.map_sub_le (g.faint H Q lt)
    (g.flip.faint H Q (by rw [force_flip H.E V i j]; exact lt))
  rw [sub_sub_sub_cancel_right] at s
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  apply (g.pole H Q).not_ge
  rw [← L.work i j g.ne,map_mul]
  exact (mul_le_mul lt.le s zero_le zero_le).trans_eq (mul_inv_cancel₀ H.ap.ne')

theorem DoubleRow.gap_w (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) :
    a * V.valuation (w i-w j) = V.valuation (u i j) := by
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  rw [← g.strong H Q,← map_mul,L.work i j g.ne]

structure DoubleCell (V : ValuationSubring K) (z w : Point)
    (a b : V.ValueGroup) (i j x y : I) : Prop where
  hor : DoubleRow V z w a b i j x
  ver : DoubleRow V w z b a i j y
  i5 : i ≠ 5
  j5 : j ≠ 5

lemma DoubleCell.flip (g : DoubleCell V z w a b i j x y) :
    DoubleCell V z w a b j i x y := ⟨g.hor.flip,g.ver.flip,g.j5,g.i5⟩

lemma DoubleCell.swap (g : DoubleCell V z w a b i j x y) :
    DoubleCell V w z b a i j y x := ⟨g.ver,g.hor,g.i5,g.j5⟩

lemma DoubleCell.fourth (g : DoubleCell V z w a b i j x y) (H : Window μ c u z w V a b)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a) :
    V.valuation (u i j)^4 = a*b := by
  rw [← map_pow,← Triangle.product H.E g.hor.ne,map_mul,g.hor.strong H P,g.ver.strong H.swap Q]

lemma DoubleCell.far_link (g : DoubleCell V z w a b i j x y)
    (H : Window μ c u z w V a b) (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    {s : I} (si : s ≠ i) (sj : s ≠ j) : V.valuation (u i s) ≤ 1 := by
  by_cases sx : s = x
  · subst s; exact g.hor.link H P
  by_cases sy : s = y
  · subst s; exact g.ver.link H.swap Q
  have dw : b ≤ V.valuation (w i-w s) := by
    rw [V.valuation.map_sub_swap]
    exact le_of_not_gt fun t =>
      (show s ∉ fibre V w b i by simp [g.hor.row,si,sj,sx]) (fibre_iff.mpr t)
  have dz : a ≤ V.valuation (z i-z s) := by
    rw [V.valuation.map_sub_swap]
    exact le_of_not_gt fun t =>
      (show s ∉ fibre V z a i by simp [g.ver.row,si,sj,sy]) (fibre_iff.mpr t)
  exact (small_inv H dz dw).le

end
end Six.Radial
#print axioms Six.Radial.DoubleCell.fourth

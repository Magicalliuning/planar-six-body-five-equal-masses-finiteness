import DoubleLink
/-! One additional order in the force and position comparisons.
The exterior link that is subleading in the ordinary valuation is
small enough even after multiplication by the internal inverse. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

open Center
variable {d : V.ValueGroup}

lemma DoubleRow.position (g : DoubleRow V z w a b i j x) (H : Window μ c u z w V a b)
    (P : Quiet V z w u a b) (du : V.valuation (u i j) = d) (four : d^4 = a*b) :
    Fine V d b (w i) (w x) := by
  have big := (g.pole H P).trans_eq du
  have good {i j} (s : DoubleRow V z w a b i j x)
      (e : V.valuation (u i x) = 1) : Fine V d b (w i) (w x) := by
    have h := metric H.E V (gap_ne H.ap s.far)
    rw [e,one_pow,one_mul,s.far] at h
    exact scale_gap big four (h.trans_le big.le)
  rcases g.faint_alternative H P with f|f
  · exact Fine.trans (scale_gap big four ((g.gap_w H P).trans du).le)
      (good g.flip (g.live H P f))
  · exact good g (g.flip.live H P f)

lemma DoubleCell.precise (g : DoubleCell V z w a b i j x y)
    (H : Window μ c u z w V a b) (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (weak : Faint V u i j x) (du : V.valuation (u i j) = d) :
    Fine V d a (z i) (force u z i j) := by
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have large := g.hor.pole H P
  have dp := zero_lt_one.trans large
  have four := g.fourth H P Q
  let f := fun t => m μ t*force u z i t
  have eq : z i - force u z i j = ∑ t ∈ Finset.univ.erase j, f t := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),show (∑ t, f t) = z i from L.row i,
      show f j = force u z i j by simp [f,m,ordinary μ g.j5]]
  unfold Fine
  rw [eq,← du,← lt_div_iff₀ dp]
  apply smallSum (div_pos H.ap dp)
  intro t ht
  unfold f
  rw [map_mul,mval H.hv H.hm,one_mul,lt_div_iff₀ dp]
  have tj := (Finset.mem_erase.mp ht).1
  by_cases ti : t = i
  · simpa [force,ti] using H.ap
  by_cases tx : t = x
  · subst t
    rw [force,map_mul,map_pow,g.hor.far,mul_right_comm]
    exact mul_lt_of_lt_one_left H.ap (weak.fine large)
  have far : b ≤ V.valuation (w i-w t) := by
    rw [V.valuation.map_sub_swap]
    exact le_of_not_gt fun h => (show t ∉ fibre V w b i by
      simp [g.hor.row,ti,tj,tx]) (fibre_iff.mpr h)
  have one : V.valuation (force u z i t)*b ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left far zero_le).trans
    rw [← map_mul,L.work i t (Ne.symm ti)]
    exact g.far_link H P Q ti tj
  apply lt_of_mul_lt_mul_right _ H.bp.le
  rw [mul_right_comm _ _ b,← four]
  exact (mul_le_of_le_one_left zero_le one).trans_lt (by
    simpa only [pow_one] using pow_lt_pow_right₀ large (by decide : 1 < 4))

lemma DoubleCell.square_force (g : DoubleCell V z w a b i j x y)
    (H : Window μ c u z w V a b) (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (du : V.valuation (u i j) = d) :
    Fine V d (a^2) (force u z i j ^ 2) (z i^2) := by
  have zi := (corner_iff.mp g.hor.first).1
  have pp := g.hor.strong H P
  rcases g.hor.faint_alternative H P with h|h
  · exact (g.precise H P Q h du).symm.square H.ap pp.le zi.le
  have f := g.flip.precise H P Q h ((congrArg V.valuation (H.E.symm j i)).trans du)
  have near : Fine V d a (z i) (z j) :=
    scale_gap ((g.hor.pole H P).trans_eq du) (by rw [← du,mul_comm b,g.fourth H P Q])
      ((g.ver.gap_w H.swap Q).trans du).le
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have e := (near.trans f).square H.ap zi.le (g.hor.flip.strong H P).le
  rw [L.flip j i,neg_sq] at e
  exact e.symm

lemma DoubleCell.eighth (g : DoubleCell V z w a b i j x y)
    (H : Window μ c u z w V a b) (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (du : V.valuation (u i j) = d) :
    Fine V d ((a*b)^2) (u i j^8) ((z i*w i)^2) := by
  have e := (g.square_force H P Q du).mul (g.swap.square_force H.swap Q P du)
    (pow_pos H.ap 2) (pow_pos H.bp 2)
    (by rw [map_pow,(corner_iff.mp g.hor.first).1])
    (by rw [map_pow,g.ver.strong H.swap Q])
  rw [← mul_pow,← mul_pow,← mul_pow,Triangle.product H.E g.hor.ne,← pow_mul] at e
  exact e

end
end Six.Radial
#print axioms Six.Radial.DoubleCell.eighth

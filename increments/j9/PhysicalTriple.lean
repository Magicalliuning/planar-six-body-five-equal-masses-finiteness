import RowBudget
import AxisPair
/-! Produce the scale-free triple equations from the physical rows.
The extra label need not actually match the two endpoints. Only the
other three labels must be separated from the endpoints in w. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {x : I}

structure Strip (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (i j x : I) : Prop where
  first : i ∈ corners V z w a b
  second : j ∈ corners V z w a b
  apart : i ≠ j
  ix : i ≠ x
  jx : j ≠ x
  small : V.valuation (z x) < a
  sum : V.valuation (z i+z j) < a
  same : V.valuation (w j-w i) < b
  rest : ∀ t, t ≠ i → t ≠ j → t ≠ x → b ≤ V.valuation (w i-w t)

lemma Strip.flip (s : Strip V z w a b i j x) : Strip V z w a b j i x := by
  refine ⟨s.second,s.first,s.apart.symm,s.jx,s.ix,s.small,by rw [add_comm]; exact s.sum,
    by rw [V.valuation.map_sub_swap]; exact s.same,?_⟩
  intro t tj ti tx
  have h := s.rest t ti tj tx
  rw [shift (s.same.trans_le h)]
  exact h

def tilt (z : Point) (i j x : I) := (z i-z j)/(z i-z x)

lemma Strip.gap (s : Strip V z w a b i j x) : V.valuation (z i-z x) = a :=
  (V.valuation.map_sub_eq_of_lt_left (s.small.trans_eq
    (corner_iff.mp s.first).1.symm)).trans (corner_iff.mp s.first).1

lemma Strip.leading (s : Strip V z w a b i j x) (H : Window μ c u z w V a b) :
    Lead V (tilt z i j x) 2 := by
  have nz := V.valuation.pos_iff.mp (H.ap.trans_eq s.gap.symm)
  have small : V.valuation (2*z x - (z i + z j)) < a := by
    apply V.valuation.map_sub_lt _ s.sum
    rw [map_mul,← map_ofNat constC 2,const_unit H.hv _ (by norm_num),one_mul]
    exact s.small
  unfold Lead tilt
  rw [map_ofNat,show (z i-z j)/(z i-z x) - 2 = (2*z x - (z i+z j))/(z i-z x) by
    field_simp; ring,V.valuation.map_div,s.gap,div_lt_one₀ H.ap]
  exact small

lemma Strip.end_row (s : Strip V z w a b i j x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (mj : mass μ j = 1) :
    Lead V (Tri.F (mass μ x) (tilt z i j x) (u i j) (u i x)) 1 := by
  let f (l) := m μ l * force u z i l
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have h : ∑ t, f t = z i := L.row i
  have tail : V.valuation (∑ t ∈ (Finset.univ.erase j).erase x, f t) < a := by
    apply smallSum H.ap
    intro t ht
    unfold f
    rw [map_mul,mval H.hv H.hm,one_mul]
    by_cases e : t = i
    · simpa [force,e] using H.ap
    simp only [Finset.mem_erase] at ht
    exact Q _ (corner_iff.mp s.first).2 t (s.rest t e ht.2.1 ht.1)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (show x ∈ Finset.univ.erase j by simp [s.jx.symm])] at h
  have err : V.valuation (f j+f x-(z i-z x)) < a := by
    convert V.valuation.map_sub_lt s.small tail using 2
    linear_combination h
  have nz := V.valuation.pos_iff.mp (H.ap.trans_eq s.gap.symm)
  unfold Lead
  rw [map_one,show Tri.F (mass μ x) (tilt z i j x) (u i j) (u i x) - 1 =
      (f j+f x-(z i-z x))/(z i-z x) by
        unfold f Tri.F tilt force
        rw [← real_mass,mj,map_one,real_mass]
        field_simp,V.valuation.map_div,s.gap,div_lt_one₀ H.ap]
  exact err

lemma inv_ne (E : Equations μ c u z w) (ne : i ≠ j) : u i j ≠ 0 := by
  intro e
  have h := E.dist i j ne
  rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  exact zero_ne_one h

lemma tilt_metric (E : Equations μ c u z w) (ne : i ≠ x) (j : I) :
    tilt z i j x / (u i x)^2 = (z i-z j)*(w i-w x) := by
  have e := E.dist i x ne
  have nz : z i-z x ≠ 0 := by intro h; rw [h,zero_mul,mul_zero] at e; exact zero_ne_one e
  rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right e,tilt]
  field_simp

theorem Strip.data (s : Strip V z w a b i j x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (mi : mass μ i = 1) (mj : mass μ j = 1) :
    Tri.Data V (mass μ x) (tilt z i j x) (tilt z j i x) (u i j) (u i x) (u j x) := by
  refine ⟨H.hv,mass_pos H.hm x,inv_ne H.E s.apart,inv_ne H.E s.ix,inv_ne H.E s.jx,
    ?_,s.leading H,s.flip.leading H,s.end_row H Q mj,?_⟩
  · rw [tilt_metric H.E s.ix,tilt_metric H.E s.jx]
    linear_combination H.E.dist i j s.apart
  · rw [H.E.symm i j]
    exact s.flip.end_row H Q mi

end
end Six.Radial
#print axioms Six.Radial.Strip.data

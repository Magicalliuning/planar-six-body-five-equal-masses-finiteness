import LargeOrSix
import TriangleUniversal
/-! Geometry of a cell of three with a single neighbour on one
side. Of two links to that neighbour at least one is strictly weaker
than the corresponding internal edge, both in inverse distance and
in the force parallel to the link. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

structure Side (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (S : Finset I) (x : I) : Prop where
  outside : x ∉ S
  vertex : x ∈ corners V z w a b
  members : S ⊆ corners V z w a b
  close : ∀ i ∈ S, ∀ j ∈ S, V.valuation (z i-z j) < a
  far : ∀ i ∈ S, V.valuation (z i-z x) = a
  row : ∀ i ∈ S, fibre V w b i = insert x S

lemma tighten (E : Equations μ c u z w) (ij : i ≠ j) (ix : i ≠ x)
    (zlt : V.valuation (z i-z j) < V.valuation (z i-z x))
    (wle : V.valuation (w i-w j) ≤ V.valuation (w i-w x)) :
    V.valuation (u i x) < V.valuation (u i j) ∧
    V.valuation (force u z i x) < V.valuation (force u z i j) := by
  have h := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos zlt wle zero_le (gap_pos E.swap V ix)
  have lt : V.valuation (u i x) < V.valuation (u i j) := by
    by_contra! le
    have g := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_left₀ zero_le le 2) h zero_le (pow_pos (inverse_pos E V ix) 2)
    rw [← mul_assoc,← mul_assoc,metric E V ij,metric E V ix] at g
    exact lt_irrefl _ g
  refine ⟨lt,?_⟩
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  rw [← L.work i x ix,← L.work i j ij,map_mul,map_mul] at lt
  exact lt_of_mul_lt_mul_right (lt.trans_le (mul_le_mul_of_nonneg_left wle zero_le)) zero_le

lemma Side.compete (g : Side V z w a b S x) (E : Equations μ c u z w)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) :
    (V.valuation (u i x) < V.valuation (u i j) ∧
      V.valuation (force u z i x) < V.valuation (force u z i j)) ∨
    (V.valuation (u j x) < V.valuation (u i j) ∧
      V.valuation (force u z j x) < V.valuation (force u z i j)) := by
  have ix : i ≠ x := fun e => g.outside (e ▸ hi)
  have jx : j ≠ x := fun e => g.outside (e ▸ hj)
  have h : V.valuation (w i-w j) ≤ max (V.valuation (w i-w x)) (V.valuation (w j-w x)) := by
    simpa only [sub_sub_sub_cancel_right] using V.valuation.map_sub (w i-w x) (w j-w x)
  rcases le_max_iff.mp h with s|s
  · exact .inl (tighten E ij ix ((g.close _ hi _ hj).trans_eq (g.far _ hi).symm) s)
  · rw [V.valuation.map_sub_swap] at s
    have e := tighten E ij.symm jx ((g.close _ hj _ hi).trans_eq (g.far _ hj).symm) s
    rw [E.symm j i,force_flip E V i j] at e
    exact .inr e

lemma Side.fiber (g : Side V z w a b S x) (hi : i ∈ S) :
    fibre V w b x = insert x S := by
  have m : x ∈ fibre V w b i := by rw [g.row i hi]; simp
  rw [fibre_eq m,g.row i hi]

lemma Side.row_sum (g : Side V z w a b S x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (hi : i ∈ S) :
    V.valuation ((∑ j ∈ S, m μ j*force u z i j) + m μ x*force u z i x-z i) < a := by
  have e := cut_identity H.E (insert x S) i
  rw [Finset.sum_insert g.outside] at e
  rw [show (∑ j ∈ S, m μ j*force u z i j) + m μ x*force u z i x-z i =
    -outsideForce μ u z (insert x S) i by linear_combination e,V.valuation.map_neg]
  apply smallSum H.ap
  intro j hj
  rw [map_mul,mval H.hv H.hm,one_mul]
  apply Q _ (corner_iff.mp (g.members hi)).2
  rw [V.valuation.map_sub_swap]
  apply le_of_not_gt
  intro h
  exact Finset.mem_compl.mp hj (by rw [← g.row i hi]; exact fibre_iff.mpr h)

end
end Six.Radial
#print axioms Six.Radial.Side.compete
#print axioms Six.Radial.Side.row_sum

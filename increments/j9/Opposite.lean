import DoubleFine
import EighthCancel
/-! The special label and the other singleton are in opposite
corners. The two pairs occupy the two remaining cells. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

structure Opposite (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (i j k l t : I) : Prop where
  left : DoubleCell V z w a b i j 5 t
  right : DoubleCell V z w a b k l t 5
  t5 : t ≠ 5

lemma Opposite.swap (G : Opposite V z w a b i j k l t) : Opposite V w z b a k l i j t :=
  ⟨G.right.swap,G.left.swap,G.t5⟩

lemma Opposite.sum (G : Opposite V z w a b i j k l t) (ap : 0 < a) (p : 0 < b) (F : I → K) :
    ∑ r, F r = F i+F j + F k+F l + F 5 + F t := by
  let S : Finset I := {i,j,5}
  let T : Finset I := {k,l,t}
  have ts : t ∉ S := by
    have no : t ∉ fibre V w b i := by
      rw [fibre_iff,V.valuation.map_sub_swap,G.left.ver.far]
      exact lt_irrefl _
    rwa [G.left.hor.row] at no
  have dis : Disjoint S T := by
    have ht := fibre_eq (show t ∈ fibre V w b k by rw [G.right.hor.row]; simp)
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have a : u ∈ fibre V w b i := by rw [G.left.hor.row]; exact hu
    have c : u ∈ fibre V w b k := by rw [G.right.hor.row]; exact hv
    have eq := ht.trans ((fibre_eq c).symm.trans (fibre_eq a))
    apply ts
    change t ∈ ({i,j,5} : Finset I)
    rw [← G.left.hor.row,← eq]
    exact self_fibre p _
  have kt := gap_ne ap G.right.hor.far
  have lt := gap_ne ap G.right.hor.flip.far
  have total : S ∪ T = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint dis]
    simp [S,T,G.left.hor.ne,G.left.i5,G.left.j5,G.right.hor.ne,kt,lt,I]
  rw [← total,Finset.sum_union dis]
  unfold S T
  rw [Finset.sum_insert (by simp [G.left.hor.ne,G.left.i5]),Finset.sum_pair G.left.j5,
    Finset.sum_insert (by simp [G.right.hor.ne,kt]),Finset.sum_pair lt]
  ring

end
end Six.Radial

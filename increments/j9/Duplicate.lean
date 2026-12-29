import FifthCorner
import RepeatedRow
/-! In the five-corner case some two labels occupy a common cell.
In each direction this cell belongs to a row with precisely one more label. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def Together (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) (i j : I) :=
  i ≠ j ∧ V.valuation (z i-z j) < a ∧ V.valuation (w i-w j) < b

theorem fifth_repeat (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (n : (corners V z w a b).card = 5) :
    ∃ i ∈ corners V z w a b, ∃ j ∈ corners V z w a b, Together V z w a b i j := by
  have P := C.partition H
  have Q := D.partition H.swap
  have f := few_five C H n
  have g := few_five D H.swap (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at Q g
  by_contra! bad
  have two (i) (hi : i ∈ corners V z w a b) : (group V z w a b i).card = 2 := by
    obtain ⟨j,hj,rj,nj⟩ := C.transverse H i hi
    have ij := Q.distinct hi nj
    have e : group V z w a b i = {i,j} := by
      apply Finset.Subset.antisymm
      · intro k hk
        have hc := P.sub i hk
        rcases Q.cover g hi hj nj hc with h|h
        · have ki : k = i := by_contra fun ne => bad k hc i hi
            ⟨ne,fibre_iff.mp (group_iff.mp h).1,fibre_iff.mp (group_iff.mp hk).1⟩
          simp [ki]
        · rw [← P.eq _ _ rj] at hk
          have kj : k = j := by_contra fun ne => bad k hc j hj
            ⟨ne,fibre_iff.mp (group_iff.mp h).1,fibre_iff.mp (group_iff.mp hk).1⟩
          simp [kj]
      · rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨P.own _ hi,rj⟩
    simp [e,ij]
  obtain ⟨i,hi⟩ := H.corner
  obtain ⟨j,hj,_,nj⟩ := D.transverse H.swap i (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at hj
  have sub : corners V z w a b ⊆ group V z w a b i ∪ group V z w a b j :=
    fun _ hx => Finset.mem_union.mpr (P.cover f hi hj nj hx)
  have e := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint (P.dis hj nj),two _ hi,two _ hj,n] at e
  omega

lemma make_double (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (n : (corners V z w a b).card = 5) (hi : i ∈ corners V z w a b)
    (hj : j ∈ corners V z w a b) (g : Together V z w a b i j) :
    ∃ k, DoubleRow V z w a b i j k := by
  obtain ⟨k,hk,far,near⟩ := C.mate H hi
  have ik := gap_ne H.ap far
  have jk : j ≠ k := by intro eq; rw [← eq] at far; exact g.2.1.ne far
  have ji := g.2.2
  rw [V.valuation.map_sub_swap] at ji near
  have sub : ({i,j,k} : Finset I) ⊆ fibre V w b i := by
    rw [Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨self_fibre H.bp _,fibre_iff.mpr ji,fibre_iff.mpr near⟩
  exact ⟨k,hi,hj,hk,g.1,g.2.1,far,(Finset.eq_of_subset_of_card_le sub
    (by simpa [g.1,ik,jk] using (five_group H C D n hi).2)).symm⟩

end
end Six.Radial
#print axioms Six.Radial.fifth_repeat
#print axioms Six.Radial.make_double

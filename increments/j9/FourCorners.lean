import WindowBalance
/-! Every nonzero leading cell has two different neighbouring cells
in the two columns. Four distinct labels follow without scale ordering. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma two_close {x y z : K} (h : V.valuation (x-y) < a)
    (g : V.valuation (y-z) < a) : V.valuation (x-z) < a := by
  simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt h g

lemma gap_ne {x : Point} (ap : 0 < a) (e : V.valuation (x i - x j) = a) : i ≠ j := by
  rintro rfl
  rw [sub_self,map_zero] at e
  exact ap.ne e

lemma Centred.other (D : Centred μ V w z b a) (H : Window μ c u z w V a b)
    (hi : i ∈ corners V z w a b) :
    ∃ k ∈ corners V z w a b, V.valuation (w i-w k) = b ∧ V.valuation (z i-z k) < a := by
  rw [← corners_swap] at hi ⊢
  exact D.mate H.swap hi

theorem Window.four (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) : 4 ≤ (corners V z w a b).card := by
  obtain ⟨i,hi⟩ := H.corner
  obtain ⟨j,hj,zij,wij⟩ := C.mate H hi
  obtain ⟨k,hk,wik,zik⟩ := D.other H hi
  obtain ⟨l,hl,wjl,zjl⟩ := D.other H hj
  have ij := gap_ne H.ap zij
  have ik := gap_ne H.bp wik
  have jl := gap_ne H.bp wjl
  have jk : j ≠ k := by rintro rfl; exact zik.ne zij
  have il : i ≠ l := by
    rintro rfl
    rw [V.valuation.map_sub_swap] at zjl
    exact zjl.ne zij
  have kl : k ≠ l := by
    rintro rfl
    rw [V.valuation.map_sub_swap] at zjl
    exact (two_close zik zjl).ne zij
  have sub : ({i,j,k,l} : Finset I) ⊆ corners V z w a b := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hi,hj,hk,hl⟩
  simpa [ij,ik,il,jk,jl,kl] using Finset.card_le_card sub

end
end Six.Radial
#print axioms Six.Radial.Window.four

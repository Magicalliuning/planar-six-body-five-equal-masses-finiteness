import Strips
/-! Any attachment to one leading w level supplies the two rows. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y : I}

lemma exterior_mate {S : Finset I} (n : S.card = 4) (hx : x ∉ S) :
    ∃ y, x ≠ y ∧ Sᶜ = {x,y} := by
  obtain ⟨p,q,ne,h⟩ := Finset.card_eq_two.mp (show Sᶜ.card = 2 by
    rw [Finset.card_compl,n]; decide)
  have ex := Finset.mem_compl.mpr hx
  rw [h,Finset.mem_insert,Finset.mem_singleton] at ex
  rcases ex with rfl|rfl
  · exact ⟨q,ne,h⟩
  · exact ⟨p,ne.symm,h.trans (Finset.pair_comm ..)⟩

lemma attach (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (hi : i ∈ corners V z w a b) (hx : x ∉ corners V z w a b)
    (wt : V.valuation (w i-w x) < b) :
    ∃ j k l y, Layout V z w a b i j k l x y := by
  have wt' := wt
  rw [V.valuation.map_sub_swap] at wt'
  have wx := fibre_value (corner_iff.mp hi).2 (fibre_iff.mpr wt')
  obtain ⟨y,xy,out⟩ := exterior_mate n hx
  have A := make_axis H C D n out xy wx
  obtain ⟨j,hj,ij,rij⟩ := row_partner H C D n hi
  obtain ⟨k,hk,far,_⟩ := D.other H hi
  obtain ⟨l,hl,kl,rkl⟩ := row_partner H C D n hk
  have fy : b ≤ V.valuation (w i-w y) := by
    rw [shift (wt.trans_eq A.gap.symm),A.gap]
  have fx : b ≤ V.valuation (w k-w x) := by
    rw [V.valuation.map_sub_swap,shift (wt'.trans_eq far.symm),far]
  have L := A.strip C ns hi hj ij rij fy
  have R := A.flip.strip C ns hk hl kl rkl fx
  have kn : k ∉ group V z w a b i := by
    intro mem
    have e := fibre_iff.mp (group_iff.mp mem).1
    rw [V.valuation.map_sub_swap] at e
    exact e.ne far
  have cover := group_layout (C.partition H) n out xy hk kn rij rkl ij kl
  refine ⟨j,k,l,y,A,L,R,cover,?_⟩
  intro s hs t ht
  rw [← cover] at ht
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  have low := L.rest t ht.1 ht.2.1 ht.2.2
  have near : V.valuation (w s-w i) < b := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · simpa using H.bp
    · exact L.same
    · exact wt'
  rw [shift (near.trans_le low)]
  exact low

end
end Six.Radial
#print axioms Six.Radial.attach

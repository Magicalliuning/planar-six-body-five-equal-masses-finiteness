import Duplicate
/-! Every pole among five corner labels must lie in one cell.
An edge crossing a column would create three strong interactions in
one row and contradict the unequal-gap test. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma corner_at_pole (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (n : (corners V z w a b).card = 5)
    (p : 1 < V.valuation (u i j)) : i ∈ corners V z w a b := by
  by_contra ni
  have n1 : ((corners V z w a b)ᶜ).card ≤ 1 := by
    rw [Finset.card_compl,n]; decide
  have hj : j ∈ corners V z w a b := by
    by_contra nj
    have eq := Finset.card_le_one.mp n1 i (Finset.mem_compl.mpr ni) j (Finset.mem_compl.mpr nj)
    rw [eq,H.E.diag,map_zero] at p
    exact one_pos.not_gt p
  have lo := fifth_low H C D n ni
  have lo' := fifth_low H.swap D C (by rwa [corners_swap V z w])
    (i := i) (by rwa [corners_swap V z w])
  obtain ⟨zj,wj⟩ := corner_iff.mp hj
  have dz := (V.valuation.map_sub_eq_of_lt_right (lo.trans_eq zj.symm)).trans zj
  have dw := (V.valuation.map_sub_eq_of_lt_right (lo'.trans_eq wj.symm)).trans wj
  exact p.not_ge (small_inv H dz.ge dw.ge).le

lemma fifth_gap (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (Q : Quiet V z w u a b) (n : (corners V z w a b).card = 5)
    (p : 1 < V.valuation (u i j)) : V.valuation (z i-z j) < a := by
  have hi := corner_at_pole H C D n p
  have pj : 1 < V.valuation (u j i) := by rwa [H.E.symm]
  have hj := corner_at_pole H C D n pj
  obtain ⟨zi,wi⟩ := corner_iff.mp hi
  by_contra! ge
  have far := (V.valuation.map_sub_le zi.le (corner_iff.mp hj).1.le).antisymm ge
  have ij := gap_ne H.ap far
  have big : a < V.valuation (force u z i j) := by
    rw [force,map_mul,map_pow,far]
    exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ p (by decide))
  have major (k) (le : V.valuation (force u z i j) ≤ V.valuation (force u z i k)) :
      k ∈ fibre V w b i := by
    rw [fibre_iff,V.valuation.map_sub_swap]
    exact lt_of_not_ge fun h => (big.trans_le le).not_ge (Q i wi k h).le
  have ji := major j le_rfl
  obtain ⟨k,ki,kj,le⟩ := second_force H.swap (zi.trans_lt big)
  have mem := major k le
  obtain ⟨eq,small⟩ := five_group H C D n hi
  have hk := (group_iff.mp (show k ∈ group V z w a b i by rwa [← eq])).2
  have sub : ({i,j,k} : Finset I) ⊆ fibre V w b i := by
    rw [Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨self_fibre H.bp _,ji,mem⟩
  have row : fibre V w b i = {i,j,k} :=
    (Finset.eq_of_subset_of_card_le sub (by simpa [ij,ki.symm,kj.symm] using small)).symm
  have F := few_five D H.swap (by rwa [corners_swap V z w])
  have P := D.partition H.swap
  rw [corners_swap V z w] at F P
  have jn : j ∉ group V w z b a i := by
    intro h
    have t := fibre_iff.mp (group_iff.mp h).1
    rw [V.valuation.map_sub_swap] at t
    exact t.ne far
  rcases P.cover F hi hj jn hk with t|t
  · have near := fibre_iff.mp (group_iff.mp t).1
    rw [V.valuation.map_sub_swap] at near
    have R : DoubleRow V z w a b i k j :=
      ⟨hi,hk,hj,ki.symm,near,far,by rw [row,Finset.pair_comm j k]⟩
    exact p.not_ge (R.link H Q)
  · have near := fibre_iff.mp (group_iff.mp t).1
    rw [V.valuation.map_sub_swap] at near far
    have R : DoubleRow V z w a b j k i :=
      ⟨hj,hk,hi,kj.symm,near,far,by rw [fibre_eq ji,row]; ext; simp; tauto⟩
    exact pj.not_ge (R.link H Q)

end
end Six.Radial
#print axioms Six.Radial.fifth_gap

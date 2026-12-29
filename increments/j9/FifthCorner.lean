import OrdinaryRectangle
/-! With five corner labels the remaining label is small in both
columns. Each leading row contains two or three labels. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma few_five (C : Centred μ V z w a b) (H : Window μ c u z w V a b)
    (n : (corners V z w a b).card = 5) :
    Few (corners V z w a b) (group V z w a b) := by
  obtain ⟨i,hi⟩ := H.corner
  by_contra ne
  rw [((C.partition H).binary ne hi).2] at n
  revert n
  decide

lemma fifth_low (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (n : (corners V z w a b).card = 5)
    (hx : i ∉ corners V z w a b) : V.valuation (z i) < a := by
  let S := corners V z w a b
  let R := group V z w a b
  have P : Partition S R := C.partition H
  obtain ⟨j,hj⟩ := H.corner
  obtain ⟨k,hk,_,kn⟩ := D.transverse H.swap j (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at hk
  have cov : R j ∪ R k = S := Finset.Subset.antisymm
    (Finset.union_subset (P.sub j) (P.sub k))
    fun _ ht => Finset.mem_union.mpr (P.cover (few_five C H n) hj hk kn ht)
  have tot : V.valuation (∑ l ∈ S, m μ l * z l) < a := by
    rw [← cov,Finset.sum_union (P.dis hk kn)]
    exact V.valuation.map_add_lt (C _ hj) (C _ hk)
  have ext : Sᶜ = {i} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_compl.mpr hx))
    rw [Finset.card_compl,n,Finset.card_singleton]; decide
  have h := Finset.sum_add_sum_compl S (fun l => m μ l*z l)
  rw [ext,Finset.sum_singleton,H.E.left.1] at h
  rw [eq_neg_of_add_eq_zero_left h,V.valuation.map_neg,map_mul,mval H.hv H.hm,one_mul] at tot
  exact tot

lemma five_group (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (n : (corners V z w a b).card = 5) (hi : i ∈ corners V z w a b) :
    fibre V w b i = group V z w a b i ∧ (fibre V w b i).card ≤ 3 := by
  have eq : fibre V w b i = group V z w a b i := by
    apply (Finset.inter_eq_left.mpr ?_).symm
    intro j h
    by_contra nj
    have small := fifth_low H.swap D C (by rwa [corners_swap V z w])
      (i := j) (by rwa [corners_swap V z w])
    exact small.ne (fibre_value (corner_iff.mp hi).2 h)
  have P := C.partition H
  obtain ⟨j,hj,_,jn⟩ := D.transverse H.swap i (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at hj
  have sz := Finset.card_le_card (Finset.union_subset (P.sub i) (P.sub j))
  rw [Finset.card_union_of_disjoint (P.dis hj jn),n] at sz
  have lower := P.two _ hj
  exact ⟨eq,by rw [eq]; omega⟩

end
end Six.Radial
#print axioms Six.Radial.fifth_low
#print axioms Six.Radial.five_group

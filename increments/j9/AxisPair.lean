import DetachedEnergy
/-! If one exterior label shares a leading row, centering the four
corners puts both exterior labels on its axis at the leading scale. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y : I}

lemma Centred.all_four (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (H : Window μ c u z w V a b) (n : (corners V z w a b).card = 4) :
    V.valuation (∑ i ∈ corners V z w a b, m μ i*z i) < a := by
  have P := C.partition H
  obtain ⟨i,hi⟩ := H.corner
  obtain ⟨j,hj,_,nj⟩ := D.transverse H.swap i (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at hj
  have dis := P.dis hj nj
  have cover : group V z w a b i ∪ group V z w a b j = corners V z w a b := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (P.sub _) (P.sub _))
    rw [Finset.card_union_of_disjoint dis,group_two C D H n hi,group_two C D H n hj,n]
  rw [← cover,Finset.sum_union dis]
  exact V.valuation.map_add_lt (C _ hi) (C _ hj)

structure Axis (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) (x y : I) : Prop where
  out : (corners V z w a b)ᶜ = {x,y}
  ne : x ≠ y
  zx : V.valuation (z x) < a
  zy : V.valuation (z y) < a
  wx : V.valuation (w x) = b
  wy : V.valuation (w y) = b
  gap : V.valuation (w x-w y) = b

lemma Axis.flip (g : Axis V z w a b x y) : Axis V z w a b y x :=
  ⟨g.out.trans (Finset.pair_comm _ _),g.ne.symm,g.zy,g.zx,g.wy,g.wx,
    (V.valuation.map_sub_swap ..).trans g.gap⟩

lemma Axis.outer (g : Axis V z w a b x y) : x ∉ corners V z w a b :=
  Finset.mem_compl.mp (by rw [g.out]; simp)

lemma make_axis (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (n : (corners V z w a b).card = 4) (out : (corners V z w a b)ᶜ = {x,y}) (ne : x ≠ y)
    (wx : V.valuation (w x) = b) : Axis V z w a b x y := by
  have cent := D.all_four C H.swap (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at cent
  have small : V.valuation (lin μ w x y) < b := by
    have eq := Finset.sum_add_sum_compl (corners V z w a b) (fun i => m μ i * w i)
    rw [H.E.right.1,out,Finset.sum_pair ne] at eq
    rw [lin,eq_neg_of_add_eq_zero_right eq,V.valuation.map_neg]
    exact cent
  have val : V.valuation (m μ x*w x) = b := by rw [map_mul,mval H.hv H.hm,one_mul,wx]
  have wy : V.valuation (w y) = b := by
    have e := V.valuation.map_sub_eq_of_lt_right (small.trans_eq val.symm)
    rwa [lin,add_sub_cancel_left,val,map_mul,mval H.hv H.hm,one_mul] at e
  have gap : V.valuation (w x-w y) = b := by
    have unit := mass_unit (S := {x,y}) H.hm H.hv (by simp)
    rw [Finset.sum_pair ne] at unit
    have h : V.valuation ((m μ x+m μ y)*w x) = b := by rw [map_mul,unit,one_mul,wx]
    have e := V.valuation.map_sub_eq_of_lt_left (small.trans_eq h.symm)
    rw [h,show (m μ x+m μ y)*w x-lin μ w x y = m μ y*(w x-w y) by unfold lin; ring,
      map_mul,mval H.hv H.hm,one_mul] at e
    exact e
  refine ⟨out,ne,(H.cap wx).lt_of_ne ?_,(H.cap wy).lt_of_ne ?_,wx,wy,gap⟩
  · intro e
    exact Finset.mem_compl.mp (show x ∈ (corners V z w a b)ᶜ by rw [out]; simp)
      (corner_iff.mpr ⟨e,wx⟩)
  · intro e
    exact Finset.mem_compl.mp (show y ∈ (corners V z w a b)ᶜ by rw [out]; simp)
      (corner_iff.mpr ⟨e,wy⟩)

end
end Six.Radial
#print axioms Six.Radial.make_axis

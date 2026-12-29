import NoThreeBox
/-! A subset closed at the leading force scales. The same argument
can be used on all six labels or on a smaller region in which the
outside links are strictly weak. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint
variable {d : V.ValueGroup} {x y r s : I}

structure Zone (V : ValuationSubring K) (u : Edges) (z w : Point)
    (a b : V.ValueGroup) (S : Finset I) : Prop where
  inside : S ⊆ box V z w a b
  contains : corners V z w a b ⊆ S
  ext : ∀ i ∈ S, ∀ j ∉ S,
    V.valuation (force u z i j) < a ∧ V.valuation (force u w i j) < b

lemma Zone.swap (G : Zone V u z w a b S) : Zone V u w z b a S :=
  ⟨by rw [box_swap]; exact G.inside,by rw [corners_swap]; exact G.contains,
    fun i hi j hj => (G.ext i hi j hj).symm⟩

lemma Zone.bound (G : Zone V u z w a b S) (hi : i ∈ S) : V.valuation (z i) ≤ a :=
  (box_mem.mp (G.inside hi)).1

lemma Zone.total (G : Zone V u z w a b S) (H : Window μ c u z w V a b) :
    V.valuation (∑ i ∈ S, m μ i*z i) < a := by
  rw [center_cut H.E]
  apply smallSum H.ap
  intro i hi
  rw [map_mul,mval H.hv H.hm,one_mul]
  apply smallSum H.ap
  intro j hj
  rw [map_mul,mval H.hv H.hm,one_mul]
  exact (G.ext _ hi _ (Finset.mem_compl.mp hj)).1

lemma Zone.far (G : Zone V u z w a b S) (H : Window μ c u z w V a b) (hi : i ∈ S) :
    ∃ j ∈ S, V.valuation (z i-z j) = a := by
  obtain ⟨k,hk⟩ := H.corner
  have zk := (corner_iff.mp hk).1
  rcases (G.bound hi).eq_or_lt with e|e
  · obtain ⟨j,hj,h⟩ := sum_far H.hm H.hv H.ap (G.total H) hi e
    exact ⟨j,hj,(V.valuation.map_sub_le e.le (G.bound hj)).antisymm h⟩
  · exact ⟨k,G.contains hk,(V.valuation.map_sub_eq_of_lt_right (e.trans_eq zk.symm)).trans zk⟩

lemma Zone.top (G : Zone V u z w a b S) (H : Window μ c u z w V a b)
    (hi : i ∈ S) (close : ∀ j ∈ S, j ≠ i → V.valuation (z j-z k) < a) :
    V.valuation (z i) = a := by
  obtain ⟨l,hl⟩ := H.corner
  apply (G.bound hi).eq_of_not_lt
  intro small
  have li : l ≠ i := fun e => small.ne (e ▸ (corner_iff.mp hl).1)
  have cluster : ∀ j ∈ S, j ≠ i → V.valuation (z j-z l) < a := by
    intro j hj ji
    have e := close l (G.contains hl) li
    rw [V.valuation.map_sub_swap] at e
    exact two_close (close j hj ji) e
  let T := S.erase i
  have sum : V.valuation (∑ j ∈ T, m μ j*z j) < a := by
    rw [show T = S.erase i from rfl,Finset.sum_erase_eq_sub hi]
    apply V.valuation.map_sub_lt (G.total H)
    rw [map_mul,mval H.hv H.hm,one_mul]
    exact small
  obtain ⟨j,hj,le⟩ := sum_far H.hm H.hv H.ap sum
    (Finset.mem_erase.mpr ⟨li,G.contains hl⟩) (corner_iff.mp hl).1
  have d := cluster j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [V.valuation.map_sub_swap] at d
  exact d.not_ge le

def Crosses (V : ValuationSubring K) (z w : Point)
    (a b : V.ValueGroup) (i j : I) :=
  V.valuation (z i-z j) = a ∨ V.valuation (w i-w j) = b

structure Major (V : ValuationSubring K) (u : Edges) (z w : Point)
    (a b d : V.ValueGroup) (S : Finset I) (i j : I) : Prop where
  iS : i ∈ S
  jS : j ∈ S
  gap : V.valuation (w i-w j) = b
  hit : V.valuation (u i j) = d
  large : a*b ≤ d
  best : ∀ k ∈ S, ∀ l ∈ S, Crosses V z w a b k l → V.valuation (u k l) ≤ d

lemma major_exists (V : ValuationSubring K) (u : Edges) (z w : Point)
    (a b : V.ValueGroup) (S : Finset I)
    (high : ∃ i ∈ S, ∃ j ∈ S, Crosses V z w a b i j ∧ a*b ≤ V.valuation (u i j)) :
    ∃ i j d, Major V u z w a b d S i j ∨ Major V u w z b a d S i j := by
  classical
  obtain ⟨r,hr,s,hs,cross,le⟩ := high
  let P := (S ×ˢ S).filter fun k => Crosses V z w a b k.1 k.2
  have mem {p q} (hp : p ∈ S) (hq : q ∈ S) (h : Crosses V z w a b p q) :
      (p,q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,h⟩
  obtain ⟨⟨i,j⟩,h,best⟩ := Finset.exists_max_image P (fun k => V.valuation (u k.1 k.2))
    ⟨_,mem hr hs cross⟩
  obtain ⟨inside,diff⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp inside
  have big := le.trans (best _ (mem hr hs cross))
  refine ⟨i,j,V.valuation (u i j),?_⟩
  rcases diff with e|e
  · exact .inr ⟨hi,hj,e,rfl,(mul_comm ..).trans_le big,
      fun _ hp _ hq g => best _ (mem hp hq (Or.symm g))⟩
  · exact .inl ⟨hi,hj,e,rfl,big,fun _ hp _ hq g => best _ (mem hp hq g)⟩

end
end Six.Radial
#print axioms Six.Radial.Zone.top
#print axioms Six.Radial.major_exists

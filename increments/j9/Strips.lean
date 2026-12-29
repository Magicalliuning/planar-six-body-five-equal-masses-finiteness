import PhysicalTriple
/-! Choose the two rows and put one exterior label into each.
One attachment to a row suffices. The other label need not share the
leading position of its two assigned endpoints. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {x y : I}

lemma row_partner (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (n : (corners V z w a b).card = 4)
    (hi : i ∈ corners V z w a b) :
    ∃ j ∈ corners V z w a b, i ≠ j ∧ group V z w a b i = {i,j} := by
  obtain ⟨j,hj,zij,wij⟩ := C.mate H hi
  have ne := gap_ne H.ap zij
  rw [V.valuation.map_sub_swap] at wij
  have sub : ({i,j} : Finset I) ⊆ group V z w a b i := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨(C.partition H).own _ hi,group_iff.mpr ⟨fibre_iff.mpr wij,hj⟩⟩
  exact ⟨j,hj,ne,(Finset.eq_of_subset_of_card_le sub
    (by rw [group_two C D H n hi]; simp [ne])).symm⟩

lemma Axis.strip (g : Axis V z w a b x y) (C : Centred μ V z w a b)
    (ns : (5:I) ∉ corners V z w a b) (hi : i ∈ corners V z w a b)
    (hj : j ∈ corners V z w a b) (ne : i ≠ j) (f : group V z w a b i = {i,j})
    (far : b ≤ V.valuation (w i-w y)) : Strip V z w a b i j x := by
  have ix : i ≠ x := fun e => g.outer (e ▸ hi)
  have jx : j ≠ x := fun e => g.outer (e ▸ hj)
  have m : j ∈ group V z w a b i := by rw [f]; simp
  refine ⟨hi,hj,ne,ix,jx,g.zx,?_,fibre_iff.mp (group_iff.mp m).1,?_⟩
  · have sum := C.two_sum hi ne f
    rw [ordinary μ (show i ≠ 5 by rintro rfl; contradiction),
      ordinary μ (show j ≠ 5 by rintro rfl; contradiction),map_one,one_mul,one_mul] at sum
    exact sum
  · intro t ti tj tx
    by_cases h : t ∈ corners V z w a b
    · by_contra! sm
      rw [V.valuation.map_sub_swap] at sm
      have m' : t ∈ group V z w a b i := group_iff.mpr ⟨fibre_iff.mpr sm,h⟩
      simp [f,ti,tj] at m'
    · have eq := Finset.mem_compl.mpr h
      rw [g.out,Finset.mem_insert,Finset.mem_singleton] at eq
      rwa [eq.resolve_left tx]

structure Layout (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (i j k l x y : I) : Prop where
  outer : Axis V z w a b x y
  left : Strip V z w a b i j x
  right : Strip V z w a b k l y
  cover : ({i,j,x} : Finset I)ᶜ = {k,l,y}
  across : ∀ s ∈ ({i,j,x} : Finset I), ∀ t ∈ ({k,l,y} : Finset I), b ≤ V.valuation (w s-w t)

lemma group_layout {R : I → Finset I} (P : Partition S R) (n : S.card = 4)
    (out : Sᶜ = {x,y}) (xy : x ≠ y)
    (hk : k ∈ S) (ki : k ∉ R i)
    (pi : R i = {i,j}) (pk : R k = {k,l}) (ij : i ≠ j) (kl : k ≠ l) :
    ({i,j,x} : Finset I)ᶜ = {k,l,y} := by
  have dis := P.dis hk ki
  have cover : R i ∪ R k = S := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (P.sub _) (P.sub _))
    rw [Finset.card_union_of_disjoint dis,n,pi,pk]
    simp [ij,kl]
  ext t
  have h : t ∈ S ↔ t ∈ R i ∨ t ∈ R k := by rw [← cover,Finset.mem_union]
  have e : t ∉ S ↔ t = x ∨ t = y := by
    rw [← Finset.mem_compl,out,Finset.mem_insert,Finset.mem_singleton]
  have sep : t ∈ R i → t ∈ R k → False := fun a b => Finset.disjoint_left.mp dis a b
  have unique : t = x → t = y → False := fun a b => xy (a.symm.trans b)
  rw [show ({i,j,x} : Finset I) = R i ∪ {x} by simp [pi],
      show ({k,l,y} : Finset I) = R k ∪ {y} by simp [pk]]
  simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_singleton]
  tauto

end
end Six.Radial
#print axioms Six.Radial.group_layout

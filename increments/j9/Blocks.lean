import ActiveEdge
/-! Finite geometry of the level partitions on at most six labels.
If two blocks do not cover the set, the partition is a perfect matching. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

structure Partition (S : Finset I) (R : I → Finset I) : Prop where
  own : ∀ i ∈ S, i ∈ R i
  sub : ∀ i, R i ⊆ S
  eq : ∀ i j, j ∈ R i → R j = R i
  two : ∀ i ∈ S, 2 ≤ (R i).card

def Few (S : Finset I) (R : I → Finset I) :=
  ∃ i ∈ S, ∃ j ∈ S, ∀ k ∈ S, k ∈ R i ∨ k ∈ R j

variable {R : I → Finset I}

lemma Partition.dis (P : Partition S R) (hj : j ∈ S) (h : j ∉ R i) : Disjoint (R i) (R j) := by
  refine Finset.disjoint_left.mpr ?_
  intro t ti tj
  have eq : R j = R i := (P.eq _ _ tj).symm.trans (P.eq _ _ ti)
  exact h (eq ▸ P.own j hj)

lemma Partition.three (P : Partition S R) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ji : j ∉ R i) (ki : k ∉ R i) (kj : k ∉ R j) :
    (R i).card = 2 ∧ (R j).card = 2 ∧ (R k).card = 2 ∧
      S = R i ∪ R j ∪ R k ∧ S = Finset.univ := by
  have sub : R i ∪ R j ∪ R k ⊆ S :=
    Finset.union_subset (Finset.union_subset (P.sub _) (P.sub _)) (P.sub _)
  have sz : (R i ∪ R j ∪ R k).card = (R i).card + (R j).card + (R k).card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨P.dis hk ki,P.dis hk kj⟩),Finset.card_union_of_disjoint (P.dis hj ji)]
  have lo := Finset.card_le_card sub
  have hi' := P.two _ hi
  have hj' := P.two _ hj
  have hk' := P.two _ hk
  have upper : S.card ≤ 6 := (Finset.card_le_univ _).trans (by decide)
  exact ⟨by omega,by omega,by omega,
    (Finset.eq_of_subset_of_card_le sub (by omega)).symm,
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [show (Finset.univ : Finset I).card = 6 by decide]; omega)⟩

lemma outside_two (h : ¬ Few S R) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ k ∈ S, k ∉ R i ∧ k ∉ R j := by
  by_contra! bad
  exact h ⟨i,hi,j,hj,fun k hk => or_iff_not_imp_left.mpr (bad k hk)⟩

lemma Partition.binary (P : Partition S R) (h : ¬ Few S R) (hi : i ∈ S) :
    (R i).card = 2 ∧ S = Finset.univ := by
  obtain ⟨j,hj,ji,_⟩ := outside_two h hi hi
  obtain ⟨k,hk,ki,kj⟩ := outside_two h hi hj
  have e := P.three hi hj hk ji ki kj
  exact ⟨e.1,e.2.2.2.2⟩

lemma Partition.only (P : Partition S R) (h : ¬ Few S R) (hi : i ∈ S)
    (ji : j ∈ R i) (ij : i ≠ j) : R i = {i,j} := by
  have sub : ({i,j} : Finset I) ⊆ R i := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨P.own _ hi,ji⟩
  exact (Finset.eq_of_subset_of_card_le sub (by rw [(P.binary h hi).1]; simp [ij])).symm

lemma Centred.partition (C : Centred μ V z w a b) (H : Window μ c u z w V a b) :
    Partition (corners V z w a b) (group V z w a b) := by
  refine ⟨fun i hi => group_iff.mpr ⟨self_fibre H.bp _,hi⟩,
    fun _ => Finset.inter_subset_right,?_,?_⟩
  · intro i j ji
    rw [group,group,fibre_eq (group_iff.mp ji).1]
  · intro i hi
    obtain ⟨j,hj,zij,wij⟩ := C.mate H hi
    have ne := gap_ne H.ap zij
    rw [V.valuation.map_sub_swap] at wij
    have sub : ({i,j} : Finset I) ⊆ group V z w a b i := by
      rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨group_iff.mpr ⟨self_fibre H.bp _,hi⟩,group_iff.mpr ⟨fibre_iff.mpr wij,hj⟩⟩
    simpa [ne] using Finset.card_le_card sub

end
end Six.Radial
#print axioms Six.Radial.Partition.binary

import CenterRadius
/-! A nontrivial angular separation among the five noncentral labels
has a two-label maximum in one column. The two extreme sets are disjoint. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

structure EndLevel (V : ValuationSubring K) (z : Point) (b : V.ValueGroup) : Prop where
  pos : 0 < b
  top : ∀ i, V.valuation (z i) ≤ b
  size : 2 ≤ (level V z b).card

lemma Centered.end_level (D : Centered μ q o z w u) (hv : underC V)
    (hi : i ≠ o) : ∃ b, EndLevel V z b := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => V.valuation (z k)) Finset.univ_nonempty
  let b := V.valuation (z j)
  have max (k) : V.valuation (z k) ≤ b := hj _ (Finset.mem_univ _)
  have p := (D.pos hv hi).trans_le (max i)
  refine ⟨b,p,max,?_⟩
  have many : ∃ l, l ≠ j ∧ V.valuation (z l) = b := by
    by_contra! alone
    have sm : V.valuation (∑ l ∈ Finset.univ.erase j, m μ l * z l) < b := by
      apply smallSum p
      intro l hl
      rw [map_mul,mval hv D.hm,one_mul]
      exact (max l).lt_of_ne (alone l (Finset.mem_erase.mp hl).1)
    have e : ∑ l ∈ Finset.univ.erase j, m μ l * z l = -(m μ j*z j) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),D.E.left.1,zero_sub]
    rw [e,V.valuation.map_neg,map_mul,mval hv D.hm,one_mul] at sm
    exact lt_irrefl _ sm
  obtain ⟨l,lj,hl⟩ := many
  have sub : ({l,j} : Finset I) ⊆ level V z b := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem_level.mpr hl,mem_level.mpr rfl⟩
  simpa [lj] using Finset.card_le_card sub

lemma EndLevel.pair (L : EndLevel V z b) (le : (level V z b).card ≤ 2) :
    ∃ i j, TopPair V z i j := by
  obtain ⟨i,j,ij,h⟩ := Finset.card_eq_two.mp (le.antisymm L.size)
  have ei : V.valuation (z i) = b := mem_level.mp (by rw [h]; simp)
  have ej : V.valuation (z j) = b := mem_level.mp (by rw [h]; simp)
  refine ⟨i,j,ij,ej.trans ei.symm,?_⟩
  intro k ki kj
  rw [ei]
  exact (L.top k).lt_of_ne fun eq =>
    (show k ∉ level V z b by simp [h,ki,kj]) (mem_level.mpr eq)

lemma extreme_pair (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o)
    (hj : j ≠ o) (lt : V.valuation (z i) < V.valuation (z j)) :
    (∃ a b, TopPair V z a b) ∨ (∃ a b, TopPair V w a b) := by
  obtain ⟨p,P⟩ := D.end_level hv hi
  obtain ⟨t,T⟩ := D.swap.end_level hv hj
  have gt : 1 < p*t := (D.unit hv hi).symm.trans_lt
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt.trans_le (P.top _))
      (T.top _) zero_le T.pos)
  have dis : Disjoint (level V z p) (level V w t) := by
    apply Finset.disjoint_left.mpr
    intro k hk kw
    have e := D.rad.units hv k
    rw [mem_level.mp hk,mem_level.mp kw] at e
    exact gt.not_ge e
  have sub : level V z p ∪ level V w t ⊆ Finset.univ.erase o := by
    intro k hk
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hk with h|h
    · have eq := mem_level.mp h
      rw [D.left,map_zero] at eq
      exact P.pos.ne eq
    · have eq := mem_level.mp h
      rw [D.right,map_zero] at eq
      exact T.pos.ne eq
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,show Fintype.card I = 6 by decide] at bound
  by_cases le : (level V z p).card ≤ 2
  · exact .inl (P.pair le)
  exact .inr (T.pair (by omega))

end
end Six.Center
#print axioms Six.Center.extreme_pair

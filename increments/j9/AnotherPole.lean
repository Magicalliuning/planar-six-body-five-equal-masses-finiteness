import WindowSplit
/-! A single exceptional inverse-distance pole would be visible in
the total potential. The two occurrences of its unordered pair have
the same sign and cannot cancel each other. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

theorem another_pole (H : Window μ c u z w V a b)
    (p : 1 < V.valuation (u i j)) :
    ∃ k l, 1 < V.valuation (u k l) ∧ (k ≠ i ∨ l ≠ j) ∧ (k ≠ j ∨ l ≠ i) := by
  by_contra! alone
  have ne : i ≠ j := by
    rintro rfl; rw [H.E.diag,map_zero] at p
    exact one_pos.not_gt p
  let g := Cut.pair (m μ) u
  let f (k l : I) := g k l -
    ((if k = i then (if l = j then g i j else 0) else 0) +
     (if k = j then (if l = i then g i j else 0) else 0))
  have bounded (k l : I) : V.valuation (f k l) ≤ 1 := by
    have sym : g j i = g i j := by unfold g Cut.pair; rw [H.E.symm j i,mul_comm (m μ j)]
    by_cases ki : k = i
    · by_cases lj : l = j
      · simp [f,ki,lj,ne]
      simp only [f,ki,lj,if_true,if_false,ne,add_zero,sub_zero]
      unfold g; rw [Cut.pair,map_mul,map_mul,mval H.hv H.hm,mval H.hv H.hm,
        one_mul,one_mul]
      exact le_of_not_gt fun h => ne (alone i l h (.inr lj)).1
    by_cases kj : k = j
    · by_cases li : l = i
      · simp [f,kj,li,ne.symm,sym]
      simp only [f,kj,li,if_true,if_false,ne.symm,add_zero,sub_zero]
      unfold g; rw [Cut.pair,map_mul,map_mul,mval H.hv H.hm,mval H.hv H.hm,one_mul,one_mul]
      exact le_of_not_gt fun h => li (alone j l h (.inl ne.symm)).2
    simp only [f,ki,kj,if_false,add_zero,sub_zero]
    unfold g; rw [Cut.pair,map_mul,map_mul,mval H.hv H.hm,mval H.hv H.hm,one_mul,one_mul]
    exact le_of_not_gt fun h => kj (alone k l h (.inl ki)).1
  have upper : V.valuation (∑ k, ∑ l, f k l) ≤ 1 :=
    V.valuation.map_sum_le fun k _ => V.valuation.map_sum_le fun l _ => bounded k l
  have rows (k : I) : ∑ l, f k l = (∑ l, g k l) -
      ((if k = i then g i j else 0) + (if k = j then g i j else 0)) := by
    by_cases e : k = i
    · subst k; simp [f,ne,Finset.sum_sub_distrib]
    by_cases e' : k = j
    · subst k; simp [f,ne.symm,Finset.sum_sub_distrib]
    simp [f,e,e']
  simp_rw [rows] at upper
  have total : ∑ k, ∑ l, g k l = 2*constC c := H.E.energy
  rw [Finset.sum_sub_distrib,total,Finset.sum_add_distrib,Finset.sum_ite_eq' _ i,
    Finset.sum_ite_eq' _ j,if_pos (Finset.mem_univ _),if_pos (Finset.mem_univ _),← two_mul] at upper
  have two : V.valuation 2 = 1 := by rw [← map_ofNat constC 2]; exact const_unit H.hv _ (by norm_num)
  have low := V.valuation.map_sub_le (show V.valuation (2*constC c) ≤ 1 by
    rw [map_mul,two,one_mul]; exact (V.valuation_le_one_iff _).mpr (H.hv _)) upper
  rw [sub_sub_cancel,map_mul,two,one_mul] at low
  unfold g at low
  rw [Cut.pair,map_mul,map_mul,mval H.hv H.hm,mval H.hv H.hm,one_mul,one_mul] at low
  exact p.not_ge low

end
end Six.Radial
#print axioms Six.Radial.another_pole

import OneZero
/-! At any place at least two labels away from the one-sided centre
remain bounded in the z-column. In the borderline case the two
bounded labels have exactly the same scale. -/
namespace Six.Angle.OneZero
open Cut
noncomputable section
variable {μ : ℝ} {q : Config} {V : ValuationSubring K} {z w : Point} {u : Edges}
    {S : Finset I} {o i j : I}
variable (P : OneZero μ q o z w u) (hv : underC V)
include P hv

lemma bounded_balance (ext : ∀ k ∉ S, 1 < V.valuation (z k)) :
    V.valuation (∑ k ∈ S, m μ k*w k) < 1 := by
  have e := P.E.right.1
  rw [← Finset.sum_add_sum_compl S] at e
  rw [eq_neg_of_add_eq_zero_left e,V.valuation.map_neg]
  apply smallSum one_pos
  intro k hk
  rw [map_mul,mval hv P.hm,one_mul]
  exact P.pole_small hv (ext k (Finset.mem_compl.mp hk))

lemma bounded_mate (io : i ≠ o) :
    ∃ j, j ≠ o ∧ j ≠ i ∧ V.valuation (z j) ≤ 1 := by
  by_contra! all
  have ext : ∀ k ∉ ({o,i} : Finset I), 1 < V.valuation (z k) := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact all k hk.1 hk.2
  have wh := P.bounded_balance hv ext
  rw [Finset.sum_pair io.symm,P.one,mul_one] at wh
  have wi := V.valuation.map_sub_eq_of_lt_right (wh.trans_eq (mval hv P.hm o).symm)
  rw [add_sub_cancel_left,map_mul,mval hv P.hm,one_mul,mval hv P.hm] at wi
  have zi := P.unit hv io
  rw [wi,mul_one] at zi
  have gw : V.valuation (w o-w i) ≤ 1 := V.valuation.map_sub_le (by rw [P.one,map_one]) wi.le
  have gz : V.valuation (z o-z i) = 1 := by rw [P.zero,zero_sub,V.valuation.map_neg,zi]
  have strong : 1 ≤ V.valuation (u o i) := by
    have t := congrArg V.valuation (P.E.dist o i io.symm)
    rw [map_mul,map_pow,map_mul,gz,one_mul,map_one] at t
    by_contra! low
    exact ((mul_le_of_le_one_right zero_le gw).trans_lt
      (pow_lt_one₀ zero_le low (by decide : 2 ≠ 0))).ne t
  have small : V.valuation (outsideForce μ u z {o,i} o) < 1 := by
    apply smallSum one_pos
    intro k hk
    rw [map_mul,mval hv P.hm,one_mul]
    exact (P.center_weak hv (ext k (Finset.mem_compl.mp hk))).1
  have row := cut_identity P.E {o,i} o
  rw [Finset.sum_pair io.symm,show force u z o o = 0 by simp [force],mul_zero,zero_add,
    P.zero] at row
  have tiny := congrArg V.valuation (eq_neg_of_add_eq_zero_right row)
  rw [V.valuation.map_neg,map_mul,mval hv P.hm,one_mul,force,map_mul,gz,mul_one,map_pow] at tiny
  exact (one_le_pow₀ strong).not_gt (tiny.symm.trans_lt small)

theorem two_bounded : ∃ i j, i ≠ o ∧ j ≠ o ∧ i ≠ j ∧
    V.valuation (z i) ≤ 1 ∧ V.valuation (z j) ≤ 1 := by
  obtain ⟨k,hk⟩ := exists_ne o
  obtain ⟨i,io,_,hi⟩ := P.bounded_mate hv hk
  obtain ⟨j,jo,ji,hj⟩ := P.bounded_mate hv io
  exact ⟨i,j,io,jo,ji.symm,hi,hj⟩

lemma compare_w (io : i ≠ o) (jo : j ≠ o) (ij : i ≠ j)
    (hi : V.valuation (z i) ≤ 1)
    (ext : ∀ k ∉ ({o,i,j} : Finset I), 1 < V.valuation (z k)) :
    V.valuation (w j) ≤ V.valuation (w i) := by
  have eq := P.unit hv io
  have hi' : 1 ≤ V.valuation (w i) :=
    eq.symm.trans_le (mul_le_of_le_one_left zero_le hi)
  by_contra! lt
  have low := P.bounded_balance hv ext
  rw [Finset.sum_insert (by simp [io.symm,jo.symm]),Finset.sum_pair ij,P.one,mul_one,
    ← add_assoc] at low
  have first : V.valuation (m μ o + m μ i*w i) ≤ V.valuation (w i) := by
    apply V.valuation.map_add_le
    · rw [mval hv P.hm]; exact hi'
    · rw [map_mul,mval hv P.hm,one_mul]
  have maxj : V.valuation (m μ j*w j) = V.valuation (w j) := by
    rw [map_mul,mval hv P.hm,one_mul]
  rw [V.valuation.map_add_eq_of_lt_right ((first.trans_lt lt).trans_eq maxj.symm),maxj] at low
  exact (hi'.trans lt.le).not_gt low

theorem same_scale (io : i ≠ o) (jo : j ≠ o) (ij : i ≠ j)
    (hi : V.valuation (z i) ≤ 1) (hj : V.valuation (z j) ≤ 1)
    (ext : ∀ k ∉ ({o,i,j} : Finset I), 1 < V.valuation (z k)) :
    V.valuation (z i) = V.valuation (z j) := by
  have ext' : ∀ k ∉ ({o,j,i} : Finset I), 1 < V.valuation (z k) := by
    rw [Finset.pair_comm j i]; exact ext
  have hw := le_antisymm (P.compare_w hv jo io ij.symm hj ext') (P.compare_w hv io jo ij hi ext)
  rw [P.rev hv io,P.rev hv jo,inv_inj] at hw
  exact hw

end
end Six.Angle.OneZero
#print axioms Six.Angle.OneZero.two_bounded
#print axioms Six.Angle.OneZero.same_scale

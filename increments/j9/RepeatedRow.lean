import UnequalGaps
import LinkTest
/-! If two of three labels sharing w are also close in z, their
mutual inverse distance has a pole. The other two inverse distances
are bounded. These implications do not use a special mass ratio. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

structure DoubleRow (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (i j k : I) : Prop where
  first : i ∈ corners V z w a b
  second : j ∈ corners V z w a b
  third : k ∈ corners V z w a b
  ne : i ≠ j
  near : V.valuation (z i-z j) < a
  far : V.valuation (z i-z k) = a
  row : fibre V w b i = {i,j,k}

lemma DoubleRow.flip (g : DoubleRow V z w a b i j k) : DoubleRow V z w a b j i k := by
  have near := g.near
  rw [V.valuation.map_sub_swap] at near
  have ji : j ∈ fibre V w b i := by rw [g.row]; simp
  exact ⟨g.second,g.first,g.third,g.ne.symm,near,
    (shift (near.trans_eq g.far.symm)).trans g.far,
    by rw [fibre_eq ji,g.row,Finset.insert_comm]⟩

lemma DoubleRow.low (g : DoubleRow V z w a b i j k) (Q : Quiet V z w u a b)
    (ap : 0 < a) {l} (lj : l ≠ j) (lk : l ≠ k) :
    V.valuation (force u z i l) < a := by
  by_cases li : l = i
  · simpa [force,li] using ap
  apply Q _ (corner_iff.mp g.first).2
  rw [V.valuation.map_sub_swap]
  exact le_of_not_gt fun h => (show l ∉ fibre V w b i by simp [g.row,li,lj,lk]) (fibre_iff.mpr h)

lemma DoubleRow.bounded (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) : V.valuation (force u z i j) ≤ a := by
  by_contra! gt
  have ik := gap_ne H.ap g.far
  have jk := gap_ne H.ap g.flip.far
  have hi := two_balance H.E H.hv H.hm jk ((corner_iff.mp g.first).1.trans_lt gt) rfl
    (fun _ lj lk => (g.low Q H.ap lj lk).trans gt)
  have hj := two_balance H.E H.hv H.hm ik ((corner_iff.mp g.second).1.trans_lt gt)
    (force_flip H.E V i j) (fun _ li lk => (g.flip.low Q H.ap li lk).trans gt)
  exact big_double_impossible H.E g.ne ik jk hi.second.symm (hj.first.trans hj.second.symm)
    g.near g.far

lemma DoubleRow.link (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) : V.valuation (u i k) ≤ 1 := by
  by_contra! big
  have gt : a < V.valuation (force u z i k) := by
    rw [force,map_mul,map_pow,g.far]
    exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ big (by decide))
  have jk := gap_ne H.ap g.flip.far
  have q := two_balance H.E H.hv H.hm jk.symm ((corner_iff.mp g.first).1.trans_lt gt) rfl
    (fun _ lk lj => (g.low Q H.ap lj lk).trans gt)
  exact gt.not_ge (q.second.symm.trans_le (g.bounded H Q))

lemma DoubleRow.distance (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (bound : V.valuation (u i j) ≤ 1) :
    V.valuation (w i-w k) ≤ a⁻¹ := by
  have alone : Solo V u z a i k := by
    intro l _ lk
    by_cases lj : l = j
    · subst l
      rw [force,map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le bound)).trans_lt g.near
    exact g.low Q H.ap lj lk
  have ne := gap_ne H.ap g.far
  have peak := alone.error H.E H.hm H.hv H.ap ne
  have e := V.valuation.map_sub_eq_of_lt_left
    (show V.valuation (z i-m μ k*force u z i k) < V.valuation (z i) from
      peak.trans_eq (corner_iff.mp g.first).1.symm)
  rw [sub_sub_cancel,map_mul,mval H.hv H.hm,one_mul,(corner_iff.mp g.first).1] at e
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  apply le_of_mul_le_mul_left _ H.ap
  rw [mul_inv_cancel₀ H.ap.ne',← e,← map_mul,L.work i k ne]
  exact g.link H Q

theorem DoubleRow.pole (g : DoubleRow V z w a b i j k) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) : 1 < V.valuation (u i j) := by
  by_contra! le
  have p := g.distance H Q le
  rw [H.E.symm] at le
  have q := g.flip.distance H Q le
  have small := V.valuation.map_sub_le p q
  rw [sub_sub_sub_cancel_right] at small
  have e := congrArg V.valuation (H.E.dist j i g.ne.symm)
  rw [H.E.symm j i,map_mul,map_pow,map_mul,V.valuation.map_sub_swap (z j),
    V.valuation.map_sub_swap (w j),map_one] at e
  rw [H.E.symm] at le
  exact (lt_irrefl (1:V.ValueGroup)) (e.symm.trans_lt
    ((mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le le)).trans_lt
      ((mul_lt_mul_of_lt_of_le_of_nonneg_of_pos g.near small zero_le
        (inv_pos.mpr H.ap)).trans_eq (mul_inv_cancel₀ H.ap.ne'))))

end
end Six.Radial
#print axioms Six.Radial.DoubleRow.pole

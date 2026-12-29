import BoxCenter
/-! Three labels in the box cannot all reach the first scale.
A crossing would force all z gaps to be small. Without a crossing,
all w gaps are small. Each contradicts a mass moment. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma Window.no_three_cross (H : Window μ c u z w V a b)
    (G : Global V z a) (n : (box V z w a b).card = 3)
    (full : ∀ i ∈ box V z w a b, V.valuation (z i) = a)
    (hi : i ∈ box V z w a b) (hj : j ∈ box V z w a b)
    (ij : i ≠ j) (high : a ≤ V.valuation (force u z i j))
    (far : b ≤ V.valuation (w i-w j)) : False := by
  obtain ⟨k,hk,ki,kj⟩ := choose_third n hi hj ij
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have dw := (V.valuation.map_sub_le (box_mem.mp hi).2 (box_mem.mp hj).2).antisymm far
  have big : 1 < V.valuation (u i j) := by
    rw [← L.work i j ij,map_mul]
    exact H.large.trans_le (mul_le_mul high far zero_le zero_le)
  have peak : b < V.valuation (force u w i j) := by
    rw [force,map_mul,map_pow,dw]
    exact lt_mul_of_one_lt_left H.bp (one_lt_pow₀ big (by decide))
  have low {r s} (hr : r ∈ box V z w a b) (hs : s ∈ box V z w a b)
      (rs : r ≠ s) (kr : k ≠ r) (ks : k ≠ s)
      (l : I) (ls : l ≠ s) (lk : l ≠ k) :
      V.valuation (force u w r l) < V.valuation (force u w i j) := by
    by_cases mem : l ∈ box V z w a b
    · have lr := (Angle.three_cover n.le hr hs hk rs kr ks mem).resolve_right
        (fun e => e.elim ls lk)
      rw [lr,force,sub_self,mul_zero,map_zero]
      exact H.bp.trans peak
    exact (H.outside_small G (full _ hr) mem).2.trans peak
  have irow := two_balance H.E.swap H.hv H.hm kj.symm ((box_mem.mp hi).2.trans_lt peak) rfl
    (low hi hj ij ki kj)
  have jrow := two_balance H.E.swap H.hv H.hm ki.symm ((box_mem.mp hj).2.trans_lt peak)
    (force_flip H.E.swap V i j) (low hj hi ij.symm kj ki)
  have gap : b ≤ V.valuation (w i-w k) := by
    have e : V.valuation (force u w k i) = V.valuation (force u w k j) := by
      rw [force_flip H.E.swap V i k,force_flip H.E.swap V j k,irow.second,jrow.second]
    exact dw.ge.trans (triangle_gaps H.E.swap ki.symm ij kj
      irow.second e)
  have uk : 1 < V.valuation (u i k) := by
    by_contra! le
    have s := peak.trans_eq irow.second.symm
    rw [force,map_mul,map_pow] at s
    exact s.not_ge ((mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le le)).trans
      (V.valuation.map_sub_le (box_mem.mp hi).2 (box_mem.mp hk).2))
  obtain ⟨l,hl,zl⟩ := H.far_z G (full _ hi)
  rcases Angle.three_cover n.le hi hj hk ij ki kj hl with e|e|e
  · rw [e,sub_self,map_zero] at zl; exact H.ap.ne zl
  · rw [e] at zl; exact big.not_ge (small_inv H zl.ge far).le
  · rw [e] at zl; exact uk.not_ge (small_inv H zl.ge gap).le

theorem Window.three_low (H : Window μ c u z w V a b)
    (G : Global V z a) (n : (box V z w a b).card = 3) :
    ∃ i ∈ box V z w a b, V.valuation (z i) < a := by
  by_contra! none
  have full (i) (hi : i ∈ box V z w a b) := (G i).antisymm (none i hi)
  obtain ⟨i,ci⟩ := H.corner
  have hi := corner_in ci
  have close (r) (hr : r ∈ box V z w a b) :
      ∃ s ∈ box V z w a b, r ≠ s ∧ V.valuation (w r-w s) < b := by
    obtain ⟨s,hs,ne,ge⟩ := H.zlead G (full _ hr)
    exact ⟨s,hs,ne,lt_of_not_ge (H.no_three_cross G n full hr hs ne ge)⟩
  obtain ⟨j,hj,far⟩ := sum_far H.hm H.hv H.bp (H.wsum G full) hi (corner_iff.mp ci).2
  obtain ⟨k,hk,ik,near⟩ := close i hi
  have ij : i ≠ j := by rintro rfl; rw [sub_self,map_zero] at far; exact H.bp.not_ge far
  have kj : k ≠ j := fun e => near.not_ge (e.symm ▸ far)
  obtain ⟨l,hl,jl,t⟩ := close j hj
  rw [V.valuation.map_sub_swap] at t
  rcases Angle.three_cover n.le hi hj hk ij ik.symm kj hl with e|e|e
  · rw [e] at t; exact far.not_gt t
  · exact jl e.symm
  · rw [e] at t; exact far.not_gt (two_close near t)

end
end Six.Radial
#print axioms Six.Radial.Window.three_low

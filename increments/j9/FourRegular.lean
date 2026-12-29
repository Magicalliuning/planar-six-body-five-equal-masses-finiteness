import ContactLimit
/-! A unit-mass quadruple with at least three equal squared radii
has no pole of any internal inverse distance. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {b : V.ValueGroup}

theorem Circle3.regular (a : Circle3 V z w A) (H : Units V z w)
    (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ)
    (card : (level V z 1).card = 4)
    (unit : ∀ i ∈ level V z 1, mass μ i = 1)
    {x y : I} (hx : x ∈ level V z 1) (hy : y ∈ level V z 1) :
    V.valuation (u x y) ≤ 1 := by
  by_contra! pole
  obtain ⟨i,ai,j,aj,up⟩ := a.find_edge H E hv hm hx hy pole
  have hi := a.1 ai
  have hj := a.1 aj
  have ij : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at up; exact one_pos.not_gt up
  obtain ⟨big,same⟩ := H.equal_contact E hi hj (a.2.1 i ai j aj) up
  obtain ⟨clz,clw⟩ := close_gaps E big same
  obtain ⟨l,hl,dz,dw⟩ := a.far H E hv hm ai
  have il : i ≠ l := by rintro rfl; simp at dz
  have jl : j ≠ l := by rintro rfl; exact clz.ne dz
  have weak := inv_le_of_far E dz dw
  have weak' : V.valuation (u j l) ≤ 1 := by
    rw [V.valuation.map_sub_swap] at clz clw
    exact inv_le_of_far E ((shift (clz.trans_eq dz.symm)).trans dz)
      ((shift (clw.trans_eq dw.symm)).trans dw)
  have non : ((((level V z 1).erase i).erase j).erase l).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (by simp [il.symm,jl.symm,hl]),
        Finset.card_erase_of_mem (by simp [ij.symm,hj]),
        Finset.card_erase_of_mem hi,card]
    decide
  obtain ⟨k,hk⟩ := non
  simp only [Finset.mem_erase] at hk
  obtain ⟨kl,kj,ki,hk⟩ := hk
  have zi := balance_four H E hv hm card hi hj hk hl
    ij ki.symm il kj.symm jl kl big rfl weak
  have zj := balance_four H E hv hm card hj hi hk hl
    ij.symm kj.symm jl ki.symm il kl big (force_flip E V i j) weak'
  have wc : (level V w 1).card = 4 := by rwa [H.equal_level]
  have mw {t : I} (h : t ∈ level V z 1) : t ∈ level V w 1 := by rwa [H.equal_level]
  have wi := balance_four H.swap E.swap hv hm wc (mw hi) (mw hj) (mw hk) (mw hl)
    ij ki.symm il kj.symm jl kl big same weak
  have wj := balance_four H.swap E.swap hv hm wc (mw hj) (mw hi) (mw hk) (mw hl)
    ij.symm kj.symm jl ki.symm il kl big ((force_flip E.swap V i j).trans same) weak'
  have t := Triangle.mass_test E hv hm (zero_lt_one.trans big)
    ij ki.symm kj.symm (unit i hi) (unit j hj) zi wi zj wj
  rw [unit k hk] at t
  norm_num at t

end
end Six.Angle
#print axioms Six.Angle.Circle3.regular

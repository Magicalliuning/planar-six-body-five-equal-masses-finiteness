import Contact
/-! Among four labels, three on one circle suffice to find a
common distant vertex in both columns for an equal-radius collision. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {b : V.ValueGroup}

def Circle3 (V : ValuationSubring K) (z w : Point) (A : Finset I) : Prop :=
  A ⊆ level V z 1 ∧
  (∀ i ∈ A, ∀ j ∈ A, z i*w i = z j*w j) ∧
  ∀ i ∈ level V z 1, i ∉ A → ∀ j ∈ level V z 1, j ∉ A → i = j

lemma Circle3.find_edge (a : Circle3 V z w A) (H : Units V z w)
    (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ)
    (hi : i ∈ level V z 1) (hj : j ∈ level V z 1)
    (hu : 1 < V.valuation (u i j)) :
    ∃ x ∈ A, ∃ y ∈ A, 1 < V.valuation (u x y) := by
  have at_left {x y} (hx : x ∈ A) (hy : y ∈ level V z 1)
      (h : 1 < V.valuation (u x y)) : ∃ t ∈ A, 1 < V.valuation (u x t) := by
    by_cases mem : y ∈ A
    · exact ⟨y,mem,h⟩
    obtain ⟨t,ht,_,ne,pt⟩ := H.another E hv hm (a.1 hx) hy h
    exact ⟨t,by_contra fun nt => ne (a.2.2 t ht nt y hy mem),pt⟩
  by_cases ai : i ∈ A
  · exact ⟨i,ai,at_left ai hj hu⟩
  have aj : j ∈ A := by
    by_contra nj
    rw [a.2.2 i hi ai j hj nj,E.diag,map_zero] at hu
    exact one_pos.not_gt hu
  rw [E.symm] at hu
  exact ⟨j,aj,at_left aj hi hu⟩

lemma Circle3.far (a : Circle3 V z w A) (H : Units V z w)
    (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ) (hi : i ∈ A) :
    ∃ l ∈ level V z 1, V.valuation (z i-z l) = 1 ∧ V.valuation (w i-w l) = 1 := by
  have gap (t : I) (ht : t ∈ A) : V.valuation (w i-w t) = V.valuation (z i-z t) := by
    have rel : z i * (w i-w t) = -(w t * (z i-z t)) := by
      linear_combination a.2.1 i hi t ht
    have h := congrArg V.valuation rel
    rwa [map_mul,V.valuation.map_neg,map_mul,mem_level.mp (a.1 hi),H.unit_w (a.1 ht),
        one_mul,one_mul] at h
  obtain ⟨d,hd,zd⟩ := H.far E hv hm (a.1 hi)
  by_cases ad : d ∈ A
  · exact ⟨d,hd,zd,(gap d ad).trans zd⟩
  obtain ⟨e,he,we⟩ := H.swap.far E.swap hv hm
    (show i ∈ level V w 1 by rw [H.equal_level]; exact a.1 hi)
  rw [H.equal_level] at he
  by_cases ae : e ∈ A
  · exact ⟨e,he,(gap e ae).symm.trans we,we⟩
  exact ⟨d,hd,zd,by rwa [a.2.2 d hd ad e he ae]⟩

lemma inv_le_of_far (E : Equations μ c u z w)
    (hz : V.valuation (z i-z j) = 1) (hw : V.valuation (w i-w j) = 1) :
    V.valuation (u i j) ≤ 1 := by
  have ij : i ≠ j := by rintro rfl; simp at hz
  have h := congrArg V.valuation (E.dist i j ij)
  rw [map_mul,map_pow,map_mul,hz,hw,mul_one,mul_one,map_one] at h
  exact le_of_not_gt fun gt => (one_lt_pow₀ gt (by decide : 2 ≠ 0)).ne h.symm

lemma balance_four (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ)
    (card : (level V z 1).card = 4)
    (hi : i ∈ level V z 1) (hj : j ∈ level V z 1)
    (hk : k ∈ level V z 1) (hl : l ∈ level V z 1)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (big : 1 < b) (peak : V.valuation (force u z i j) = b)
    (weak : V.valuation (u i l) ≤ 1) :
    Triangle.Two V b u z i j k := by
  apply two_balance E hv hm jk ((mem_level.mp hi).trans_lt big) peak
  intro t tj tk
  by_cases mem : t ∈ level V z 1
  · by_cases eq : t = l
    · subst t; exact (bound_edge hi hl weak).trans_lt big
    have cover := @three_cover ((level V z 1).erase l) i j k
      (by rw [Finset.card_erase_of_mem hl,card])
      (Finset.mem_erase.mpr ⟨il,hi⟩) (Finset.mem_erase.mpr ⟨jl,hj⟩)
      (Finset.mem_erase.mpr ⟨kl,hk⟩) ij ik.symm jk.symm
    have ti : t = i := (cover (Finset.mem_erase.mpr ⟨eq,mem⟩)).resolve_right
      (fun h => h.elim tj tk)
    subst t
    simpa [force] using zero_lt_one.trans big
  · exact (H.cross_force E (fun e => mem (mem_level.mpr
      (e.symm.trans (mem_level.mp hi))))).trans ((mem_level.mp hi).trans_lt big)

end
end Six.Angle

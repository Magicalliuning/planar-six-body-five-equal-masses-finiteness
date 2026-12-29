import ExtremeBox
/-! In a selected box below a maximum of z, the leading z moment
vanishes. If all retained labels reach this z level, their w moment
vanishes as well, by summing the w force rows. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma Window.zsum (H : Window μ c u z w V a b) (G : Global V z a) :
    V.valuation (∑ i ∈ box V z w a b, m μ i * z i) < a := by
  have e := Finset.sum_add_sum_compl (box V z w a b) (fun i => m μ i * z i)
  rw [H.E.left.1] at e
  rw [eq_neg_of_add_eq_zero_left e,V.valuation.map_neg]
  apply smallSum H.ap
  intro i hi
  rw [map_mul,mval H.hv H.hm,one_mul]
  exact H.swap.cross_cap (lt_of_not_ge fun h =>
    Finset.mem_compl.mp hi (box_mem.mpr ⟨G _,h⟩))

lemma Window.wsum (H : Window μ c u z w V a b) (G : Global V z a)
    (full : ∀ i ∈ box V z w a b, V.valuation (z i) = a) :
    V.valuation (∑ i ∈ box V z w a b, m μ i * w i) < b := by
  rw [center_cut H.E.swap]
  apply smallSum H.bp
  intro i hi
  rw [map_mul,mval H.hv H.hm,one_mul]
  apply smallSum H.bp
  intro j hj
  rw [map_mul,mval H.hv H.hm,one_mul]
  exact (H.outside_small G (full _ hi) (Finset.mem_compl.mp hj)).2

lemma sum_far (hm : 0 < μ) (hv : underC V) (p : 0 < a)
    (sm : V.valuation (∑ i ∈ S, m μ i*z i) < a)
    (hi : i ∈ S) (top : V.valuation (z i)=a) :
    ∃ j ∈ S, a ≤ V.valuation (z i-z j) := by
  by_contra! no
  have near : V.valuation (∑ j ∈ S, m μ j*(z i-z j)) < a := by
    apply smallSum p
    intro j hj
    rw [map_mul,mval hv hm,one_mul]
    exact no j hj
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at near
  have h := V.valuation.map_add_lt near sm
  rw [sub_add_cancel,map_mul,mass_unit hm hv ⟨i,hi⟩,one_mul,top] at h
  exact lt_irrefl _ h

lemma Window.far_z (H : Window μ c u z w V a b) (G : Global V z a)
    (top : V.valuation (z i)=a) :
    ∃ j ∈ box V z w a b, V.valuation (z i-z j) = a := by
  obtain ⟨j,hj,le⟩ := sum_far H.hm H.hv H.ap (H.zsum G) (H.high_here top) top
  exact ⟨_,hj,(V.valuation.map_sub_le top.le (G _)).antisymm le⟩

lemma high_row (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (p : 0 < a) (hi : V.valuation (z i) = a) :
    ∃ j, i ≠ j ∧ a ≤ V.valuation (force u z i j) := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  by_contra! none
  have bad : V.valuation (z i) < a := by
    rw [← L.row i]
    apply smallSum p
    intro j _
    rw [map_mul,mval hv hm,one_mul]
    by_cases ne : i = j
    · simpa [ne,force] using p
    · exact none _ ne
  exact bad.ne hi

lemma Window.zlead (H : Window μ c u z w V a b) (G : Global V z a)
    (top : V.valuation (z i) = a) :
    ∃ j ∈ box V z w a b, i ≠ j ∧ a ≤ V.valuation (force u z i j) := by
  obtain ⟨j,ne,h⟩ := high_row H.E H.hm H.hv H.ap top
  exact ⟨j,by_contra fun out => h.not_gt (H.outside_small G top out).1,ne,h⟩

lemma choose_third (n : S.card = 3) (_hi : i ∈ S) (_hj : j ∈ S) (ij : i ≠ j) :
    ∃ k ∈ S, k ≠ i ∧ k ≠ j := by
  by_contra! no
  have sub : S ⊆ ({i,j}: Finset I) := fun t ht =>
    Finset.mem_insert.mpr (or_iff_not_imp_left.mpr
      (fun e => Finset.mem_singleton.mpr (no t ht e)))
  have e := Finset.card_le_card sub
  simp [n,ij] at e

end
end Six.Radial
#print axioms Six.Radial.Window.zsum
#print axioms Six.Radial.Window.wsum

import PeakBinary
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {i j : I} {b : V.ValueGroup}

lemma lin_le (hv : underC V) (hm : 0 < μ) (z : Point) (i j : I) :
    V.valuation (lin μ z i j) ≤ max (V.valuation (z i)) (V.valuation (z j)) := by
  unfold lin
  apply (V.valuation.map_add ..).trans
  rw [map_mul,map_mul,mval hv hm,mval hv hm,one_mul,one_mul]

lemma weight_le (hv : underC V) (hm : 0 < μ) (H : Units V z w) (i j : I) :
    V.valuation (weightFn μ z w i j) ≤
      max (V.valuation (z i)) (V.valuation (z j)) *
      max (V.valuation (z i))⁻¹ (V.valuation (z j))⁻¹ := by
  rw [weightFn,map_mul,← H.rev,← H.rev]
  exact mul_le_mul (lin_le hv hm z i j) (lin_le hv hm w i j) zero_le zero_le

lemma weight_same (hv : underC V) (hm : 0 < μ) (H : Units V z w)
    (e : V.valuation (z i) = V.valuation (z j)) :
    V.valuation (weightFn μ z w i j) ≤ 1 := by
  apply (weight_le hv hm H i j).trans
  rw [e,max_self,max_self,mul_inv_cancel₀ (H.left j).ne']

lemma lin_nonzero (hv : underC V) (hm : 0 < μ) (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    lin μ z i j ≠ 0 := by
  intro he
  apply ne
  have t := congrArg V.valuation (eq_neg_of_add_eq_zero_left he)
  rwa [map_mul,V.valuation.map_neg,map_mul,mval hv hm,mval hv hm,one_mul,one_mul] at t

lemma weight_nonzero (hv : underC V) (hm : 0 < μ) (H : Units V z w)
    (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    weightFn μ z w i j ≠ 0 := mul_ne_zero (lin_nonzero hv hm ne) (lin_nonzero hv hm (H.diff ne))

/-- Uniform bounds on all pair functions at a binary place. If the
binary is the small z level, exchange the two columns before estimating. -/
lemma Binary.weights (B : Binary V z i j)
    (hm : 0 < μ) (F : FamilyPoint μ q z w u) (r : radii q z w)
    (off : ∀ k, q k ≠ 0) (hv : underC V) :
    ∃ D : V.ValueGroup, 1 < D ∧
      V.valuation (weightFn μ z w i j) * D^3 ≤ 1 ∧
      ∀ a b, V.valuation (weightFn μ z w a b) ≤ D := by
  obtain ⟨c,cn,rest⟩ := B.rest
  have H := units_of_off_center hv r off
  have ed : Edge z i j := ⟨V,hv,B⟩
  have al := ed.alignment hm F r off
  have cp : 0 < c := by
    obtain ⟨l,hl⟩ : (level V z c).Nonempty := Finset.card_pos.mp (by
      rw [rest,Finset.card_compl,show ({i,j}:Finset I).card = 2 by simp [B.distinct]]; decide)
    exact (H.left l).trans_eq (mem_level.mp hl)
  let D := max c (V.valuation (z i)) * max c⁻¹ (V.valuation (z i))⁻¹
  have vals (l) : V.valuation (z l) = c ∨ V.valuation (z l) = V.valuation (z i) := by
    by_cases he : l ∈ ({i,j} : Finset I)
    · exact .inr (mem_level.mp (by rwa [B.pair]))
    · exact .inl (mem_level.mp (by rw [rest]; exact Finset.mem_compl.mpr he))
  have le (a b) : V.valuation (weightFn μ z w a b) ≤ D := by
    apply (weight_le hv hm H a b).trans
    have t (l) : V.valuation (z l) ≤ max c (V.valuation (z i)) ∧
        (V.valuation (z l))⁻¹ ≤ max c⁻¹ (V.valuation (z i))⁻¹ := by
      rcases vals l with e|e <;> rw [e]
      · exact ⟨le_max_left ..,le_max_left ..⟩
      · exact ⟨le_max_right ..,le_max_right ..⟩
    exact mul_le_mul (max_le (t a).1 (t b).1) (max_le (t a).2 (t b).2) zero_le zero_le
  refine ⟨D,?_,?_,le⟩
  · unfold D
    rcases lt_or_gt_of_ne cn with h|h
    · rw [max_eq_right h.le,max_eq_left ((inv_lt_inv₀ (H.left i) cp).mpr h).le,
        ← div_eq_mul_inv]
      exact (lt_div_iff₀ cp).mpr (by rwa [one_mul])
    · rw [max_eq_left h.le,max_eq_right ((inv_lt_inv₀ cp (H.left i)).mpr h).le,
        ← div_eq_mul_inv]
      exact (lt_div_iff₀ (H.left i)).mpr (by rwa [one_mul])
  · unfold D
    rcases lt_or_gt_of_ne cn with h|h
    · rw [max_eq_right h.le,max_eq_left ((inv_lt_inv₀ (H.left i) cp).mpr h).le,
        ← div_eq_mul_inv]
      exact B.large_side F.eqs hv hm H rest h al
    · have hw : c⁻¹ < V.valuation (w i) := by
        rw [H.rev]; exact (inv_lt_inv₀ cp (H.left i)).mpr h
      have invrest := (H.inverse_level c).trans rest
      have al' : lin μ w i j * (m μ i * z i) = lin μ z i j * (m μ j * w j) := by
        unfold lin at al ⊢
        linear_combination al
      have h' := (B.reverse H).large_side F.eqs.swap hv hm H.swap invrest hw al'
      rw [weight_swap,H.rev,div_eq_mul_inv,inv_inv,mul_comm _ c] at h'
      rw [max_eq_left h.le,max_eq_right ((inv_lt_inv₀ cp (H.left i)).mpr h).le]
      exact h'

end
end Six.Angle
#print axioms Six.Angle.Binary.weights

import CircleScale
import EqualClosed
/-! With internal inverse distances bounded in two complementary levels,
the complete force graphs can be read off after a single complex rotation.
No seven-product assumption at this place is needed. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {b : V.ValueGroup}

lemma Units.full_clique (H : Units V z w) (E : Equations μ c u z w)
    (hb : 1 < b) (non : S.Nonempty) (inside : ∀ i ∈ S, V.valuation (z i) = b)
    (outside : ∀ i ∉ S, V.valuation (w i) = b) (reg : Internal V u S) :
    Clique V.valuation z u b S := by
  have small (i) (hi : i ∉ S) : V.valuation (z i) < b := by
    have h := H i
    rw [outside i hi] at h
    exact (le_of_not_gt fun gt =>
      (one_lt_mul_of_lt_of_le gt hb.le).ne h.symm).trans_lt hb
  obtain ⟨t,ht⟩ := non
  refine ⟨hb,?_,small,⟨t,ht,inside t ht⟩,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · exact (inside i hi).le
    · exact (small i hi).le
  · intro i hi j hj ne
    exact H.full_force E (inside i hi) (inside j hj) ne (reg i hi j hj)

lemma level_cover {p d : V.ValueGroup} (H : Units V z w)
    (E : Equations μ c u z w) (lt : d < p)
    (core : level V z d = S) (wing : level V z p = Sᶜ)
    (nc : S.Nonempty) (nw : Sᶜ.Nonempty)
    (rc : Internal V u S) (rw' : Internal V u Sᶜ) :
    ∃ (Z W : Point) (a : K), Equations μ c u Z W ∧ Cover V Z W u (V.valuation a) S Sᶜ := by
  obtain ⟨i,hi⟩ := nc
  obtain ⟨j,hj⟩ := nw
  have wi : w i ≠ 0 := V.valuation.pos_iff.mp (H.swap.left i)
  have zj : z j ≠ 0 := V.valuation.pos_iff.mp (H.left j)
  obtain ⟨r,hr⟩ := squareRoot (w i/z j)
  have rn : r ≠ 0 := by
    intro e; rw [e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact div_ne_zero wi zj hr.symm
  have eq : r * z j = r⁻¹ * w i := by
    apply mul_left_cancel₀ rn
    rw [← mul_assoc,← sq,hr,div_mul_cancel₀ _ zj,← mul_assoc,mul_inv_cancel₀ rn,one_mul]
  let Z := rescale r z
  let W := rescale r⁻¹ w
  let β := V.valuation (r*z j)
  have H' : Units V Z W := H.rotate rn
  have E' : Equations μ c u Z W := E.rotate rn
  have valc (t) (ht : t ∈ S) : V.valuation (z t) = d := mem_level.mp (by rwa [core])
  have valw (t) (ht : t ∈ Sᶜ) : V.valuation (z t) = p := mem_level.mp (by rwa [wing])
  have large (t) (ht : t ∈ Sᶜ) : V.valuation (Z t) = β := by
    unfold Z rescale β
    rw [map_mul,map_mul,valw t ht,valw j hj]
  have short (t) (ht : t ∈ S) : V.valuation (W t) = β := by
    unfold W rescale β
    rw [eq,map_mul,map_mul,H.rev,H.rev,valc t ht,valc i hi]
  have gt : 1 < β := by
    have low : V.valuation (Z i) < β := by
      unfold Z rescale β
      rw [map_mul,map_mul,valc i hi,valw j hj]
      exact mul_lt_mul_of_pos_left lt (V.valuation.pos_iff.mpr rn)
    have h := H' i
    rw [short i hi] at h
    by_contra! le
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (low.trans_le le) le).ne h
  have wc (t) (ht : t ∉ Sᶜ) := short t (Finset.notMem_compl.mp ht)
  have zw (t) (ht : t ∉ S) := large t (Finset.mem_compl.mpr ht)
  exact ⟨Z,W,r*z j,E',H'.swap.full_clique E'.swap gt ⟨i,hi⟩ short zw rc,
    H'.full_clique E' gt ⟨j,hj⟩ large wc rw',wc,zw⟩

lemma unequal_at_split {p d : V.ValueGroup} (H : Units V z w)
    (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (lt : d < p) (card : S.card = 4) (core : level V z d = S) (wing : level V z p = Sᶜ)
    (rc : Internal V u S) (rw' : Internal V u Sᶜ) : 5 ∈ S := by
  obtain ⟨Z,W,a,E',g⟩ := level_cover H E lt core wing
    (Finset.card_pos.mp (by rw [card]; decide))
    (Finset.card_pos.mp (by rw [Finset.card_compl,card]; decide)) rc rw'
  obtain ⟨x,y,d,t,h⟩ := residue_chart g E' hm hv rfl
  obtain ⟨_,_,_,_,h'⟩ :=
    chart_specialize (baseMap hv) (M := fun k => (mass μ k : ℂ)) (e := c) h
  exact (chart_placement hm card h' hc strict).1

end
end Six.Angle
#print axioms Six.Angle.unequal_at_split

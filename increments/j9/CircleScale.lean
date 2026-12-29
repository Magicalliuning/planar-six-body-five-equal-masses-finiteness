import FourRegular
/-! The local regularity test is independent of rotation.
The inverse column is rescaled by the reciprocal factor. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {b : V.ValueGroup}

def Internal (V : ValuationSubring K) (u : Edges) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, V.valuation (u i j) ≤ 1

lemma Units.rotate (H : Units V z w) {r : K} (hr : r ≠ 0) :
    Units V (rescale r z) (rescale r⁻¹ w) := by
  intro i
  unfold rescale
  rw [map_mul,map_mul,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hr,map_one,one_mul,H i]

lemma scaled_level {r : K} (hr : r ≠ 0) :
    level V (rescale r z) (V.valuation r * b) = level V z b := by
  ext i
  rw [mem_level,mem_level,rescale,map_mul,mul_right_inj' ((V.valuation.pos_iff.mpr hr).ne')]

lemma four_regular (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ)
    (lev : level V z b = S) (card : S.card = 4)
    (unit : ∀ i ∈ S, mass μ i = 1)
    (sub : A ⊆ S) (equal : ∀ i ∈ A, ∀ j ∈ A, z i*w i = z j*w j)
    (single : ∀ i ∈ S, i ∉ A → ∀ j ∈ S, j ∉ A → i = j) :
    Internal V u S := by
  obtain ⟨i,hi⟩ : S.Nonempty := Finset.card_pos.mp (by rw [card]; decide)
  have zi := mem_level.mp (show i ∈ level V z b by rwa [lev])
  let r := (z i)⁻¹
  have rn : r ≠ 0 := inv_ne_zero (V.valuation.pos_iff.mp (H.left i))
  have e : V.valuation r * b = 1 := by
    unfold r
    rw [map_inv₀,← zi,inv_mul_cancel₀ (H.left i).ne']
  have L : level V (rescale r z) 1 = S := by rw [← e,scaled_level rn,lev]
  have rad (j) : rescale r z j * rescale r⁻¹ w j = z j*w j := by
    unfold rescale
    rw [mul_mul_mul_comm,mul_inv_cancel₀ rn,one_mul]
  have a : Circle3 V (rescale r z) (rescale r⁻¹ w) A := by
    unfold Circle3
    rw [L]
    refine ⟨sub,?_,single⟩
    intro j hj k hk
    rw [rad,rad,equal j hj k hk]
  intro j hj k hk
  exact a.regular (H.rotate rn) (E.rotate rn) hv hm
    (by rwa [L]) (by rwa [L]) (by rwa [L]) (by rwa [L])

lemma Units.full_force (H : Units V z w) (E : Equations μ c u z w)
    (hi : V.valuation (z i) = b) (hj : V.valuation (z j) = b)
    (ij : i ≠ j) (bounded : V.valuation (u i j) ≤ 1) :
    V.valuation (force u z i j) = b := by
  have bp := (H.left i).trans_eq hi
  have dz := V.valuation.map_sub_le hi.le hj.le
  have dw : V.valuation (w i - w j) ≤ b⁻¹ :=
    V.valuation.map_sub_le (by rw [H.rev,hi]) (by rw [H.rev,hj])
  have h := congrArg V.valuation (E.dist i j ij)
  rw [map_mul,map_pow,map_mul,map_one] at h
  have uu : V.valuation (u i j) = 1 := by
    refine bounded.eq_of_not_lt ?_
    intro lt
    apply (lt_irrefl (1 : V.ValueGroup))
    calc
      _ = _ := h.symm
      _ ≤ V.valuation (u i j)^2 * (b*b⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul dz dw zero_le zero_le) zero_le
      _ < 1 := by
        rw [mul_inv_cancel₀ bp.ne',mul_one]
        exact pow_lt_one₀ zero_le lt (by decide)
  rw [uu,one_pow,one_mul] at h
  rw [force,map_mul,map_pow,uu,one_pow,one_mul]
  refine dz.eq_of_not_lt ?_
  intro lt
  exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt dw zero_le
    (inv_pos.mpr bp)).ne (h.trans (mul_inv_cancel₀ bp.ne').symm)

end
end Six.Angle
#print axioms Six.Angle.four_regular

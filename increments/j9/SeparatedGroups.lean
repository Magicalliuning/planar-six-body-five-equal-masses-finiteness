import GroupGaps
import LargeActiveGroup
import ZeroLargeActive

/-! Separation inequalities with no distinguished crossing or choice of endpoints. -/
namespace Six.Radial
open Cut
noncomputable section
variable {μ c : ℝ} {V : ValuationSubring K} {z w : Point} {u : Edges}
  {a b d : V.ValueGroup} {U : Finset I}

lemma Separated.at_top (S : Separated V z w b d U)
    (H : Window μ c u z w V a b) (gz : Global V z a) (gw : Global V w b)
    (hd : a*b ≤ d) (hn : μ ≠ 1/4) : ∀ p ∈ U, V.valuation (z p) = a := by
  intro p hp
  apply (gz p).eq_of_not_lt
  intro low
  refine zero_large_active_impossible hn H gw S.size S.apart ?_
  intro q hq
  have big := H.large.trans_le hd
  have small : (d^2*b)⁻¹ < a := by
    apply (inv_lt_iff_one_lt_mul₀ (mul_pos (pow_pos (zero_lt_one.trans big) 2) H.bp)).mpr
    calc
      1 < a*b := H.large
      _ ≤ d^2*(a*b) := le_mul_of_one_le_left zero_le (one_le_pow₀ big.le)
      _ = _ := by ac_rfl
  have adjacent : V.valuation (z q-z p) < a :=
    (S.close q hq p hp).trans_lt small
  rw [show z q = z q-z p+z p by ring]
  exact V.valuation.map_add_lt adjacent low

lemma Separated.impossible_ge_one (S : Separated V z w b d U)
    (H : Window μ c u z w V a b) (gz : Global V z a) (gw : Global V w b)
    (hd : a*b ≤ d) (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5*(2+μ))^3 < (5+μ)*c^3) : False := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < U.card from lt_of_lt_of_le (by decide) S.size)
  exact large_active_group_impossible_ge_one hm hc strict H gz gw hd S.size hp
    S.close S.apart (S.at_top H gz gw hd (by linarith))
    (fun q hq _ => (S.outside p hp q hq).trans_eq (V.valuation.map_sub_swap ..))

end
end Six.Radial
#print axioms Six.Radial.Separated.at_top
#print axioms Six.Radial.Separated.impossible_ge_one

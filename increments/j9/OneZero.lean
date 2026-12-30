import RegionBlock
/-! A possible one-sided centre has z_o = 0 and w_o ≠ 0.
Scale the columns reciprocally so w_o = 1. The other products
z_i w_i are the fixed, positive physical squared radii. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

structure OneZero (μ : ℝ) (q : Config) (o : I) (z w : Point) (u : Edges) : Prop where
  hm : 0 < μ
  phys : UnitForce μ q
  center : q o = 0
  E : Equations μ (inertia μ q) u z w
  rad : radii q z w
  zero : z o = 0
  one : w o = 1

namespace OneZero
variable {μ : ℝ} {q : Config} {V : ValuationSubring K} {z w : Point} {u : Edges}
    {S : Finset I} {o i j : I}
variable (P : OneZero μ q o z w u) (hv : underC V)
include P hv

lemma unit (hi : i ≠ o) : V.valuation (z i)*V.valuation (w i) = 1 := by
  have n : q i ≠ 0 := fun e => P.phys.1.ne hi (e.trans P.center.symm)
  rw [← map_mul,P.rad i]
  exact const_unit hv _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr n)))

lemma posZ (hi : i ≠ o) : 0 < V.valuation (z i) :=
  pos_of_mul_pos_left (one_pos.trans_eq (P.unit hv hi).symm) zero_le

lemma posW (hi : i ≠ o) : 0 < V.valuation (w i) :=
  pos_of_mul_pos_right (one_pos.trans_eq (P.unit hv hi).symm) zero_le

lemma rev (hi : i ≠ o) : V.valuation (w i) = (V.valuation (z i))⁻¹ :=
  (inv_eq_of_mul_eq_one_right (P.unit hv hi)).symm

lemma pole_small (lt : 1 < V.valuation (z i)) : V.valuation (w i) < 1 := by
  have io : i ≠ o := by rintro rfl; simp [P.zero] at lt
  rw [P.rev hv io]
  exact inv_lt_one_of_one_lt₀ lt

lemma unit_gap (ei : i ≠ o) (ej : j ≠ o) (h : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (w i) ≠ V.valuation (w j) ∧
    1 < V.valuation (z i-z j)*V.valuation (w i-w j) := by
  have ne : V.valuation (w i) ≠ V.valuation (w j) := by
    rw [P.rev hv ei,P.rev hv ej]
    exact inv_injective.ne h
  refine ⟨ne,?_⟩
  rw [unequal_diff h,unequal_diff ne]
  rcases lt_or_gt_of_ne h with lt|gt
  · exact (P.unit hv ei).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (lt.trans_le (le_max_right ..)) (le_max_left ..) zero_le ((P.posW hv ei).trans_le (le_max_left ..)))
  · exact (P.unit hv ej).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (gt.trans_le (le_max_left ..)) (le_max_right ..) zero_le ((P.posW hv ej).trans_le (le_max_right ..)))

omit hv in
lemma weak_of_gaps (ij : i ≠ j) (big : 1 < V.valuation (z i-z j)*V.valuation (w i-w j)) :
    V.valuation (u i j) < 1 := by
  have eq := congrArg V.valuation (P.E.dist i j ij)
  rw [map_mul,map_pow,map_mul,map_one] at eq
  by_contra! high
  exact big.not_ge ((le_mul_of_one_le_left zero_le (one_le_pow₀ high)).trans_eq eq)

lemma cross (ei : i ≠ o) (h : V.valuation (z i) ≠ V.valuation (z j))
    (side : j = o → 1 < V.valuation (z i)) :
    V.valuation (force u z i j) < V.valuation (z i) ∧
    V.valuation (force u w i j) < V.valuation (w i) := by
  have ij : i ≠ j := by rintro rfl; contradiction
  have aux : V.valuation (w i) ≠ V.valuation (w j) ∧
      1 < V.valuation (z i-z j)*V.valuation (w i-w j) := by
    by_cases e : j = o
    · subst j
      have hi := side rfl
      have low := P.pole_small hv hi
      rw [P.zero,P.one,sub_zero,map_one,V.valuation.map_sub_eq_of_lt_right
        (low.trans_eq (map_one V.valuation).symm),map_one,mul_one]
      exact ⟨low.ne,hi⟩
    · exact P.unit_gap hv ei e h
  obtain ⟨ne,big⟩ := aux
  have weak := P.weak_of_gaps ij big
  have L : Laws (m μ) z w u := cut_laws P.E (Equiv.refl _)
  have R : Laws (m μ) w z u := cut_laws P.E.swap (Equiv.refl _)
  constructor
  · have e := congrArg V.valuation (L.work i j ij)
    rw [map_mul,unequal_diff ne] at e
    apply lt_of_mul_lt_mul_right _ (P.posW hv ei).le
    rw [P.unit hv ei]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le).trans_lt (e.trans_lt weak)
  · have e := congrArg V.valuation (R.work i j ij)
    rw [map_mul,unequal_diff h] at e
    apply lt_of_mul_lt_mul_right _ (P.posZ hv ei).le
    rw [mul_comm (V.valuation (w i)),P.unit hv ei]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le).trans_lt (e.trans_lt weak)

lemma center_weak (high : 1 < V.valuation (z j)) :
    V.valuation (force u z o j) < 1 ∧ V.valuation (force u w o j) < 1 := by
  have jo : j ≠ o := by rintro rfl; simp [P.zero] at high
  have low := P.pole_small hv high
  have g : V.valuation (w o-w j) = 1 := by
    rw [P.one,V.valuation.map_sub_eq_of_lt_left (low.trans_eq (map_one V.valuation).symm),map_one]
  have big : 1 < V.valuation (z o-z j)*V.valuation (w o-w j) := by
    rw [g,mul_one,P.zero,zero_sub,V.valuation.map_neg];exact high
  have weak := P.weak_of_gaps jo.symm big
  have L : Laws (m μ) z w u := cut_laws P.E (Equiv.refl _)
  have e := congrArg V.valuation (L.work o j jo.symm)
  rw [map_mul,g,mul_one] at e
  refine ⟨e.trans_lt weak,?_⟩
  rw [force,map_mul,g,mul_one,map_pow]
  exact pow_lt_one₀ zero_le weak (by decide : 3 ≠ 0)

end OneZero
end
end Six.Angle
#print axioms Six.Angle.OneZero.cross
#print axioms Six.Angle.OneZero.center_weak

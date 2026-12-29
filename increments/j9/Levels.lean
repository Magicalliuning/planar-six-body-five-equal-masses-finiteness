import RadiusSplit
/-! Fixed radii, no central label. All estimates use multiplicative
valuations trivial on ℂ. A level collects the indices of equal z-value.
Compare §3 of Jandhyala, Zenodo 25688389. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S : Finset I} {b : V.ValueGroup}

/-- The product of the two moduli is one at each noncentral label. -/
def Units (V : ValuationSubring K) (z w : Point) :=
  ∀ i, V.valuation (z i) * V.valuation (w i) = 1

lemma units_of_off_center (hv : underC V) (r : radii q z w)
    (h : ∀ i, q i ≠ 0) : Units V z w := by
  intro i
  rw [← map_mul,r i]
  exact const_unit hv _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h i))))

lemma Units.left (H : Units V z w) (i : I) : 0 < V.valuation (z i) :=
  pos_of_ne_zero (by intro e; have h := H i; rw [e,zero_mul] at h; exact zero_ne_one h)

lemma Units.swap (H : Units V z w) : Units V w z := by
  intro i; rw [mul_comm,H i]

lemma Units.rev (H : Units V z w) (i : I) :
    V.valuation (w i) = (V.valuation (z i))⁻¹ :=
  (inv_eq_of_mul_eq_one_right (H i)).symm

lemma Units.diff (H : Units V z w) {i j : I}
    (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (w i) ≠ V.valuation (w j) := by
  rw [H.rev,H.rev]
  exact inv_injective.ne ne

def level (V : ValuationSubring K) (z : Point) (b : V.ValueGroup) :=
  Finset.univ.filter fun i => V.valuation (z i) = b

@[simp] lemma mem_level {i} : i ∈ level V z b ↔ V.valuation (z i) = b := by simp [level]

lemma Units.inverse_level (H : Units V z w) (b : V.ValueGroup) :
    level V w b⁻¹ = level V z b := by
  ext i
  rw [mem_level,mem_level,H.rev,inv_inj]

lemma unequal_diff {i j : I} (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (z i - z j) = max (V.valuation (z i)) (V.valuation (z j)) := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [V.valuation.map_sub_eq_of_lt_right h,max_eq_right h.le]
  · rw [V.valuation.map_sub_eq_of_lt_left h,max_eq_left h.le]

lemma Units.cross_inv (H : Units V z w) {c : ℝ} (E : Equations μ c u z w)
    {i j : I} (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (u i j) < 1 := by
  have big : 1 < V.valuation (z i - z j) * V.valuation (w i - w j) := by
    rw [unequal_diff ne,unequal_diff (H.diff ne)]
    rcases lt_or_gt_of_ne ne with l|l
    · exact (H i).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (l.trans_le (le_max_right ..)) (le_max_left ..) zero_le ((H.swap.left i).trans_le (le_max_left ..)))
    · exact (H j).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (l.trans_le (le_max_left ..)) (le_max_right ..) zero_le ((H.swap.left j).trans_le (le_max_right ..)))
  have t := congrArg V.valuation (E.dist i j (by rintro rfl; contradiction))
  rw [map_mul,map_pow,map_mul,map_one] at t
  by_contra! hu
  exact big.not_ge ((le_mul_of_one_le_left zero_le (one_le_pow₀ hu)).trans_eq t)

lemma Units.cross_force (H : Units V z w) {c : ℝ} (E : Equations μ c u z w)
    {i j : I} (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    V.valuation (force u z i j) < V.valuation (z i) := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have t := congrArg V.valuation (L.work i j (by rintro rfl; contradiction))
  rw [map_mul,unequal_diff (H.diff ne)] at t
  apply lt_of_mul_lt_mul_right _ (H.swap.left i).le
  rw [H i]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le)
    (t.trans_lt (H.cross_inv E ne))

end
end Six.Angle
#print axioms Six.Angle.Units.cross_force

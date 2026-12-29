import HubLayers
/-! If every spoke to a marked label is fixed, all squared distances
are fixed. Away from the centre the translated rows suffice. At the
centre use the three-label argument. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma Spokes.off_bound (H : Spokes o z w) (E : Equations μ c u z w) (hm : 0 < μ)
    (hv : underC V) (unit : V.valuation (z o) * V.valuation (w o) = 1) (i : I) :
    V.valuation (z i) ≤ V.valuation (z o) := by
  by_cases hi : i = o
  · exact le_of_eq (by rw [hi])
  have pos : 0 < V.valuation (w o) := by
    apply pos_of_ne_zero
    intro e; rw [e,mul_zero] at unit; exact zero_ne_one unit
  have le : V.valuation (z i-z o) ≤ V.valuation (z o) := by
    apply le_of_mul_le_mul_right _ pos
    rw [unit]
    exact (mul_le_mul_of_nonneg_left (H.swap.bound E.swap hm hv hi) zero_le).trans_eq
      (H.unit E hv hi)
  have e := V.valuation.map_add_le le (le_refl (V.valuation (z o)))
  rwa [sub_add_cancel] at e

lemma Spokes.at_center (H : Spokes o z w) (F : FamilyPoint μ q z w u)
    (hm : 0 < μ) (hv : underC V) (zo : z o = 0) (i j : I) :
    V.valuation ((z i-z j)*(w i-w j)) ≤ 1 := by
  have wo := (F.trace.1 o).mp zo
  have r : radii q z w := fun l => radii_of_fixed F.trace (by
    simpa only [zo,wo,sub_zero] using H l)
  have D := Center.of_point hm F r ((center_iff F.trace r o).mp zo)
  by_cases hi : i = o
  · subst i
    rw [map_mul,V.valuation.map_sub_swap,V.valuation.map_sub_swap (w o),← map_mul]
    exact (V.valuation_le_one_iff _).mpr ((fixed_iff_bounded _).mp (H j) V hv)
  by_cases hj : j = o
  · subst j
    exact (V.valuation_le_one_iff _).mpr ((fixed_iff_bounded _).mp (H i) V hv)
  have eq : V.valuation (z i) = V.valuation (z j) := le_antisymm
    (le_of_not_gt (Center.no_separation D hv hj hi)) (le_of_not_gt (Center.no_separation D hv hi hj))
  have wq : V.valuation (w i) = V.valuation (w j) := by rw [D.rev hv,D.rev hv,eq]
  rw [map_mul]
  exact (mul_le_mul (V.valuation.map_sub_le eq.le le_rfl) (V.valuation.map_sub_le wq.le le_rfl)
    zero_le zero_le).trans_eq (D.unit hv hj)

theorem Spokes.all_fixed (H : Spokes o z w) (F : FamilyPoint μ q z w u)
    (hm : 0 < μ) (i j : I) : Fixed ((z i-z j)*(w i-w j)) := by
  rw [fixed_iff_bounded]
  intro v hv
  rw [← v.valuation_le_one_iff]
  by_cases zo : z o = 0
  · exact H.at_center F hm hv zo i j
  have unit := (F.eqs.fixed_axis hm H).unit hv
    (mul_ne_zero zo (mt (F.trace.1 o).mpr zo))
  rw [map_mul] at unit ⊢
  exact (mul_le_mul
    (v.valuation.map_sub_le (H.off_bound F.eqs hm hv unit i) (H.off_bound F.eqs hm hv unit j))
    (v.valuation.map_sub_le
      (H.swap.off_bound F.eqs.swap hm hv ((mul_comm ..).trans unit) i)
      (H.swap.off_bound F.eqs.swap hm hv ((mul_comm ..).trans unit) j))
    zero_le zero_le).trans_eq unit

end
end Six
#print axioms Six.Spokes.all_fixed

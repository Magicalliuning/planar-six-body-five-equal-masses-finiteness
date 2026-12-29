import MatchElimination
/-! A local alternative to the final polynomial star calculation.
At a level of four unit masses with three equal radii, an internal
collision would give a forbidden isolated double triangle. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {i j k l : I}
  {b : V.ValueGroup}

lemma two_balance (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ)
    (jk : j ≠ k) (si : V.valuation (z i) < b) (peak : V.valuation (force u z i j) = b)
    (low : ∀ l, l ≠ j → l ≠ k → V.valuation (force u z i l) < b) :
    Triangle.Two V b u z i j k := by
  refine ⟨si,peak,?_,low⟩
  have bp := lt_of_le_of_lt zero_le si
  let f := fun l => m μ l * force u z i l
  have tail : V.valuation (∑ l ∈ (Finset.univ.erase j).erase k, f l) < b := by
    apply smallSum bp
    intro l hl
    have t := Finset.mem_erase.mp hl
    unfold f
    rw [map_mul,mval hv hm,one_mul]
    exact low l (Finset.mem_erase.mp t.2).1 t.1
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have cut : f k = (z i - ∑ l ∈ (Finset.univ.erase j).erase k, f l) - f j := by
    have d : ∑ l, f l = z i := L.row i
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ j),
        ← Finset.sum_erase_add _ f (show k ∈ Finset.univ.erase j by simp [jk.symm])] at d
    linear_combination d
  have fj : V.valuation (f j) = b := by unfold f; rw [map_mul,mval hv hm,one_mul,peak]
  have fk := congrArg V.valuation cut
  rw [V.valuation.map_sub_eq_of_lt_right
    ((V.valuation.map_sub_lt si tail).trans_eq fj.symm),fj] at fk
  unfold f at fk
  rwa [map_mul,mval hv hm,one_mul] at fk

lemma force_flip (E : Equations μ c u z w) (V : ValuationSubring K) (i j : I) :
    V.valuation (force u z j i) = V.valuation (force u z i j) := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  rw [L.flip j i,V.valuation.map_neg]

lemma Units.unit_w (H : Units V z w) (hi : i ∈ level V z 1) : V.valuation (w i) = 1 := by
  rw [H.rev,mem_level.mp hi,inv_one]

lemma Units.equal_level (H : Units V z w) : level V w 1 = level V z 1 := by
  simpa only [inv_one] using H.inverse_level 1

lemma bound_edge
    (hi : i ∈ level V z 1) (hj : j ∈ level V z 1)
    (hu : V.valuation (u i j) ≤ 1) : V.valuation (force u z i j) ≤ 1 := by
  have hz := (mem_level.mp hi).le
  have hw := (mem_level.mp hj).le
  rw [force,map_mul,map_pow]
  exact mul_le_one₀ (pow_le_one₀ zero_le hu) zero_le (V.valuation.map_sub_le hz hw)

lemma Units.equal_contact (H : Units V z w) (E : Equations μ c u z w)
    (hi : i ∈ level V z 1) (hj : j ∈ level V z 1)
    (eq : z i*w i = z j*w j) (hu : 1 < V.valuation (u i j)) :
    1 < V.valuation (force u z i j) ∧
    V.valuation (force u w i j) = V.valuation (force u z i j) := by
  have ne : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at hu; exact one_pos.not_gt hu
  have rel : z i * (w i-w j) = -(w j * (z i-z j)) := by linear_combination eq
  have gap := congrArg V.valuation rel
  rw [map_mul,V.valuation.map_neg,map_mul,mem_level.mp hi,H.unit_w hj,one_mul,one_mul] at gap
  have same : V.valuation (force u w i j) = V.valuation (force u z i j) := by
    rw [force,force,map_mul,map_mul,gap]
  have e := congrArg V.valuation (Triangle.product E ne)
  rw [map_mul,map_pow,same] at e
  refine ⟨?_,same⟩
  by_contra! le
  exact (one_lt_pow₀ hu (by decide : 4 ≠ 0)).not_ge
    (e.symm.trans_le (mul_le_one₀ le zero_le le))

lemma close_gaps (E : Equations μ c u z w)
    (big : 1 < V.valuation (force u z i j))
    (same : V.valuation (force u w i j) = V.valuation (force u z i j)) :
    V.valuation (z i-z j) < 1 ∧ V.valuation (w i-w j) < 1 := by
  have ne : i ≠ j := by
    rintro rfl; simp [force] at big
  have e := congrArg V.valuation (Triangle.product E ne)
  rw [map_mul,map_pow,same,← sq,show 4 = (2:ℕ)*2 by decide,pow_mul] at e
  have fe := (sq_eq_sq₀ zero_le zero_le).mp e
  have up : 1 < V.valuation (u i j) :=
    (one_lt_pow_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp (big.trans_eq fe)
  have less : V.valuation (u i j) < V.valuation (force u z i j) := by
    rw [fe,sq]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans up) up
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ V.valuation (force u w i j) from zero_le)
    rw [← map_mul,L.dual i j ne,mul_one,same]
    exact less
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ V.valuation (force u z i j) from zero_le)
    rw [← map_mul,L.work i j ne,mul_one]
    exact less

end
end Six.Angle

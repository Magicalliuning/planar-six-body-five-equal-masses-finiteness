import StarClosed
/-! At an outermost body, every inward radial component is nonnegative.
The central label is at radius zero, so its denominator can be retained
exactly even when all other distances are bounded by the diameter. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma radius_max (hm : 0 < μ) (P : UnitForce μ q) (ho : q o = 0)
    (top : ∀ j, ‖q j‖ ≤ ‖q i‖) :
    5 + μ + 7 * mass μ o ≤ 8 * ‖q i‖^3 := by
  let R := ‖q i‖
  have rp : 0 < R := by
    by_contra! h
    have zero (j) : q j = 0 := norm_eq_zero.mp ((top j).trans h |>.antisymm (norm_nonneg _))
    exact (by decide : (0:I) ≠ 1) (P.1 ((zero 0).trans (zero 1).symm))
  let g (j : I) := R^2 - inner ℝ (q i) (q j)
  let f (j : I) := mass μ j / ‖q j-q i‖^3 * g j
  have gz (j) : 0 ≤ g j := by
    apply sub_nonneg.mpr
    rw [sq]
    exact (real_inner_le_norm (q i) (q j)).trans
      (mul_le_mul_of_nonneg_left (top j) rp.le)
  have tot : ∑ j, f j = R^2 := by
    have e := congrArg (fun x => inner ℝ (q i) x) (P.2.2 i)
    rw [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq] at e
    calc
      _ = -∑ j, inner ℝ (q i) ((mass μ j / ‖q j-q i‖^3) • (q j-q i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq]
        unfold f g R
        ring
      _ = _ := by rw [e]; unfold R; ring
  have t : ∑ j, mass μ j * g j = (5+μ)*R^2 := by
    unfold g
    simp_rw [mul_sub,← real_inner_smul_right]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_mass,← inner_sum,P.2.1,
      inner_zero_right,sub_zero]
  have lower (j : I) : mass μ j * g j + (if j = o then 7*mass μ o*R^2 else 0)
      ≤ 8*R^3 * f j := by
    by_cases jo : j = o
    · subst j
      simp only [f,g,ho,zero_sub,norm_neg,inner_zero_right,sub_zero,if_true]
      change _ ≤ 8*R^3 * (mass μ o / R^3 * R^2)
      apply le_of_eq
      field_simp
      ring
    rw [if_neg jo,add_zero]
    by_cases ji : j = i
    · subst j
      simp [f,g,R]
    have p := norm_sub_pos_iff.mpr (P.1.ne ji)
    have d : ‖q j-q i‖ ≤ 2*R := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (top j) le_rfl)
    have cube : ‖q j-q i‖^3 ≤ 8*R^3 := by
      calc
        _ ≤ (2*R)^3 := pow_le_pow_left₀ p.le d 3
        _ = _ := by ring
    calc
      _ = ‖q j-q i‖^3 * f j := by unfold f; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cube
        (mul_nonneg (div_nonneg (mass_pos hm j).le (pow_nonneg p.le _)) (gz j))
  have estimate := Finset.sum_le_sum (s := Finset.univ) fun j _ => lower j
  rw [Finset.sum_add_distrib,t,Finset.sum_ite_eq' _ o,if_pos (Finset.mem_univ _),
    ← Finset.mul_sum,tot,← add_mul] at estimate
  exact le_of_mul_le_mul_right estimate (pow_pos rp 2)

theorem large_radius (hm : 0 < μ) (P : UnitForce μ q) (ho : q o = 0) :
    ∃ i, i ≠ o ∧ mass μ o + 1/4 < ‖q i‖^3 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖q j‖) Finset.univ_nonempty
  have h := radius_max hm P ho (fun j => hi j (Finset.mem_univ _))
  have t : mass μ o + 1/4 < ‖q i‖^3 := by
    unfold mass at h ⊢
    split at h <;> simp_all only [if_true,if_false] <;> linarith
  exact ⟨i,by rintro rfl; rw [ho,norm_zero] at t; linarith [mass_pos hm i],t⟩

end
end Six.Center
#print axioms Six.Center.radius_max
#print axioms Six.Center.large_radius

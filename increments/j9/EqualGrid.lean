import ActiveGroups
import OuterPair
import LimitEnergy
/-! Ruling out the 2×3 complete grid of equal-mass planar 6-body central configurations (`μ = 1`,
Jandhyala Part I §5):
* `equal_parallel_three_fibres_impossible`: kills two size-3 active `z`-groups sharing all 3
  `w`-fibres in the `Disrupted` branch at `μ = 1` (needed by `ActiveTriples.disrupted_forces_large_active_ge_one`).
* `equal_quiet_grid_impossible`: kills a quiet 2×3 complete grid with all six corners (`Cells 1 ∧ AllSix`),
  using purely algebraic diagonal cancellation (`φ_x = -z_x + 2 ξ_x`, `ψ_x = -w_x + 2 η_x`) and
  elementary rational polynomial tangent bounds (zero derivatives, zero calculus). -/
namespace Six.Radial
open Cut Angle Center IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup}

/-! ### Part 1: Elementary real/complex energy bounds for equal masses (`μ = 1`) -/

private lemma mass_one_eq (i : I) : mass 1 i = 1 := by
  unfold mass; split_ifs <;> rfl

private lemma m_one_eq (i : I) : m 1 i = 1 := by
  rw [← real_mass, mass_one_eq, map_one]

private lemma equal_c_gt {c : ℝ} (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3) :
    (33 : ℝ) / 4 < c := by
  apply (pow_lt_pow_iff_left₀ (by norm_num) hc.le (by decide : 3 ≠ 0)).mp
  nlinarith

private lemma cbrt2_gt {r2 : ℝ} (hr2 : 0 < r2) (h2 : r2 ^ 3 = 2) : (5 : ℝ) / 4 < r2 := by
  apply (pow_lt_pow_iff_left₀ (by norm_num) hr2.le (by decide : 3 ≠ 0)).mp
  rw [h2]; norm_num

private lemma cbrt3_gt {r3 : ℝ} (hr3 : 0 < r3) (h3 : r3 ^ 3 = 3) : (36 : ℝ) / 25 < r3 := by
  apply (pow_lt_pow_iff_left₀ (by norm_num) hr3.le (by decide : 3 ≠ 0)).mp
  rw [h3]; norm_num

/-- Collapsed-column bound (Eq. (12) for equal masses `a_j = 1, c_1 = c_2 = 1`). -/
private lemma equal_collapse_bound {c r2 : ℝ} (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (hr2 : 0 < r2) (h2 : r2 ^ 3 = 2)
    {y₁ y₂ y₃ U₁ U₂ U₃ : ℂ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (hc1 : y₁ ^ 3 = 1 - U₁) (hc2 : y₂ ^ 3 = 1 - U₂) (hc3 : y₃ ^ 3 = 1 - U₃)
    (hrat : ∀ i j : Fin 3, ‖![U₁, U₂, U₃] i‖ ≤ 6 * ‖![U₁, U₂, U₃] j‖)
    (heq1 : (c : ℂ) = ((r2 : ℂ)⁻¹) * (y₁ + y₂ + y₃))
    (heq2 : (c : ℂ) = ((r2 : ℂ)⁻¹) * (y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2)) : False := by
  have hc_gt : (33 : ℝ) / 4 < c := equal_c_gt hc strict
  have hr2_gt : (5 : ℝ) / 4 < r2 := cbrt2_gt hr2 h2
  have hrc_gt : (165 : ℝ) / 16 < r2 * c := by nlinarith
  have hnorm1 : r2 * c = ‖y₁ + y₂ + y₃‖ := by
    have h := congrArg (fun x : ℂ => (r2 : ℂ) * x) heq1
    have hr2c : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hr2c, one_mul] at h
    have hn := congrArg norm h
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr2.le,
      Real.norm_of_nonneg hc.le] at hn
    exact hn
  have hnorm2 : r2 * c = ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2‖ := by
    have h := congrArg (fun x : ℂ => (r2 : ℂ) * x) heq2
    have hr2c : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hr2c, one_mul] at h
    have hn := congrArg norm h
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr2.le,
      Real.norm_of_nonneg hc.le] at hn
    exact hn
  by_cases hall : (54 : ℝ) / 100 ≤ ‖y₁‖ ∧ (54 : ℝ) / 100 ≤ ‖y₂‖ ∧ (54 : ℝ) / 100 ≤ ‖y₃‖
  · have hinv_le (y : ℂ) (hy : (54 : ℝ) / 100 ≤ ‖y‖) : ‖y⁻¹ ^ 2‖ ≤ 1 / ((54 : ℝ) / 100) ^ 2 := by
      rw [norm_pow, norm_inv, inv_pow, one_div]
      exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hy 2)
    have hle : r2 * c ≤ 3 * (1 / ((54 : ℝ) / 100) ^ 2) := by
      rw [hnorm2]
      calc ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2‖
          ≤ ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2‖ + ‖y₃⁻¹ ^ 2‖ := norm_add_le _ _
        _ ≤ (‖y₁⁻¹ ^ 2‖ + ‖y₂⁻¹ ^ 2‖) + ‖y₃⁻¹ ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 3 * (1 / ((54 : ℝ) / 100) ^ 2) := by
            linarith [hinv_le y₁ hall.1, hinv_le y₂ hall.2.1, hinv_le y₃ hall.2.2]
    linarith
  · have hex : ∃ idx : Fin 3, ‖![y₁, y₂, y₃] idx‖ < 54 / 100 := by
      by_contra! hge
      exact hall ⟨hge 0, hge 1, hge 2⟩
    obtain ⟨idx, hidx⟩ := hex
    have hU_idx : ‖![U₁, U₂, U₃] idx‖ ≤ 1 + ((54 : ℝ) / 100) ^ 3 := by
      have heq : ![U₁, U₂, U₃] idx = 1 - (![y₁, y₂, y₃] idx) ^ 3 := by
        fin_cases idx <;> simp [hc1, hc2, hc3]
      rw [heq]
      calc ‖1 - (![y₁, y₂, y₃] idx) ^ 3‖
          ≤ ‖(1 : ℂ)‖ + ‖(![y₁, y₂, y₃] idx) ^ 3‖ := norm_sub_le _ _
        _ = 1 + ‖![y₁, y₂, y₃] idx‖ ^ 3 := by rw [norm_one, norm_pow]
        _ ≤ 1 + ((54 : ℝ) / 100) ^ 3 := by
            gcongr
    have hy_le (j : Fin 3) : ‖![y₁, y₂, y₃] j‖ < 2 := by
      have hj3 : (![y₁, y₂, y₃] j) ^ 3 = 1 - ![U₁, U₂, U₃] j := by
        fin_cases j <;> simp [hc1, hc2, hc3]
      have hcube : ‖![y₁, y₂, y₃] j‖ ^ 3 < 2 ^ 3 := by
        rw [← norm_pow, hj3]
        have h1 : ‖1 - ![U₁, U₂, U₃] j‖ ≤ 1 + ‖![U₁, U₂, U₃] j‖ := by
          simpa only [norm_one] using norm_sub_le (1 : ℂ) (![U₁, U₂, U₃] j)
        have h2 := hrat j idx
        linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 3 ≠ 0)).mp hcube
    have hle : r2 * c ≤ 6 := by
      rw [hnorm1]
      calc ‖y₁ + y₂ + y₃‖
          ≤ ‖y₁ + y₂‖ + ‖y₃‖ := norm_add_le _ _
        _ ≤ (‖y₁‖ + ‖y₂‖) + ‖y₃‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 6 := by
            have h0 := hy_le 0; have h1 := hy_le 1; have h2 := hy_le 2
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
            linarith
    have _ := hy₁; have _ := hy₂; have _ := hy₃
    linarith

/-- One-regular-column bound when the other column collapses (`‖p_i‖ ≤ 6 ‖p_j‖`). -/
private lemma equal_one_regular_bound {y₁ y₂ y₃ p₁ p₂ p₃ k : ℂ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (heq1 : p₁ * (y₁ ^ 3 - 1) = k) (heq2 : p₂ * (y₂ ^ 3 - 1) = k) (heq3 : p₃ * (y₃ ^ 3 - 1) = k)
    (hrat : ∀ i j : Fin 3, ‖![p₁, p₂, p₃] i‖ ≤ 6 * ‖![p₁, p₂, p₃] j‖)
    (hsum : y₁ + y₂ + y₃ = y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2) :
    ‖y₁ + y₂ + y₃‖ ≤ 7 := by
  by_cases hall : (7 : ℝ) / 10 ≤ ‖y₁‖ ∧ (7 : ℝ) / 10 ≤ ‖y₂‖ ∧ (7 : ℝ) / 10 ≤ ‖y₃‖
  · rw [hsum]
    have hinv_le (y : ℂ) (hy : (7 : ℝ) / 10 ≤ ‖y‖) : ‖y⁻¹ ^ 2‖ ≤ 1 / ((7 : ℝ) / 10) ^ 2 := by
      rw [norm_pow, norm_inv, inv_pow, one_div]
      exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hy 2)
    calc ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2‖
        ≤ ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2‖ + ‖y₃⁻¹ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖y₁⁻¹ ^ 2‖ + ‖y₂⁻¹ ^ 2‖) + ‖y₃⁻¹ ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 7 := by linarith [hinv_le y₁ hall.1, hinv_le y₂ hall.2.1, hinv_le y₃ hall.2.2]
  · have hex : ∃ idx : Fin 3, ‖![y₁, y₂, y₃] idx‖ < 7 / 10 := by
      by_contra! hge; exact hall ⟨hge 0, hge 1, hge 2⟩
    obtain ⟨idx, hidx⟩ := hex
    have hk_le : ‖k‖ ≤ ‖![p₁, p₂, p₃] idx‖ * (1 + ((7 : ℝ) / 10) ^ 3) := by
      have hk_eq : k = ![p₁, p₂, p₃] idx * ((![y₁, y₂, y₃] idx) ^ 3 - 1) := by
        fin_cases idx <;> simp [heq1, heq2, heq3]
      rw [hk_eq, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖(![y₁, y₂, y₃] idx) ^ 3 - 1‖
          ≤ ‖(![y₁, y₂, y₃] idx) ^ 3‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖![y₁, y₂, y₃] idx‖ ^ 3 + 1 := by rw [norm_pow, norm_one]
        _ ≤ 1 + ((7 : ℝ) / 10) ^ 3 := by
            have : ‖![y₁, y₂, y₃] idx‖ ^ 3 ≤ ((7 : ℝ) / 10) ^ 3 :=
              pow_le_pow_left₀ (norm_nonneg _) hidx.le 3
            linarith
    have hy_le (j : Fin 3) : ‖![y₁, y₂, y₃] j‖ < 21 / 10 := by
      have hpj_pos : 0 < ‖![p₁, p₂, p₃] j‖ := norm_pos_iff.mpr (by fin_cases j <;> simp [hp₁, hp₂, hp₃])
      have hsub : ‖(![y₁, y₂, y₃] j) ^ 3 - 1‖ ≤ 6 * (1 + ((7 : ℝ) / 10) ^ 3) := by
        have heqj : ![p₁, p₂, p₃] j * ((![y₁, y₂, y₃] j) ^ 3 - 1) = k := by
          fin_cases j <;> simp [heq1, heq2, heq3]
        have hm : ‖![p₁, p₂, p₃] j‖ * ‖(![y₁, y₂, y₃] j) ^ 3 - 1‖ = ‖k‖ := by
          rw [← norm_mul, heqj]
        have h1 : ‖![p₁, p₂, p₃] j‖ * ‖(![y₁, y₂, y₃] j) ^ 3 - 1‖ ≤
            ‖![p₁, p₂, p₃] j‖ * (6 * (1 + ((7 : ℝ) / 10) ^ 3)) := by
          have hr := hrat idx j
          have hpos : (0 : ℝ) ≤ 1 + ((7 : ℝ) / 10) ^ 3 := by norm_num
          calc ‖![p₁, p₂, p₃] j‖ * ‖(![y₁, y₂, y₃] j) ^ 3 - 1‖
              = ‖k‖ := hm
            _ ≤ ‖![p₁, p₂, p₃] idx‖ * (1 + ((7 : ℝ) / 10) ^ 3) := hk_le
            _ ≤ (6 * ‖![p₁, p₂, p₃] j‖) * (1 + ((7 : ℝ) / 10) ^ 3) :=
                mul_le_mul_of_nonneg_right hr hpos
            _ = ‖![p₁, p₂, p₃] j‖ * (6 * (1 + ((7 : ℝ) / 10) ^ 3)) := by ring
        exact le_of_mul_le_mul_left h1 hpj_pos
      have hcube : ‖![y₁, y₂, y₃] j‖ ^ 3 < ((21 : ℝ) / 10) ^ 3 := by
        have h1 : ‖(![y₁, y₂, y₃] j) ^ 3‖ ≤ 1 + ‖(![y₁, y₂, y₃] j) ^ 3 - 1‖ := by
          have := norm_add_le ((![y₁, y₂, y₃] j) ^ 3 - 1) (1 : ℂ)
          simpa only [sub_add_cancel, norm_one] using this.trans_eq (add_comm _ _)
        rw [norm_pow] at h1; linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 3 ≠ 0)).mp hcube
    calc ‖y₁ + y₂ + y₃‖
        ≤ ‖y₁ + y₂‖ + ‖y₃‖ := norm_add_le _ _
      _ ≤ (‖y₁‖ + ‖y₂‖) + ‖y₃‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 7 := by
          have h0 := hy_le 0; have h1 := hy_le 1; have h2 := hy_le 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
          linarith

/-- Elementary cubic-tangent lemma 1 (`d = 3/2`, valid for all `u ≥ 7/10`):
`u + 1 / (4 u^2) ≤ 32/27 + (92/729) u^3`. -/
private lemma tangent_d_three_halves {u : ℝ} (hu : (7 : ℝ) / 10 ≤ u) :
    u + 1 / (4 * u ^ 2) ≤ 32 / 27 + (92 / 729) * u ^ 3 := by
  have hu_pos : 0 < u := by linarith
  have hden : (0 : ℝ) < 4 * u ^ 2 := by positivity
  rw [← sub_nonneg]
  have hrew : (32 / 27 + (92 / 729) * u ^ 3) - (u + 1 / (4 * u ^ 2)) =
      (2 * u - 3) ^ 2 * (92 * u ^ 3 + 276 * u ^ 2 - 108 * u - 81) / (2916 * u ^ 2) := by
    field_simp; ring
  rw [hrew]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (sq_nonneg _)
  let w := u - 7 / 10
  have hw : 0 ≤ w := sub_nonneg.mpr hu
  have huw : u = w + 7 / 10 := by dsimp only [w]; ring
  rw [huw]
  nlinarith [sq_nonneg w, mul_nonneg hw (sq_nonneg w)]

/-- Elementary cubic-tangent lemma 2 (`e = 2`, valid for all `u ≥ 7/10`):
`u + 1 / (4 u^2) ≤ 23/16 + (5/64) u^3`. -/
private lemma tangent_e_two {u : ℝ} (hu : (7 : ℝ) / 10 ≤ u) :
    u + 1 / (4 * u ^ 2) ≤ 23 / 16 + (5 / 64) * u ^ 3 := by
  have hu_pos : 0 < u := by linarith
  rw [← sub_nonneg]
  have hrew : (23 / 16 + (5 / 64) * u ^ 3) - (u + 1 / (4 * u ^ 2)) =
      (u - 2) ^ 2 * (5 * u ^ 3 + 20 * u ^ 2 - 4 * u - 4) / (64 * u ^ 2) := by
    field_simp; ring
  rw [hrew]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (sq_nonneg _)
  let w := u - 7 / 10
  have hw : 0 ≤ w := sub_nonneg.mpr hu
  have huw : u = w + 7 / 10 := by dsimp only [w]; ring
  rw [huw]
  nlinarith [sq_nonneg w, mul_nonneg hw (sq_nonneg w)]

/-- Exact complex norm identity: `‖z + 1/4‖^2 = (5/4)(‖z‖^2 + 1/4) - (1/4)‖z - 1‖^2`. -/
private lemma norm_sq_add_quarter (z : ℂ) :
    ‖z + (1 / 4 : ℂ)‖ ^ 2 = (5 / 4 : ℝ) * (‖z‖ ^ 2 + 1 / 4) - (1 / 4 : ℝ) * ‖z - 1‖ ^ 2 := by
  have h1 : ‖z + (1 / 4 : ℂ)‖ ^ 2 = (z.re + 1 / 4) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, zero_div, add_zero]; ring
  have h2 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]; ring
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2, h3]; ring

/-- Lower bound `219/1000 ≤ t` from `1 ≤ s + t` and `1/√t ≤ 1 + 1/√s`. -/
private lemma gap_ratio_lower {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsum : 1 ≤ s + t) (htri : 1 / Real.sqrt t ≤ 1 + 1 / Real.sqrt s) :
    (219 : ℝ) / 1000 ≤ t := by
  by_contra! hlt
  have hs_gt : (781 : ℝ) / 1000 < s := by linarith
  have hst : Real.sqrt t < 468 / 1000 := by
    have hsq : Real.sqrt t ^ 2 < ((468 : ℝ) / 1000) ^ 2 := by
      rw [Real.sq_sqrt ht.le]; linarith
    exact (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num) (by decide : 2 ≠ 0)).mp hsq
  have hss : (883 : ℝ) / 1000 < Real.sqrt s := by
    have hsq : ((883 : ℝ) / 1000) ^ 2 < Real.sqrt s ^ 2 := by
      rw [Real.sq_sqrt hs.le]; linarith
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp hsq
  have h1 : (1000 : ℝ) / 468 < 1 / Real.sqrt t := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr ht)]; linarith
  have h2 : 1 / Real.sqrt s < 1000 / 883 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hs) (by norm_num)]; linarith
  linarith

/-- Ordered equal-mass regular column bound (`‖y₁‖ ≤ ‖y₂‖, ‖y₃‖` and `‖p₃‖ ≤ ‖p₂‖`):
`‖y₁ + y₂ + y₃‖ ≤ 42 / 10`. -/
private lemma equal_regular_col_bound_ordered {y₁ y₂ y₃ p₁ p₂ p₃ k : ℂ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (hp_sum : p₁ + p₂ + p₃ = 0)
    (heq1 : p₁ * (y₁ ^ 3 - 1) = k) (heq2 : p₂ * (y₂ ^ 3 - 1) = k) (heq3 : p₃ * (y₃ ^ 3 - 1) = k)
    (hsum : y₁ + y₂ + y₃ = y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2)
    (hmin2 : ‖y₁‖ ≤ ‖y₂‖) (hmin3 : ‖y₁‖ ≤ ‖y₃‖)
    (hp_ord : ‖p₃‖ ≤ ‖p₂‖)
    (htri : 1 / Real.sqrt ‖p₃‖ ≤ 1 / Real.sqrt ‖p₁‖ + 1 / Real.sqrt ‖p₂‖) :
    ‖y₁ + y₂ + y₃‖ ≤ 42 / 10 := by
  set r := ‖y₁‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hy₁
  have hp1_pos : 0 < ‖p₁‖ := norm_pos_iff.mpr hp₁
  have hp2_pos : 0 < ‖p₂‖ := norm_pos_iff.mpr hp₂
  have hp3_pos : 0 < ‖p₃‖ := norm_pos_iff.mpr hp₃
  set s := ‖p₂‖ / ‖p₁‖
  set t := ‖p₃‖ / ‖p₁‖
  have hs_pos : 0 < s := div_pos hp2_pos hp1_pos
  have ht_pos : 0 < t := div_pos hp3_pos hp1_pos
  have hst_ge : 1 ≤ s + t := by
    have h1 : ‖p₁‖ ≤ ‖p₂‖ + ‖p₃‖ := by
      have : p₁ = -(p₂ + p₃) := by linear_combination hp_sum
      rw [this, norm_neg]; exact norm_add_le _ _
    dsimp only [s, t]; rw [← add_div, one_le_div hp1_pos]; exact h1
  have hs_ge_half : (1 : ℝ) / 2 ≤ s := by
    have hts : t ≤ s := div_le_div_of_nonneg_right hp_ord hp1_pos.le
    linarith
  have htri_st : 1 / Real.sqrt t ≤ 1 + 1 / Real.sqrt s := by
    have hsq1 : 0 < Real.sqrt ‖p₁‖ := Real.sqrt_pos.mpr hp1_pos
    have hm := mul_le_mul_of_nonneg_left htri hsq1.le
    rw [mul_add] at hm
    have ha : Real.sqrt ‖p₁‖ * (1 / Real.sqrt ‖p₃‖) = 1 / Real.sqrt t := by
      dsimp only [t]; rw [Real.sqrt_div hp3_pos.le]; field_simp
    have hb : Real.sqrt ‖p₁‖ * (1 / Real.sqrt ‖p₁‖) = 1 := by field_simp
    have hc : Real.sqrt ‖p₁‖ * (1 / Real.sqrt ‖p₂‖) = 1 / Real.sqrt s := by
      dsimp only [s]; rw [Real.sqrt_div hp2_pos.le]; field_simp
    rw [ha, hb, hc] at hm; exact hm
  have ht_ge : (219 : ℝ) / 1000 ≤ t := gap_ratio_lower hs_pos ht_pos hst_ge htri_st
  set lam := ‖y₁ ^ 3 - 1‖
  have hlam_nn : 0 ≤ lam := norm_nonneg _
  have hlam_le : lam ≤ 1 + r ^ 3 := by
    dsimp only [lam, r]
    calc ‖y₁ ^ 3 - 1‖ ≤ ‖y₁ ^ 3‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖y₁‖ ^ 3 := by rw [norm_pow, norm_one, add_comm]
  have hy2_cube : ‖y₂‖ ^ 3 ≤ 1 + 2 * lam := by
    have hsub : ‖y₂ ^ 3 - 1‖ = lam / s := by
      have hm1 : ‖p₂‖ * ‖y₂ ^ 3 - 1‖ = ‖p₁‖ * lam := by
        rw [← norm_mul, heq2, ← heq1, norm_mul]
      dsimp only [s]; field_simp [hp1_pos.ne', hp2_pos.ne']; linarith
    have h1 : ‖y₂ ^ 3‖ ≤ 1 + ‖y₂ ^ 3 - 1‖ := by
      have := norm_add_le (y₂ ^ 3 - 1) (1 : ℂ)
      simpa only [sub_add_cancel, norm_one] using this.trans_eq (add_comm _ _)
    rw [norm_pow, hsub] at h1
    have h2 : lam / s ≤ 2 * lam := by
      rw [div_le_iff₀ hs_pos]; nlinarith
    linarith
  have hy3_cube : ‖y₃‖ ^ 3 ≤ 1 + (1000 / 219) * lam := by
    have hsub : ‖y₃ ^ 3 - 1‖ = lam / t := by
      have hm1 : ‖p₃‖ * ‖y₃ ^ 3 - 1‖ = ‖p₁‖ * lam := by
        rw [← norm_mul, heq3, ← heq1, norm_mul]
      dsimp only [t]; field_simp [hp1_pos.ne', hp3_pos.ne']; linarith
    have h1 : ‖y₃ ^ 3‖ ≤ 1 + ‖y₃ ^ 3 - 1‖ := by
      have := norm_add_le (y₃ ^ 3 - 1) (1 : ℂ)
      simpa only [sub_add_cancel, norm_one] using this.trans_eq (add_comm _ _)
    rw [norm_pow, hsub] at h1
    have h2 : lam / t ≤ (1000 / 219) * lam := by
      rw [div_le_iff₀ ht_pos]; nlinarith
    linarith
  -- Split into r ≥ 85/100, r ≤ 70/100, and 70/100 < r < 85/100!
  by_cases hr_hi : (85 : ℝ) / 100 ≤ r
  · rw [hsum]
    have hinv_le (y : ℂ) (hy : (85 : ℝ) / 100 ≤ ‖y‖) : ‖y⁻¹ ^ 2‖ ≤ 1 / ((85 : ℝ) / 100) ^ 2 := by
      rw [norm_pow, norm_inv, inv_pow, one_div]
      exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hy 2)
    calc ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2‖
        ≤ ‖y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2‖ + ‖y₃⁻¹ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖y₁⁻¹ ^ 2‖ + ‖y₂⁻¹ ^ 2‖) + ‖y₃⁻¹ ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 42 / 10 := by
          linarith [hinv_le y₁ hr_hi, hinv_le y₂ (hr_hi.trans hmin2), hinv_le y₃ (hr_hi.trans hmin3)]
  · push Not at hr_hi
    by_cases hr_lo : r ≤ 70 / 100
    · have hlam_7 : lam ≤ 1343 / 1000 := by
        have : r ^ 3 ≤ ((70 : ℝ) / 100) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_lo 3
        linarith
      have hy2_lt : ‖y₂‖ < 155 / 100 := by
        apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 3 ≠ 0)).mp
        linarith
      have hy3_lt : ‖y₃‖ < 193 / 100 := by
        apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 3 ≠ 0)).mp
        linarith
      calc ‖y₁ + y₂ + y₃‖
          ≤ ‖y₁ + y₂‖ + ‖y₃‖ := norm_add_le _ _
        _ ≤ (‖y₁‖ + ‖y₂‖) + ‖y₃‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 42 / 10 := by linarith
    · push Not at hr_lo
      -- Middle range: 70/100 < r < 85/100, constant b = 1/4 + tangent bounds + Cauchy-Schwarz!
      have hcomb : ((5 : ℝ) / 4 : ℂ) * (y₁ + y₂ + y₃) =
          (y₁ + (1 / 4 : ℂ) * y₁⁻¹ ^ 2) + (y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2) + (y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2) := by
        have h1 : (1 / 4 : ℂ) * (y₁ + y₂ + y₃) = (1 / 4 : ℂ) * (y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2) :=
          congrArg ((1 / 4 : ℂ) * ·) hsum
        push_cast; linear_combination h1
      set g := ‖y₁ + (1 / 4 : ℂ) * y₁⁻¹ ^ 2‖
      have hg_nn : 0 ≤ g := norm_nonneg _
      have hg_sq : g ^ 2 + lam ^ 2 / (4 * r ^ 4) = (5 / 4 : ℝ) * (r ^ 2 + 1 / (4 * r ^ 4)) := by
        have hfac : y₁ + (1 / 4 : ℂ) * y₁⁻¹ ^ 2 = (y₁ ^ 3 + (1 / 4 : ℂ)) / y₁ ^ 2 := by
          field_simp [hy₁]
        have hgn : g ^ 2 = ‖y₁ ^ 3 + (1 / 4 : ℂ)‖ ^ 2 / r ^ 4 := by
          dsimp only [g, r]; rw [hfac, norm_div, div_pow, norm_pow, ← pow_mul]
        rw [hgn, norm_sq_add_quarter (y₁ ^ 3), norm_pow]
        change ((5 / 4 : ℝ) * ((r ^ 3) ^ 2 + 1 / 4) - (1 / 4 : ℝ) * lam ^ 2) / r ^ 4 +
          lam ^ 2 / (4 * r ^ 4) = (5 / 4 : ℝ) * (r ^ 2 + 1 / (4 * r ^ 4))
        field_simp [hr_pos.ne']; ring
      have hb2 : ‖y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2‖ ≤ 956 / 729 + (184 / 729) * lam := by
        have h1 : ‖y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2‖ ≤ ‖y₂‖ + 1 / (4 * ‖y₂‖ ^ 2) := by
          calc ‖y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2‖
              ≤ ‖y₂‖ + ‖(1 / 4 : ℂ) * y₂⁻¹ ^ 2‖ := norm_add_le _ _
            _ = ‖y₂‖ + 1 / (4 * ‖y₂‖ ^ 2) := by
                rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow, norm_inv]
                have : 0 < ‖y₂‖ := norm_pos_iff.mpr hy₂
                field_simp
        have h2 := tangent_d_three_halves (by linarith : (7 : ℝ) / 10 ≤ ‖y₂‖)
        linarith
      have hb3 : ‖y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2‖ ≤ 97 / 64 + (625 / 1752) * lam := by
        have h1 : ‖y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2‖ ≤ ‖y₃‖ + 1 / (4 * ‖y₃‖ ^ 2) := by
          calc ‖y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2‖
              ≤ ‖y₃‖ + ‖(1 / 4 : ℂ) * y₃⁻¹ ^ 2‖ := norm_add_le _ _
            _ = ‖y₃‖ + 1 / (4 * ‖y₃‖ ^ 2) := by
                rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow, norm_inv]
                have : 0 < ‖y₃‖ := norm_pos_iff.mpr hy₃
                field_simp
        have h2 := tangent_e_two (by linarith : (7 : ℝ) / 10 ≤ ‖y₃‖)
        linarith
      have hglam_lt : g + ((61 : ℝ) / 100) * lam < 2 := by
        have hcs : (g + ((61 : ℝ) / 100) * lam) ^ 2 ≤
            (g ^ 2 + lam ^ 2 / (4 * r ^ 4)) * (1 + 4 * r ^ 4 * ((61 : ℝ) / 100) ^ 2) := by
          have hsq : 0 ≤ (g * (2 * r ^ 2 * (61 / 100 : ℝ)) - lam / (2 * r ^ 2)) ^ 2 := sq_nonneg _
          have hid : (g ^ 2 + lam ^ 2 / (4 * r ^ 4)) * (1 + 4 * r ^ 4 * ((61 : ℝ) / 100) ^ 2) -
              (g + ((61 : ℝ) / 100) * lam) ^ 2 =
              (g * (2 * r ^ 2 * (61 / 100 : ℝ)) - lam / (2 * r ^ 2)) ^ 2 := by
            field_simp [hr_pos.ne']; ring
          linarith
        have hr4_lo : ((70 : ℝ) / 100) ^ 4 < r ^ 4 :=
          pow_lt_pow_left₀ hr_lo (by norm_num) (by decide : 4 ≠ 0)
        have hr4_hi : r ^ 4 < ((85 : ℝ) / 100) ^ 4 :=
          pow_lt_pow_left₀ hr_hi hr_pos.le (by decide : 4 ≠ 0)
        have hfac1 : g ^ 2 + lam ^ 2 / (4 * r ^ 4) < 221 / 100 := by
          rw [hg_sq]
          have hinv : 1 / (4 * r ^ 4) < 1 / (4 * ((70 : ℝ) / 100) ^ 4) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
          nlinarith
        have hfac2 : 1 + 4 * r ^ 4 * ((61 : ℝ) / 100) ^ 2 < 180 / 100 := by linarith
        have hsq_lt : (g + ((61 : ℝ) / 100) * lam) ^ 2 < 2 ^ 2 := by
          have hnn1 : 0 ≤ g ^ 2 + lam ^ 2 / (4 * r ^ 4) := by positivity
          have hnn2 : 0 ≤ 1 + 4 * r ^ 4 * ((61 : ℝ) / 100) ^ 2 := by positivity
          nlinarith
        exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp hsq_lt
      have h54 : (5 / 4 : ℝ) * ‖y₁ + y₂ + y₃‖ ≤ g + ((61 : ℝ) / 100) * lam + 283 / 100 := by
        have hcomb' : ((5 / 4 : ℝ) : ℂ) * (y₁ + y₂ + y₃) =
            (y₁ + (1 / 4 : ℂ) * y₁⁻¹ ^ 2) + (y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2) + (y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2) := by
          simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hcomb
        have hn := congrArg norm hcomb'
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)] at hn
        rw [hn]
        calc ‖(y₁ + (1 / 4 : ℂ) * y₁⁻¹ ^ 2) + (y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2) + (y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2)‖
            ≤ ‖(y₁ + (1 / 4 : ℂ) * y₁⁻¹ ^ 2) + (y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2)‖ + ‖y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2‖ :=
              norm_add_le _ _
          _ ≤ (g + ‖y₂ + (1 / 4 : ℂ) * y₂⁻¹ ^ 2‖) + ‖y₃ + (1 / 4 : ℂ) * y₃⁻¹ ^ 2‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ g + ((61 : ℝ) / 100) * lam + 283 / 100 := by linarith
      linarith

/-- Symmetric regular-column bound: removes ordering assumptions on `y_j` and `p_j`. -/
private lemma equal_regular_col_bound {y₁ y₂ y₃ p₁ p₂ p₃ k : ℂ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (hp_sum : p₁ + p₂ + p₃ = 0)
    (heq1 : p₁ * (y₁ ^ 3 - 1) = k) (heq2 : p₂ * (y₂ ^ 3 - 1) = k) (heq3 : p₃ * (y₃ ^ 3 - 1) = k)
    (hsum : y₁ + y₂ + y₃ = y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2)
    (ht1 : 1 / Real.sqrt ‖p₁‖ ≤ 1 / Real.sqrt ‖p₂‖ + 1 / Real.sqrt ‖p₃‖)
    (ht2 : 1 / Real.sqrt ‖p₂‖ ≤ 1 / Real.sqrt ‖p₁‖ + 1 / Real.sqrt ‖p₃‖)
    (ht3 : 1 / Real.sqrt ‖p₃‖ ≤ 1 / Real.sqrt ‖p₁‖ + 1 / Real.sqrt ‖p₂‖) :
    ‖y₁ + y₂ + y₃‖ ≤ 42 / 10 := by
  have hrun (a₁ a₂ a₃ q₁ q₂ q₃ : ℂ)
      (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
      (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hq₃ : q₃ ≠ 0)
      (hq_sum : q₁ + q₂ + q₃ = 0)
      (he1 : q₁ * (a₁ ^ 3 - 1) = k) (he2 : q₂ * (a₂ ^ 3 - 1) = k) (he3 : q₃ * (a₃ ^ 3 - 1) = k)
      (hsm : a₁ + a₂ + a₃ = a₁⁻¹ ^ 2 + a₂⁻¹ ^ 2 + a₃⁻¹ ^ 2)
      (hm2 : ‖a₁‖ ≤ ‖a₂‖) (hm3 : ‖a₁‖ ≤ ‖a₃‖)
      (htq2 : 1 / Real.sqrt ‖q₂‖ ≤ 1 / Real.sqrt ‖q₁‖ + 1 / Real.sqrt ‖q₃‖)
      (htq3 : 1 / Real.sqrt ‖q₃‖ ≤ 1 / Real.sqrt ‖q₁‖ + 1 / Real.sqrt ‖q₂‖) :
      ‖a₁ + a₂ + a₃‖ ≤ 42 / 10 := by
    rcases le_total ‖q₃‖ ‖q₂‖ with hle | hle
    · exact equal_regular_col_bound_ordered ha₁ ha₂ ha₃ hq₁ hq₂ hq₃ hq_sum he1 he2 he3 hsm hm2 hm3 hle htq3
    · rw [show a₁ + a₂ + a₃ = a₁ + a₃ + a₂ by ring]
      exact equal_regular_col_bound_ordered ha₁ ha₃ ha₂ hq₁ hq₃ hq₂ (by linear_combination hq_sum)
        he1 he3 he2 (by linear_combination hsm) hm3 hm2 hle (by linarith)
  rcases le_total ‖y₁‖ ‖y₂‖ with h12 | h21
  · rcases le_total ‖y₁‖ ‖y₃‖ with h13 | h31
    · exact hrun y₁ y₂ y₃ p₁ p₂ p₃ hy₁ hy₂ hy₃ hp₁ hp₂ hp₃ hp_sum heq1 heq2 heq3 hsum h12 h13 ht2 ht3
    · rw [show y₁ + y₂ + y₃ = y₃ + y₁ + y₂ by ring]
      exact hrun y₃ y₁ y₂ p₃ p₁ p₂ hy₃ hy₁ hy₂ hp₃ hp₁ hp₂ (by linear_combination hp_sum)
        heq3 heq1 heq2 (by linear_combination hsum) h31 (h31.trans h12) (by linarith) (by linarith)
  · rcases le_total ‖y₂‖ ‖y₃‖ with h23 | h32
    · rw [show y₁ + y₂ + y₃ = y₂ + y₁ + y₃ by ring]
      exact hrun y₂ y₁ y₃ p₂ p₁ p₃ hy₂ hy₁ hy₃ hp₂ hp₁ hp₃ (by linear_combination hp_sum)
        heq2 heq1 heq3 (by linear_combination hsum) h21 h23 (by linarith) (by linarith)
    · rw [show y₁ + y₂ + y₃ = y₃ + y₁ + y₂ by ring]
      exact hrun y₃ y₁ y₂ p₃ p₁ p₂ hy₃ hy₁ hy₂ hp₃ hp₁ hp₂ (by linear_combination hp_sum)
        heq3 heq1 heq2 (by linear_combination hsum) (h32.trans h21) h32 (by linarith) (by linarith)

/-! ### Part 2: Algebraic 2×3 equal-mass grid structure and `K_row ≤ 1`, `H_col < a * b` -/

/-- A 2×3 complete grid partition of `Fin 6` into two `z`-fibres `A = {a₁, a₂, a₃}`,
`B = {b₁, b₂, b₃}` and three `w`-fibres `{a_j, b_j}` (`j = 1, 2, 3`). -/
structure EqualGridData (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (a₁ a₂ a₃ b₁ b₂ b₃ : I) : Prop where
  a12 : a₁ ≠ a₂
  a13 : a₁ ≠ a₃
  a23 : a₂ ≠ a₃
  b12 : b₁ ≠ b₂
  b13 : b₁ ≠ b₃
  b23 : b₂ ≠ b₃
  disj : Disjoint ({a₁, a₂, a₃} : Finset I) {b₁, b₂, b₃}
  univ : ({a₁, a₂, a₃} : Finset I) ∪ {b₁, b₂, b₃} = Finset.univ
  hzA : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({a₁, a₂, a₃} : Finset I), V.valuation (z x - z y) < a
  hzB : ∀ x ∈ ({b₁, b₂, b₃} : Finset I), ∀ y ∈ ({b₁, b₂, b₃} : Finset I), V.valuation (z x - z y) < a
  hzAB : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({b₁, b₂, b₃} : Finset I), V.valuation (z x - z y) = a
  hw1 : V.valuation (w a₁ - w b₁) < b
  hw2 : V.valuation (w a₂ - w b₂) < b
  hw3 : V.valuation (w a₃ - w b₃) < b
  hwA : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({a₁, a₂, a₃} : Finset I), x ≠ y → V.valuation (w x - w y) = b

namespace EqualGridData

lemma ne_ab {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    {x y : I} (hx : x ∈ ({a₁, a₂, a₃} : Finset I)) (hy : y ∈ ({b₁, b₂, b₃} : Finset I)) : x ≠ y :=
  fun e => Finset.disjoint_left.mp G.disj hx (e ▸ hy)

lemma sum_univ {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (f : I → K) :
    ∑ x : I, f x = (f a₁ + f a₂ + f a₃) + (f b₁ + f b₂ + f b₃) := by
  rw [← G.univ, Finset.sum_union G.disj,
    Finset.sum_insert (by simp [G.a12, G.a13]), Finset.sum_pair G.a23,
    Finset.sum_insert (by simp [G.b12, G.b13]), Finset.sum_pair G.b23]
  ring

lemma hw_cross {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (i j : Fin 3) (hij : i ≠ j) :
    V.valuation (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) = b := by
  have h1 : V.valuation (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) = b := by
    apply G.hwA
    · fin_cases i <;> simp
    · fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp [G.a12, G.a13, G.a23, G.a12.symm, G.a13.symm, G.a23.symm] at hij ⊢
  have h2 : V.valuation (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j)) < b := by
    fin_cases j <;> simp [G.hw1, G.hw2, G.hw3]
  rw [show w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j) =
    (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) + (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j)) by ring]
  exact (V.valuation.map_add_eq_of_lt_left (h2.trans_eq h1.symm)).trans h1

lemma hwB {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (i j : Fin 3) (hij : i ≠ j) :
    V.valuation (w (![b₁, b₂, b₃] i) - w (![b₁, b₂, b₃] j)) = b := by
  have h1 := G.hw_cross i j hij
  have h2 : V.valuation (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] i)) < b := by
    fin_cases i <;> simp [G.hw1, G.hw2, G.hw3]
  rw [show w (![b₁, b₂, b₃] i) - w (![b₁, b₂, b₃] j) =
    (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) - (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] i)) by ring]
  exact (V.valuation.map_sub_eq_of_lt_left (h2.trans_eq h1.symm)).trans h1

lemma z_center {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) :
    (∀ x ∈ ({a₁, a₂, a₃} : Finset I), V.valuation (z x) = a) ∧
    (∀ y ∈ ({b₁, b₂, b₃} : Finset I), V.valuation (z y) = a) ∧
    (∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({b₁, b₂, b₃} : Finset I), V.valuation (z x + z y) < a) := by
  have hsum : (z a₁ + z a₂ + z a₃) + (z b₁ + z b₂ + z b₃) = 0 := by
    have h := H.E.left.1
    rw [G.sum_univ] at h
    simpa only [m_one_eq, one_mul] using h
  have hv3 : V.valuation (3 : K) = 1 := by
    rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
  have hadd_ab : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({b₁, b₂, b₃} : Finset I),
      V.valuation (z x + z y) < a := fun x hx y hy => by
    have h3 : (3 : K) * (z x + z y) =
        ((z x - z a₁) + (z x - z a₂) + (z x - z a₃)) +
        ((z y - z b₁) + (z y - z b₂) + (z y - z b₃)) := by linear_combination hsum
    have hlt : V.valuation ((3 : K) * (z x + z y)) < a := by
      rw [h3]
      exact V.valuation.map_add_lt
        (V.valuation.map_add_lt (V.valuation.map_add_lt (G.hzA x hx a₁ (by simp)) (G.hzA x hx a₂ (by simp)))
          (G.hzA x hx a₃ (by simp)))
        (V.valuation.map_add_lt (V.valuation.map_add_lt (G.hzB y hy b₁ (by simp)) (G.hzB y hy b₂ (by simp)))
          (G.hzB y hy b₃ (by simp)))
    rwa [map_mul, hv3, one_mul] at hlt
  have hza : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), V.valuation (z x) = a := fun x hx => by
    have h1 := G.hzAB x hx b₁ (by simp)
    have h2 := hadd_ab x hx b₁ (by simp)
    have h2x : V.valuation ((2 : K) * z x) = a := by
      rw [show (2 : K) * z x = (z x - z b₁) + (z x + z b₁) by ring]
      exact (V.valuation.map_add_eq_of_lt_left (h2.trans_eq h1.symm)).trans h1
    rwa [map_mul, val_two H.hv, one_mul] at h2x
  have hzb : ∀ y ∈ ({b₁, b₂, b₃} : Finset I), V.valuation (z y) = a := fun y hy => by
    have h1 := G.hzAB a₁ (by simp) y hy
    have h2 := hadd_ab a₁ (by simp) y hy
    have h2y : V.valuation ((2 : K) * z y) = a := by
      rw [show (2 : K) * z y = (z a₁ + z y) - (z a₁ - z y) by ring]
      exact (V.valuation.map_sub_eq_of_lt_right (h2.trans_eq h1.symm)).trans h1
    rwa [map_mul, val_two H.hv, one_mul] at h2y
  exact ⟨hza, hzb, hadd_ab⟩

lemma w_center {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) :
    V.valuation (w a₁ + w a₂ + w a₃) < b := by
  have hsum : (w a₁ + w a₂ + w a₃) + (w b₁ + w b₂ + w b₃) = 0 := by
    have h := H.E.right.1
    rw [G.sum_univ] at h
    simpa only [m_one_eq, one_mul] using h
  have h2 : (2 : K) * (w a₁ + w a₂ + w a₃) =
      (w a₁ - w b₁) + (w a₂ - w b₂) + (w a₃ - w b₃) := by linear_combination hsum
  have hlt : V.valuation ((2 : K) * (w a₁ + w a₂ + w a₃)) < b := by
    rw [h2]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt G.hw1 G.hw2) G.hw3
  rwa [map_mul, val_two H.hv, one_mul] at hlt

lemma u_diag_lt1 {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (i j : Fin 3) (hij : i ≠ j) :
    V.valuation (u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) < 1 := by
  have hzi : ![a₁, a₂, a₃] i ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases i <;> simp
  have hzj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
  exact small_inv H (G.hzAB _ hzi _ hzj).ge (G.hw_cross i j hij).ge

lemma u_diag_sq {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (i j : Fin 3) (hij : i ≠ j) :
    V.valuation (u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) ^ 2 * (a * b) = 1 := by
  have hzi : ![a₁, a₂, a₃] i ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases i <;> simp
  have hzj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
  have hm := Cancellation.metric H.E V (G.ne_ab hzi hzj)
  rw [G.hzAB _ hzi _ hzj, G.hw_cross i j hij, mul_assoc] at hm
  exact hm

/-- Force-gap identity in `z` for equal masses: `V(force u z x y) * V(w x - w y) = V(u x y)`. -/
private lemma force_z_mul_w (V : ValuationSubring K) {x y : I} (E : Equations 1 c u z w) (xy : x ≠ y) :
    V.valuation (force u z x y) * V.valuation (w x - w y) = V.valuation (u x y) := by
  have L : Laws (m 1) z w u := cut_laws E (Equiv.refl _)
  rw [← map_mul, L.work x y xy]

/-- Force-gap identity in `w` for equal masses: `V(force u w x y) * V(z x - z y) = V(u x y)`. -/
private lemma force_w_mul_z (V : ValuationSubring K) {x y : I} (E : Equations 1 c u z w) (xy : x ≠ y) :
    V.valuation (force u w x y) * V.valuation (z x - z y) = V.valuation (u x y) := by
  have L : Laws (m 1) w z u := cut_laws E.swap (Equiv.refl _)
  rw [← map_mul, L.work x y xy]

private lemma val_realK (hv : underC V) {r : ℝ} (hr : r ≠ 0) : V.valuation (realK r) = 1 :=
  const_unit hv (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)

private lemma smallSumFin3 {s : Finset (Fin 3)} {f : Fin 3 → K} {t : V.ValueGroup}
    (ht : 0 < t) (h : ∀ k ∈ s, V.valuation (f k) < t) : V.valuation (∑ k ∈ s, f k) < t := by
  induction s using Finset.cons_induction with
  | empty => simpa [map_zero] using ht
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact V.valuation.map_add_lt (h a (Finset.mem_cons_self a s))
      (ih fun k hk => h k (Finset.mem_cons_of_mem hk))

private lemma res_eq_of_lead {x : V} {r : ℂ} (hv : underC V) (h : Lead V (x : K) r) :
    residue V x = baseMap hv r := by
  apply sub_eq_zero.mp
  rw [show baseMap hv r = residue V ⟨constC r, hv r⟩ from rfl, ← map_sub, res_zero]
  exact h

/-- If a column `{x₁, x₂, x₃}` has max inverse scale `L > 1` with `max b (K_row / a) < L ^ 3 * b`,
then `{x₁, x₂, x₃}` is a `CancellingTriple` in `(z, w)` at scale `L`, every edge has valuation `L`,
every `zNet` has valuation `L / b`, and its internal potential has valuation `< 1` if `L ^ 2 > max 1 (K_row / (a * b))`. -/
private lemma col_cancelling_info {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (gw : Global V w b)
    (K_row : V.ValueGroup) (hK1 : 1 ≤ K_row)
    (hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ K_row)
    (L : V.ValueGroup)
    (hL_def : L = max (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃))))
    (hL_gt1 : 1 < L) (hL_dom : K_row / a < L ^ 3 * b) :
    CancellingTriple 1 c V u z w a₁ a₂ a₃ ∧
    (V.valuation (u a₁ a₂) = L ∧ V.valuation (u a₁ a₃) = L ∧ V.valuation (u a₂ a₃) = L) ∧
    (V.valuation (CancellingTriple.zNet 1 u z a₁ a₂ a₃) = L / b ∧
     V.valuation (CancellingTriple.zNet 1 u z a₂ a₃ a₁) = L / b ∧
     V.valuation (CancellingTriple.zNet 1 u z a₃ a₁ a₂) = L / b) ∧
    (∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({a₁, a₂, a₃} : Finset I),
      V.valuation (z x - z y) ≤ (L ^ 2 * b)⁻¹) := by
  have hLp : 0 < L := zero_lt_one.trans hL_gt1
  have hL3b_gt : b < L ^ 3 * b := (lt_mul_iff_one_lt_left H.bp).mpr (one_lt_pow₀ hL_gt1 (by decide))
  have hL3b_pos : 0 < L ^ 3 * b := H.bp.trans hL3b_gt
  have hKp : 0 < K_row := zero_lt_one.trans_le hK1
  have hfw_ext : ∀ j : Fin 3, ∀ k : Fin 3,
      V.valuation (force u w (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) < L ^ 3 * b := fun j k => by
    have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
    have hbk : ![b₁, b₂, b₃] k ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases k <;> simp
    have hmul := force_w_mul_z V H.E (G.ne_ab haj hbk)
    rw [G.hzAB _ haj _ hbk] at hmul
    have hu_le : V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) ≤ K_row := by
      by_cases hjk : j = k
      · subst hjk; exact hKr j
      · exact (G.u_diag_lt1 H j k hjk).le.trans hK1
    have hle : V.valuation (force u w (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) ≤ K_row / a := by
      rw [le_div_iff₀ H.ap, hmul]; exact hu_le
    exact hle.trans_lt hL_dom
  have hfw_A (i j : Fin 3) : V.valuation (force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j)) ≤ L ^ 3 * b := by
    by_cases hij : i = j
    · subst hij; simp [force]
    · have hu : V.valuation (u (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j)) ≤ L := by
        rw [hL_def]
        fin_cases i <;> fin_cases j <;> simp [H.E.symm] at hij ⊢
      rw [force, map_mul, map_pow]
      have hw : V.valuation (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) = b := by
        refine G.hwA _ (by fin_cases i <;> simp) _ (by fin_cases j <;> simp) ?_
        fin_cases i <;> fin_cases j <;> simp [G.a12, G.a13, G.a23, G.a12.symm, G.a13.symm, G.a23.symm] at hij ⊢
      rw [hw]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hu 3) zero_le
  -- Every vertex in A has internal w-net < L^3 * b!
  have hw_net_lt (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      V.valuation (m 1 (![a₁, a₂, a₃] j) * force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j) +
        m 1 (![a₁, a₂, a₃] k) * force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] k)) < L ^ 3 * b := by
    have htot := H.E.right.2 (![a₁, a₂, a₃] i)
    rw [G.sum_univ] at htot
    have hsumA : m 1 a₁ * u (![a₁, a₂, a₃] i) a₁ ^ 3 * (w (![a₁, a₂, a₃] i) - w a₁) +
        m 1 a₂ * u (![a₁, a₂, a₃] i) a₂ ^ 3 * (w (![a₁, a₂, a₃] i) - w a₂) +
        m 1 a₃ * u (![a₁, a₂, a₃] i) a₃ ^ 3 * (w (![a₁, a₂, a₃] i) - w a₃) =
        m 1 (![a₁, a₂, a₃] j) * force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j) +
        m 1 (![a₁, a₂, a₃] k) * force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] k) := by
      unfold force; simp only [m_one_eq, one_mul]
      have ha0 : ![a₁, a₂, a₃] 0 = a₁ := rfl
      have ha1 : ![a₁, a₂, a₃] 1 = a₂ := rfl
      have ha2 : ![a₁, a₂, a₃] 2 = a₃ := rfl
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
          (rw [ha0, ha1, ha2]; ring)
    have hrew : m 1 (![a₁, a₂, a₃] j) * force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j) +
        m 1 (![a₁, a₂, a₃] k) * force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] k) =
        w (![a₁, a₂, a₃] i) - (force u w (![a₁, a₂, a₃] i) b₁ +
          force u w (![a₁, a₂, a₃] i) b₂ + force u w (![a₁, a₂, a₃] i) b₃) := by
      rw [← hsumA]; unfold force
      simp only [m_one_eq, one_mul] at htot ⊢
      linear_combination htot
    rw [hrew]
    exact V.valuation.map_sub_lt ((gw _).trans_lt hL3b_gt)
      (V.valuation.map_add_lt (V.valuation.map_add_lt (hfw_ext i 0) (hfw_ext i 1)) (hfw_ext i 2))
  -- Any two edges in A must share valuation L because the max edge must cancel!
  have hall_L : V.valuation (u a₁ a₂) = L ∧ V.valuation (u a₁ a₃) = L ∧ V.valuation (u a₂ a₃) = L := by
    have hpair (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (hmax : V.valuation (u (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j)) = L) :
        V.valuation (u (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] k)) = L := by
      have hnet := hw_net_lt i j k hij hik hjk
      simp only [m_one_eq, one_mul] at hnet
      have hfj : V.valuation (force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j)) = L ^ 3 * b := by
        rw [force, map_mul, map_pow, hmax]
        have hw : V.valuation (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) = b := by
          refine G.hwA _ (by fin_cases i <;> simp) _ (by fin_cases j <;> simp) ?_
          fin_cases i <;> fin_cases j <;> simp [G.a12, G.a13, G.a23, G.a12.symm, G.a13.symm, G.a23.symm] at hij ⊢
        rw [hw]
      have hfk : V.valuation (force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] k)) = L ^ 3 * b := by
        by_contra hne
        have hlt : V.valuation (force u w (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] k)) < L ^ 3 * b :=
          (hfw_A i k).lt_of_ne hne
        have heq := (V.valuation.map_add_eq_of_lt_left (hlt.trans_eq hfj.symm)).trans hfj
        exact hnet.ne heq
      rw [force, map_mul, map_pow] at hfk
      have hw : V.valuation (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] k)) = b := by
        refine G.hwA _ (by fin_cases i <;> simp) _ (by fin_cases k <;> simp) ?_
        fin_cases i <;> fin_cases k <;> simp [G.a12, G.a13, G.a23, G.a12.symm, G.a13.symm, G.a23.symm] at hik ⊢
      rw [hw] at hfk
      exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.bp.ne' hfk)
    rcases max_choice (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃))) with hm1 | hm1
    · have h12 : V.valuation (u a₁ a₂) = L := hm1.symm.trans hL_def.symm
      have h13 : V.valuation (u a₁ a₃) = L := hpair 0 1 2 (by decide) (by decide) (by decide) h12
      have h23 : V.valuation (u a₂ a₃) = L := hpair 1 0 2 (by decide) (by decide) (by decide) (by rwa [H.E.symm])
      exact ⟨h12, h13, h23⟩
    · rcases max_choice (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃)) with hm2 | hm2
      · have h13 : V.valuation (u a₁ a₃) = L := (hm1.trans hm2).symm.trans hL_def.symm
        have h12 : V.valuation (u a₁ a₂) = L := hpair 0 2 1 (by decide) (by decide) (by decide) h13
        have h32 : V.valuation (u a₃ a₂) = L := hpair 2 0 1 (by decide) (by decide) (by decide) (by rwa [H.E.symm])
        exact ⟨h12, h13, by rwa [H.E.symm] at h32⟩
      · have h23 : V.valuation (u a₂ a₃) = L := (hm1.trans hm2).symm.trans hL_def.symm
        have h21 : V.valuation (u a₂ a₁) = L := hpair 1 2 0 (by decide) (by decide) (by decide) h23
        have h12 : V.valuation (u a₁ a₂) = L := by rwa [H.E.symm] at h21
        have h13 : V.valuation (u a₁ a₃) = L := hpair 0 1 2 (by decide) (by decide) (by decide) h12
        exact ⟨h12, h13, h23⟩
  have hT : CancellingTriple 1 c V u z w a₁ a₂ a₃ := by
    refine ⟨H.hm, H.hv, H.E, G.a12, G.a13, G.a23, ?_, ?_⟩
    · have hf1 : V.valuation (force u w a₁ a₂) = L ^ 3 * b := by
        rw [force, map_mul, map_pow, hall_L.1, G.hwA a₁ (by simp) a₂ (by simp) G.a12]
      have hf2 : V.valuation (force u w a₁ a₃) = L ^ 3 * b := by
        rw [force, map_mul, map_pow, hall_L.2.1, G.hwA a₁ (by simp) a₃ (by simp) G.a13]
      rw [hf1, hf2, max_self]; exact hw_net_lt 0 1 2 (by decide) (by decide) (by decide)
    · have hf1 : V.valuation (force u w a₂ a₃) = L ^ 3 * b := by
        rw [force, map_mul, map_pow, hall_L.2.2, G.hwA a₂ (by simp) a₃ (by simp) G.a23]
      have hf2 : V.valuation (force u w a₂ a₁) = L ^ 3 * b := by
        rw [force, map_mul, map_pow, H.E.symm a₂ a₁, hall_L.1, G.hwA a₂ (by simp) a₁ (by simp) G.a12.symm]
      rw [hf1, hf2, max_self]; exact hw_net_lt 1 2 0 (by decide) (by decide) (by decide)
  have hznc := hT.triple_z_noncancel le_rfl
  have hmet23 : L ^ 2 * V.valuation (z a₂ - z a₃) * b = 1 := by
    have hm := Cancellation.metric H.E V G.a23
    rwa [hall_L.2.2, G.hwA a₂ (by simp) a₃ (by simp) G.a23] at hm
  have hZ_eq : V.valuation (u a₂ a₃) ^ 3 * V.valuation (z a₂ - z a₃) = L / b := by
    rw [hall_L.2.2, eq_div_iff H.bp.ne']
    calc L ^ 3 * V.valuation (z a₂ - z a₃) * b
        = L * (L ^ 2 * V.valuation (z a₂ - z a₃) * b) := by
            rw [show L ^ 3 = L * L ^ 2 from pow_succ' L 2]; simp only [mul_assoc]
      _ = L := by rw [hmet23, mul_one]
  have hz_cl : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({a₁, a₂, a₃} : Finset I),
      V.valuation (z x - z y) ≤ (L ^ 2 * b)⁻¹ := fun x hx y hy => by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hm := Cancellation.metric H.E V hxy
      have huxy : V.valuation (u x y) = L := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hall_L.1
        · exact hall_L.2.1
        · rw [H.E.symm]; exact hall_L.1
        · exact (hxy rfl).elim
        · exact hall_L.2.2
        · rw [H.E.symm]; exact hall_L.2.1
        · rw [H.E.symm]; exact hall_L.2.2
        · exact (hxy rfl).elim
      rw [huxy, G.hwA x hx y hy hxy] at hm
      have hEq : V.valuation (z x - z y) = (L ^ 2 * b)⁻¹ := by
        apply mul_left_cancel₀ (mul_pos (pow_pos hLp 2) H.bp).ne'
        rw [mul_inv_cancel₀ (mul_pos (pow_pos hLp 2) H.bp).ne']
        calc L ^ 2 * b * V.valuation (z x - z y) = L ^ 2 * V.valuation (z x - z y) * b := by
              rw [mul_assoc, mul_comm b, ← mul_assoc]
          _ = 1 := hm
      exact hEq.le
  exact ⟨hT, hall_L, ⟨hznc.1.trans hZ_eq, hznc.2.1.trans hZ_eq, hznc.2.2.trans hZ_eq⟩, hz_cl⟩

/-- Symmetry: swap the two columns `A ↔ B` of an `EqualGridData`. -/
lemma flip {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃) :
    EqualGridData V z w a b b₁ b₂ b₃ a₁ a₂ a₃ where
  a12 := G.b12
  a13 := G.b13
  a23 := G.b23
  b12 := G.a12
  b13 := G.a13
  b23 := G.a23
  disj := G.disj.symm
  univ := by rw [Finset.union_comm]; exact G.univ
  hzA := G.hzB
  hzB := G.hzA
  hzAB := fun x hx y hy => by rw [V.valuation.map_sub_swap]; exact G.hzAB y hy x hx
  hw1 := by rw [V.valuation.map_sub_swap]; exact G.hw1
  hw2 := by rw [V.valuation.map_sub_swap]; exact G.hw2
  hw3 := by rw [V.valuation.map_sub_swap]; exact G.hw3
  hwA := fun x hx y hy hxy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact G.hwB 0 1 (by decide)
    · exact G.hwB 0 2 (by decide)
    · exact G.hwB 1 0 (by decide)
    · exact (hxy rfl).elim
    · exact G.hwB 1 2 (by decide)
    · exact G.hwB 2 0 (by decide)
    · exact G.hwB 2 1 (by decide)
    · exact (hxy rfl).elim

/-- Step 2.1: Every row inverse distance in an equal-mass 2×3 grid satisfies `V(u a_j b_j) ≤ 1`. -/
lemma K_le_one {a₁ a₂ a₃ b₁ b₂ b₃ : I} (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (hc : 0 < c) (gz : Global V z a) (gw : Global V w b) :
    V.valuation (u a₁ b₁) ≤ 1 ∧ V.valuation (u a₂ b₂) ≤ 1 ∧ V.valuation (u a₃ b₃) ≤ 1 := by
  let K_row := max (1 : V.ValueGroup) (max (V.valuation (u a₁ b₁))
    (max (V.valuation (u a₂ b₂)) (V.valuation (u a₃ b₃))))
  have hK1 : 1 ≤ K_row := le_max_left _ _
  have hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ K_row := fun j => by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  by_contra hnot
  have hK_gt1 : 1 < K_row := by
    by_contra! hle
    have hKeq : K_row = 1 := le_antisymm hle hK1
    exact hnot ⟨(hKr 0).trans_eq hKeq, (hKr 1).trans_eq hKeq, (hKr 2).trans_eq hKeq⟩
  have hKp : 0 < K_row := zero_lt_one.trans hK_gt1
  -- Some row j₀ attains K_row > 1!
  have hex : ∃ j₀ : Fin 3, V.valuation (u (![a₁, a₂, a₃] j₀) (![b₁, b₂, b₃] j₀)) = K_row := by
    rcases max_choice (1 : V.ValueGroup) (max (V.valuation (u a₁ b₁))
        (max (V.valuation (u a₂ b₂)) (V.valuation (u a₃ b₃)))) with h1 | h1
    · exact (hK_gt1.ne h1.symm).elim
    · rcases max_choice (V.valuation (u a₁ b₁)) (max (V.valuation (u a₂ b₂)) (V.valuation (u a₃ b₃))) with h2 | h2
      · exact ⟨0, (h1.trans h2).symm⟩
      · rcases max_choice (V.valuation (u a₂ b₂)) (V.valuation (u a₃ b₃)) with h3 | h3
        · exact ⟨1, (h1.trans (h2.trans h3)).symm⟩
        · exact ⟨2, (h1.trans (h2.trans h3)).symm⟩
  obtain ⟨j₀, hj₀⟩ := hex
  let L_A := max (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃)))
  let L_B := max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃)))
  -- Helper: column max ≥ K_row^3 * (a * b) > a * b!
  have hcol_ge : ∀ (X₁ X₂ X₃ Y₁ Y₂ Y₃ : I) (GX : EqualGridData V z w a b X₁ X₂ X₃ Y₁ Y₂ Y₃)
      (hY : V.valuation (u (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] j₀)) = K_row),
      K_row ^ 3 * (a * b) ≤ max (V.valuation (u X₁ X₂)) (max (V.valuation (u X₁ X₃)) (V.valuation (u X₂ X₃))) := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ GX hY
    set L_X := max (V.valuation (u X₁ X₂)) (max (V.valuation (u X₁ X₃)) (V.valuation (u X₂ X₃)))
    have hK3a_gt : a < K_row ^ 3 * a := (lt_mul_iff_one_lt_left H.ap).mpr (one_lt_pow₀ hK_gt1 (by decide))
    have hK3a_pos : 0 < K_row ^ 3 * a := H.ap.trans hK3a_gt
    have hf_row : V.valuation (force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] j₀)) = K_row ^ 3 * a := by
      have hxj : ![X₁, X₂, X₃] j₀ ∈ ({X₁, X₂, X₃} : Finset I) := by fin_cases j₀ <;> simp
      have hyj : ![Y₁, Y₂, Y₃] j₀ ∈ ({Y₁, Y₂, Y₃} : Finset I) := by fin_cases j₀ <;> simp
      rw [force, map_mul, map_pow, hY, GX.hzAB _ hxj _ hyj]
    have htot := H.E.left.2 (![X₁, X₂, X₃] j₀)
    rw [GX.sum_univ] at htot
    simp only [m_one_eq, one_mul] at htot
    -- In X_{j₀}'s z-row, internal column sum must have valuation ≥ K_row^3 * a!
    have hint_ge : K_row ^ 3 * a ≤
        V.valuation (force u z (![X₁, X₂, X₃] j₀) X₁ + force u z (![X₁, X₂, X₃] j₀) X₂ +
          force u z (![X₁, X₂, X₃] j₀) X₃) := by
      by_contra! hlt
      have hdiag_lt (k : Fin 3) (hk : k ≠ j₀) :
          V.valuation (force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] k)) < K_row ^ 3 * a := by
        have hxj : ![X₁, X₂, X₃] j₀ ∈ ({X₁, X₂, X₃} : Finset I) := by fin_cases j₀ <;> simp
        have hyk : ![Y₁, Y₂, Y₃] k ∈ ({Y₁, Y₂, Y₃} : Finset I) := by fin_cases k <;> simp
        rw [force, map_mul, map_pow, GX.hzAB _ hxj _ hyk]
        exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (GX.u_diag_lt1 H j₀ k hk.symm) (by decide : 3 ≠ 0))).trans hK3a_gt
      have hrew : force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] j₀) =
          z (![X₁, X₂, X₃] j₀) -
          (force u z (![X₁, X₂, X₃] j₀) X₁ + force u z (![X₁, X₂, X₃] j₀) X₂ + force u z (![X₁, X₂, X₃] j₀) X₃) -
          (∑ k ∈ Finset.univ.erase j₀, force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] k)) := by
        have hsumY : force u z (![X₁, X₂, X₃] j₀) Y₁ + force u z (![X₁, X₂, X₃] j₀) Y₂ +
            force u z (![X₁, X₂, X₃] j₀) Y₃ =
            force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] j₀) +
            ∑ k ∈ Finset.univ.erase j₀, force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] k) := by
          calc force u z (![X₁, X₂, X₃] j₀) Y₁ + force u z (![X₁, X₂, X₃] j₀) Y₂ +
                force u z (![X₁, X₂, X₃] j₀) Y₃
              = ∑ k : Fin 3, force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] k) := by
                rw [Fin.sum_univ_three]; rfl
            _ = _ := (Finset.add_sum_erase Finset.univ
                (fun k : Fin 3 => force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] k)) (Finset.mem_univ j₀)).symm
        unfold force at hsumY ⊢; linear_combination htot - hsumY
      have hlt_row : V.valuation (force u z (![X₁, X₂, X₃] j₀) (![Y₁, Y₂, Y₃] j₀)) < K_row ^ 3 * a := by
        rw [hrew]
        apply V.valuation.map_sub_lt (V.valuation.map_sub_lt ((gz _).trans_lt hK3a_gt) hlt)
        exact smallSumFin3 hK3a_pos fun k hk => hdiag_lt k (Finset.mem_erase.mp hk).1
      exact hlt_row.ne hf_row
    -- Every internal z-force in X has valuation ≤ L_X / b!
    have hint_le : V.valuation (force u z (![X₁, X₂, X₃] j₀) X₁ + force u z (![X₁, X₂, X₃] j₀) X₂ +
        force u z (![X₁, X₂, X₃] j₀) X₃) ≤ L_X / b := by
      have h1 (k : Fin 3) : V.valuation (force u z (![X₁, X₂, X₃] j₀) (![X₁, X₂, X₃] k)) ≤ L_X / b := by
        by_cases hkj : k = j₀
        · subst hkj; simp [force]
        · have hne : ![X₁, X₂, X₃] j₀ ≠ ![X₁, X₂, X₃] k := by
            fin_cases j₀ <;> fin_cases k <;> simp [GX.a12, GX.a13, GX.a23, GX.a12.symm, GX.a13.symm, GX.a23.symm] at hkj ⊢
          have hmul := force_z_mul_w V H.E hne
          have hw : V.valuation (w (![X₁, X₂, X₃] j₀) - w (![X₁, X₂, X₃] k)) = b :=
            GX.hwA _ (by fin_cases j₀ <;> simp) _ (by fin_cases k <;> simp) hne
          rw [hw] at hmul
          rw [le_div_iff₀ H.bp, hmul]
          dsimp only [L_X]
          fin_cases j₀ <;> fin_cases k <;> simp [H.E.symm] at hkj ⊢
      exact V.valuation.map_add_le (V.valuation.map_add_le (h1 0) (h1 1)) (h1 2)
    have hle := hint_ge.trans hint_le
    rw [le_div_iff₀ H.bp, mul_assoc] at hle; exact hle
  have hLA_ge : K_row ^ 3 * (a * b) ≤ L_A := hcol_ge a₁ a₂ a₃ b₁ b₂ b₃ G hj₀
  have hLB_ge : K_row ^ 3 * (a * b) ≤ L_B :=
    hcol_ge b₁ b₂ b₃ a₁ a₂ a₃ G.flip (by rw [H.E.symm]; exact hj₀)
  have hLA_gt1 : 1 < L_A :=
    H.large.trans ((lt_mul_of_one_lt_left (zero_lt_one.trans H.large) (one_lt_pow₀ hK_gt1 (by decide : 3 ≠ 0))).trans_le hLA_ge)
  have hLB_gt1 : 1 < L_B :=
    H.large.trans ((lt_mul_of_one_lt_left (zero_lt_one.trans H.large) (one_lt_pow₀ hK_gt1 (by decide : 3 ≠ 0))).trans_le hLB_ge)
  have hdom_of (L : V.ValueGroup) (hL : K_row ^ 3 * (a * b) ≤ L) : K_row / a < L ^ 3 * b := by
    have hK_lt_L : K_row < L :=
      (lt_mul_of_one_lt_right hKp H.large).trans_le
        ((mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 (by decide : 3 ≠ 0)) zero_le).trans hL)
    have h1 : K_row < L ^ 3 := hK_lt_L.trans_le (le_self_pow₀ (hK_gt1.trans hK_lt_L).le (by decide : 3 ≠ 0))
    rw [div_lt_iff₀ H.ap]
    calc K_row < L ^ 3 := h1
      _ < L ^ 3 * (a * b) := lt_mul_of_one_lt_right (pow_pos (hKp.trans hK_lt_L) 3) H.large
      _ = L ^ 3 * b * a := by rw [mul_comm a b, mul_assoc]
  have ⟨_, _, hznA, hzclA⟩ := G.col_cancelling_info H gw K_row hK1 hKr L_A rfl hLA_gt1 (hdom_of L_A hLA_ge)
  have ⟨_, _, hznB, hzclB⟩ := G.flip.col_cancelling_info H gw K_row hK1
    (fun j => by rw [H.E.symm]; exact hKr j) L_B rfl hLB_gt1 (hdom_of L_B hLB_ge)
  -- Every row j must have V(u a_j b_j) = K_row > 1 (since zNet_z(A, a_j) has valuation L_A / b ≥ K_row^3 * a)!
  have hrow_all : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) = K_row := fun j => by
    have hLAb_ge : K_row ^ 3 * a ≤ L_A / b := by
      rw [le_div_iff₀ H.bp, mul_assoc]; exact hLA_ge
    have hK3a_gt : a < K_row ^ 3 * a := (lt_mul_iff_one_lt_left H.ap).mpr (one_lt_pow₀ hK_gt1 (by decide))
    have hLAb_gt : a < L_A / b := hK3a_gt.trans_le hLAb_ge
    have hzn_j : V.valuation (force u z (![a₁, a₂, a₃] j) a₁ + force u z (![a₁, a₂, a₃] j) a₂ +
        force u z (![a₁, a₂, a₃] j) a₃) = L_A / b := by
      match j with
      | 0 => simpa [CancellingTriple.zNet, force, m_one_eq] using hznA.1
      | 1 =>
        have hrew : force u z a₂ a₁ + force u z a₂ a₂ + force u z a₂ a₃ =
            CancellingTriple.zNet 1 u z a₂ a₃ a₁ := by
          unfold CancellingTriple.zNet force; simp [m_one_eq]; ring
        change V.valuation (force u z a₂ a₁ + force u z a₂ a₂ + force u z a₂ a₃) = L_A / b
        rw [hrew]; exact hznA.2.1
      | 2 =>
        have hrew : force u z a₃ a₁ + force u z a₃ a₂ + force u z a₃ a₃ =
            CancellingTriple.zNet 1 u z a₃ a₁ a₂ := by
          unfold CancellingTriple.zNet force; simp [m_one_eq]
        change V.valuation (force u z a₃ a₁ + force u z a₃ a₂ + force u z a₃ a₃) = L_A / b
        rw [hrew]; exact hznA.2.2
    have htot := H.E.left.2 (![a₁, a₂, a₃] j)
    rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
    have hrew : force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) =
        z (![a₁, a₂, a₃] j) -
        (force u z (![a₁, a₂, a₃] j) a₁ + force u z (![a₁, a₂, a₃] j) a₂ + force u z (![a₁, a₂, a₃] j) a₃) -
        ∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
      have hsumB : force u z (![a₁, a₂, a₃] j) b₁ + force u z (![a₁, a₂, a₃] j) b₂ +
          force u z (![a₁, a₂, a₃] j) b₃ =
          force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) +
          ∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
        calc force u z (![a₁, a₂, a₃] j) b₁ + force u z (![a₁, a₂, a₃] j) b₂ +
              force u z (![a₁, a₂, a₃] j) b₃
            = ∑ k : Fin 3, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
              rw [Fin.sum_univ_three]; rfl
          _ = _ := (Finset.add_sum_erase Finset.univ
              (fun k : Fin 3 => force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) (Finset.mem_univ j)).symm
      unfold force at hsumB ⊢; linear_combination htot - hsumB
    have hdiag_lt : V.valuation (∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) < L_A / b := by
      apply smallSumFin3 (H.ap.trans hLAb_gt); intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
      have hbk : ![b₁, b₂, b₃] k ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases k <;> simp
      rw [force, map_mul, map_pow, G.hzAB _ haj _ hbk]
      exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (G.u_diag_lt1 H j k hkj.symm) (by decide : 3 ≠ 0))).trans hLAb_gt
    have hf_eq : V.valuation (force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) = L_A / b := by
      rw [hrew]
      have h1 : V.valuation (z (![a₁, a₂, a₃] j) - (force u z (![a₁, a₂, a₃] j) a₁ +
          force u z (![a₁, a₂, a₃] j) a₂ + force u z (![a₁, a₂, a₃] j) a₃)) = L_A / b :=
        (V.valuation.map_sub_eq_of_lt_right (((gz _).trans_lt hLAb_gt).trans_eq hzn_j.symm)).trans hzn_j
      exact (V.valuation.map_sub_eq_of_lt_left (hdiag_lt.trans_eq h1.symm)).trans h1
    have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
    have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
    rw [force, map_mul, map_pow, G.hzAB _ haj _ hbj] at hf_eq
    have hge : K_row ^ 3 ≤ V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ^ 3 :=
      le_of_mul_le_mul_right (hLAb_ge.trans_eq hf_eq.symm) H.ap
    exact le_antisymm (hKr j) ((pow_le_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp hge)
  -- Contradict moment_trace: 2 * constC c = 2 * ∑ z_i w_i has valuation < 1!
  have htr : (z a₁ * w a₁ + z a₂ * w a₂ + z a₃ * w a₃) +
      (z b₁ * w b₁ + z b₂ * w b₂ + z b₃ * w b₃) = constC c := by
    have h := moment_trace H.E
    rw [G.sum_univ] at h
    simpa only [m_one_eq, one_mul] using h
  have hsum_z : (z a₁ + z a₂ + z a₃) + (z b₁ + z b₂ + z b₃) = 0 := by
    have h := H.E.left.1; rw [G.sum_univ] at h; simpa only [m_one_eq, one_mul] using h
  let Z_A : K := (z a₁ + z a₂ + z a₃) / 3
  have hv3 : V.valuation (3 : K) = 1 := by
    rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
  have h3ne : (3 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hv3.symm)
  have hZ_clA (j : Fin 3) : V.valuation (z (![a₁, a₂, a₃] j) - Z_A) ≤ (L_A ^ 2 * b)⁻¹ := by
    have hrew : (3 : K) * (z (![a₁, a₂, a₃] j) - Z_A) =
        (z (![a₁, a₂, a₃] j) - z a₁) + (z (![a₁, a₂, a₃] j) - z a₂) + (z (![a₁, a₂, a₃] j) - z a₃) := by
      dsimp only [Z_A]; field_simp [h3ne]; ring
    have hle : V.valuation ((3 : K) * (z (![a₁, a₂, a₃] j) - Z_A)) ≤ (L_A ^ 2 * b)⁻¹ := by
      rw [hrew]
      have hjA : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
      exact V.valuation.map_add_le (V.valuation.map_add_le (hzclA _ hjA a₁ (by simp))
        (hzclA _ hjA a₂ (by simp))) (hzclA _ hjA a₃ (by simp))
    rwa [map_mul, hv3, one_mul] at hle
  have hZ_clB (j : Fin 3) : V.valuation (z (![b₁, b₂, b₃] j) + Z_A) ≤ (L_B ^ 2 * b)⁻¹ := by
    have hrew : (3 : K) * (z (![b₁, b₂, b₃] j) + Z_A) =
        (z (![b₁, b₂, b₃] j) - z b₁) + (z (![b₁, b₂, b₃] j) - z b₂) + (z (![b₁, b₂, b₃] j) - z b₃) := by
      dsimp only [Z_A]; field_simp [h3ne]; linear_combination hsum_z
    have hle : V.valuation ((3 : K) * (z (![b₁, b₂, b₃] j) + Z_A)) ≤ (L_B ^ 2 * b)⁻¹ := by
      rw [hrew]
      have hjB : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
      exact V.valuation.map_add_le (V.valuation.map_add_le (hzclB _ hjB b₁ (by simp))
        (hzclB _ hjB b₂ (by simp))) (hzclB _ hjB b₃ (by simp))
    rwa [map_mul, hv3, one_mul] at hle
  have hrow_term_lt (j : Fin 3) :
      V.valuation ((2 : K) * (z (![a₁, a₂, a₃] j) * w (![a₁, a₂, a₃] j) +
        z (![b₁, b₂, b₃] j) * w (![b₁, b₂, b₃] j))) < 1 := by
    have hid : (2 : K) * (z (![a₁, a₂, a₃] j) * w (![a₁, a₂, a₃] j) +
        z (![b₁, b₂, b₃] j) * w (![b₁, b₂, b₃] j)) =
        (z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j)) * (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j)) +
        (z (![a₁, a₂, a₃] j) - Z_A) * (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j)) +
        (z (![b₁, b₂, b₃] j) + Z_A) * (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j)) := by ring
    rw [hid]
    have h1 : V.valuation ((z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j)) *
        (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j))) < 1 := by
      have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
      have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
      have hm := H.E.dist _ _ (G.ne_ab haj hbj)
      have hv := congrArg V.valuation hm
      rw [map_mul, map_pow, map_one, hrow_all j] at hv
      have hlt : V.valuation ((z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j)) *
          (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j))) * K_row ^ 2 < 1 * K_row ^ 2 := by
        rw [mul_comm, hv, one_mul]; exact one_lt_pow₀ hK_gt1 (by decide)
      exact lt_of_mul_lt_mul_right hlt (pow_pos hKp 2).le
    have h2 : V.valuation ((z (![a₁, a₂, a₃] j) - Z_A) * (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))) < 1 := by
      rw [map_mul]
      calc V.valuation (z (![a₁, a₂, a₃] j) - Z_A) * V.valuation (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))
          ≤ (L_A ^ 2 * b)⁻¹ * b :=
            mul_le_mul' (hZ_clA j) (V.valuation.map_add_le (gw _) (gw _))
        _ = (L_A ^ 2)⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
        _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hLA_gt1 (by decide))
    have h3 : V.valuation ((z (![b₁, b₂, b₃] j) + Z_A) * (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))) < 1 := by
      rw [map_mul]
      calc V.valuation (z (![b₁, b₂, b₃] j) + Z_A) * V.valuation (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))
          ≤ (L_B ^ 2 * b)⁻¹ * b :=
            mul_le_mul' (hZ_clB j) (V.valuation.map_add_le (gw _) (gw _))
        _ = (L_B ^ 2)⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
        _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hLB_gt1 (by decide))
    exact V.valuation.map_add_lt (V.valuation.map_add_lt h1 h2) h3
  have h2c_lt : V.valuation ((2 : K) * constC (c : ℂ)) < 1 := by
    rw [show (2 : K) * constC (c : ℂ) =
      (2 : K) * (z a₁ * w a₁ + z b₁ * w b₁) +
      (2 : K) * (z a₂ * w a₂ + z b₂ * w b₂) +
      (2 : K) * (z a₃ * w a₃ + z b₃ * w b₃) by linear_combination -2 * htr]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt (hrow_term_lt 0) (hrow_term_lt 1)) (hrow_term_lt 2)
  rw [map_mul, val_two H.hv, one_mul, const_unit H.hv (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')] at h2c_lt
  exact lt_irrefl 1 h2c_lt

/-- Helper: a 6×6 Sylvester resultant shows `X ∈ baseMap hv(ℂ)` whenever `y_j^3 = 1 - c_j X`
and `y₁ + y₂ + y₃ = baseMap hv C₀` with real `C₀ > 10`. -/
private lemma sylvester_mem_baseMap {V : ValuationSubring K} (hv : underC V)
    {c₁ c₂ c₃ : ℂ} {C₀ : ℝ} (hC₀ : 10 < C₀)
    {X y₁ y₂ y₃ : ResidueField V}
    (hy₁ : y₁ ^ 3 = 1 - baseMap hv c₁ * X)
    (hy₂ : y₂ ^ 3 = 1 - baseMap hv c₂ * X)
    (hy₃ : y₃ ^ 3 = 1 - baseMap hv c₃ * X)
    (hsum : y₁ + y₂ + y₃ = baseMap hv (C₀ : ℂ)) :
    ∃ X₀ : ℂ, X = baseMap hv X₀ := by
  open Polynomial in
  let A : Polynomial ℂ := 1 - C c₁ * Polynomial.X
  let B : Polynomial ℂ := 1 - C c₂ * Polynomial.X
  let Cp : Polynomial ℂ := 1 - C c₃ * Polynomial.X
  let D : ℂ := ((C₀ ^ 3 : ℝ) : ℂ)
  let a2 : Polynomial ℂ := -3 * (A + B)
  let a1 : Polynomial ℂ := 3 * (A + B) ^ 2 - 27 * A * B
  let a0 : Polynomial ℂ := -(A + B) ^ 3
  let b2 : Polynomial ℂ := 3 * (Cp - C D)
  let b1 : Polynomial ℂ := 3 * (Cp - C D) ^ 2 + 27 * Cp * C D
  let b0 : Polynomial ℂ := (Cp - C D) ^ 3
  let M : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
    Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 0, 1 => a2 | 0, 2 => a1 | 0, 3 => a0
      | 1, 1 => 1 | 1, 2 => a2 | 1, 3 => a1 | 1, 4 => a0
      | 2, 2 => 1 | 2, 3 => a2 | 2, 4 => a1 | 2, 5 => a0
      | 3, 0 => 1 | 3, 1 => b2 | 3, 2 => b1 | 3, 3 => b0
      | 4, 1 => 1 | 4, 2 => b2 | 4, 3 => b1 | 4, 4 => b0
      | 5, 2 => 1 | 5, 3 => b2 | 5, 4 => b1 | 5, 5 => b0
      | _, _ => 0
  let f : Polynomial ℂ →+* ResidueField V := Polynomial.eval₂RingHom (baseMap hv) X
  let T : ResidueField V := (y₁ + y₂) ^ 3
  have hfA : f A = y₁ ^ 3 := by simp [f, A, hy₁]
  have hfB : f B = y₂ ^ 3 := by simp [f, B, hy₂]
  have hfC : f Cp = y₃ ^ 3 := by simp [f, Cp, hy₃]
  have hfD : f (C D) = (baseMap hv (C₀ : ℂ)) ^ 3 := by
    simp only [f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, D, Complex.ofReal_pow, map_pow]
  have hP1 : T ^ 3 + f a2 * T ^ 2 + f a1 * T + f a0 = 0 := by
    have h1 : f A + f B - T = -3 * y₁ * y₂ * (y₁ + y₂) := by rw [hfA, hfB]; dsimp only [T]; ring
    have h2 : (f A + f B - T) ^ 3 + 27 * f A * f B * T = 0 := by
      rw [h1, hfA, hfB]; dsimp only [T]; ring
    have hrew : T ^ 3 + f a2 * T ^ 2 + f a1 * T + f a0 = -((f A + f B - T) ^ 3 + 27 * f A * f B * T) := by
      simp only [a2, a1, a0, map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    rw [hrew, h2, neg_zero]
  have hP2 : T ^ 3 + f b2 * T ^ 2 + f b1 * T + f b0 = 0 := by
    have hy3_eq : y₃ + (y₁ + y₂) = baseMap hv (C₀ : ℂ) := by linear_combination hsum
    have h1 : f Cp + T - f (C D) = -3 * y₃ * (y₁ + y₂) * baseMap hv (C₀ : ℂ) := by
      rw [hfC, hfD]; dsimp only [T]
      have hcb := congrArg (· ^ 3) hy3_eq
      linear_combination hcb - 3 * y₃ * (y₁ + y₂) * hy3_eq
    have h2 : (f Cp + T - f (C D)) ^ 3 + 27 * f Cp * f (C D) * T = 0 := by
      rw [h1, hfC, hfD]; dsimp only [T]; ring
    have hrew : T ^ 3 + f b2 * T ^ 2 + f b1 * T + f b0 = (f Cp + T - f (C D)) ^ 3 + 27 * f Cp * f (C D) * T := by
      simp only [b2, b1, b0, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    rw [hrew, h2]
  have hdet_zero : M.det.eval₂ (baseMap hv) X = 0 := by
    have hmap : f M.det = (M.map f).det := RingHom.map_det f M
    change f M.det = 0
    rw [hmap]
    let v : Fin 6 → ResidueField V := fun
      | 0 => T ^ 5 | 1 => T ^ 4 | 2 => T ^ 3 | 3 => T ^ 2 | 4 => T | 5 => 1
    have hMv : (M.map f).mulVec v = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.zero_apply]
      simp only [Matrix.map_apply]
      rcases (by decide : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) r with
        rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [M, v, Matrix.of_apply]; simp only [map_one, map_zero]; linear_combination T ^ 2 * hP1
      · dsimp only [M, v, Matrix.of_apply]; simp only [map_one, map_zero]; linear_combination T * hP1
      · dsimp only [M, v, Matrix.of_apply]; simp only [map_one, map_zero]; linear_combination hP1
      · dsimp only [M, v, Matrix.of_apply]; simp only [map_one, map_zero]; linear_combination T ^ 2 * hP2
      · dsimp only [M, v, Matrix.of_apply]; simp only [map_one, map_zero]; linear_combination T * hP2
      · dsimp only [M, v, Matrix.of_apply]; simp only [map_one, map_zero]; linear_combination hP2
    have hadj := congrArg (fun u => ((M.map f).adjugate.mulVec u) 5) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    simpa [v] using hadj
  -- Show M.det ≠ 0 by evaluating at X = 0 and proving (M.map (eval 0))ᵀ has trivial kernel!
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    let e0 : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
    have hdet0 : (M.map e0).det = 0 := by
      change (e0.mapMatrix M).det = 0
      rw [← RingHom.map_det e0 M, h0, map_zero]
    have hdetT : (M.map e0).transpose.det = 0 := by rw [Matrix.det_transpose, hdet0]
    obtain ⟨v, hv_ne, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    -- Construct degree ≤ 2 polynomials q₁, q₂ with P₁₀ * q₁ + P₂₀ * q₂ = 0!
    let P10 : Polynomial ℂ := Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 - 15 * Polynomial.X - 8
    let P20 : Polynomial ℂ := Polynomial.X ^ 3 + C (3 * (1 - D)) * Polynomial.X ^ 2 +
      C (3 * (1 - D) ^ 2 + 27 * D) * Polynomial.X + C ((1 - D) ^ 3)
    let q1 : Polynomial ℂ := C (v 0) * Polynomial.X ^ 2 + C (v 1) * Polynomial.X + C (v 2)
    let q2 : Polynomial ℂ := C (v 3) * Polynomial.X ^ 2 + C (v 4) * Polynomial.X + C (v 5)
    have hcoeff (k : Fin 6) : ((M.map e0).transpose.mulVec v) k = 0 := congrFun hTv k
    have heA : e0 A = 1 := by simp [e0, A]
    have heB : e0 B = 1 := by simp [e0, B]
    have heC : e0 Cp = 1 := by simp [e0, Cp]
    have hea2 : e0 a2 = -6 := by
      simp only [a2, map_neg, map_mul, map_add, map_ofNat, heA, heB]; norm_num
    have hea1 : e0 a1 = -15 := by
      simp only [a1, map_sub, map_mul, map_pow, map_add, map_ofNat, heA, heB]; norm_num
    have hea0 : e0 a0 = -8 := by
      simp only [a0, map_neg, map_pow, map_add, heA, heB]; norm_num
    have heD : e0 (C D) = D := Polynomial.eval_C
    have heb2 : e0 b2 = 3 * (1 - D) := by
      simp only [b2, map_mul, map_sub, map_ofNat, heC, heD]
    have heb1 : e0 b1 = 3 * (1 - D) ^ 2 + 27 * D := by
      simp only [b1, map_add, map_mul, map_pow, map_sub, map_ofNat, heC, heD]; ring
    have heb0 : e0 b0 = (1 - D) ^ 3 := by
      simp only [b0, map_pow, map_sub, heC, heD]
    have h0' : v 0 + v 3 = 0 := by
      have h := hcoeff 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
      simp only [Matrix.transpose_apply, Matrix.map_apply] at h
      dsimp only [M, Matrix.of_apply] at h
      simp only [map_zero, map_one] at h
      linear_combination h
    have h1' : v 0 * (-6) + v 1 + v 3 * (3 * (1 - D)) + v 4 = 0 := by
      have h := hcoeff 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
      simp only [Matrix.transpose_apply, Matrix.map_apply] at h
      dsimp only [M, Matrix.of_apply] at h
      simp only [map_zero, map_one, hea2, heb2] at h
      linear_combination h
    have h2' : v 0 * (-15) + v 1 * (-6) + v 2 + v 3 * (3 * (1 - D) ^ 2 + 27 * D) + v 4 * (3 * (1 - D)) + v 5 = 0 := by
      have h := hcoeff 2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
      simp only [Matrix.transpose_apply, Matrix.map_apply] at h
      dsimp only [M, Matrix.of_apply] at h
      simp only [map_one, hea2, hea1, heb2, heb1] at h
      linear_combination h
    have h3' : v 0 * (-8) + v 1 * (-15) + v 2 * (-6) + v 3 * (1 - D) ^ 3 + v 4 * (3 * (1 - D) ^ 2 + 27 * D) + v 5 * (3 * (1 - D)) = 0 := by
      have h := hcoeff 3
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
      simp only [Matrix.transpose_apply, Matrix.map_apply] at h
      dsimp only [M, Matrix.of_apply] at h
      simp only [hea2, hea1, hea0, heb2, heb1, heb0] at h
      linear_combination h
    have h4' : v 1 * (-8) + v 2 * (-15) + v 4 * (1 - D) ^ 3 + v 5 * (3 * (1 - D) ^ 2 + 27 * D) = 0 := by
      have h := hcoeff 4
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
      simp only [Matrix.transpose_apply, Matrix.map_apply] at h
      dsimp only [M, Matrix.of_apply] at h
      simp only [map_zero, hea1, hea0, heb1, heb0] at h
      linear_combination h
    have h5' : v 2 * (-8) + v 5 * (1 - D) ^ 3 = 0 := by
      have h := hcoeff 5
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
      simp only [Matrix.transpose_apply, Matrix.map_apply] at h
      dsimp only [M, Matrix.of_apply] at h
      simp only [map_zero, hea0, heb0] at h
      linear_combination h
    have hpoly0 : P10 * q1 + P20 * q2 = 0 := by
      have hexp : P10 * q1 + P20 * q2 =
          C (v 0 + v 3) * Polynomial.X ^ 5 +
          C (v 0 * (-6) + v 1 + v 3 * (3 * (1 - D)) + v 4) * Polynomial.X ^ 4 +
          C (v 0 * (-15) + v 1 * (-6) + v 2 + v 3 * (3 * (1 - D) ^ 2 + 27 * D) + v 4 * (3 * (1 - D)) + v 5) * Polynomial.X ^ 3 +
          C (v 0 * (-8) + v 1 * (-15) + v 2 * (-6) + v 3 * (1 - D) ^ 3 + v 4 * (3 * (1 - D) ^ 2 + 27 * D) + v 5 * (3 * (1 - D))) * Polynomial.X ^ 2 +
          C (v 1 * (-8) + v 2 * (-15) + v 4 * (1 - D) ^ 3 + v 5 * (3 * (1 - D) ^ 2 + 27 * D)) * Polynomial.X +
          C (v 2 * (-8) + v 5 * (1 - D) ^ 3) := by
        dsimp only [P10, P20, q1, q2]; simp only [map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one]; ring
      rw [hexp, h0', h1', h2', h3', h4', h5']; simp
    have hP10_fac : P10 = (Polynomial.X - 8) * (Polynomial.X + 1) ^ 2 := by dsimp only [P10]; ring
    have hD_gt : (1000 : ℝ) < C₀ ^ 3 := by
      have : (10 : ℝ) ^ 3 < C₀ ^ 3 := pow_lt_pow_left₀ hC₀ (by norm_num) (by decide : 3 ≠ 0)
      linarith
    have hP20_8 : P20.eval 8 ≠ 0 := by
      have hv8 : P20.eval 8 = (((9 - C₀ ^ 3) ^ 3 + 216 * C₀ ^ 3 : ℝ) : ℂ) := by
        simp only [P20, D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]; push_cast; ring
      rw [hv8, Complex.ofReal_ne_zero]
      generalize C₀ ^ 3 = x at hD_gt ⊢
      have hsq : (991 : ℝ) ^ 2 < (x - 9) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide : 2 ≠ 0)
      have hcub : (991 : ℝ) ^ 2 * (x - 9) < (x - 9) ^ 3 := by
        rw [show (x - 9) ^ 3 = (x - 9) ^ 2 * (x - 9) by ring]
        exact mul_lt_mul_of_pos_right hsq (by linarith)
      have hlt : (9 - x) ^ 3 + 216 * x < 0 := by
        linarith [show (9 - x) ^ 3 = -((x - 9) ^ 3) by ring]
      exact ne_of_lt hlt
    have hP20_m1 : P20.eval (-1) ≠ 0 := by
      have hvm1 : P20.eval (-1) = ((-(C₀ ^ 3 * ((C₀ ^ 3) ^ 2 + 27)) : ℝ) : ℂ) := by
        simp only [P20, D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]; push_cast; ring
      rw [hvm1, Complex.ofReal_ne_zero]
      generalize C₀ ^ 3 = x at hD_gt ⊢
      exact ne_of_lt (neg_lt_zero.mpr (mul_pos (by linarith) (by positivity)))
    have hq2_8 : q2.eval 8 = 0 := by
      have h := congrArg (Polynomial.eval 8) hpoly0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero, hP10_fac,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat, sub_self, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hP20_8
    have hq2_m1 : q2.eval (-1) = 0 := by
      have h := congrArg (Polynomial.eval (-1)) hpoly0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero, hP10_fac,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hP20_m1
    have hq2_eq : q2 = C (v 3) * (Polynomial.X - 8) * (Polynomial.X + 1) := by
      simp only [q2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hq2_8 hq2_m1
      have hv4 : v 4 = -7 * v 3 := by linear_combination (hq2_8 - hq2_m1) / 9
      have hv5 : v 5 = -8 * v 3 := by linear_combination hq2_m1 + hv4
      dsimp only [q2]; rw [hv4, hv5]
      simp only [map_neg, map_mul, map_ofNat]; ring
    have hfac : (Polynomial.X - 8) * (Polynomial.X + 1) * ((Polynomial.X + 1) * q1 + C (v 3) * P20) = 0 := by
      have h1 : (Polynomial.X - 8) * (Polynomial.X + 1) * ((Polynomial.X + 1) * q1 + C (v 3) * P20) =
          P10 * q1 + P20 * q2 := by rw [hP10_fac, hq2_eq]; ring
      rw [h1, hpoly0]
    have hne_lin : (Polynomial.X - 8 : Polynomial ℂ) * (Polynomial.X + 1) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; simp at this
    have hrem : (Polynomial.X + 1) * q1 + C (v 3) * P20 = 0 := (mul_eq_zero.mp hfac).resolve_left hne_lin
    have hv3_zero : v 3 = 0 := by
      have h := congrArg (Polynomial.eval (-1)) hrem
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_zero, neg_add_cancel, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hP20_m1
    have hq2_zero : q2 = 0 := by rw [hq2_eq, hv3_zero, map_zero, zero_mul, zero_mul]
    have hq1_zero : q1 = 0 := by
      rw [hq2_zero, mul_zero, add_zero] at hpoly0
      have hP10_ne : P10 ≠ 0 := by intro h; have := congrArg (Polynomial.eval 0) h; simp [P10] at this
      exact (mul_eq_zero.mp hpoly0).resolve_left hP10_ne
    apply hv_ne; ext k
    have hc (a b c : ℂ) (h : C a * Polynomial.X ^ 2 + C b * Polynomial.X + C c = 0) :
        a = 0 ∧ b = 0 ∧ c = 0 := by
      have h0 := congrArg (Polynomial.eval 0) h
      have h1 := congrArg (Polynomial.eval 1) h
      have hm1 := congrArg (Polynomial.eval (-1)) h
      simp at h0 h1 hm1
      refine ⟨?_, ?_, h0⟩ <;> [linear_combination (h1 + hm1) / 2 - h0; linear_combination (h1 - hm1) / 2]
    have ⟨r0, r1, r2⟩ := hc (v 0) (v 1) (v 2) hq1_zero
    have ⟨r3, r4, r5⟩ := hc (v 3) (v 4) (v 5) hq2_zero
    fin_cases k <;> simp [r0, r1, r2, r3, r4, r5]
  exact (mem_baseMap_of_eval₂_eq_zero hv hdet_ne hdet_zero).imp fun _ h => h.1

/-- Internal energy of a collapsing column `L > 1` in an equal-mass grid with `K_row ≤ 1` is `< 1`. -/
private lemma col_energy_lt1 {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (gw : Global V w b)
    (L_A : V.ValueGroup) (hL_gt1 : 1 < L_A)
    (hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ 1)
    (hzcl : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({a₁, a₂, a₃} : Finset I),
      V.valuation (z x - z y) ≤ (L_A ^ 2 * b)⁻¹) :
    V.valuation (sectionEnergy 1 u {a₁, a₂, a₃} {a₁, a₂, a₃}) < 1 := by
  apply work_bound_at H.E H.hm H.hv {a₁, a₂, a₃} (z a₁)
  intro p hp
  have hrow : V.valuation (∑ q ∈ ({a₁, a₂, a₃} : Finset I), m 1 q * force u w p q) ≤ b := by
    have htot := H.E.right.2 p
    rw [← G.univ, Finset.sum_union G.disj] at htot
    have hrew : ∑ q ∈ ({a₁, a₂, a₃} : Finset I), m 1 q * force u w p q =
        w p - ∑ q ∈ ({b₁, b₂, b₃} : Finset I), m 1 q * force u w p q := by
      have hs : ∀ S : Finset I, ∑ q ∈ S, m 1 q * force u w p q =
          ∑ q ∈ S, m 1 q * u p q ^ 3 * (w p - w q) := fun S =>
        Finset.sum_congr rfl fun _ _ => by unfold force; ring
      rw [hs, hs]; linear_combination htot
    rw [hrew]
    apply V.valuation.map_sub_le (gw p)
    apply V.valuation.map_sum_le; intro q hq
    rw [map_mul, m_one_eq, map_one, one_mul]
    have hmul := force_w_mul_z V H.E (G.ne_ab hp hq)
    rw [G.hzAB p hp q hq] at hmul
    have hu_le : V.valuation (u p q) ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact hKr 0
      · exact (G.u_diag_lt1 H 0 1 (by decide)).le
      · exact (G.u_diag_lt1 H 0 2 (by decide)).le
      · exact (G.u_diag_lt1 H 1 0 (by decide)).le
      · exact hKr 1
      · exact (G.u_diag_lt1 H 1 2 (by decide)).le
      · exact (G.u_diag_lt1 H 2 0 (by decide)).le
      · exact (G.u_diag_lt1 H 2 1 (by decide)).le
      · exact hKr 2
    have hle_b : V.valuation (force u w p q) ≤ b := by
      have h1 : V.valuation (force u w p q) * a ≤ b * a :=
        (hmul.le.trans hu_le).trans (H.large.le.trans_eq (mul_comm a b))
      exact le_of_mul_le_mul_right h1 H.ap
    exact hle_b
  calc V.valuation (z p - z a₁) * V.valuation (∑ q ∈ ({a₁, a₂, a₃} : Finset I), m 1 q * force u w p q)
      ≤ (L_A ^ 2 * b)⁻¹ * b := mul_le_mul' (hzcl p hp a₁ (by simp)) hrow
    _ = (L_A ^ 2)⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
    _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hL_gt1 (by decide))

/-- Helper: cyclic ratios of an equal-mass `CancellingTriple` all have complex leads of norm `≤ 6`
and nonzero imaginary part. -/
private lemma equal_triple_ratios_le_six {x₁ x₂ x₃ : I}
    (hT : CancellingTriple 1 c V u z w x₁ x₂ x₃) :
    ∃ (r₁₂ r₂₃ r₃₁ : ℂ),
      r₁₂.im ≠ 0 ∧ r₂₃.im ≠ 0 ∧ r₃₁.im ≠ 0 ∧
      r₁₂ * r₂₃ * r₃₁ = 1 ∧
      ‖r₁₂‖ ≤ 6 ∧ ‖r₂₃‖ ≤ 6 ∧ ‖r₃₁‖ ≤ 6 ∧
      ‖r₁₂⁻¹‖ ≤ 6 ∧ ‖r₂₃⁻¹‖ ≤ 6 ∧ ‖r₃₁⁻¹‖ ≤ 6 ∧
      Lead V (CancellingTriple.zNet 1 u z x₁ x₂ x₃ / CancellingTriple.zNet 1 u z x₂ x₃ x₁) r₁₂ ∧
      Lead V (CancellingTriple.zNet 1 u z x₂ x₃ x₁ / CancellingTriple.zNet 1 u z x₃ x₁ x₂) r₂₃ ∧
      Lead V (CancellingTriple.zNet 1 u z x₃ x₁ x₂ / CancellingTriple.zNet 1 u z x₁ x₂ x₃) r₃₁ ∧
      Lead V ((w x₂ - w x₃) / (w x₃ - w x₁)) r₁₂ ∧
      Lead V ((w x₃ - w x₁) / (w x₁ - w x₂)) r₂₃ ∧
      Lead V ((w x₁ - w x₂) / (w x₂ - w x₃)) r₃₁ := by
  obtain ⟨gi, gj, gk, pi, pj, pk, lam, r₁₂, r₂₃, r₃₁,
    hgi, hgj, hgk, hpi, hpj, hpk, hgin, hgjn, hgkn, hpin, hpjn, hpkn, hlamn,
    hpi_eq, hpj_eq, hpk_eq, hr12_im, hr23_im, hr31_im, hL12, hL23, hL31⟩ :=
    hT.triple_z_forces_prop le_rfl
  simp only [m_one_eq, one_mul, mass_one_eq, Complex.ofReal_one, map_one, one_mul] at hpi_eq hpj_eq hpk_eq hL12 hL23 hL31
  have hL_w (pa pb : V) (xa xb cw : K) (hpa : (pa : K) = xa / cw) (hpb : (pb : K) = xb / cw)
      (hpbn : residue V pb ≠ 0) (ga gb : V) (hga : residue V ga = lam * residue V pa)
      (hgb : residue V gb = lam * residue V pb)
      (r : ℂ) (hLr : Lead V ((ga : K) / (gb : K)) r) :
      Lead V (xa / xb) r := by
    have hgb_val : V.valuation (gb : K) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).mpr gb.property)
        (le_of_not_gt fun hlt => (show residue V gb ≠ 0 by rw [hgb]; exact mul_ne_zero hlamn hpbn) ((res_zero _).mpr hlt))
    have hpb_val : V.valuation (pb : K) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).mpr pb.property)
        (le_of_not_gt fun hlt => hpbn ((res_zero _).mpr hlt))
    have hmem_p : (pa : K) / (pb : K) ∈ V :=
      (V.valuation_le_one_iff _).mp (by rw [V.valuation.map_div, hpb_val, div_one]; exact (V.valuation_le_one_iff _).mpr pa.property)
    have hmem_g : (ga : K) / (gb : K) ∈ V :=
      (V.valuation_le_one_iff _).mp (by rw [V.valuation.map_div, hgb_val, div_one]; exact (V.valuation_le_one_iff _).mpr ga.property)
    let qp : V := ⟨(pa : K) / (pb : K), hmem_p⟩
    let qg : V := ⟨(ga : K) / (gb : K), hmem_g⟩
    have hres_eq : residue V qp = residue V qg := by
      have hm1 : qp * pb = pa := Subtype.ext (div_mul_cancel₀ _ (V.valuation.pos_iff.mp (zero_lt_one.trans_eq hpb_val.symm)))
      have hm2 : qg * gb = ga := Subtype.ext (div_mul_cancel₀ _ (V.valuation.pos_iff.mp (zero_lt_one.trans_eq hgb_val.symm)))
      have hr1 := congrArg (residue V) hm1; have hr2 := congrArg (residue V) hm2
      simp only [map_mul] at hr1 hr2
      apply mul_right_cancel₀ (mul_ne_zero hlamn hpbn)
      calc residue V qp * (lam * residue V pb) = lam * (residue V qp * residue V pb) := by ring
        _ = lam * residue V pa := by rw [hr1]
        _ = residue V ga := hga.symm
        _ = residue V qg * residue V gb := hr2.symm
        _ = residue V qg * (lam * residue V pb) := by rw [hgb]
    have hqg_res : residue V qg = baseMap hT.hv r := res_eq_of_lead hT.hv hLr
    have hLp : Lead V (qp : K) r := lead_of_residue_eq_baseMap hT.hv (hres_eq.trans hqg_res)
    have hcw_ne : cw ≠ 0 := by
      intro h0; rw [h0, div_zero] at hpb
      have : V.valuation (pb : K) = 0 := by rw [hpb, map_zero]
      exact zero_ne_one (this.symm.trans hpb_val)
    have hdiv_eq : (qp : K) = xa / xb := by
      change (pa : K) / (pb : K) = xa / xb
      rw [hpa, hpb, div_div_div_cancel_right₀ hcw_ne]
    rwa [hdiv_eq] at hLp
  have hL12_g : Lead V ((gi : K) / (gj : K)) r₁₂ := by
    have hcF_ne : u x₃ x₁ ^ 3 * (z x₃ - z x₁) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hgj
      exact hgjn ((res_zero gj).mpr (by rw [hgj, map_zero]; exact zero_lt_one))
    rwa [hgi, hgj, div_div_div_cancel_right₀ hcF_ne]
  have hL23_g : Lead V ((gj : K) / (gk : K)) r₂₃ := by
    have hcF_ne : u x₃ x₁ ^ 3 * (z x₃ - z x₁) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hgk
      exact hgkn ((res_zero gk).mpr (by rw [hgk, map_zero]; exact zero_lt_one))
    rwa [hgj, hgk, div_div_div_cancel_right₀ hcF_ne]
  have hL31_g : Lead V ((gk : K) / (gi : K)) r₃₁ := by
    have hcF_ne : u x₃ x₁ ^ 3 * (z x₃ - z x₁) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hgi
      exact hgin ((res_zero gi).mpr (by rw [hgi, map_zero]; exact zero_lt_one))
    rwa [hgk, hgi, div_div_div_cancel_right₀ hcF_ne]
  have hLw12 := hL_w pi pj (w x₂ - w x₃) (w x₃ - w x₁) (w x₃ - w x₁) hpi hpj hpjn gi gj hpi_eq hpj_eq r₁₂ hL12_g
  have hLw23 := hL_w pj pk (w x₃ - w x₁) (w x₁ - w x₂) (w x₃ - w x₁) hpj hpk hpkn gj gk hpj_eq hpk_eq r₂₃ hL23_g
  have hLw31 := hL_w pk pi (w x₁ - w x₂) (w x₂ - w x₃) (w x₃ - w x₁) hpk hpi hpin gk gi hpk_eq hpi_eq r₃₁ hL31_g
  have hprod1 : r₁₂ * r₂₃ * r₃₁ = 1 := by
    have hLprod : Lead V (((w x₂ - w x₃) / (w x₃ - w x₁)) * ((w x₃ - w x₁) / (w x₁ - w x₂)) *
        ((w x₁ - w x₂) / (w x₂ - w x₃))) (r₁₂ * r₂₃ * r₃₁) :=
      (hLw12.mul hLw23 hT.hv).mul hLw31 hT.hv
    have hs := hT.scales
    have h1 : w x₂ - w x₃ ≠ 0 := V.valuation.pos_iff.mp hs.2.1
    have h2 : w x₃ - w x₁ ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.1.symm)
    have h3 : w x₁ - w x₂ ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.2.1.symm)
    have hone : ((w x₂ - w x₃) / (w x₃ - w x₁)) * ((w x₃ - w x₁) / (w x₁ - w x₂)) *
        ((w x₁ - w x₂) / (w x₂ - w x₃)) = 1 := by field_simp [h1, h2, h3]
    rw [hone] at hLprod
    exact Lead.unique hLprod (Lead.one V) hT.hv
  have hcyc_of : ∀ v : ℂ, cyclicPoly 1 1 1 v = 0 →
      ‖v‖ ≤ 6 ∧ ‖v⁻¹‖ ≤ 6 ∧ cyclicPoly 1 1 1 (-(v + 1)⁻¹) = 0 := fun v hcyc => by
    have hv_ne : v ≠ 0 := fun e => by rw [e] at hcyc; simp [cyclicPoly] at hcyc
    have hv1_ne : v + 1 ≠ 0 := fun e => by
      have hv_m1 : v = -1 := eq_neg_of_add_eq_zero_left e
      rw [hv_m1] at hcyc; simp [cyclicPoly] at hcyc
    have hcyc_inv : cyclicPoly 1 1 1 v⁻¹ = 0 := by
      unfold cyclicPoly at hcyc ⊢
      simp only [Complex.ofReal_one] at hcyc ⊢
      have hrew : (1 ^ 2 * v⁻¹ - 1 ^ 2 * v⁻¹ * (v⁻¹ + 1) - 1 ^ 2 * (v⁻¹ + 1)) ^ 3 -
            27 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * v⁻¹ ^ 2 * (v⁻¹ + 1) ^ 2 =
          ((1 ^ 2 * v - 1 ^ 2 * v * (v + 1) - 1 ^ 2 * (v + 1)) ^ 3 -
            27 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * v ^ 2 * (v + 1) ^ 2) / v ^ 6 := by
        field_simp [hv_ne]; ring
      rw [hrew, hcyc, zero_div]
    have hcyc_rot : cyclicPoly 1 1 1 (-(v + 1)⁻¹) = 0 := by
      unfold cyclicPoly at hcyc ⊢
      simp only [Complex.ofReal_one] at hcyc ⊢
      have hrew : (1 ^ 2 * -(v + 1)⁻¹ - 1 ^ 2 * -(v + 1)⁻¹ * (-(v + 1)⁻¹ + 1) - 1 ^ 2 * (-(v + 1)⁻¹ + 1)) ^ 3 -
            27 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * (-(v + 1)⁻¹) ^ 2 * (-(v + 1)⁻¹ + 1) ^ 2 =
          ((1 ^ 2 * v - 1 ^ 2 * v * (v + 1) - 1 ^ 2 * (v + 1)) ^ 3 -
            27 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * v ^ 2 * (v + 1) ^ 2) / (v + 1) ^ 6 := by
        field_simp [hv1_ne]; ring
      rw [hrew, hcyc, zero_div]
    exact ⟨cyclicPoly_light_norm_le_six zero_lt_one hcyc,
      cyclicPoly_light_norm_le_six zero_lt_one hcyc_inv, hcyc_rot⟩
  have hcyc12 : cyclicPoly 1 1 1 r₁₂ = 0 := by
    obtain ⟨_, v₀, _, hLv₀, _, _, _, hcyc, _, _⟩ := hT.noncollinear_triple le_rfl
    have heq : r₁₂ = v₀ := Lead.unique hLw12 hLv₀ hT.hv
    rw [heq]; simpa only [mass_one_eq, mul_one] using hcyc
  have hr23_ne : r₂₃ ≠ 0 := fun e => hr23_im (by rw [e]; simp)
  have hr12_add1 : r₁₂ + 1 + r₂₃⁻¹ = 0 := by
    have hs := hT.scales
    have h2 : w x₃ - w x₁ ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.1.symm)
    have h3 : w x₁ - w x₂ ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.2.1.symm)
    have hLsum : Lead V ((w x₂ - w x₃) / (w x₃ - w x₁) + 1 + ((w x₃ - w x₁) / (w x₁ - w x₂))⁻¹)
        (r₁₂ + 1 + r₂₃⁻¹) :=
      (hLw12.add (Lead.one V)).add (hLw23.inv hT.hv hr23_ne)
    have hzero : (w x₂ - w x₃) / (w x₃ - w x₁) + 1 + ((w x₃ - w x₁) / (w x₁ - w x₂))⁻¹ = 0 := by
      field_simp [h2, h3]; ring
    rw [hzero] at hLsum
    exact Lead.unique hLsum (Lead.zero (by rw [map_zero]; exact zero_lt_one)) hT.hv
  have hr23_eq : r₂₃ = -(r₁₂ + 1)⁻¹ := by
    have h1 : r₂₃⁻¹ = -(r₁₂ + 1) := by linear_combination hr12_add1
    rw [← inv_inv r₂₃, h1, inv_neg]
  have hr31_eq : r₃₁ = -(r₂₃ + 1)⁻¹ := by
    have hr12_ne : r₁₂ ≠ 0 := fun e => hr12_im (by rw [e]; simp)
    have hr12_1 : r₁₂ + 1 ≠ 0 := fun e => by
      have : r₂₃⁻¹ = 0 := by linear_combination hr12_add1 - e
      exact inv_ne_zero hr23_ne this
    have hr23_1 : r₂₃ + 1 ≠ 0 := by
      rw [hr23_eq]; intro e
      have : r₁₂ = 0 := by
        have h := congrArg (· * (r₁₂ + 1)) e; simp only [add_mul, neg_mul, inv_mul_cancel₀ hr12_1, one_mul, zero_mul] at h
        linear_combination h
      exact hr12_ne this
    have h1 : r₃₁ * (r₁₂ * r₂₃) = 1 := by linear_combination hprod1
    have h2 : r₁₂ * r₂₃ = -(r₂₃ + 1) := by
      rw [hr23_eq]; field_simp [hr12_1]; ring
    rw [h2] at h1
    field_simp [hr23_1]; linear_combination -h1
  have ⟨hn12_1, hn12_2, hcyc23⟩ := hcyc_of r₁₂ hcyc12
  rw [← hr23_eq] at hcyc23
  have ⟨hn23_1, hn23_2, hcyc31⟩ := hcyc_of r₂₃ hcyc23
  rw [← hr31_eq] at hcyc31
  have ⟨hn31_1, hn31_2, _⟩ := hcyc_of r₃₁ hcyc31
  exact ⟨r₁₂, r₂₃, r₃₁, hr12_im, hr23_im, hr31_im, hprod1,
    hn12_1, hn23_1, hn31_1, hn12_2, hn23_2, hn31_2, hL12, hL23, hL31, hLw12, hLw23, hLw31⟩

/-- Finish `collapsing_col_impossible`: now using `col_energy_lt1`, `equal_triple_ratios_le_six`,
`sylvester_mem_baseMap`, and `equal_collapse_bound`! -/
lemma collapsing_col_impossible_aux {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (_gz : Global V z a) (gw : Global V w b)
    (hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ 1)
    (_hLA_eq : max (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃))) = a * b)
    (hLB_gt1 : 1 < max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃))))
    (hTA : CancellingTriple 1 c V u z w a₁ a₂ a₃)
    (hznA : V.valuation (CancellingTriple.zNet 1 u z a₁ a₂ a₃) = a ∧
      V.valuation (CancellingTriple.zNet 1 u z a₂ a₃ a₁) = a ∧
      V.valuation (CancellingTriple.zNet 1 u z a₃ a₁ a₂) = a)
    (hzclA : ∀ x ∈ ({a₁, a₂, a₃} : Finset I), ∀ y ∈ ({a₁, a₂, a₃} : Finset I),
      V.valuation (z x - z y) ≤ ((a * b) ^ 2 * b)⁻¹)
    (hzclB : ∀ x ∈ ({b₁, b₂, b₃} : Finset I), ∀ y ∈ ({b₁, b₂, b₃} : Finset I),
      V.valuation (z x - z y) ≤ (max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃))) ^ 2 * b)⁻¹) :
    False := by
  have ⟨hza, _, hz_add⟩ := G.z_center H
  have hEA_lt : V.valuation (sectionEnergy 1 u {a₁, a₂, a₃} {a₁, a₂, a₃}) < 1 :=
    G.col_energy_lt1 H gw (a * b) H.large hKr hzclA
  have hEB_lt : V.valuation (sectionEnergy 1 u {b₁, b₂, b₃} {b₁, b₂, b₃}) < 1 :=
    G.flip.col_energy_lt1 H gw _ hLB_gt1 (fun j => by rw [H.E.symm]; exact hKr j) hzclB
  -- Total energy: u a₁ b₁ + u a₂ b₂ + u a₃ b₃ = c + o(1)!
  have henergy_row : V.valuation (u a₁ b₁ + u a₂ b₂ + u a₃ b₃ - constC (c : ℂ)) < 1 := by
    have hE2 := H.E.energy
    have hdiff : (2 : K) * (u a₁ b₁ + u a₂ b₂ + u a₃ b₃ - constC (c : ℂ)) =
        -(sectionEnergy 1 u {a₁, a₂, a₃} {a₁, a₂, a₃} + sectionEnergy 1 u {b₁, b₂, b₃} {b₁, b₂, b₃} +
          2 * (u a₁ b₂ + u a₁ b₃ + u a₂ b₁ + u a₂ b₃ + u a₃ b₁ + u a₃ b₂)) := by
      rw [mul_sub, ← hE2]
      have hsec : ∀ (X₁ X₂ X₃ : I), X₁ ≠ X₂ → X₁ ≠ X₃ → X₂ ≠ X₃ →
          sectionEnergy 1 u {X₁, X₂, X₃} {X₁, X₂, X₃} =
            u X₁ X₂ + u X₁ X₃ + u X₂ X₁ + u X₂ X₃ + u X₃ X₁ + u X₃ X₂ := fun X₁ X₂ X₃ h12 h13 h23 => by
        unfold sectionEnergy Cut.pair
        have hnot : X₁ ∉ ({X₂, X₃} : Finset I) := by simp [h12, h13]
        simp_rw [Finset.sum_insert hnot, Finset.sum_pair h23]
        simp only [m_one_eq, one_mul, H.E.diag]; ring
      rw [hsec a₁ a₂ a₃ G.a12 G.a13 G.a23, hsec b₁ b₂ b₃ G.b12 G.b13 G.b23]
      rw [G.sum_univ]
      have hinner : ∀ x : I, ∑ y : I, m 1 x * m 1 y * u x y =
          (u x a₁ + u x a₂ + u x a₃) + (u x b₁ + u x b₂ + u x b₃) := fun x => by
        rw [G.sum_univ]; simp only [m_one_eq, one_mul]
      simp_rw [hinner]
      simp only [H.E.diag]
      rw [H.E.symm b₁ a₁, H.E.symm b₂ a₂, H.E.symm b₃ a₃,
        H.E.symm b₂ a₁, H.E.symm b₃ a₁, H.E.symm b₁ a₂,
        H.E.symm b₃ a₂, H.E.symm b₁ a₃, H.E.symm b₂ a₃]
      ring
    have hlt2 : V.valuation ((2 : K) * (u a₁ b₁ + u a₂ b₂ + u a₃ b₃ - constC (c : ℂ))) < 1 := by
      rw [hdiff, V.valuation.map_neg]
      refine V.valuation.map_add_lt (V.valuation.map_add_lt hEA_lt hEB_lt) ?_
      rw [map_mul, val_two H.hv, one_mul]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
        (V.valuation.map_add_lt (V.valuation.map_add_lt
          (G.u_diag_lt1 H 0 1 (by decide)) (G.u_diag_lt1 H 0 2 (by decide)))
          (G.u_diag_lt1 H 1 0 (by decide))) (G.u_diag_lt1 H 1 2 (by decide)))
          (G.u_diag_lt1 H 2 0 (by decide))) (G.u_diag_lt1 H 2 1 (by decide))
    rwa [map_mul, val_two H.hv, one_mul] at hlt2
  -- Extract ratios of zNet_j from equal_triple_ratios_le_six!
  obtain ⟨r₁₂, r₂₃, r₃₁, hr12_im, hr23_im, hr31_im, hprod1,
    hn12, hn23, hn31, hn12i, hn23i, hn31i, hL12, hL23, hL31, _, _, _⟩ :=
    equal_triple_ratios_le_six hTA
  obtain ⟨r2, hr2_pos, hr2_cube⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 2)
  have hz0_val : V.valuation (z a₁) = a := hza a₁ (by simp)
  have hz0_ne : z a₁ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hz0_val.symm)
  -- For each row j: 2 * u a_j b_j ^ 3 + zNet_j / z a₁ = 1 + o(1)!
  let zn : Fin 3 → K := ![CancellingTriple.zNet 1 u z a₁ a₂ a₃,
    CancellingTriple.zNet 1 u z a₂ a₃ a₁, CancellingTriple.zNet 1 u z a₃ a₁ a₂]
  have hrow_rel (j : Fin 3) :
      V.valuation (2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 + zn j / z a₁ - 1) < 1 := by
    have htot := H.E.left.2 (![a₁, a₂, a₃] j)
    rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
    have hnum : (2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 + zn j / z a₁ - 1) * z a₁ =
        u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 * (2 * z a₁ - (z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j))) +
        (z (![a₁, a₂, a₃] j) - z a₁) -
        ∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hz0_ne]
      have hsumB : force u z (![a₁, a₂, a₃] j) b₁ + force u z (![a₁, a₂, a₃] j) b₂ +
          force u z (![a₁, a₂, a₃] j) b₃ =
          force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) +
          ∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
        calc force u z (![a₁, a₂, a₃] j) b₁ + force u z (![a₁, a₂, a₃] j) b₂ +
              force u z (![a₁, a₂, a₃] j) b₃
            = ∑ k : Fin 3, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
              rw [Fin.sum_univ_three]; rfl
          _ = _ := (Finset.add_sum_erase Finset.univ
              (fun k : Fin 3 => force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) (Finset.mem_univ j)).symm
      have hznA_eq : force u z (![a₁, a₂, a₃] j) a₁ + force u z (![a₁, a₂, a₃] j) a₂ +
          force u z (![a₁, a₂, a₃] j) a₃ = zn j := by
        dsimp only [zn]; unfold CancellingTriple.zNet force; simp only [m_one_eq, one_mul]
        have ha0 : ![a₁, a₂, a₃] 0 = a₁ := rfl
        have ha1 : ![a₁, a₂, a₃] 1 = a₂ := rfl
        have ha2 : ![a₁, a₂, a₃] 2 = a₃ := rfl
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
        · rw [ha0]; change _ = u a₁ a₂ ^ 3 * (z a₁ - z a₂) + u a₁ a₃ ^ 3 * (z a₁ - z a₃); ring
        · rw [ha1]; change _ = u a₂ a₃ ^ 3 * (z a₂ - z a₃) + u a₂ a₁ ^ 3 * (z a₂ - z a₁); ring
        · rw [ha2]; change _ = u a₃ a₁ ^ 3 * (z a₃ - z a₁) + u a₃ a₂ ^ 3 * (z a₃ - z a₂); ring
      unfold force at hsumB hznA_eq ⊢
      linear_combination htot - hsumB - hznA_eq
    have hlt_a : V.valuation ((2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 + zn j / z a₁ - 1) * z a₁) < a := by
      rw [hnum]
      apply V.valuation.map_sub_lt (V.valuation.map_add_lt _ _) _
      · rw [map_mul, map_pow]
        have hgap : V.valuation (2 * z a₁ - (z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j))) < a := by
          rw [show 2 * z a₁ - (z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j)) =
            (z a₁ - z (![a₁, a₂, a₃] j)) + (z a₁ + z (![b₁, b₂, b₃] j)) by ring]
          exact V.valuation.map_add_lt (G.hzA a₁ (by simp) _ (by fin_cases j <;> simp))
            (hz_add a₁ (by simp) _ (by fin_cases j <;> simp))
        exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hKr j))).trans_lt hgap
      · exact G.hzA _ (by fin_cases j <;> simp) a₁ (by simp)
      · apply smallSumFin3 H.ap; intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
        have hbk : ![b₁, b₂, b₃] k ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases k <;> simp
        rw [force, map_mul, map_pow, G.hzAB _ haj _ hbk]
        exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (G.u_diag_lt1 H j k hkj.symm) (by decide : 3 ≠ 0))
    rw [map_mul, hz0_val] at hlt_a
    exact lt_of_mul_lt_mul_right (hlt_a.trans_eq (one_mul a).symm) H.ap.le
  -- Lift to ResidueField V and apply sylvester_mem_baseMap!
  let yV (j : Fin 3) : V := ⟨realK r2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j),
    (V.valuation_le_one_iff _).mp (by
      rw [map_mul, val_realK H.hv hr2_pos.ne', one_mul]; exact hKr j)⟩
  let uV (j : Fin 3) : V := ⟨zn j / z a₁, (V.valuation_le_one_iff _).mp (by
    rw [V.valuation.map_div, hz0_val]
    have hzj : V.valuation (zn j) = a := by fin_cases j <;> simp [zn, hznA]
    rw [hzj, div_self H.ap.ne'])⟩
  have hy_cube (j : Fin 3) : residue V (yV j) ^ 3 = 1 - residue V (uV j) := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_one (residue V), ← map_sub, ← map_sub, res_zero]
    change V.valuation ((realK r2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ^ 3 - (1 - zn j / z a₁)) < 1
    have hr2k : realK r2 ^ 3 = (2 : K) := by
      rw [← map_pow, hr2_cube]; change constC ((2 : ℝ) : ℂ) = 2; push_cast; rfl
    rw [mul_pow, hr2k, show 2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 - (1 - zn j / z a₁) =
      2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 + zn j / z a₁ - 1 by ring]
    exact hrow_rel j
  have hy_sum : residue V (yV 0) + residue V (yV 1) + residue V (yV 2) = baseMap H.hv ((r2 * c : ℝ) : ℂ) := by
    apply sub_eq_zero.mp
    rw [show baseMap H.hv ((r2 * c : ℝ) : ℂ) = residue V ⟨realK (r2 * c), H.hv _⟩ from rfl,
      ← map_add, ← map_add, ← map_sub, res_zero]
    change V.valuation (realK r2 * u a₁ b₁ + realK r2 * u a₂ b₂ + realK r2 * u a₃ b₃ - realK (r2 * c)) < 1
    rw [show realK r2 * u a₁ b₁ + realK r2 * u a₂ b₂ + realK r2 * u a₃ b₃ - realK (r2 * c) =
      realK r2 * (u a₁ b₁ + u a₂ b₂ + u a₃ b₃ - constC (c : ℂ)) by
        change constC (r2 : ℂ) * u a₁ b₁ + constC (r2 : ℂ) * u a₂ b₂ + constC (r2 : ℂ) * u a₃ b₃ -
          constC ((r2 * c : ℝ) : ℂ) = constC (r2 : ℂ) * _; rw [Complex.ofReal_mul, map_mul]; ring,
      map_mul, val_realK H.hv hr2_pos.ne', one_mul]
    exact henergy_row
  have hu2_eq : residue V (uV 1) = baseMap H.hv r₁₂⁻¹ * residue V (uV 0) := by
    have hr12_ne : r₁₂ ≠ 0 := fun e => hr12_im (by rw [e]; simp)
    have hL_inv : Lead V (zn 1 / zn 0) r₁₂⁻¹ := by
      have := hL12.inv H.hv hr12_ne; rwa [inv_div] at this
    have hq_eq : (uV 1 : K) - constC r₁₂⁻¹ * (uV 0 : K) = (zn 1 / zn 0 - constC r₁₂⁻¹) * (zn 0 / z a₁) := by
      have hzn0_ne : zn 0 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hznA.1.symm)
      change zn 1 / z a₁ - constC r₁₂⁻¹ * (zn 0 / z a₁) = _; field_simp [hzn0_ne, hz0_ne]
    apply sub_eq_zero.mp
    rw [show baseMap H.hv r₁₂⁻¹ = residue V ⟨constC r₁₂⁻¹, H.hv _⟩ from rfl, ← map_mul, ← map_sub, res_zero]
    change V.valuation ((uV 1 : K) - constC r₁₂⁻¹ * (uV 0 : K)) < 1
    rw [hq_eq, map_mul, V.valuation.map_div]; dsimp only [zn]; simp only [Matrix.cons_val_zero]; rw [hznA.1, hz0_val, div_self H.ap.ne', mul_one]
    exact hL_inv
  have hu3_eq : residue V (uV 2) = baseMap H.hv r₃₁ * residue V (uV 0) := by
    have hq_eq : (uV 2 : K) - constC r₃₁ * (uV 0 : K) = (zn 2 / zn 0 - constC r₃₁) * (zn 0 / z a₁) := by
      have hzn0_ne : zn 0 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hznA.1.symm)
      change zn 2 / z a₁ - constC r₃₁ * (zn 0 / z a₁) = _; field_simp [hzn0_ne, hz0_ne]
    apply sub_eq_zero.mp
    rw [show baseMap H.hv r₃₁ = residue V ⟨constC r₃₁, H.hv _⟩ from rfl, ← map_mul, ← map_sub, res_zero]
    change V.valuation ((uV 2 : K) - constC r₃₁ * (uV 0 : K)) < 1
    rw [hq_eq, map_mul, V.valuation.map_div]; dsimp only [zn]; simp only [Matrix.cons_val_zero]; rw [hznA.1, hz0_val, div_self H.ap.ne', mul_one]
    exact hL31
  have hr2c_gt : (10 : ℝ) < r2 * c := by
    have := equal_c_gt hc strict; have := cbrt2_gt hr2_pos hr2_cube; nlinarith
  obtain ⟨U₁, hU₁_res⟩ := sylvester_mem_baseMap H.hv hr2c_gt
    (by rw [map_one, one_mul]; exact hy_cube 0)
    (by rw [hy_cube 1, hu2_eq])
    (by rw [hy_cube 2, hu3_eq])
    hy_sum
  -- Lift all three U_j and y_j to ℂ!
  let U₂ : ℂ := r₁₂⁻¹ * U₁
  let U₃ : ℂ := r₃₁ * U₁
  have hU_lead (j : Fin 3) : Lead V ((yV j : K) ^ 3) (1 - ![U₁, U₂, U₃] j) := by
    have hres : residue V (yV j ^ 3) = baseMap H.hv (1 - ![U₁, U₂, U₃] j) := by
      rw [map_pow, hy_cube j]
      fin_cases j <;> simp [U₂, U₃, hU₁_res, hu2_eq, hu3_eq]
    exact lead_of_residue_eq_baseMap H.hv hres
  obtain ⟨y₁, hy1_c, hLy1⟩ := (hU_lead 0).root3
  obtain ⟨y₂, hy2_c, hLy2⟩ := (hU_lead 1).root3
  obtain ⟨y₃, hy3_c, hLy3⟩ := (hU_lead 2).root3
  have hLy_sum : Lead V ((yV 0 : K) + (yV 1 : K) + (yV 2 : K)) (y₁ + y₂ + y₃) := (hLy1.add hLy2).add hLy3
  have hLy_c : Lead V ((yV 0 : K) + (yV 1 : K) + (yV 2 : K)) ((r2 * c : ℝ) : ℂ) := by
    have h1 : V.valuation ((yV 0 : K) + (yV 1 : K) + (yV 2 : K) - constC ((r2 * c : ℝ) : ℂ)) < 1 := by
      change V.valuation (realK r2 * u a₁ b₁ + realK r2 * u a₂ b₂ + realK r2 * u a₃ b₃ - realK (r2 * c)) < 1
      rw [show realK r2 * u a₁ b₁ + realK r2 * u a₂ b₂ + realK r2 * u a₃ b₃ - realK (r2 * c) =
        realK r2 * (u a₁ b₁ + u a₂ b₂ + u a₃ b₃ - constC (c : ℂ)) by
          change constC (r2 : ℂ) * u a₁ b₁ + constC (r2 : ℂ) * u a₂ b₂ + constC (r2 : ℂ) * u a₃ b₃ -
            constC ((r2 * c : ℝ) : ℂ) = constC (r2 : ℂ) * _; rw [Complex.ofReal_mul, map_mul]; ring,
        map_mul, val_realK H.hv hr2_pos.ne', one_mul]
      exact henergy_row
    exact h1
  have heq1 : (c : ℂ) = (r2 : ℂ)⁻¹ * (y₁ + y₂ + y₃) := by
    have h := Lead.unique hLy_c hLy_sum H.hv
    have hr2c : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
    calc (c : ℂ) = (r2 : ℂ)⁻¹ * ((r2 : ℂ) * (c : ℂ)) := by field_simp [hr2c]
      _ = (r2 : ℂ)⁻¹ * (y₁ + y₂ + y₃) := by rw [← Complex.ofReal_mul, h]
  -- Moment trace gives 2 * c = ∑ u a_j b_j⁻² + o(1), forcing all y_j ≠ 0 and heq2!
  have htr : (z a₁ * w a₁ + z a₂ * w a₂ + z a₃ * w a₃) +
      (z b₁ * w b₁ + z b₂ * w b₂ + z b₃ * w b₃) = constC c := by
    have h := moment_trace H.E; rw [G.sum_univ] at h; simpa only [m_one_eq, one_mul] using h
  have hsum_z : (z a₁ + z a₂ + z a₃) + (z b₁ + z b₂ + z b₃) = 0 := by
    have h := H.E.left.1; rw [G.sum_univ] at h; simpa only [m_one_eq, one_mul] using h
  let Z_A : K := (z a₁ + z a₂ + z a₃) / 3
  have hv3 : V.valuation (3 : K) = 1 := by
    rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
  have h3ne : (3 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hv3.symm)
  have htr_diff : V.valuation ((u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2 - 2 * constC (c : ℂ)) < 1 := by
    have hrow_tr (j : Fin 3) :
        V.valuation ((u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j))⁻¹ ^ 2 -
          2 * (z (![a₁, a₂, a₃] j) * w (![a₁, a₂, a₃] j) + z (![b₁, b₂, b₃] j) * w (![b₁, b₂, b₃] j))) < 1 := by
      have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
      have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
      have hdist := H.E.dist _ _ (G.ne_ab haj hbj)
      have hzw_eq : (z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j)) * (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j)) =
          (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j))⁻¹ ^ 2 := by
        rw [inv_pow]
        exact eq_inv_of_mul_eq_one_left (by linear_combination hdist)
      have hid : (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j))⁻¹ ^ 2 -
          2 * (z (![a₁, a₂, a₃] j) * w (![a₁, a₂, a₃] j) + z (![b₁, b₂, b₃] j) * w (![b₁, b₂, b₃] j)) =
          -((z (![a₁, a₂, a₃] j) - Z_A) * (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j)) +
            (z (![b₁, b₂, b₃] j) + Z_A) * (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))) := by
        rw [← hzw_eq]; ring
      rw [hid, V.valuation.map_neg]
      have hclA : V.valuation (z (![a₁, a₂, a₃] j) - Z_A) ≤ ((a * b) ^ 2 * b)⁻¹ := by
        have hrew : (3 : K) * (z (![a₁, a₂, a₃] j) - Z_A) =
            (z (![a₁, a₂, a₃] j) - z a₁) + (z (![a₁, a₂, a₃] j) - z a₂) + (z (![a₁, a₂, a₃] j) - z a₃) := by
          dsimp only [Z_A]; field_simp [h3ne]; ring
        have hle : V.valuation ((3 : K) * (z (![a₁, a₂, a₃] j) - Z_A)) ≤ ((a * b) ^ 2 * b)⁻¹ := by
          rw [hrew]; exact V.valuation.map_add_le (V.valuation.map_add_le (hzclA _ haj a₁ (by simp))
            (hzclA _ haj a₂ (by simp))) (hzclA _ haj a₃ (by simp))
        rwa [map_mul, hv3, one_mul] at hle
      have hclB : V.valuation (z (![b₁, b₂, b₃] j) + Z_A) ≤
          (max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃))) ^ 2 * b)⁻¹ := by
        have hrew : (3 : K) * (z (![b₁, b₂, b₃] j) + Z_A) =
            (z (![b₁, b₂, b₃] j) - z b₁) + (z (![b₁, b₂, b₃] j) - z b₂) + (z (![b₁, b₂, b₃] j) - z b₃) := by
          dsimp only [Z_A]; field_simp [h3ne]; linear_combination hsum_z
        have hle : V.valuation ((3 : K) * (z (![b₁, b₂, b₃] j) + Z_A)) ≤
            (max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃))) ^ 2 * b)⁻¹ := by
          rw [hrew]; exact V.valuation.map_add_le (V.valuation.map_add_le (hzclB _ hbj b₁ (by simp))
            (hzclB _ hbj b₂ (by simp))) (hzclB _ hbj b₃ (by simp))
        rwa [map_mul, hv3, one_mul] at hle
      apply V.valuation.map_add_lt
      · rw [map_mul]
        calc V.valuation (z (![a₁, a₂, a₃] j) - Z_A) * V.valuation (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))
            ≤ ((a * b) ^ 2 * b)⁻¹ * b := mul_le_mul' hclA (V.valuation.map_add_le (gw _) (gw _))
          _ = ((a * b) ^ 2)⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
          _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ H.large (by decide))
      · rw [map_mul]
        calc V.valuation (z (![b₁, b₂, b₃] j) + Z_A) * V.valuation (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j))
            ≤ (max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃))) ^ 2 * b)⁻¹ * b :=
              mul_le_mul' hclB (V.valuation.map_add_le (gw _) (gw _))
          _ = (max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃))) ^ 2)⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
          _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hLB_gt1 (by decide))
    rw [show (u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2 - 2 * constC (c : ℂ) =
      ((u a₁ b₁)⁻¹ ^ 2 - 2 * (z a₁ * w a₁ + z b₁ * w b₁)) +
      ((u a₂ b₂)⁻¹ ^ 2 - 2 * (z a₂ * w a₂ + z b₂ * w b₂)) +
      ((u a₃ b₃)⁻¹ ^ 2 - 2 * (z a₃ * w a₃ + z b₃ * w b₃)) by linear_combination 2 * htr]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt (hrow_tr 0) (hrow_tr 1)) (hrow_tr 2)
  -- At most one y_j can be 0 (else two U_j = 1 contradicting nonreal ratio!), and if one is 0 then V(sum u⁻²) > 1!
  have hy_ne (j : Fin 3) : ![y₁, y₂, y₃] j ≠ 0 := by
    intro h0
    have hUj : ![U₁, U₂, U₃] j = 1 := by
      have hc : (![y₁, y₂, y₃] j) ^ 3 = 1 - ![U₁, U₂, U₃] j := by
        fin_cases j <;> simp [hy1_c, hy2_c, hy3_c]
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hc; linear_combination hc
    have hother_ne (k : Fin 3) (hk : k ≠ j) : ![y₁, y₂, y₃] k ≠ 0 := by
      intro h0k
      have hUk : ![U₁, U₂, U₃] k = 1 := by
        have hc : (![y₁, y₂, y₃] k) ^ 3 = 1 - ![U₁, U₂, U₃] k := by
          fin_cases k <;> simp [hy1_c, hy2_c, hy3_c]
        rw [h0k, zero_pow (by decide : 3 ≠ 0)] at hc; linear_combination hc
      fin_cases j <;> fin_cases k <;> simp [U₂, U₃] at hUj hUk hk
      · have hr12 : r₁₂ = 1 := by rw [hUj, mul_one] at hUk; exact inv_eq_one.mp hUk
        exact hr12_im (by rw [hr12]; simp)
      · rw [hUj, mul_one] at hUk; exact hr31_im (by rw [hUk]; simp)
      · have hr12 : r₁₂ = 1 := by rw [hUk, mul_one] at hUj; exact inv_eq_one.mp hUj
        exact hr12_im (by rw [hr12]; simp)
      · have hU1_ne : U₁ ≠ 0 := fun e => by rw [e, mul_zero] at hUj; norm_num at hUj
        have hr23_eq : r₂₃ = 1 := by
          have h1 : r₃₁ * r₁₂ = 1 := by
            have hr12_ne : r₁₂ ≠ 0 := fun e => hr12_im (by rw [e]; simp)
            have hU1_eq : U₁ = r₁₂ := by
              have := congrArg (r₁₂ * ·) hUj
              rw [← mul_assoc, mul_inv_cancel₀ hr12_ne, one_mul, mul_one] at this
              exact this
            have h2 : r₃₁ * r₁₂ * U₁ = U₁ := by
              calc r₃₁ * r₁₂ * U₁ = r₁₂ * (r₃₁ * U₁) := by ring
                _ = r₁₂ := by rw [hUk, mul_one]
                _ = U₁ := hU1_eq.symm
            exact mul_right_cancel₀ hU1_ne (by linear_combination h2)
          have h2 : r₂₃ * (r₃₁ * r₁₂) = 1 := by linear_combination hprod1
          rwa [h1, mul_one] at h2
        exact hr23_im (by rw [hr23_eq]; simp)
      · rw [hUk, mul_one] at hUj; exact hr31_im (by rw [hUj]; simp)
      · have hU1_ne : U₁ ≠ 0 := fun e => by rw [e, mul_zero] at hUk; norm_num at hUk
        have hr23_eq : r₂₃ = 1 := by
          have h1 : r₃₁ * r₁₂ = 1 := by
            have hr12_ne : r₁₂ ≠ 0 := fun e => hr12_im (by rw [e]; simp)
            have h2 : r₁₂ = U₁ := by
              have := congrArg (r₁₂ * ·) hUk; rw [← mul_assoc, mul_inv_cancel₀ hr12_ne, one_mul, mul_one] at this; exact this.symm
            have h3 : r₃₁ * r₁₂ * U₁ = U₁ := by
              calc r₃₁ * r₁₂ * U₁ = r₁₂ * (r₃₁ * U₁) := by ring
                _ = r₁₂ := by rw [hUj, mul_one]
                _ = U₁ := h2
            exact mul_right_cancel₀ hU1_ne (by linear_combination h3)
          have h2 : r₂₃ * (r₃₁ * r₁₂) = 1 := by linear_combination hprod1
          rwa [h1, mul_one] at h2
        exact hr23_im (by rw [hr23_eq]; simp)
    have hv_small : V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) < 1 := by
      have hLyj : Lead V (yV j : K) 0 := by
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
        · exact h0 ▸ hLy1
        · exact h0 ▸ hLy2
        · exact h0 ▸ hLy3
      have hlt := (hLyj.small_iff H.hv).mpr rfl
      change V.valuation (realK r2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) < 1 at hlt
      rwa [map_mul, val_realK H.hv hr2_pos.ne', one_mul] at hlt
    have hv_big : 1 < V.valuation ((u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j))⁻¹ ^ 2) := by
      have hpos : 0 < V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) :=
        Cancellation.inverse_pos H.E V (G.ne_ab (by fin_cases j <;> simp) (by fin_cases j <;> simp))
      rw [map_pow, map_inv₀]
      exact one_lt_pow₀ ((one_lt_inv₀ hpos).mpr hv_small) (by decide : 2 ≠ 0)
    have hv_unit (k : Fin 3) (hk : k ≠ j) : V.valuation ((u (![a₁, a₂, a₃] k) (![b₁, b₂, b₃] k))⁻¹ ^ 2) = 1 := by
      have hLyk : Lead V (yV k : K) (![y₁, y₂, y₃] k) := by fin_cases k <;> simp [hLy1, hLy2, hLy3]
      have h1 := hLyk.unit H.hv (hother_ne k hk)
      change V.valuation (realK r2 * u (![a₁, a₂, a₃] k) (![b₁, b₂, b₃] k)) = 1 at h1
      rw [map_mul, val_realK H.hv hr2_pos.ne', one_mul] at h1
      rw [map_pow, map_inv₀, h1, inv_one, one_pow]
    have hv_sum_gt : 1 < V.valuation ((u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2) := by
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
      · change 1 < V.valuation ((u a₁ b₁)⁻¹ ^ 2) at hv_big
        have h23 : V.valuation ((u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2) ≤ 1 :=
          V.valuation.map_add_le (hv_unit 1 (by decide)).le (hv_unit 2 (by decide)).le
        rw [show (u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2 =
          (u a₁ b₁)⁻¹ ^ 2 + ((u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2) by ring,
          V.valuation.map_add_eq_of_lt_left (h23.trans_lt hv_big)]
        exact hv_big
      · change 1 < V.valuation ((u a₂ b₂)⁻¹ ^ 2) at hv_big
        have h13 : V.valuation ((u a₁ b₁)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2) ≤ 1 :=
          V.valuation.map_add_le (hv_unit 0 (by decide)).le (hv_unit 2 (by decide)).le
        rw [show (u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2 =
          (u a₂ b₂)⁻¹ ^ 2 + ((u a₁ b₁)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2) by ring,
          V.valuation.map_add_eq_of_lt_left (h13.trans_lt hv_big)]
        exact hv_big
      · change 1 < V.valuation ((u a₃ b₃)⁻¹ ^ 2) at hv_big
        have h12 : V.valuation ((u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2) ≤ 1 :=
          V.valuation.map_add_le (hv_unit 0 (by decide)).le (hv_unit 1 (by decide)).le
        rw [V.valuation.map_add_eq_of_lt_right (h12.trans_lt hv_big)]
        exact hv_big
    have h2c_val : V.valuation ((2 : K) * constC (c : ℂ)) = 1 := by
      rw [map_mul, val_two H.hv, one_mul, const_unit H.hv (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')]
    have hbad : V.valuation ((u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2 - 2 * constC (c : ℂ)) =
        V.valuation ((u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2) :=
      V.valuation.map_sub_eq_of_lt_left (h2c_val.trans_lt hv_sum_gt)
    exact hv_sum_gt.not_gt (hbad ▸ htr_diff)
  -- Extract heq2 from moment_trace!
  have hy1_ne : y₁ ≠ 0 := hy_ne 0
  have hy2_ne : y₂ ≠ 0 := hy_ne 1
  have hy3_ne : y₃ ≠ 0 := hy_ne 2
  have hL_inv2 (j : Fin 3) :
      Lead V ((yV j : K)⁻¹ ^ 2) ((![y₁, y₂, y₃] j)⁻¹ ^ 2) := by
    have hLyj : Lead V (yV j : K) (![y₁, y₂, y₃] j) := by fin_cases j <;> simp [hLy1, hLy2, hLy3]
    exact (hLyj.inv H.hv (hy_ne j)).pow H.hv 2
  have hL_inv2_sum : Lead V ((yV 0 : K)⁻¹ ^ 2 + (yV 1 : K)⁻¹ ^ 2 + (yV 2 : K)⁻¹ ^ 2)
      (y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2) := ((hL_inv2 0).add (hL_inv2 1)).add (hL_inv2 2)
  have hL_inv2_c : Lead V ((yV 0 : K)⁻¹ ^ 2 + (yV 1 : K)⁻¹ ^ 2 + (yV 2 : K)⁻¹ ^ 2) ((r2 * c : ℝ) : ℂ) := by
    have hr2_ne : realK r2 ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_realK H.hv hr2_pos.ne').symm)
    have hrew : (yV 0 : K)⁻¹ ^ 2 + (yV 1 : K)⁻¹ ^ 2 + (yV 2 : K)⁻¹ ^ 2 - constC ((r2 * c : ℝ) : ℂ) =
        realK r2⁻¹ ^ 2 * ((u a₁ b₁)⁻¹ ^ 2 + (u a₂ b₂)⁻¹ ^ 2 + (u a₃ b₃)⁻¹ ^ 2 - 2 * constC (c : ℂ)) := by
      change (realK r2 * u a₁ b₁)⁻¹ ^ 2 + (realK r2 * u a₂ b₂)⁻¹ ^ 2 + (realK r2 * u a₃ b₃)⁻¹ ^ 2 -
        constC ((r2 * c : ℝ) : ℂ) = _
      have hr2_2 : realK r2⁻¹ ^ 2 * (2 : K) = realK r2 := by
        have : (r2⁻¹ : ℝ) ^ 2 * 2 = r2 := by rw [← hr2_cube]; field_simp [hr2_pos.ne']
        rw [← map_pow, show (2 : K) = realK 2 by change (2 : K) = constC ((2 : ℝ) : ℂ); push_cast; rfl,
          ← map_mul, this]
      have hrc : constC ((r2 * c : ℝ) : ℂ) = realK r2 * constC (c : ℂ) := by
        change constC ((r2 * c : ℝ) : ℂ) = constC (r2 : ℂ) * constC (c : ℂ); push_cast; rw [map_mul]
      rw [hrc, mul_inv, mul_inv, mul_inv, mul_pow, mul_pow, mul_pow]
      have hi : (realK r2)⁻¹ = realK r2⁻¹ := (map_inv₀ realK r2).symm
      rw [hi, ← hr2_2]; ring
    change V.valuation ((yV 0 : K)⁻¹ ^ 2 + (yV 1 : K)⁻¹ ^ 2 + (yV 2 : K)⁻¹ ^ 2 - constC ((r2 * c : ℝ) : ℂ)) < 1
    rw [hrew, map_mul, map_pow, val_realK H.hv (inv_ne_zero hr2_pos.ne'), one_pow, one_mul]
    exact htr_diff
  have heq2 : (c : ℂ) = (r2 : ℂ)⁻¹ * (y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2) := by
    have h := Lead.unique hL_inv2_c hL_inv2_sum H.hv
    have hr2c : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
    calc (c : ℂ) = (r2 : ℂ)⁻¹ * ((r2 : ℂ) * (c : ℂ)) := by field_simp [hr2c]
      _ = (r2 : ℂ)⁻¹ * (y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2) := by rw [← Complex.ofReal_mul, h]
  -- Check ratio bound ‖U_i‖ ≤ 6 ‖U_j‖!
  have hU_rat : ∀ i j : Fin 3, ‖![U₁, U₂, U₃] i‖ ≤ 6 * ‖![U₁, U₂, U₃] j‖ := by
    have hr12_ne : r₁₂ ≠ 0 := fun e => hr12_im (by rw [e]; simp)
    have hr31_ne : r₃₁ ≠ 0 := fun e => hr31_im (by rw [e]; simp)
    have h23_eq : r₂₃ = (r₁₂ * r₃₁)⁻¹ := by
      have : r₂₃ * (r₁₂ * r₃₁) = 1 := by linear_combination hprod1
      exact eq_inv_of_mul_eq_one_left this
    intro i j
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
    · change ‖U₁‖ ≤ 6 * ‖U₁‖; linarith [norm_nonneg U₁]
    · change ‖U₁‖ ≤ 6 * ‖r₁₂⁻¹ * U₁‖; rw [norm_mul, norm_inv]
      have hinv : ‖r₁₂‖ * ‖r₁₂‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr12_ne)
      have h1 : 1 ≤ 6 * ‖r₁₂‖⁻¹ := by nlinarith [inv_pos.mpr (norm_pos_iff.mpr hr12_ne)]
      nlinarith [norm_nonneg U₁]
    · change ‖U₁‖ ≤ 6 * ‖r₃₁ * U₁‖; rw [norm_mul]
      have hinv : ‖r₃₁‖ * ‖r₃₁⁻¹‖ = 1 := by rw [norm_inv]; exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr31_ne)
      have h1 : 1 ≤ 6 * ‖r₃₁‖ := by nlinarith [norm_pos_iff.mpr hr31_ne]
      nlinarith [norm_nonneg U₁]
    · change ‖r₁₂⁻¹ * U₁‖ ≤ 6 * ‖U₁‖; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hn12i (norm_nonneg _)
    · change ‖r₁₂⁻¹ * U₁‖ ≤ 6 * ‖r₁₂⁻¹ * U₁‖; linarith [norm_nonneg (r₁₂⁻¹ * U₁)]
    · change ‖r₁₂⁻¹ * U₁‖ ≤ 6 * ‖r₃₁ * U₁‖; rw [norm_mul, norm_mul]
      have h1 : ‖r₁₂⁻¹‖ = ‖r₂₃‖ * ‖r₃₁‖ := by
        rw [norm_inv, h23_eq, norm_inv, norm_mul]
        field_simp [norm_ne_zero_iff.mpr hr12_ne, norm_ne_zero_iff.mpr hr31_ne]
      rw [h1]; nlinarith [mul_nonneg (norm_nonneg r₃₁) (norm_nonneg U₁)]
    · change ‖r₃₁ * U₁‖ ≤ 6 * ‖U₁‖; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hn31 (norm_nonneg _)
    · change ‖r₃₁ * U₁‖ ≤ 6 * ‖r₁₂⁻¹ * U₁‖; rw [norm_mul, norm_mul]
      have h1 : ‖r₃₁‖ = ‖r₂₃⁻¹‖ * ‖r₁₂⁻¹‖ := by
        rw [h23_eq, inv_inv, norm_mul, norm_inv]
        field_simp [norm_ne_zero_iff.mpr hr12_ne]
      rw [h1]; nlinarith [mul_nonneg (norm_nonneg r₁₂⁻¹) (norm_nonneg U₁)]
    · change ‖r₃₁ * U₁‖ ≤ 6 * ‖r₃₁ * U₁‖; linarith [norm_nonneg (r₃₁ * U₁)]
  exact equal_collapse_bound hc strict hr2_pos hr2_cube hy1_ne hy2_ne hy3_ne hy1_c hy2_c hy3_c hU_rat heq1 heq2

lemma collapsing_col_impossible {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (hLA_ge : a * b ≤ max (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃)))) :
    False := by
  have ⟨hK1, hK2, hK3⟩ := G.K_le_one H hc gz gw
  have hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ 1 := fun j => by
    fin_cases j <;> simp [hK1, hK2, hK3]
  set L_A := max (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃)))
  set L_B := max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃)))
  have hLA_gt1 : 1 < L_A := H.large.trans_le hLA_ge
  have hdom (L : V.ValueGroup) (hL : 1 < L) : (1 : V.ValueGroup) / a < L ^ 3 * b := by
    rw [div_lt_iff₀ H.ap]
    have h1 : 1 < L ^ 3 := one_lt_pow₀ hL (by decide : 3 ≠ 0)
    calc (1 : V.ValueGroup) < L ^ 3 := h1
      _ < L ^ 3 * (b * a) := lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hL) 3) (by rw [mul_comm]; exact H.large)
      _ = L ^ 3 * b * a := by rw [mul_assoc]
  have ⟨hTA, _, hznA, hzclA⟩ := G.col_cancelling_info H gw 1 le_rfl hKr L_A rfl hLA_gt1 (hdom L_A hLA_gt1)
  have ⟨_, _, hz_add⟩ := G.z_center H
  have hLA_eq : L_A = a * b := by
    have hle : L_A / b ≤ a := by
      rw [← hznA.1]
      have htot := H.E.left.2 a₁
      rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
      have hrew : CancellingTriple.zNet 1 u z a₁ a₂ a₃ =
          z a₁ - force u z a₁ b₁ - force u z a₁ b₂ - force u z a₁ b₃ := by
        unfold CancellingTriple.zNet force; simp only [m_one_eq, one_mul] at htot ⊢; linear_combination htot
      rw [hrew]
      apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz a₁) _) _) _
      · rw [force, map_mul, map_pow, G.hzAB a₁ (by simp) b₁ (by simp)]
        exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hK1)
      · rw [force, map_mul, map_pow, G.hzAB a₁ (by simp) b₂ (by simp)]
        exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (G.u_diag_lt1 H 0 1 (by decide)) (by decide : 3 ≠ 0))).le
      · rw [force, map_mul, map_pow, G.hzAB a₁ (by simp) b₃ (by simp)]
        exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (G.u_diag_lt1 H 0 2 (by decide)) (by decide : 3 ≠ 0))).le
    exact le_antisymm ((div_le_iff₀ H.bp).mp hle) hLA_ge
  have hLAb_eq : L_A / b = a := by rw [hLA_eq, mul_div_cancel_right₀ _ H.bp.ne']
  have hLB_ge : a * b ≤ L_B := by
    have h1 := H.E.left.2 a₁; have h2 := H.E.left.2 b₁
    rw [G.sum_univ] at h1 h2; simp only [m_one_eq, one_mul] at h1 h2
    have hsum_z : CancellingTriple.zNet 1 u z a₁ a₂ a₃ + CancellingTriple.zNet 1 u z b₁ b₂ b₃ =
        (z a₁ + z b₁) - (force u z a₁ b₂ + force u z a₁ b₃ + force u z b₁ a₂ + force u z b₁ a₃) := by
      unfold CancellingTriple.zNet force; simp only [m_one_eq, one_mul] at h1 h2 ⊢
      rw [H.E.symm b₁ a₁] at h2; linear_combination h1 + h2
    have hdiag_lt (x y : I) (hx : x ∈ ({a₁, a₂, a₃} : Finset I)) (hy : y ∈ ({b₁, b₂, b₃} : Finset I))
        (hu : V.valuation (u x y) < 1) : V.valuation (force u z x y) < a := by
      rw [force, map_mul, map_pow, G.hzAB x hx y hy]
      exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0))
    have hsum_lt : V.valuation (CancellingTriple.zNet 1 u z a₁ a₂ a₃ + CancellingTriple.zNet 1 u z b₁ b₂ b₃) < a := by
      rw [hsum_z]
      apply V.valuation.map_sub_lt (hz_add a₁ (by simp) b₁ (by simp))
      refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_) ?_
      · exact hdiag_lt a₁ b₂ (by simp) (by simp) (G.u_diag_lt1 H 0 1 (by decide))
      · exact hdiag_lt a₁ b₃ (by simp) (by simp) (G.u_diag_lt1 H 0 2 (by decide))
      · rw [← force_flip H.E V b₁ a₂]; exact hdiag_lt a₂ b₁ (by simp) (by simp) (G.u_diag_lt1 H 1 0 (by decide))
      · rw [← force_flip H.E V b₁ a₃]; exact hdiag_lt a₃ b₁ (by simp) (by simp) (G.u_diag_lt1 H 2 0 (by decide))
    have hznB1 : V.valuation (CancellingTriple.zNet 1 u z b₁ b₂ b₃) = a := by
      have hznA1 : V.valuation (CancellingTriple.zNet 1 u z a₁ a₂ a₃) = a := hznA.1.trans hLAb_eq
      rw [show CancellingTriple.zNet 1 u z b₁ b₂ b₃ =
        (CancellingTriple.zNet 1 u z a₁ a₂ a₃ + CancellingTriple.zNet 1 u z b₁ b₂ b₃) -
        CancellingTriple.zNet 1 u z a₁ a₂ a₃ by ring]
      exact (V.valuation.map_sub_eq_of_lt_right (hsum_lt.trans_eq hznA1.symm)).trans hznA1
    have hle : V.valuation (CancellingTriple.zNet 1 u z b₁ b₂ b₃) ≤ L_B / b := by
      unfold CancellingTriple.zNet; simp only [m_one_eq, one_mul]
      apply V.valuation.map_add_le
      · rw [le_div_iff₀ H.bp, ← (show V.valuation (w b₁ - w b₂) = b from G.hwB 0 1 (by decide)), force_z_mul_w V H.E G.b12]; exact le_max_left _ _
      · rw [le_div_iff₀ H.bp, ← (show V.valuation (w b₁ - w b₃) = b from G.hwB 0 2 (by decide)), force_z_mul_w V H.E G.b13]
        exact (le_max_left _ _).trans (le_max_right _ _)
    rw [hznB1, le_div_iff₀ H.bp] at hle; exact hle
  have hLB_gt1 : 1 < L_B := H.large.trans_le hLB_ge
  have ⟨_, _, _, hzclB⟩ := G.flip.col_cancelling_info H gw 1 le_rfl
    (fun j => by rw [H.E.symm]; exact hKr j) L_B rfl hLB_gt1 (hdom L_B hLB_gt1)
  exact G.collapsing_col_impossible_aux H hc strict gz gw hKr hLA_eq hLB_gt1 hTA
    ⟨hznA.1.trans hLAb_eq, hznA.2.1.trans hLAb_eq, hznA.2.2.trans hLAb_eq⟩
    (by simpa only [hLA_eq] using hzclA) hzclB

/-! ### Part 3: Regular columns, diagonal cancellation, and quiet 2×3 grid exclusion -/

set_option maxHeartbeats 800000 in
/-- Nonzero polynomial `Q(X) ∈ ℂ[X]` forcing `k ∈ baseMap hv(ℂ)` in a regular column! -/
private lemma poly_k_mem_baseMap {V : ValuationSubring K} (hv : underC V)
    {p₁ p₂ p₃ : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (hpsum : p₁ + p₂ + p₃ = 0)
    {k y₁ y₂ y₃ : ResidueField V} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (heq1 : baseMap hv p₁ * (y₁ ^ 3 - 1) = k)
    (heq2 : baseMap hv p₂ * (y₂ ^ 3 - 1) = k)
    (heq3 : baseMap hv p₃ * (y₃ ^ 3 - 1) = k)
    (hclos : y₁⁻¹ ^ 2 / baseMap hv p₁ + y₂⁻¹ ^ 2 / baseMap hv p₂ + y₃⁻¹ ^ 2 / baseMap hv p₃ = 0) :
    ∃ k₀ : ℂ, k = baseMap hv k₀ := by
  open Polynomial in
  let A : Polynomial ℂ := C p₁ + Polynomial.X
  let B : Polynomial ℂ := C p₂ + Polynomial.X
  let Cp : Polynomial ℂ := C p₃ + Polynomial.X
  let Q : Polynomial ℂ :=
    (C (p₂ * p₃) * B ^ 2 * Cp ^ 2 + C (p₁ * p₃) * A ^ 2 * Cp ^ 2 + C (p₁ * p₂) * A ^ 2 * B ^ 2) ^ 3 -
    27 * C ((p₁ * p₂ * p₃) ^ 2) * A ^ 4 * B ^ 4 * Cp ^ 4
  have hQ_zero : Q.eval₂ (baseMap hv) k = 0 := by
    let z1 := y₁⁻¹ ^ 2 / baseMap hv p₁
    let z2 := y₂⁻¹ ^ 2 / baseMap hv p₂
    let z3 := y₃⁻¹ ^ 2 / baseMap hv p₃
    have hz_cube : (z1 ^ 3 + z2 ^ 3 + z3 ^ 3) ^ 3 - 27 * z1 ^ 3 * z2 ^ 3 * z3 ^ 3 = 0 := by
      have h1 : z1 ^ 3 + z2 ^ 3 + z3 ^ 3 = 3 * z1 * z2 * z3 := by
        have : z1 + z2 + z3 = 0 := hclos
        linear_combination (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 - z1 * z2 - z2 * z3 - z3 * z1) * this
      rw [h1]; ring
    have hbp1 : baseMap hv p₁ ≠ 0 := (map_ne_zero (baseMap hv)).mpr hp₁
    have hbp2 : baseMap hv p₂ ≠ 0 := (map_ne_zero (baseMap hv)).mpr hp₂
    have hbp3 : baseMap hv p₃ ≠ 0 := (map_ne_zero (baseMap hv)).mpr hp₃
    have hA_eq : baseMap hv p₁ + k = baseMap hv p₁ * y₁ ^ 3 := by linear_combination -heq1
    have hB_eq : baseMap hv p₂ + k = baseMap hv p₂ * y₂ ^ 3 := by linear_combination -heq2
    have hC_eq : baseMap hv p₃ + k = baseMap hv p₃ * y₃ ^ 3 := by linear_combination -heq3
    have hz1_c : z1 ^ 3 * (baseMap hv p₁ * (baseMap hv p₁ + k) ^ 2) = 1 := by
      dsimp only [z1]; rw [hA_eq]; field_simp [hbp1, hy₁]
    have hz2_c : z2 ^ 3 * (baseMap hv p₂ * (baseMap hv p₂ + k) ^ 2) = 1 := by
      dsimp only [z2]; rw [hB_eq]; field_simp [hbp2, hy₂]
    have hz3_c : z3 ^ 3 * (baseMap hv p₃ * (baseMap hv p₃ + k) ^ 2) = 1 := by
      dsimp only [z3]; rw [hC_eq]; field_simp [hbp3, hy₃]
    let f := Polynomial.eval₂RingHom (baseMap hv) k
    have hfA : f A = baseMap hv p₁ + k := by simp [f, A]
    have hfB : f B = baseMap hv p₂ + k := by simp [f, B]
    have hfC : f Cp = baseMap hv p₃ + k := by simp [f, Cp]
    let Dmul := (baseMap hv p₁ * (baseMap hv p₁ + k) ^ 2) *
      (baseMap hv p₂ * (baseMap hv p₂ + k) ^ 2) * (baseMap hv p₃ * (baseMap hv p₃ + k) ^ 2)
    have hrel : f Q = Dmul ^ 3 * ((z1 ^ 3 + z2 ^ 3 + z3 ^ 3) ^ 3 - 27 * z1 ^ 3 * z2 ^ 3 * z3 ^ 3) := by
      have hfC_eval (c : ℂ) : f (C c) = baseMap hv c := by simp [f]
      simp only [Q, map_sub, map_pow, map_add, map_mul, map_ofNat, hfC_eval]
      rw [hfA, hfB, hfC]
      have hd1 : Dmul * z1 ^ 3 = baseMap hv p₂ * baseMap hv p₃ * (baseMap hv p₂ + k) ^ 2 * (baseMap hv p₃ + k) ^ 2 := by
        dsimp only [Dmul]; linear_combination
          baseMap hv p₂ * (baseMap hv p₂ + k) ^ 2 * (baseMap hv p₃ * (baseMap hv p₃ + k) ^ 2) * hz1_c
      have hd2 : Dmul * z2 ^ 3 = baseMap hv p₁ * baseMap hv p₃ * (baseMap hv p₁ + k) ^ 2 * (baseMap hv p₃ + k) ^ 2 := by
        dsimp only [Dmul]; linear_combination
          baseMap hv p₁ * (baseMap hv p₁ + k) ^ 2 * (baseMap hv p₃ * (baseMap hv p₃ + k) ^ 2) * hz2_c
      have hd3 : Dmul * z3 ^ 3 = baseMap hv p₁ * baseMap hv p₂ * (baseMap hv p₁ + k) ^ 2 * (baseMap hv p₂ + k) ^ 2 := by
        dsimp only [Dmul]; linear_combination
          baseMap hv p₁ * (baseMap hv p₁ + k) ^ 2 * (baseMap hv p₂ * (baseMap hv p₂ + k) ^ 2) * hz3_c
      have hd123 : Dmul ^ 3 * (z1 ^ 3 * z2 ^ 3 * z3 ^ 3) =
          (baseMap hv p₁ * baseMap hv p₂ * baseMap hv p₃) ^ 2 *
          (baseMap hv p₁ + k) ^ 4 * (baseMap hv p₂ + k) ^ 4 * (baseMap hv p₃ + k) ^ 4 := by
        have hmul : (Dmul * z1 ^ 3) * (Dmul * z2 ^ 3) * (Dmul * z3 ^ 3) = Dmul ^ 3 * (z1 ^ 3 * z2 ^ 3 * z3 ^ 3) := by ring
        rw [← hmul, hd1, hd2, hd3]; ring
      have hsum_d : Dmul * (z1 ^ 3 + z2 ^ 3 + z3 ^ 3) =
          baseMap hv p₂ * baseMap hv p₃ * (baseMap hv p₂ + k) ^ 2 * (baseMap hv p₃ + k) ^ 2 +
          baseMap hv p₁ * baseMap hv p₃ * (baseMap hv p₁ + k) ^ 2 * (baseMap hv p₃ + k) ^ 2 +
          baseMap hv p₁ * baseMap hv p₂ * (baseMap hv p₁ + k) ^ 2 * (baseMap hv p₂ + k) ^ 2 := by
        linear_combination hd1 + hd2 + hd3
      rw [mul_sub, ← mul_pow, hsum_d,
        show Dmul ^ 3 * (27 * z1 ^ 3 * z2 ^ 3 * z3 ^ 3) = 27 * (Dmul ^ 3 * (z1 ^ 3 * z2 ^ 3 * z3 ^ 3)) by ring,
        hd123]
      exact congrArg (_ - ·) (by ac_rfl)
    change f Q = 0
    rw [hrel, hz_cube, mul_zero]
  -- Evaluate Q at -p_a where p_a is distinct from the other two!
  have hQ_ne : Q ≠ 0 := by
    intro h0
    by_cases h12 : p₁ = p₂
    · have hp31 : p₃ ≠ p₁ := fun e => by
        have : (3 : ℂ) * p₁ = 0 := by linear_combination hpsum + h12 - e
        exact hp₁ ((mul_eq_zero.mp this).resolve_left (by norm_num))
      have hev := congrArg (Polynomial.eval (-p₃)) h0
      simp only [Q, A, B, Cp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_zero, add_neg_cancel, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 4 ≠ 0), mul_zero, zero_add, sub_zero] at hev
      have hne0 : p₁ * p₂ * (p₁ + -p₃) ^ 2 * (p₂ + -p₃) ^ 2 ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero hp₁ hp₂) ?_) ?_
        · exact pow_ne_zero 2 (fun e => hp31 (by linear_combination -e))
        · exact pow_ne_zero 2 (fun e => hp31 (by linear_combination -e - h12))
      exact pow_ne_zero 3 hne0 hev
    · by_cases h13 : p₁ = p₃
      · have hp21 : p₂ ≠ p₁ := Ne.symm h12
        have hev := congrArg (Polynomial.eval (-p₂)) h0
        simp only [Q, A, B, Cp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
          Polynomial.eval_zero, add_neg_cancel] at hev
        have hne0 : p₁ * p₃ * (p₁ + -p₂) ^ 2 * (p₃ + -p₂) ^ 2 ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (mul_ne_zero hp₁ hp₃) ?_) ?_
          · exact pow_ne_zero 2 (fun e => hp21 (by linear_combination -e))
          · exact pow_ne_zero 2 (fun e => hp21 (by linear_combination -e - h13))
        exact pow_ne_zero 3 hne0 (by linear_combination hev)
      · have hev := congrArg (Polynomial.eval (-p₁)) h0
        simp only [Q, A, B, Cp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
          Polynomial.eval_zero, add_neg_cancel] at hev
        have hne0 : p₂ * p₃ * (p₂ + -p₁) ^ 2 * (p₃ + -p₁) ^ 2 ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (mul_ne_zero hp₂ hp₃) ?_) ?_
          · exact pow_ne_zero 2 (fun e => h12 (by linear_combination -e))
          · exact pow_ne_zero 2 (fun e => h13 (by linear_combination -e))
        exact pow_ne_zero 3 hne0 (by linear_combination hev)
  exact (mem_baseMap_of_eval₂_eq_zero hv hQ_ne hQ_zero).imp fun _ h => h.1

/-- Extract complex leading values `(k₀, y₁, y₂, y₃)` from a regular column `{a₁, a₂, a₃}`
(all 3 column edges `V(u) = 1`, `K_row ≤ 1`) given complex `W`-gap leads `p₁, p₂, p₃`. -/
private lemma regular_col_extract {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b)
    (hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ 1)
    (hu12 : V.valuation (u a₁ a₂) = 1) (hu13 : V.valuation (u a₁ a₃) = 1) (hu23 : V.valuation (u a₂ a₃) = 1)
    {p₁ p₂ : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp_sum : p₁ + p₂ + 1 = 0)
    (hLp1 : Lead V ((w a₂ - w a₃) / (w a₁ - w a₂)) p₁)
    (hLp2 : Lead V ((w a₃ - w a₁) / (w a₁ - w a₂)) p₂)
    {r3 : ℝ} (hr3_pos : 0 < r3) (hr3_cube : r3 ^ 3 = 3) :
    ∃ (k₀ y₁ y₂ y₃ : ℂ),
      y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 ∧
      p₁ * (y₁ ^ 3 - 1) = k₀ ∧ p₂ * (y₂ ^ 3 - 1) = k₀ ∧ (1 : ℂ) * (y₃ ^ 3 - 1) = k₀ ∧
      y₁ + y₂ + y₃ = y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2 ∧
      Lead V (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) ((r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃)) := by
  have hw_sum := G.w_center H
  have hw12_val : V.valuation (w a₁ - w a₂) = b := G.hwA a₁ (by simp) a₂ (by simp) G.a12
  have hw12_ne : w a₁ - w a₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12_val.symm)
  have hfw_ext (i j : Fin 3) : V.valuation (force u w (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) < b := by
    have hai : ![a₁, a₂, a₃] i ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases i <;> simp
    have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
    have hmul := force_w_mul_z V H.E (G.ne_ab hai hbj)
    rw [G.hzAB _ hai _ hbj] at hmul
    have hu_le : V.valuation (u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) ≤ 1 := by
      by_cases hij : i = j
      · subst hij; exact hKr i
      · exact (G.u_diag_lt1 H i j hij).le
    have hlt : V.valuation (force u w (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) * a < b * a :=
      (hmul.le.trans hu_le).trans_lt (H.large.trans_eq (mul_comm a b))
    exact lt_of_mul_lt_mul_right hlt H.ap.le
  -- Row w-equations in A give (3 u₁₂^3 - 1) w₁₂ = (3 u₁₃^3 - 1) w₃₁ = (3 u₂₃^3 - 1) w₂₃ + o(b)!
  have hrow_diff1 : V.valuation ((3 * u a₁ a₂ ^ 3 - 1) * (w a₁ - w a₂) - (3 * u a₃ a₁ ^ 3 - 1) * (w a₃ - w a₁)) < b := by
    have htot := H.E.right.2 a₁; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
    rw [H.E.symm a₁ a₃] at htot
    have hrew : (3 * u a₁ a₂ ^ 3 - 1) * (w a₁ - w a₂) - (3 * u a₃ a₁ ^ 3 - 1) * (w a₃ - w a₁) =
        (w a₁ + w a₂ + w a₃) - 3 * (force u w a₁ b₁ + force u w a₁ b₂ + force u w a₁ b₃) := by
      unfold force; linear_combination 3 * htot
    rw [hrew]
    refine V.valuation.map_sub_lt hw_sum ?_
    have hv3 : V.valuation (3 : K) = 1 := by rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
    rw [map_mul, hv3, one_mul]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt (hfw_ext 0 0) (hfw_ext 0 1)) (hfw_ext 0 2)
  have hrow_diff2 : V.valuation ((3 * u a₂ a₃ ^ 3 - 1) * (w a₂ - w a₃) - (3 * u a₁ a₂ ^ 3 - 1) * (w a₁ - w a₂)) < b := by
    have htot := H.E.right.2 a₂; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
    rw [H.E.symm a₂ a₁] at htot
    have hrew : (3 * u a₂ a₃ ^ 3 - 1) * (w a₂ - w a₃) - (3 * u a₁ a₂ ^ 3 - 1) * (w a₁ - w a₂) =
        (w a₁ + w a₂ + w a₃) - 3 * (force u w a₂ b₁ + force u w a₂ b₂ + force u w a₂ b₃) := by
      unfold force; linear_combination 3 * htot
    rw [hrew]
    refine V.valuation.map_sub_lt hw_sum ?_
    have hv3 : V.valuation (3 : K) = 1 := by rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
    rw [map_mul, hv3, one_mul]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt (hfw_ext 1 0) (hfw_ext 1 1)) (hfw_ext 1 2)
  -- Lift y₁, y₂, y₃ to ResidueField V (y₁ = r3 * u₂₃, y₂ = r3 * u₃₁, y₃ = r3 * u₁₂)!
  have hu31 : V.valuation (u a₃ a₁) = 1 := by rw [H.E.symm]; exact hu13
  have hvr3 : V.valuation (realK r3) = 1 := val_realK H.hv hr3_pos.ne'
  let y1V : V := ⟨realK r3 * u a₂ a₃, (V.valuation_le_one_iff _).mp (by rw [map_mul, hvr3, one_mul, hu23])⟩
  let y2V : V := ⟨realK r3 * u a₃ a₁, (V.valuation_le_one_iff _).mp (by rw [map_mul, hvr3, one_mul, hu31])⟩
  let y3V : V := ⟨realK r3 * u a₁ a₂, (V.valuation_le_one_iff _).mp (by rw [map_mul, hvr3, one_mul, hu12])⟩
  have hy1_ne : residue V y1V ≠ 0 := fun h0 => by
    have hlt := (res_zero y1V).mp h0
    change V.valuation (realK r3 * u a₂ a₃) < 1 at hlt
    rw [map_mul, hvr3, one_mul, hu23] at hlt
    exact lt_irrefl 1 hlt
  have hy2_ne : residue V y2V ≠ 0 := fun h0 => by
    have hlt := (res_zero y2V).mp h0
    change V.valuation (realK r3 * u a₃ a₁) < 1 at hlt
    rw [map_mul, hvr3, one_mul, hu31] at hlt
    exact lt_irrefl 1 hlt
  have hy3_ne : residue V y3V ≠ 0 := fun h0 => by
    have hlt := (res_zero y3V).mp h0
    change V.valuation (realK r3 * u a₁ a₂) < 1 at hlt
    rw [map_mul, hvr3, one_mul, hu12] at hlt
    exact lt_irrefl 1 hlt
  have hr3k : realK r3 ^ 3 = (3 : K) := by
    rw [← map_pow, hr3_cube]; change constC ((3 : ℝ) : ℂ) = 3; push_cast; rfl
  let kR : ResidueField V := residue V y3V ^ 3 - 1
  have hk1 : baseMap H.hv p₁ * (residue V y1V ^ 3 - 1) = kR := by
    let p1V : V := ⟨(w a₂ - w a₃) / (w a₁ - w a₂), (V.valuation_le_one_iff _).mp (hLp1.bound H.hv)⟩
    have hp1_res : residue V p1V = baseMap H.hv p₁ := res_eq_of_lead H.hv hLp1
    rw [← hp1_res]; apply sub_eq_zero.mp
    rw [show kR = residue V (y3V ^ 3 - 1) by simp [kR], ← map_one (residue V), ← map_pow, ← map_sub,
      ← map_mul, ← map_sub, res_zero]
    change V.valuation (((w a₂ - w a₃) / (w a₁ - w a₂)) * ((realK r3 * u a₂ a₃) ^ 3 - 1) -
      ((realK r3 * u a₁ a₂) ^ 3 - 1)) < 1
    rw [mul_pow, mul_pow, hr3k,
      show ((w a₂ - w a₃) / (w a₁ - w a₂)) * (3 * u a₂ a₃ ^ 3 - 1) - (3 * u a₁ a₂ ^ 3 - 1) =
        ((3 * u a₂ a₃ ^ 3 - 1) * (w a₂ - w a₃) - (3 * u a₁ a₂ ^ 3 - 1) * (w a₁ - w a₂)) / (w a₁ - w a₂) by
          field_simp [hw12_ne],
      V.valuation.map_div, hw12_val, div_lt_one₀ H.bp]
    exact hrow_diff2
  have hk2 : baseMap H.hv p₂ * (residue V y2V ^ 3 - 1) = kR := by
    let p2V : V := ⟨(w a₃ - w a₁) / (w a₁ - w a₂), (V.valuation_le_one_iff _).mp (hLp2.bound H.hv)⟩
    have hp2_res : residue V p2V = baseMap H.hv p₂ := res_eq_of_lead H.hv hLp2
    rw [← hp2_res]; apply sub_eq_zero.mp
    rw [show kR = residue V (y3V ^ 3 - 1) by simp [kR], ← map_one (residue V), ← map_pow, ← map_sub,
      ← map_mul, ← map_sub, res_zero]
    change V.valuation (((w a₃ - w a₁) / (w a₁ - w a₂)) * ((realK r3 * u a₃ a₁) ^ 3 - 1) -
      ((realK r3 * u a₁ a₂) ^ 3 - 1)) < 1
    rw [mul_pow, mul_pow, hr3k,
      show ((w a₃ - w a₁) / (w a₁ - w a₂)) * (3 * u a₃ a₁ ^ 3 - 1) - (3 * u a₁ a₂ ^ 3 - 1) =
        -(((3 * u a₁ a₂ ^ 3 - 1) * (w a₁ - w a₂) - (3 * u a₃ a₁ ^ 3 - 1) * (w a₃ - w a₁)) / (w a₁ - w a₂)) by
          field_simp [hw12_ne]; ring,
      V.valuation.map_neg, V.valuation.map_div, hw12_val, div_lt_one₀ H.bp]
    exact hrow_diff1
  -- z-closure: (y1^-2)/p1 + (y2^-2)/p2 + (y3^-2)/1 = 0 in ResidueField V!
  have hclos : (residue V y1V)⁻¹ ^ 2 / baseMap H.hv p₁ +
      (residue V y2V)⁻¹ ^ 2 / baseMap H.hv p₂ + (residue V y3V)⁻¹ ^ 2 / baseMap H.hv 1 = 0 := by
    let p1V : V := ⟨(w a₂ - w a₃) / (w a₁ - w a₂), (V.valuation_le_one_iff _).mp (hLp1.bound H.hv)⟩
    let p2V : V := ⟨(w a₃ - w a₁) / (w a₁ - w a₂), (V.valuation_le_one_iff _).mp (hLp2.bound H.hv)⟩
    have hp1_res : residue V p1V = baseMap H.hv p₁ := res_eq_of_lead H.hv hLp1
    have hp2_res : residue V p2V = baseMap H.hv p₂ := res_eq_of_lead H.hv hLp2
    have hbp1 : baseMap H.hv p₁ ≠ 0 := (map_ne_zero (baseMap H.hv)).mpr hp₁
    have hbp2 : baseMap H.hv p₂ ≠ 0 := (map_ne_zero (baseMap H.hv)).mpr hp₂
    -- Multiply by y1^2 * y2^2 * y3^2 * p1 * p2 and check in V!
    have hV0 : y2V ^ 2 * y3V ^ 2 * p2V + y1V ^ 2 * y3V ^ 2 * p1V + y1V ^ 2 * y2V ^ 2 * (p1V * p2V) = 0 := by
      apply Subtype.ext
      change (realK r3 * u a₃ a₁) ^ 2 * (realK r3 * u a₁ a₂) ^ 2 * ((w a₃ - w a₁) / (w a₁ - w a₂)) +
        (realK r3 * u a₂ a₃) ^ 2 * (realK r3 * u a₁ a₂) ^ 2 * ((w a₂ - w a₃) / (w a₁ - w a₂)) +
        (realK r3 * u a₂ a₃) ^ 2 * (realK r3 * u a₃ a₁) ^ 2 *
          (((w a₂ - w a₃) / (w a₁ - w a₂)) * ((w a₃ - w a₁) / (w a₁ - w a₂))) = 0
      have d12 := H.E.dist a₁ a₂ G.a12
      have d23 := H.E.dist a₂ a₃ G.a23
      have d31 := H.E.dist a₃ a₁ G.a13.symm
      have hclose_z : (z a₂ - z a₃) + (z a₃ - z a₁) + (z a₁ - z a₂) = 0 := by ring
      have hmul : (w a₁ - w a₂) ^ 2 * ((realK r3 * u a₃ a₁) ^ 2 * (realK r3 * u a₁ a₂) ^ 2 * ((w a₃ - w a₁) / (w a₁ - w a₂)) +
          (realK r3 * u a₂ a₃) ^ 2 * (realK r3 * u a₁ a₂) ^ 2 * ((w a₂ - w a₃) / (w a₁ - w a₂)) +
          (realK r3 * u a₂ a₃) ^ 2 * (realK r3 * u a₃ a₁) ^ 2 *
            (((w a₂ - w a₃) / (w a₁ - w a₂)) * ((w a₃ - w a₁) / (w a₁ - w a₂)))) = 0 := by
        have h1 : (w a₁ - w a₂) ^ 2 * ((w a₃ - w a₁) / (w a₁ - w a₂)) = (w a₁ - w a₂) * (w a₃ - w a₁) := by field_simp [hw12_ne]
        have h2 : (w a₁ - w a₂) ^ 2 * ((w a₂ - w a₃) / (w a₁ - w a₂)) = (w a₁ - w a₂) * (w a₂ - w a₃) := by field_simp [hw12_ne]
        have h3 : (w a₁ - w a₂) ^ 2 * (((w a₂ - w a₃) / (w a₁ - w a₂)) * ((w a₃ - w a₁) / (w a₁ - w a₂))) =
            (w a₂ - w a₃) * (w a₃ - w a₁) := by field_simp [hw12_ne]
        rw [mul_add, mul_add, mul_left_comm ((w a₁ - w a₂) ^ 2), mul_left_comm ((w a₁ - w a₂) ^ 2),
          mul_left_comm ((w a₁ - w a₂) ^ 2), h1, h2, h3]
        have e1 : u a₃ a₁ ^ 2 * u a₁ a₂ ^ 2 * ((w a₁ - w a₂) * (w a₃ - w a₁)) * (z a₂ - z a₃) =
            u a₃ a₁ ^ 2 * u a₁ a₂ ^ 2 * ((w a₁ - w a₂) * (w a₃ - w a₁)) * (z a₂ - z a₃) := rfl
        have hfac : u a₂ a₃ ^ 2 * u a₃ a₁ ^ 2 * u a₁ a₂ ^ 2 *
            ((w a₂ - w a₃) * (w a₃ - w a₁) * (w a₁ - w a₂)) * ((z a₂ - z a₃) + (z a₃ - z a₁) + (z a₁ - z a₂)) =
            u a₃ a₁ ^ 2 * u a₁ a₂ ^ 2 * ((w a₁ - w a₂) * (w a₃ - w a₁)) +
            u a₂ a₃ ^ 2 * u a₁ a₂ ^ 2 * ((w a₁ - w a₂) * (w a₂ - w a₃)) +
            u a₂ a₃ ^ 2 * u a₃ a₁ ^ 2 * ((w a₂ - w a₃) * (w a₃ - w a₁)) := by
          linear_combination
            u a₃ a₁ ^ 2 * u a₁ a₂ ^ 2 * (w a₃ - w a₁) * (w a₁ - w a₂) * d23 +
            u a₂ a₃ ^ 2 * u a₁ a₂ ^ 2 * (w a₂ - w a₃) * (w a₁ - w a₂) * d31 +
            u a₂ a₃ ^ 2 * u a₃ a₁ ^ 2 * (w a₂ - w a₃) * (w a₃ - w a₁) * d12
        rw [hclose_z, mul_zero] at hfac
        linear_combination -(realK r3 ^ 4) * hfac
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hw12_ne)
    have hres0 := congrArg (residue V) hV0
    simp only [map_add, map_mul, map_pow, map_zero, hp1_res, hp2_res] at hres0
    rw [map_one, div_one]
    field_simp [hy1_ne, hy2_ne, hy3_ne, hbp1, hbp2]
    linear_combination hres0
  obtain ⟨k₀, hk₀⟩ := poly_k_mem_baseMap H.hv hp₁ hp₂ one_ne_zero hp_sum hy1_ne hy2_ne hy3_ne hk1 hk2
    (by rw [map_one, one_mul]) hclos
  have hL_y3 (yV : V) (p : ℂ) (hp : p ≠ 0) (hk : baseMap H.hv p * (residue V yV ^ 3 - 1) = baseMap H.hv k₀) :
      Lead V ((yV : K) ^ 3) (1 + k₀ / p) := by
    have hbp : baseMap H.hv p ≠ 0 := (map_ne_zero (baseMap H.hv)).mpr hp
    have hres : residue V (yV ^ 3) = baseMap H.hv (1 + k₀ / p) := by
      rw [map_pow, map_add, map_one, map_div₀]
      apply mul_left_cancel₀ hbp
      rw [mul_add, mul_one, mul_div_cancel₀ _ hbp]; linear_combination hk
    exact lead_of_residue_eq_baseMap H.hv hres
  obtain ⟨y₁, hy1_c, hLy1⟩ := (hL_y3 y1V p₁ hp₁ (hk1.trans hk₀)).root3
  obtain ⟨y₂, hy2_c, hLy2⟩ := (hL_y3 y2V p₂ hp₂ (hk2.trans hk₀)).root3
  obtain ⟨y₃, hy3_c, hLy3⟩ := (hL_y3 y3V 1 one_ne_zero (by rw [map_one, one_mul]; exact hk₀)).root3
  have hy1_neC : y₁ ≠ 0 := fun e => hy1_ne (by
    have h1 := res_eq_of_lead H.hv hLy1; rw [h1, e, map_zero])
  have hy2_neC : y₂ ≠ 0 := fun e => hy2_ne (by
    have h1 := res_eq_of_lead H.hv hLy2; rw [h1, e, map_zero])
  have hy3_neC : y₃ ≠ 0 := fun e => hy3_ne (by
    have h1 := res_eq_of_lead H.hv hLy3; rw [h1, e, map_zero])
  have hclosC : y₁⁻¹ ^ 2 / p₁ + y₂⁻¹ ^ 2 / p₂ + y₃⁻¹ ^ 2 / 1 = 0 := by
    have h1 := res_eq_of_lead H.hv hLy1
    have h2 := res_eq_of_lead H.hv hLy2
    have h3 := res_eq_of_lead H.hv hLy3
    rw [h1, h2, h3] at hclos
    apply (baseMap H.hv).injective
    simpa only [map_add, map_div₀, map_pow, map_inv₀, map_one, map_zero] using hclos
  have heq1C : p₁ * (y₁ ^ 3 - 1) = k₀ := by rw [hy1_c]; field_simp [hp₁]; ring
  have heq2C : p₂ * (y₂ ^ 3 - 1) = k₀ := by rw [hy2_c]; field_simp [hp₂]; ring
  have heq3C : (1 : ℂ) * (y₃ ^ 3 - 1) = k₀ := by rw [hy3_c]; ring
  have hsumC : y₁ + y₂ + y₃ = y₁⁻¹ ^ 2 + y₂⁻¹ ^ 2 + y₃⁻¹ ^ 2 := by
    have h1 : y₁ - y₁⁻¹ ^ 2 = k₀ * (y₁⁻¹ ^ 2 / p₁) := by field_simp [hy1_neC, hp₁]; linear_combination heq1C
    have h2 : y₂ - y₂⁻¹ ^ 2 = k₀ * (y₂⁻¹ ^ 2 / p₂) := by field_simp [hy2_neC, hp₂]; linear_combination heq2C
    have h3 : y₃ - y₃⁻¹ ^ 2 = k₀ * (y₃⁻¹ ^ 2 / 1) := by field_simp [hy3_neC]; linear_combination heq3C
    linear_combination h1 + h2 + h3 + k₀ * hclosC
  have hL_sum : Lead V (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) ((r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃)) := by
    have hLr3 : Lead V (realK r3⁻¹) ((r3 : ℂ)⁻¹) := by
      change Lead V (constC ((r3⁻¹ : ℝ) : ℂ)) ((r3 : ℂ)⁻¹); push_cast; exact Lead.exact_value V _
    have hL := hLr3.mul ((hLy1.add hLy2).add hLy3) H.hv
    have hrew : realK r3⁻¹ * ((y1V : K) + (y2V : K) + (y3V : K)) = u a₂ a₃ + u a₃ a₁ + u a₁ a₂ := by
      change realK r3⁻¹ * (realK r3 * u a₂ a₃ + realK r3 * u a₃ a₁ + realK r3 * u a₁ a₂) = _
      have hi : realK r3⁻¹ * realK r3 = 1 := by rw [← map_mul, inv_mul_cancel₀ hr3_pos.ne', map_one]
      linear_combination (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) * hi
    rwa [hrew] at hL
  exact ⟨k₀, y₁, y₂, y₃, hy1_neC, hy2_neC, hy3_neC, heq1C, heq2C, heq3C, hsumC, hL_sum⟩

set_option maxHeartbeats 1200000 in
/-- Purely algebraic diagonal cancellation when BOTH columns `A` and `B` are regular (`V(u) = 1`
on all 6 column edges and all 3 row edges): extracts complex `W`-gap leads `p₁, p₂, 1` satisfying
all 3 square-root triangle inequalities `1/√‖p_a‖ ≤ 1/√‖p_b‖ + 1/√‖p_c‖`! -/
private lemma diag_extract_p {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b)
    (huA : V.valuation (u a₁ a₂) = 1 ∧ V.valuation (u a₁ a₃) = 1 ∧ V.valuation (u a₂ a₃) = 1)
    (huB : V.valuation (u b₁ b₂) = 1 ∧ V.valuation (u b₁ b₃) = 1 ∧ V.valuation (u b₂ b₃) = 1)
    (huR : V.valuation (u a₁ b₁) = 1 ∧ V.valuation (u a₂ b₂) = 1 ∧ V.valuation (u a₃ b₃) = 1) :
    ∃ (p₁ p₂ : ℂ), p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ + p₂ + 1 = 0 ∧
      Lead V ((w a₂ - w a₃) / (w a₁ - w a₂)) p₁ ∧
      Lead V ((w a₃ - w a₁) / (w a₁ - w a₂)) p₂ ∧
      1 / Real.sqrt ‖p₁‖ ≤ 1 / Real.sqrt ‖p₂‖ + 1 / Real.sqrt ‖(1 : ℂ)‖ ∧
      1 / Real.sqrt ‖p₂‖ ≤ 1 / Real.sqrt ‖p₁‖ + 1 / Real.sqrt ‖(1 : ℂ)‖ ∧
      1 / Real.sqrt ‖(1 : ℂ)‖ ≤ 1 / Real.sqrt ‖p₁‖ + 1 / Real.sqrt ‖p₂‖ := by
  have hv2 := val_two H.hv
  have h2ne : (2 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hv2.symm)
  have hv3 : V.valuation (3 : K) = 1 := by rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
  have h3ne : (3 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hv3.symm)
  -- Center coordinates z₀, W_j and perturbations ξ, η!
  let z₀ : K := (z a₁ + z a₂ + z a₃) / 3
  let Wj : Fin 3 → K := fun j => (w (![a₁, a₂, a₃] j) + w (![b₁, b₂, b₃] j)) / 2
  have hsum_z : (z a₁ + z a₂ + z a₃) + (z b₁ + z b₂ + z b₃) = 0 := by
    have h := H.E.left.1; rw [G.sum_univ] at h; simpa only [m_one_eq, one_mul] using h
  -- Valuations of column z-gaps (= b⁻¹) and row w-gaps (= a⁻¹)!
  have hz_col_A (i j : Fin 3) : V.valuation (z (![a₁, a₂, a₃] i) - z (![a₁, a₂, a₃] j)) ≤ b⁻¹ := by
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ![a₁, a₂, a₃] i ≠ ![a₁, a₂, a₃] j := by
        fin_cases i <;> fin_cases j <;> simp [G.a12, G.a13, G.a23, G.a12.symm, G.a13.symm, G.a23.symm] at hij ⊢
      have hm := Cancellation.metric H.E V hne
      have hu1 : V.valuation (u (![a₁, a₂, a₃] i) (![a₁, a₂, a₃] j)) = 1 := by
        fin_cases i <;> fin_cases j <;> simp [H.E.symm, huA] at hij ⊢
      have hw : V.valuation (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) = b :=
        G.hwA _ (by fin_cases i <;> simp) _ (by fin_cases j <;> simp) hne
      rw [hu1, one_pow, one_mul, hw] at hm
      exact (eq_inv_of_mul_eq_one_left hm).le
  have hz_col_B (i j : Fin 3) : V.valuation (z (![b₁, b₂, b₃] i) - z (![b₁, b₂, b₃] j)) ≤ b⁻¹ := by
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ![b₁, b₂, b₃] i ≠ ![b₁, b₂, b₃] j := by
        fin_cases i <;> fin_cases j <;> simp [G.b12, G.b13, G.b23, G.b12.symm, G.b13.symm, G.b23.symm] at hij ⊢
      have hm := Cancellation.metric H.E V hne
      have hu1 : V.valuation (u (![b₁, b₂, b₃] i) (![b₁, b₂, b₃] j)) = 1 := by
        fin_cases i <;> fin_cases j <;> simp [H.E.symm, huB] at hij ⊢
      have hw : V.valuation (w (![b₁, b₂, b₃] i) - w (![b₁, b₂, b₃] j)) = b := G.hwB i j hij
      rw [hu1, one_pow, one_mul, hw] at hm
      exact (eq_inv_of_mul_eq_one_left hm).le
  have hw_row (j : Fin 3) : V.valuation (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j)) = a⁻¹ := by
    have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
    have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
    have hm := Cancellation.metric H.E V (G.ne_ab haj hbj)
    have hu1 : V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) = 1 := by fin_cases j <;> simp [huR]
    rw [hu1, one_pow, one_mul, G.hzAB _ haj _ hbj] at hm
    exact eq_inv_of_mul_eq_one_right hm
  -- Define ξ, η, φ, ψ on Fin 6!
  let ξ : I → K := fun x => if x ∈ ({a₁, a₂, a₃} : Finset I) then z x - z₀ else z x + z₀
  let η : I → K := fun x =>
    if x = a₁ ∨ x = b₁ then w x - Wj 0
    else if x = a₂ ∨ x = b₂ then w x - Wj 1
    else w x - Wj 2
  let φ : I → K := fun x => -z x + 2 * ξ x
  let ψ : I → K := fun x => -w x + 2 * η x
  have hξ_le (x : I) : V.valuation (ξ x) ≤ b⁻¹ := by
    have hx : x ∈ ({a₁, a₂, a₃} : Finset I) ∪ {b₁, b₂, b₃} := G.univ.symm ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hxA | hxB
    · dsimp only [ξ]; rw [if_pos hxA]
      have h3 : (3 : K) * (z x - z₀) = (z x - z a₁) + (z x - z a₂) + (z x - z a₃) := by
        dsimp only [z₀]; field_simp [h3ne]; ring
      have hle : V.valuation ((3 : K) * (z x - z₀)) ≤ b⁻¹ := by
        rw [h3]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl | rfl
        · exact V.valuation.map_add_le (V.valuation.map_add_le (hz_col_A 0 0) (hz_col_A 0 1)) (hz_col_A 0 2)
        · exact V.valuation.map_add_le (V.valuation.map_add_le (hz_col_A 1 0) (hz_col_A 1 1)) (hz_col_A 1 2)
        · exact V.valuation.map_add_le (V.valuation.map_add_le (hz_col_A 2 0) (hz_col_A 2 1)) (hz_col_A 2 2)
      rwa [map_mul, hv3, one_mul] at hle
    · have hnotA : x ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h hxB
      dsimp only [ξ]; rw [if_neg hnotA]
      have h3 : (3 : K) * (z x + z₀) = (z x - z b₁) + (z x - z b₂) + (z x - z b₃) := by
        dsimp only [z₀]; field_simp [h3ne]; linear_combination hsum_z
      have hle : V.valuation ((3 : K) * (z x + z₀)) ≤ b⁻¹ := by
        rw [h3]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with rfl | rfl | rfl
        · exact V.valuation.map_add_le (V.valuation.map_add_le (hz_col_B 0 0) (hz_col_B 0 1)) (hz_col_B 0 2)
        · exact V.valuation.map_add_le (V.valuation.map_add_le (hz_col_B 1 0) (hz_col_B 1 1)) (hz_col_B 1 2)
        · exact V.valuation.map_add_le (V.valuation.map_add_le (hz_col_B 2 0) (hz_col_B 2 1)) (hz_col_B 2 2)
      rwa [map_mul, hv3, one_mul] at hle
  have hη_eq : (η a₁ = (w a₁ - w b₁) / 2 ∧ η b₁ = -(w a₁ - w b₁) / 2) ∧
      (η a₂ = (w a₂ - w b₂) / 2 ∧ η b₂ = -(w a₂ - w b₂) / 2) ∧
      (η a₃ = (w a₃ - w b₃) / 2 ∧ η b₃ = -(w a₃ - w b₃) / 2) := by
    have hna2a1 : a₂ ≠ a₁ := G.a12.symm; have hna2b1 : a₂ ≠ b₁ := G.ne_ab (by simp) (by simp)
    have hnb2a1 : b₂ ≠ a₁ := (G.ne_ab (by simp) (by simp)).symm; have hnb2b1 : b₂ ≠ b₁ := G.b12.symm
    have hna3a1 : a₃ ≠ a₁ := G.a13.symm; have hna3b1 : a₃ ≠ b₁ := G.ne_ab (by simp) (by simp)
    have hna3a2 : a₃ ≠ a₂ := G.a23.symm; have hna3b2 : a₃ ≠ b₂ := G.ne_ab (by simp) (by simp)
    have hnb3a1 : b₃ ≠ a₁ := (G.ne_ab (by simp) (by simp)).symm; have hnb3b1 : b₃ ≠ b₁ := G.b13.symm
    have hnb3a2 : b₃ ≠ a₂ := (G.ne_ab (by simp) (by simp)).symm; have hnb3b2 : b₃ ≠ b₂ := G.b23.symm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      (dsimp only [η, Wj]; simp [hna2a1, hna2b1, hnb2a1, hnb2b1, hna3a1, hna3b1, hna3a2, hna3b2,
        hnb3a1, hnb3b1, hnb3a2, hnb3b2]; field_simp [h2ne]; ring)
  have hη_le (x : I) : V.valuation (η x) ≤ a⁻¹ := by
    have hx : x ∈ ({a₁, a₂, a₃} : Finset I) ∪ {b₁, b₂, b₃} := G.univ.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ((rfl | rfl | rfl) | (rfl | rfl | rfl))
    · rw [hη_eq.1.1, V.valuation.map_div, hv2, div_one]; exact (hw_row 0).le
    · rw [hη_eq.2.1.1, V.valuation.map_div, hv2, div_one]; exact (hw_row 1).le
    · rw [hη_eq.2.2.1, V.valuation.map_div, hv2, div_one]; exact (hw_row 2).le
    · rw [hη_eq.1.2, V.valuation.map_div, V.valuation.map_neg, hv2, div_one]; exact (hw_row 0).le
    · rw [hη_eq.2.1.2, V.valuation.map_div, V.valuation.map_neg, hv2, div_one]; exact (hw_row 1).le
    · rw [hη_eq.2.2.2, V.valuation.map_div, V.valuation.map_neg, hv2, div_one]; exact (hw_row 2).le
  -- Diagonal scale U_d := V(u a₁ b₂) satisfies U_d^2 * (a * b) = 1 and (a * b)⁻¹ = U_d^2 < U_d!
  set U_d : V.ValueGroup := V.valuation (u a₁ b₂)
  have hUd_sq : U_d ^ 2 * (a * b) = 1 := G.u_diag_sq H 0 1 (by decide)
  have hUd_lt1 : U_d < 1 := G.u_diag_lt1 H 0 1 (by decide)
  have hUd_pos : 0 < U_d := Cancellation.inverse_pos H.E V (G.ne_ab (by simp) (by simp))
  have hab_inv_eq : a⁻¹ * b⁻¹ = U_d ^ 2 := by
    apply mul_left_cancel₀ (mul_pos H.ap H.bp).ne'
    calc a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
      _ = 1 := by rw [mul_inv_cancel₀ H.ap.ne', mul_inv_cancel₀ H.bp.ne', mul_one]
      _ = U_d ^ 2 * (a * b) := hUd_sq.symm
      _ = a * b * U_d ^ 2 := mul_comm _ _
  have hUd2_lt : U_d ^ 2 < U_d := by
    rw [sq]; exact mul_lt_of_lt_one_right hUd_pos hUd_lt1
  have hu_diag_eq (i j : Fin 3) (hij : i ≠ j) :
      V.valuation (u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) = U_d := by
    have h1 := G.u_diag_sq H i j hij
    exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
      (mul_right_cancel₀ (mul_pos H.ap H.bp).ne' (h1.trans hUd_sq.symm))
  -- Purely algebraic identity: 2 * ∑_x (φ_x w_x + ψ_x z_x) = ∑_x ∑_y u_{xy}^3 * B(x, y)!
  have hmain_id : (2 : K) * ∑ x : I, (φ x * w x + ψ x * z x) =
      ∑ x : I, ∑ y : I, u x y ^ 3 * ((φ x - φ y) * (w x - w y) + (ψ x - ψ y) * (z x - z y)) := by
    have hrow_eq : ∑ x : I, (φ x * w x + ψ x * z x) =
        ∑ x : I, ∑ y : I, u x y ^ 3 * (φ x * (w x - w y) + ψ x * (z x - z y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have rw_w := H.E.right.2 x; have rw_z := H.E.left.2 x
      simp only [m_one_eq, one_mul] at rw_w rw_z
      calc φ x * w x + ψ x * z x
          = φ x * (∑ y : I, u x y ^ 3 * (w x - w y)) + ψ x * (∑ y : I, u x y ^ 3 * (z x - z y)) := by
            rw [rw_w, rw_z]
        _ = ∑ y : I, u x y ^ 3 * (φ x * (w x - w y) + ψ x * (z x - z y)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
    have hswap : ∑ x : I, ∑ y : I, u x y ^ 3 * (φ x * (w x - w y) + ψ x * (z x - z y)) =
        ∑ x : I, ∑ y : I, u x y ^ 3 * (-φ y * (w x - w y) - ψ y * (z x - z y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [H.E.symm y x]; ring
    calc (2 : K) * ∑ x : I, (φ x * w x + ψ x * z x)
        = (∑ x : I, ∑ y : I, u x y ^ 3 * (φ x * (w x - w y) + ψ x * (z x - z y))) +
          (∑ x : I, ∑ y : I, u x y ^ 3 * (-φ y * (w x - w y) - ψ y * (z x - z y))) := by
            rw [← hswap, ← hrow_eq]; ring
      _ = _ := by
            simp_rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  -- LHS has valuation ≤ U_d^2 < U_d!
  have hLHS_lt : V.valuation ((2 : K) * ∑ x : I, (φ x * w x + ψ x * z x)) < U_d := by
    have hcancel : ∑ x : I, (φ x * w x + ψ x * z x) = 2 * ∑ x : I, ξ x * η x := by
      rw [G.sum_univ, G.sum_univ]
      have hφA : φ a₁ = -z₀ + ξ a₁ ∧ φ a₂ = -z₀ + ξ a₂ ∧ φ a₃ = -z₀ + ξ a₃ :=
        ⟨by simp [φ, ξ]; ring, by simp [φ, ξ]; ring, by simp [φ, ξ]; ring⟩
      have hφB : φ b₁ = z₀ + ξ b₁ ∧ φ b₂ = z₀ + ξ b₂ ∧ φ b₃ = z₀ + ξ b₃ := by
        have nb1 : b₁ ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h (by simp)
        have nb2 : b₂ ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h (by simp)
        have nb3 : b₃ ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h (by simp)
        exact ⟨by dsimp only [φ, ξ]; rw [if_neg nb1]; ring,
          by dsimp only [φ, ξ]; rw [if_neg nb2]; ring,
          by dsimp only [φ, ξ]; rw [if_neg nb3]; ring⟩
      have hzA' : z a₁ = z₀ + ξ a₁ ∧ z a₂ = z₀ + ξ a₂ ∧ z a₃ = z₀ + ξ a₃ :=
        ⟨by simp [ξ], by simp [ξ], by simp [ξ]⟩
      have hzB' : z b₁ = -z₀ + ξ b₁ ∧ z b₂ = -z₀ + ξ b₂ ∧ z b₃ = -z₀ + ξ b₃ := by
        have nb1 : b₁ ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h (by simp)
        have nb2 : b₂ ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h (by simp)
        have nb3 : b₃ ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h (by simp)
        exact ⟨by dsimp only [ξ]; rw [if_neg nb1]; ring,
          by dsimp only [ξ]; rw [if_neg nb2]; ring,
          by dsimp only [ξ]; rw [if_neg nb3]; ring⟩
      have hw_dec : (w a₁ = Wj 0 + η a₁ ∧ w b₁ = Wj 0 + η b₁) ∧
          (w a₂ = Wj 1 + η a₂ ∧ w b₂ = Wj 1 + η b₂) ∧
          (w a₃ = Wj 2 + η a₃ ∧ w b₃ = Wj 2 + η b₃) := by
        have h1 : Wj 0 + (w a₁ - w b₁) / 2 = w a₁ := by
          change (w a₁ + w b₁) / 2 + (w a₁ - w b₁) / 2 = w a₁; field_simp [h2ne]; ring
        have h2 : Wj 0 + -(w a₁ - w b₁) / 2 = w b₁ := by
          change (w a₁ + w b₁) / 2 + -(w a₁ - w b₁) / 2 = w b₁; field_simp [h2ne]; ring
        have h3 : Wj 1 + (w a₂ - w b₂) / 2 = w a₂ := by
          change (w a₂ + w b₂) / 2 + (w a₂ - w b₂) / 2 = w a₂; field_simp [h2ne]; ring
        have h4 : Wj 1 + -(w a₂ - w b₂) / 2 = w b₂ := by
          change (w a₂ + w b₂) / 2 + -(w a₂ - w b₂) / 2 = w b₂; field_simp [h2ne]; ring
        have h5 : Wj 2 + (w a₃ - w b₃) / 2 = w a₃ := by
          change (w a₃ + w b₃) / 2 + (w a₃ - w b₃) / 2 = w a₃; field_simp [h2ne]; ring
        have h6 : Wj 2 + -(w a₃ - w b₃) / 2 = w b₃ := by
          change (w a₃ + w b₃) / 2 + -(w a₃ - w b₃) / 2 = w b₃; field_simp [h2ne]; ring
        rw [hη_eq.1.1, hη_eq.1.2, hη_eq.2.1.1, hη_eq.2.1.2, hη_eq.2.2.1, hη_eq.2.2.2]
        exact ⟨⟨h1.symm, h2.symm⟩, ⟨h3.symm, h4.symm⟩, ⟨h5.symm, h6.symm⟩⟩
      dsimp only [ψ]
      rw [hφA.1, hφA.2.1, hφA.2.2, hφB.1, hφB.2.1, hφB.2.2,
        hzA'.1, hzA'.2.1, hzA'.2.2, hzB'.1, hzB'.2.1, hzB'.2.2,
        hw_dec.1.1, hw_dec.1.2, hw_dec.2.1.1, hw_dec.2.1.2, hw_dec.2.2.1, hw_dec.2.2.2]
      ring
    rw [hcancel, map_mul, map_mul, hv2, one_mul, one_mul]
    apply smallSum hUd_pos; intro x _
    rw [map_mul]
    exact (mul_le_mul' (hξ_le x) (hη_le x)).trans_lt (by rw [mul_comm, hab_inv_eq]; exact hUd2_lt)
  -- Bound every non-diagonal pair term in RHS by U_d^2 < U_d, and diagonal error by U_d^3 < U_d!
  let Bterm (x y : I) : K := u x y ^ 3 * ((φ x - φ y) * (w x - w y) + (ψ x - ψ y) * (z x - z y))
  have hB_sym (x y : I) : Bterm x y = Bterm y x := by
    dsimp only [Bterm]; rw [H.E.symm x y]; ring
  have hB_col (x y : I) (hx : x ∈ ({a₁, a₂, a₃} : Finset I)) (hy : y ∈ ({a₁, a₂, a₃} : Finset I)) :
      V.valuation (Bterm x y) < U_d := by
    by_cases hxy : x = y
    · subst hxy; simp [Bterm, H.E.diag, hUd_pos]
    · have hφxy : φ x - φ y = z x - z y := by dsimp only [φ, ξ]; rw [if_pos hx, if_pos hy]; ring
      have hψxy : ψ x - ψ y = -(w x - w y) + 2 * (η x - η y) := by dsimp only [ψ]; ring
      have hrew : Bterm x y = 2 * u x y ^ 3 * (η x - η y) * (z x - z y) := by
        dsimp only [Bterm]; rw [hφxy, hψxy]; ring
      have hu1 : V.valuation (u x y) = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact huA.1
        · exact huA.2.1
        · rw [H.E.symm]; exact huA.1
        · exact (hxy rfl).elim
        · exact huA.2.2
        · rw [H.E.symm]; exact huA.2.1
        · rw [H.E.symm]; exact huA.2.2
        · exact (hxy rfl).elim
      have hz_le : V.valuation (z x - z y) ≤ b⁻¹ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact hz_col_A 0 0
        · exact hz_col_A 0 1
        · exact hz_col_A 0 2
        · exact hz_col_A 1 0
        · exact hz_col_A 1 1
        · exact hz_col_A 1 2
        · exact hz_col_A 2 0
        · exact hz_col_A 2 1
        · exact hz_col_A 2 2
      rw [hrew, map_mul, map_mul, map_mul, map_pow, hv2, hu1, one_pow, one_mul, one_mul]
      exact (mul_le_mul' (V.valuation.map_sub_le (hη_le x) (hη_le y)) hz_le).trans_lt (hab_inv_eq ▸ hUd2_lt)
  have hB_colB (x y : I) (hx : x ∈ ({b₁, b₂, b₃} : Finset I)) (hy : y ∈ ({b₁, b₂, b₃} : Finset I)) :
      V.valuation (Bterm x y) < U_d := by
    by_cases hxy : x = y
    · subst hxy; simp [Bterm, H.E.diag, hUd_pos]
    · have hnx : x ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h hx
      have hny : y ∉ ({a₁, a₂, a₃} : Finset I) := fun h => Finset.disjoint_left.mp G.disj h hy
      have hφxy : φ x - φ y = z x - z y := by dsimp only [φ, ξ]; rw [if_neg hnx, if_neg hny]; ring
      have hψxy : ψ x - ψ y = -(w x - w y) + 2 * (η x - η y) := by dsimp only [ψ]; ring
      have hrew : Bterm x y = 2 * u x y ^ 3 * (η x - η y) * (z x - z y) := by
        dsimp only [Bterm]; rw [hφxy, hψxy]; ring
      have hu1 : V.valuation (u x y) = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact huB.1
        · exact huB.2.1
        · rw [H.E.symm]; exact huB.1
        · exact (hxy rfl).elim
        · exact huB.2.2
        · rw [H.E.symm]; exact huB.2.1
        · rw [H.E.symm]; exact huB.2.2
        · exact (hxy rfl).elim
      have hz_le : V.valuation (z x - z y) ≤ b⁻¹ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact hz_col_B 0 0
        · exact hz_col_B 0 1
        · exact hz_col_B 0 2
        · exact hz_col_B 1 0
        · exact hz_col_B 1 1
        · exact hz_col_B 1 2
        · exact hz_col_B 2 0
        · exact hz_col_B 2 1
        · exact hz_col_B 2 2
      rw [hrew, map_mul, map_mul, map_mul, map_pow, hv2, hu1, one_pow, one_mul, one_mul]
      exact (mul_le_mul' (V.valuation.map_sub_le (hη_le x) (hη_le y)) hz_le).trans_lt (hab_inv_eq ▸ hUd2_lt)
  have hB_row (j : Fin 3) : V.valuation (Bterm (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) < U_d := by
    have hη_diff : η (![a₁, a₂, a₃] j) - η (![b₁, b₂, b₃] j) = w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j) := by
      fin_cases j <;> simp [hη_eq] <;> field_simp [h2ne] <;> ring
    have hψ_diff : ψ (![a₁, a₂, a₃] j) - ψ (![b₁, b₂, b₃] j) = w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j) := by
      dsimp only [ψ]; linear_combination 2 * hη_diff
    have hφ_diff : φ (![a₁, a₂, a₃] j) - φ (![b₁, b₂, b₃] j) =
        -(z (![a₁, a₂, a₃] j) - z (![b₁, b₂, b₃] j)) + 2 * (ξ (![a₁, a₂, a₃] j) - ξ (![b₁, b₂, b₃] j)) := by
      dsimp only [φ]; ring
    have hrew : Bterm (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) =
        2 * u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 *
          (ξ (![a₁, a₂, a₃] j) - ξ (![b₁, b₂, b₃] j)) * (w (![a₁, a₂, a₃] j) - w (![b₁, b₂, b₃] j)) := by
      dsimp only [Bterm]; rw [hφ_diff, hψ_diff]; ring
    have hu1 : V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) = 1 := by fin_cases j <;> simp [huR]
    rw [hrew, map_mul, map_mul, map_mul, map_pow, hv2, hu1, one_pow, one_mul, one_mul, hw_row j]
    exact (mul_le_mul_of_nonneg_right (V.valuation.map_sub_le (hξ_le _) (hξ_le _)) zero_le).trans_lt
      (by rw [mul_comm, hab_inv_eq]; exact hUd2_lt)
  have hB_diag (i j : Fin 3) (hij : i ≠ j) :
      V.valuation (Bterm (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) + 2 * u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j)) < U_d := by
    have hai : ![a₁, a₂, a₃] i ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases i <;> simp
    have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
    have hdist := H.E.dist _ _ (G.ne_ab hai hbj)
    have hrew : Bterm (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) + 2 * u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) =
        2 * u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) ^ 3 *
          ((ξ (![a₁, a₂, a₃] i) - ξ (![b₁, b₂, b₃] j)) * (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) +
           (η (![a₁, a₂, a₃] i) - η (![b₁, b₂, b₃] j)) * (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j))) := by
      dsimp only [Bterm, φ, ψ]
      linear_combination -2 * u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) * hdist
    rw [hrew, map_mul, map_mul, map_pow, hv2, one_mul, hu_diag_eq i j hij]
    have hbr_le : V.valuation ((ξ (![a₁, a₂, a₃] i) - ξ (![b₁, b₂, b₃] j)) * (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) +
        (η (![a₁, a₂, a₃] i) - η (![b₁, b₂, b₃] j)) * (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j))) ≤ 1 := by
      apply V.valuation.map_add_le
      · rw [map_mul, G.hw_cross i j hij]
        exact (mul_le_mul_of_nonneg_right (V.valuation.map_sub_le (hξ_le _) (hξ_le _)) zero_le).trans_eq
          (inv_mul_cancel₀ H.bp.ne')
      · rw [map_mul, G.hzAB _ hai _ hbj]
        exact (mul_le_mul_of_nonneg_right (V.valuation.map_sub_le (hη_le _) (hη_le _)) zero_le).trans_eq
          (inv_mul_cancel₀ H.ap.ne')
    calc U_d ^ 3 * _ ≤ U_d ^ 3 * 1 := mul_le_mul_of_nonneg_left hbr_le zero_le
      _ = U_d ^ 2 * U_d := by rw [mul_one, pow_succ U_d 2]
      _ < 1 * U_d := mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hUd_lt1 (by decide : 2 ≠ 0)) hUd_pos
      _ = U_d := one_mul _
  -- Combine: V(u a₁ b₂ + u a₂ b₁ + u a₂ b₃ + u a₃ b₂ + u a₃ b₁ + u a₁ b₃) < U_d!
  have hdiag_sum_lt : V.valuation ((u a₁ b₂ + u a₂ b₁) + (u a₂ b₃ + u a₃ b₂) + (u a₃ b₁ + u a₁ b₃)) < U_d := by
    have h4 : (4 : K) * ((u a₁ b₂ + u a₂ b₁) + (u a₂ b₃ + u a₃ b₂) + (u a₃ b₁ + u a₁ b₃)) =
        -(2 * ∑ x : I, (φ x * w x + ψ x * z x)) +
        (∑ x ∈ ({a₁, a₂, a₃} : Finset I), ∑ y ∈ ({a₁, a₂, a₃} : Finset I), Bterm x y) +
        (∑ x ∈ ({b₁, b₂, b₃} : Finset I), ∑ y ∈ ({b₁, b₂, b₃} : Finset I), Bterm x y) +
        2 * (Bterm a₁ b₁ + Bterm a₂ b₂ + Bterm a₃ b₃) +
        2 * ((Bterm a₁ b₂ + 2 * u a₁ b₂) + (Bterm a₂ b₁ + 2 * u a₂ b₁) +
             (Bterm a₂ b₃ + 2 * u a₂ b₃) + (Bterm a₃ b₂ + 2 * u a₃ b₂) +
             (Bterm a₃ b₁ + 2 * u a₃ b₁) + (Bterm a₁ b₃ + 2 * u a₁ b₃)) := by
      have hB_tot : ∑ x : I, ∑ y : I, u x y ^ 3 * ((φ x - φ y) * (w x - w y) + (ψ x - ψ y) * (z x - z y)) =
          ∑ x : I, ∑ y : I, Bterm x y := rfl
      rw [hmain_id, hB_tot]
      have hsplit : ∑ x : I, ∑ y : I, Bterm x y =
          (∑ x ∈ ({a₁, a₂, a₃} : Finset I), ∑ y ∈ ({a₁, a₂, a₃} : Finset I), Bterm x y) +
          (∑ x ∈ ({b₁, b₂, b₃} : Finset I), ∑ y ∈ ({b₁, b₂, b₃} : Finset I), Bterm x y) +
          2 * (Bterm a₁ b₁ + Bterm a₂ b₂ + Bterm a₃ b₃ +
               Bterm a₁ b₂ + Bterm a₂ b₁ + Bterm a₂ b₃ + Bterm a₃ b₂ + Bterm a₃ b₁ + Bterm a₁ b₃) := by
        rw [G.sum_univ]; simp_rw [G.sum_univ]
        have ha1 : a₁ ∉ ({a₂, a₃} : Finset I) := by simp [G.a12, G.a13]
        have hb1 : b₁ ∉ ({b₂, b₃} : Finset I) := by simp [G.b12, G.b13]
        simp_rw [Finset.sum_insert ha1, Finset.sum_pair G.a23,
          Finset.sum_insert hb1, Finset.sum_pair G.b23]
        rw [hB_sym b₁ a₁, hB_sym b₂ a₂, hB_sym b₃ a₃, hB_sym b₂ a₁, hB_sym b₁ a₂,
          hB_sym b₃ a₂, hB_sym b₂ a₃, hB_sym b₁ a₃, hB_sym b₃ a₁]
        ring
      rw [hsplit]; ring
    have hv4 : V.valuation (4 : K) = 1 := by rw [← map_ofNat constC 4]; exact const_unit H.hv 4 (by norm_num)
    have hlt4 : V.valuation ((4 : K) * ((u a₁ b₂ + u a₂ b₁) + (u a₂ b₃ + u a₃ b₂) + (u a₃ b₁ + u a₁ b₃))) < U_d := by
      rw [h4]
      refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_) ?_) ?_
      · rw [V.valuation.map_neg]; exact hLHS_lt
      · exact smallSum hUd_pos fun x hx => smallSum hUd_pos fun y hy => hB_col x y hx hy
      · exact smallSum hUd_pos fun x hx => smallSum hUd_pos fun y hy => hB_colB x y hx hy
      · rw [map_mul, hv2, one_mul]
        exact V.valuation.map_add_lt (V.valuation.map_add_lt (hB_row 0) (hB_row 1)) (hB_row 2)
      · rw [map_mul, hv2, one_mul]
        exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
          (V.valuation.map_add_lt (V.valuation.map_add_lt
            (hB_diag 0 1 (by decide)) (hB_diag 1 0 (by decide)))
            (hB_diag 1 2 (by decide))) (hB_diag 2 1 (by decide)))
            (hB_diag 2 0 (by decide))) (hB_diag 0 2 (by decide))
    rwa [map_mul, hv4, one_mul] at hlt4
  -- Divide by u a₁ b₂ and extract p₁, p₂ ∈ ℂ via the polynomial P(0) = 1 ≠ 0!
  have hu12_ne : u a₁ b₂ ≠ 0 := V.valuation.pos_iff.mp hUd_pos
  have hw12_val : V.valuation (w a₁ - w a₂) = b := G.hwA a₁ (by simp) a₂ (by simp) G.a12
  have hw12_ne : w a₁ - w a₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12_val.symm)
  let mkq (i j : Fin 3) (hij : i ≠ j) : V :=
    ⟨u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) / u a₁ b₂,
      (V.valuation_le_one_iff _).mp (by rw [V.valuation.map_div, hu_diag_eq i j hij, div_self hUd_pos.ne'])⟩
  let q12 := residue V (mkq 0 1 (by decide))
  let q21 := residue V (mkq 1 0 (by decide))
  let q23 := residue V (mkq 1 2 (by decide))
  let q32 := residue V (mkq 2 1 (by decide))
  let q31 := residue V (mkq 2 0 (by decide))
  let q13 := residue V (mkq 0 2 (by decide))
  let p1V : V := ⟨(w a₂ - w a₃) / (w a₁ - w a₂), (V.valuation_le_one_iff _).mp (by
    rw [V.valuation.map_div, G.hwA a₂ (by simp) a₃ (by simp) G.a23, hw12_val, div_self H.bp.ne'])⟩
  let p2V : V := ⟨(w a₃ - w a₁) / (w a₁ - w a₂), (V.valuation_le_one_iff _).mp (by
    rw [V.valuation.map_div, G.hwA a₃ (by simp) a₁ (by simp) G.a13.symm, hw12_val, div_self H.bp.ne'])⟩
  let rp1 := residue V p1V
  let rp2 := residue V p2V
  have hrp_sum : rp1 + rp2 + 1 = 0 := by
    have hV : p1V + p2V + 1 = 0 := Subtype.ext (by
      change (w a₂ - w a₃) / (w a₁ - w a₂) + (w a₃ - w a₁) / (w a₁ - w a₂) + 1 = 0
      field_simp [hw12_ne]; ring)
    simpa only [map_add, map_one, map_zero] using congrArg (residue V) hV
  have hrp1_ne : rp1 ≠ 0 := fun h0 => by
    have hlt := (res_zero p1V).mp h0
    change V.valuation ((w a₂ - w a₃) / (w a₁ - w a₂)) < 1 at hlt
    rw [V.valuation.map_div, G.hwA a₂ (by simp) a₃ (by simp) G.a23, hw12_val, div_self H.bp.ne'] at hlt
    exact lt_irrefl 1 hlt
  have hrp2_ne : rp2 ≠ 0 := fun h0 => by
    have hlt := (res_zero p2V).mp h0
    change V.valuation ((w a₃ - w a₁) / (w a₁ - w a₂)) < 1 at hlt
    rw [V.valuation.map_div, G.hwA a₃ (by simp) a₁ (by simp) G.a13.symm, hw12_val, div_self H.bp.ne'] at hlt
    exact lt_irrefl 1 hlt
  -- Squares of q_{ij} in ResidueField V!
  have hq_sq (i j : Fin 3) (hij : i ≠ j) (pV : V)
      (hpw : V.valuation ((w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) / (w a₁ - w a₂) - (pV : K)) < 1) :
      residue V (mkq i j hij) ^ 2 * residue V pV = 1 := by
    have hV : V.valuation ((mkq i j hij : K) ^ 2 * (pV : K) - 1) < 1 := by
      have hai : ![a₁, a₂, a₃] i ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases i <;> simp
      have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
      have hd_ij := H.E.dist _ _ (G.ne_ab hai hbj)
      have hd_12 := H.E.dist a₁ b₂ (G.ne_ab (by simp) (by simp))
      have hz12_ne : z a₁ - z b₂ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (G.hzAB a₁ (by simp) b₂ (by simp)).symm)
      have hzij_ne : z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j) ≠ 0 :=
        V.valuation.pos_iff.mp (H.ap.trans_eq (G.hzAB _ hai _ hbj).symm)
      have hwij_ne : w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j) ≠ 0 :=
        V.valuation.pos_iff.mp (H.bp.trans_eq (G.hw_cross i j hij).symm)
      have hrat_u : (mkq i j hij : K) ^ 2 =
          ((z a₁ - z b₂) / (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j))) *
          ((w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j))) := by
        change (u (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) / u a₁ b₂) ^ 2 = _
        rw [div_pow]
        field_simp [hu12_ne, hzij_ne, hwij_ne]
        linear_combination hd_ij - hd_12
      have hz_close1 : V.valuation ((z a₁ - z b₂) / (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j)) - 1) < 1 := by
        rw [show (z a₁ - z b₂) / (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j)) - 1 =
            ((z a₁ - z (![a₁, a₂, a₃] i)) - (z b₂ - z (![b₁, b₂, b₃] j))) / (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j)) by
              field_simp [hzij_ne]; ring,
          V.valuation.map_div, G.hzAB _ hai _ hbj, div_lt_one₀ H.ap]
        exact V.valuation.map_sub_lt (G.hzA a₁ (by simp) _ hai) (G.hzB b₂ (by simp) _ hbj)
      have hw12_cl : V.valuation ((w a₁ - w b₂) / (w a₁ - w a₂) - 1) < 1 := by
        rw [show (w a₁ - w b₂) / (w a₁ - w a₂) - 1 = (w a₂ - w b₂) / (w a₁ - w a₂) by field_simp [hw12_ne]; ring,
          V.valuation.map_div, hw12_val, div_lt_one₀ H.bp]
        exact G.hw2
      have hdiv_w : V.valuation ((w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) * (pV : K) - 1) < 1 := by
        have hrew : (w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) * (pV : K) - 1 =
            ((w a₁ - w b₂) / (w a₁ - w a₂) - 1) *
              (((w a₁ - w a₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j))) * (pV : K)) -
            ((w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) / (w a₁ - w a₂) - (pV : K)) *
              ((w a₁ - w a₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j))) := by
          field_simp [hw12_ne, hwij_ne]; ring
        have hw_u2 : V.valuation ((w a₁ - w a₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j))) = 1 := by
          rw [V.valuation.map_div, hw12_val, G.hw_cross i j hij, div_self H.bp.ne']
        rw [hrew]
        apply V.valuation.map_sub_lt
        · rw [map_mul, map_mul, hw_u2, one_mul]
          exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr pV.property)).trans_lt hw12_cl
        · rw [map_mul, hw_u2, mul_one]; exact hpw
      rw [hrat_u, mul_assoc]
      have hrew : ((z a₁ - z b₂) / (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j))) *
          ((w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) * (pV : K)) - 1 =
          ((z a₁ - z b₂) / (z (![a₁, a₂, a₃] i) - z (![b₁, b₂, b₃] j)) - 1) *
            ((w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) * (pV : K)) +
          ((w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) * (pV : K) - 1) := by ring
      rw [hrew]
      apply V.valuation.map_add_lt _ hdiv_w
      have hbd : V.valuation ((w a₁ - w b₂) / (w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) * (pV : K)) ≤ 1 := by
        rw [map_mul, V.valuation.map_div,
          (show V.valuation (w a₁ - w b₂) = b from G.hw_cross 0 1 (by decide)),
          G.hw_cross i j hij, div_self H.bp.ne', one_mul]
        exact (V.valuation_le_one_iff _).mpr pV.property
      rw [map_mul]; exact (mul_le_of_le_one_right zero_le hbd).trans_lt hz_close1
    exact sub_eq_zero.mp (by rw [← map_pow, ← map_mul, ← map_one (residue V), ← map_sub, res_zero]; exact hV)
  have hpw_cl (i j : Fin 3) (h : V.valuation ((w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) -
      (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j))) < b) :
      V.valuation ((w (![a₁, a₂, a₃] i) - w (![b₁, b₂, b₃] j)) / (w a₁ - w a₂) -
        (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) / (w a₁ - w a₂)) < 1 := by
    rw [← sub_div, V.valuation.map_div, hw12_val, div_lt_one₀ H.bp]; exact h
  have hq12_sq : q12 ^ 2 = 1 := by
    have := hq_sq 0 1 (by decide) 1 (by
      have h := hpw_cl 0 1 (by
        change V.valuation (w a₁ - w b₂ - (w a₁ - w a₂)) < b
        rw [show w a₁ - w b₂ - (w a₁ - w a₂) = w a₂ - w b₂ by ring]; exact G.hw2)
      change V.valuation ((w a₁ - w b₂) / (w a₁ - w a₂) - (w a₁ - w a₂) / (w a₁ - w a₂)) < 1 at h
      rwa [div_self hw12_ne] at h)
    simpa only [map_one, mul_one] using this
  have hq21_sq : q21 ^ 2 = -1 := by
    have := hq_sq 1 0 (by decide) (-1) (by
      have h := hpw_cl 1 0 (by
        change V.valuation (w a₂ - w b₁ - (w a₂ - w a₁)) < b
        rw [show w a₂ - w b₁ - (w a₂ - w a₁) = w a₁ - w b₁ by ring]; exact G.hw1)
      change V.valuation ((w a₂ - w b₁) / (w a₁ - w a₂) - (w a₂ - w a₁) / (w a₁ - w a₂)) < 1 at h
      have hneg : (w a₂ - w a₁) / (w a₁ - w a₂) = -1 := by field_simp [hw12_ne]; ring
      change V.valuation ((w a₂ - w b₁) / (w a₁ - w a₂) - ((-1 : V) : K)) < 1
      rw [Subring.coe_neg, OneMemClass.coe_one, ← hneg]; exact h)
    simp only [map_neg, map_one, mul_neg, mul_one] at this; linear_combination -this
  have hq23_sq : q23 ^ 2 * rp1 = 1 :=
    hq_sq 1 2 (by decide) p1V (hpw_cl 1 2 (by
      change V.valuation (w a₂ - w b₃ - (w a₂ - w a₃)) < b
      rw [show w a₂ - w b₃ - (w a₂ - w a₃) = w a₃ - w b₃ by ring]; exact G.hw3))
  have hq32_sq : q32 ^ 2 * rp1 = -1 := by
    have := hq_sq 2 1 (by decide) (-p1V) (by
      have h := hpw_cl 2 1 (by
        change V.valuation (w a₃ - w b₂ - (w a₃ - w a₂)) < b
        rw [show w a₃ - w b₂ - (w a₃ - w a₂) = w a₂ - w b₂ by ring]; exact G.hw2)
      change V.valuation ((w a₃ - w b₂) / (w a₁ - w a₂) - (w a₃ - w a₂) / (w a₁ - w a₂)) < 1 at h
      have hneg : (w a₃ - w a₂) / (w a₁ - w a₂) = -(p1V : K) := by
        change _ = -((w a₂ - w a₃) / (w a₁ - w a₂)); ring
      change V.valuation ((w a₃ - w b₂) / (w a₁ - w a₂) - ((-p1V : V) : K)) < 1
      rw [Subring.coe_neg, ← hneg]; exact h)
    simp only [map_neg, mul_neg] at this; linear_combination -this
  have hq31_sq : q31 ^ 2 * rp2 = 1 :=
    hq_sq 2 0 (by decide) p2V (hpw_cl 2 0 (by
      change V.valuation (w a₃ - w b₁ - (w a₃ - w a₁)) < b
      rw [show w a₃ - w b₁ - (w a₃ - w a₁) = w a₁ - w b₁ by ring]; exact G.hw1))
  have hq13_sq : q13 ^ 2 * rp2 = -1 := by
    have := hq_sq 0 2 (by decide) (-p2V) (by
      have h := hpw_cl 0 2 (by
        change V.valuation (w a₁ - w b₃ - (w a₁ - w a₃)) < b
        rw [show w a₁ - w b₃ - (w a₁ - w a₃) = w a₃ - w b₃ by ring]; exact G.hw3)
      change V.valuation ((w a₁ - w b₃) / (w a₁ - w a₂) - (w a₁ - w a₃) / (w a₁ - w a₂)) < 1 at h
      have hneg : (w a₁ - w a₃) / (w a₁ - w a₂) = -(p2V : K) := by
        change _ = -((w a₃ - w a₁) / (w a₁ - w a₂)); ring
      change V.valuation ((w a₁ - w b₃) / (w a₁ - w a₂) - ((-p2V : V) : K)) < 1
      rw [Subring.coe_neg, ← hneg]; exact h)
    simp only [map_neg, mul_neg] at this; linear_combination -this
  have hq_sum : (q12 + q21) + (q23 + q32) + (q31 + q13) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add, res_zero]
    change V.valuation (((u a₁ b₂ / u a₁ b₂ + u a₂ b₁ / u a₁ b₂) + (u a₂ b₃ / u a₁ b₂ + u a₃ b₂ / u a₁ b₂)) +
      (u a₃ b₁ / u a₁ b₂ + u a₁ b₃ / u a₁ b₂)) < 1
    rw [show ((u a₁ b₂ / u a₁ b₂ + u a₂ b₁ / u a₁ b₂) + (u a₂ b₃ / u a₁ b₂ + u a₃ b₂ / u a₁ b₂)) +
        (u a₃ b₁ / u a₁ b₂ + u a₁ b₃ / u a₁ b₂) =
        ((u a₁ b₂ + u a₂ b₁) + (u a₂ b₃ + u a₃ b₂) + (u a₃ b₁ + u a₁ b₃)) / u a₁ b₂ by ring,
      V.valuation.map_div, div_lt_one₀ hUd_pos]
    exact hdiag_sum_lt
  -- Each pair sum (q + q') has (q + q')^2 = ± (2 i) / p!
  let iR : ResidueField V := baseMap H.hv Complex.I
  have hiR_sq : iR ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hiR_ne : iR ≠ 0 := (map_ne_zero (baseMap H.hv)).mpr Complex.I_ne_zero
  have h2R_ne : (2 : ResidueField V) ≠ 0 := by
    rw [show (2 : ResidueField V) = baseMap H.hv 2 from rfl]; exact (map_ne_zero (baseMap H.hv)).mpr (by norm_num)
  have hpair_sq (x y p : ResidueField V) (hp : p ≠ 0) (hx : x ^ 2 * p = 1) (hy : y ^ 2 * p = -1) :
      (x + y) ^ 2 * p = 2 * iR ∨ (x + y) ^ 2 * p = -(2 * iR) := by
    have hxy_sq : (y - iR * x) * (y + iR * x) = 0 := by
      have : ((y - iR * x) * (y + iR * x)) * p = 0 := by
        calc ((y - iR * x) * (y + iR * x)) * p = y ^ 2 * p - iR ^ 2 * (x ^ 2 * p) := by ring
          _ = -1 - (-1) * 1 := by rw [hy, hiR_sq, hx]
          _ = 0 := by ring
      exact (mul_eq_zero.mp this).resolve_right hp
    rcases mul_eq_zero.mp hxy_sq with h1 | h1
    · left; have hy' : y = iR * x := sub_eq_zero.mp h1
      rw [hy']; calc (x + iR * x) ^ 2 * p = (1 + 2 * iR + iR ^ 2) * (x ^ 2 * p) := by ring
        _ = 2 * iR := by rw [hiR_sq, hx]; ring
    · right; have hy' : y = -(iR * x) := eq_neg_of_add_eq_zero_left h1
      rw [hy']; calc (x + -(iR * x)) ^ 2 * p = (1 - 2 * iR + iR ^ 2) * (x ^ 2 * p) := by ring
        _ = -(2 * iR) := by rw [hiR_sq, hx]; ring
  have hs3 : (q12 + q21) ^ 2 = 2 * iR ∨ (q12 + q21) ^ 2 = -(2 * iR) := by
    simpa only [mul_one] using hpair_sq q12 q21 1 one_ne_zero (by simpa using hq12_sq) (by simpa using hq21_sq)
  have hs1 := hpair_sq q23 q32 rp1 hrp1_ne hq23_sq hq32_sq
  have hs2 := hpair_sq q31 q13 rp2 hrp2_ne hq31_sq hq13_sq
  have hq12_21_ne : q12 + q21 ≠ 0 := fun e => by
    rw [e, zero_pow (by decide : 2 ≠ 0)] at hs3
    rcases hs3 with h | h
    · exact mul_ne_zero h2R_ne hiR_ne h.symm
    · exact neg_ne_zero.mpr (mul_ne_zero h2R_ne hiR_ne) h.symm
  let α : ResidueField V := (q23 + q32) / (q12 + q21)
  let β : ResidueField V := (q31 + q13) / (q12 + q21)
  have hαβ_sum : α + β + 1 = 0 := by
    dsimp only [α, β]; field_simp [hq12_21_ne]; linear_combination hq_sum
  have hα_sq : ∃ ε₁ : ℂ, (ε₁ = 1 ∨ ε₁ = -1) ∧ α ^ 2 * rp1 = baseMap H.hv ε₁ := by
    rcases hs1 with h1 | h1 <;> rcases hs3 with h3 | h3
    · refine ⟨1, .inl rfl, ?_⟩; dsimp only [α]; rw [div_pow, h3, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h2R_ne hiR_ne)]; linear_combination h1
    · refine ⟨-1, .inr rfl, ?_⟩; dsimp only [α]; rw [div_pow, h3, map_neg, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2R_ne hiR_ne))]; linear_combination h1
    · refine ⟨-1, .inr rfl, ?_⟩; dsimp only [α]; rw [div_pow, h3, map_neg, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h2R_ne hiR_ne)]; linear_combination h1
    · refine ⟨1, .inl rfl, ?_⟩; dsimp only [α]; rw [div_pow, h3, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2R_ne hiR_ne))]; linear_combination h1
  have hβ_sq : ∃ ε₂ : ℂ, (ε₂ = 1 ∨ ε₂ = -1) ∧ β ^ 2 * rp2 = baseMap H.hv ε₂ := by
    rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3
    · refine ⟨1, .inl rfl, ?_⟩; dsimp only [β]; rw [div_pow, h3, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h2R_ne hiR_ne)]; linear_combination h2
    · refine ⟨-1, .inr rfl, ?_⟩; dsimp only [β]; rw [div_pow, h3, map_neg, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2R_ne hiR_ne))]; linear_combination h2
    · refine ⟨-1, .inr rfl, ?_⟩; dsimp only [β]; rw [div_pow, h3, map_neg, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h2R_ne hiR_ne)]; linear_combination h2
    · refine ⟨1, .inl rfl, ?_⟩; dsimp only [β]; rw [div_pow, h3, map_one]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2R_ne hiR_ne))]; linear_combination h2
  obtain ⟨ε₁, hε₁, hα2⟩ := hα_sq
  obtain ⟨ε₂, hε₂, hβ2⟩ := hβ_sq
  -- Polynomial P(X) = (ε₁ (1 + X) + ε₂ X - X (1 + X))^2 + 4 ε₂ X^2 (1 + X) has P(0) = 1 ≠ 0!
  let P : Polynomial ℂ :=
    (Polynomial.C ε₁ * (1 + Polynomial.X) + Polynomial.C ε₂ * Polynomial.X - Polynomial.X * (1 + Polynomial.X)) ^ 2 +
    4 * Polynomial.C ε₂ * Polynomial.X ^ 2 * (1 + Polynomial.X)
  have hP_ne : P ≠ 0 := by
    intro h0; have h := congrArg (Polynomial.eval 0) h0
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_zero, add_zero, mul_one, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h
    rcases hε₁ with rfl | rfl <;> norm_num at h
  have hP_zero : P.eval₂ (baseMap H.hv) rp1 = 0 := by
    have hrp2_eq : rp2 = -(1 + rp1) := by linear_combination hrp_sum
    have hαβ : (α ^ 2 - β ^ 2 - 1) ^ 2 = 4 * β ^ 2 := by
      have h1 : α = -(β + 1) := by linear_combination hαβ_sum
      rw [h1]; ring
    have hmul := congrArg (· * (rp1 ^ 2 * (1 + rp1) ^ 2)) hαβ
    have hLHS_rew : (α ^ 2 - β ^ 2 - 1) ^ 2 * (rp1 ^ 2 * (1 + rp1) ^ 2) =
        (baseMap H.hv ε₁ * (1 + rp1) + baseMap H.hv ε₂ * rp1 - rp1 * (1 + rp1)) ^ 2 := by
      have h1 : (α ^ 2 - β ^ 2 - 1) * (rp1 * (1 + rp1)) =
          baseMap H.hv ε₁ * (1 + rp1) + baseMap H.hv ε₂ * rp1 - rp1 * (1 + rp1) := by
        rw [hrp2_eq] at hβ2
        linear_combination (1 + rp1) * hα2 + rp1 * hβ2
      calc (α ^ 2 - β ^ 2 - 1) ^ 2 * (rp1 ^ 2 * (1 + rp1) ^ 2)
          = ((α ^ 2 - β ^ 2 - 1) * (rp1 * (1 + rp1))) ^ 2 := by ring
        _ = _ := by rw [h1]
    have hRHS_rew : 4 * β ^ 2 * (rp1 ^ 2 * (1 + rp1) ^ 2) = -(4 * baseMap H.hv ε₂ * rp1 ^ 2 * (1 + rp1)) := by
      rw [hrp2_eq] at hβ2
      linear_combination -4 * rp1 ^ 2 * (1 + rp1) * hβ2
    rw [hLHS_rew, hRHS_rew] at hmul
    simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one,
      Polynomial.eval₂_ofNat]
    linear_combination hmul
  obtain ⟨p₁, hp1_res, _⟩ := mem_baseMap_of_eval₂_eq_zero H.hv hP_ne hP_zero
  let p₂ : ℂ := -(1 + p₁)
  have hp2_res : rp2 = baseMap H.hv p₂ := by
    have : rp2 = -(1 + rp1) := by linear_combination hrp_sum
    rw [this, hp1_res]; simp [p₂]
  have hp1_ne : p₁ ≠ 0 := fun e => hrp1_ne (by rw [hp1_res, e, map_zero])
  have hp2_ne : p₂ ≠ 0 := fun e => hrp2_ne (by rw [hp2_res, e, map_zero])
  have hp_sum : p₁ + p₂ + 1 = 0 := by dsimp only [p₂]; ring
  have hLp1 : Lead V ((w a₂ - w a₃) / (w a₁ - w a₂)) p₁ := lead_of_residue_eq_baseMap H.hv hp1_res
  have hLp2 : Lead V ((w a₃ - w a₁) / (w a₁ - w a₂)) p₂ := lead_of_residue_eq_baseMap H.hv hp2_res
  -- Extract complex α₀, β₀ with α₀ + β₀ + 1 = 0, ‖α₀‖ = 1/√‖p₁‖, ‖β₀‖ = 1/√‖p₂‖!
  have hα_inC : ∃ α₀ : ℂ, α = baseMap H.hv α₀ ∧ α₀ ^ 2 = ε₁ / p₁ := by
    have hpoly : (Polynomial.X ^ 2 - Polynomial.C (ε₁ / p₁)).eval₂ (baseMap H.hv) α = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_div₀]
      apply mul_right_cancel₀ ((map_ne_zero (baseMap H.hv)).mpr hp1_ne)
      rw [sub_mul, div_mul_cancel₀ _ ((map_ne_zero (baseMap H.hv)).mpr hp1_ne), zero_mul, ← hp1_res]
      exact sub_eq_zero.mpr hα2
    have hne : (Polynomial.X ^ 2 - Polynomial.C (ε₁ / p₁) : Polynomial ℂ) ≠ 0 := by
      intro h; have := congrArg (fun q => q.coeff 2) h; simp at this
    obtain ⟨α₀, hα₀, _⟩ := mem_baseMap_of_eval₂_eq_zero H.hv hne hpoly
    refine ⟨α₀, hα₀, (baseMap H.hv).injective ?_⟩
    rw [map_pow, ← hα₀, map_div₀]
    apply mul_right_cancel₀ ((map_ne_zero (baseMap H.hv)).mpr hp1_ne)
    rw [div_mul_cancel₀ _ ((map_ne_zero (baseMap H.hv)).mpr hp1_ne), ← hp1_res]; exact hα2
  have hβ_inC : ∃ β₀ : ℂ, β = baseMap H.hv β₀ ∧ β₀ ^ 2 = ε₂ / p₂ := by
    have hpoly : (Polynomial.X ^ 2 - Polynomial.C (ε₂ / p₂)).eval₂ (baseMap H.hv) β = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_div₀]
      apply mul_right_cancel₀ ((map_ne_zero (baseMap H.hv)).mpr hp2_ne)
      rw [sub_mul, div_mul_cancel₀ _ ((map_ne_zero (baseMap H.hv)).mpr hp2_ne), zero_mul, ← hp2_res]
      exact sub_eq_zero.mpr hβ2
    have hne : (Polynomial.X ^ 2 - Polynomial.C (ε₂ / p₂) : Polynomial ℂ) ≠ 0 := by
      intro h; have := congrArg (fun q => q.coeff 2) h; simp at this
    obtain ⟨β₀, hβ₀, _⟩ := mem_baseMap_of_eval₂_eq_zero H.hv hne hpoly
    refine ⟨β₀, hβ₀, (baseMap H.hv).injective ?_⟩
    rw [map_pow, ← hβ₀, map_div₀]
    apply mul_right_cancel₀ ((map_ne_zero (baseMap H.hv)).mpr hp2_ne)
    rw [div_mul_cancel₀ _ ((map_ne_zero (baseMap H.hv)).mpr hp2_ne), ← hp2_res]; exact hβ2
  obtain ⟨α₀, hα₀, hα0_sq⟩ := hα_inC
  obtain ⟨β₀, hβ₀, hβ0_sq⟩ := hβ_inC
  have hsum0 : α₀ + β₀ + 1 = 0 := (baseMap H.hv).injective (by
    rw [map_add, map_add, map_one, map_zero, ← hα₀, ← hβ₀]; exact hαβ_sum)
  have hnα : ‖α₀‖ = 1 / Real.sqrt ‖p₁‖ := by
    have hsq : ‖α₀‖ ^ 2 = (1 / Real.sqrt ‖p₁‖) ^ 2 := by
      rw [← norm_pow, hα0_sq, norm_div, div_pow, one_pow, Real.sq_sqrt (norm_nonneg p₁)]
      rcases hε₁ with rfl | rfl <;> simp
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp hsq
  have hnβ : ‖β₀‖ = 1 / Real.sqrt ‖p₂‖ := by
    have hsq : ‖β₀‖ ^ 2 = (1 / Real.sqrt ‖p₂‖) ^ 2 := by
      rw [← norm_pow, hβ0_sq, norm_div, div_pow, one_pow, Real.sq_sqrt (norm_nonneg p₂)]
      rcases hε₂ with rfl | rfl <;> simp
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp hsq
  have hn1 : (1 : ℝ) = 1 / Real.sqrt ‖(1 : ℂ)‖ := by simp
  refine ⟨p₁, p₂, hp1_ne, hp2_ne, hp_sum, hLp1, hLp2, ?_, ?_, ?_⟩
  · rw [← hnα, ← hnβ, ← hn1, show α₀ = -(β₀ + 1) by linear_combination hsum0, norm_neg]
    simpa only [norm_one] using norm_add_le β₀ (1 : ℂ)
  · rw [← hnα, ← hnβ, ← hn1, show β₀ = -(α₀ + 1) by linear_combination hsum0, norm_neg]
    simpa only [norm_one] using norm_add_le α₀ (1 : ℂ)
  · rw [← hnα, ← hnβ, ← hn1, show (1 : ℝ) = ‖(1 : ℂ)‖ by simp,
      show (1 : ℂ) = -(α₀ + β₀) by linear_combination hsum0, norm_neg]
    exact norm_add_le α₀ β₀

/-- Main Theorem 1: No two active `z`-triples at `μ = 1` can share all three `w`-fibres
(closes `parallel_three_fibres` in `ActiveTriples.disrupted_forces_large_active_ge_one` at `μ = 1`). -/
theorem equal_parallel_three_fibres_impossible {d : V.ValueGroup} {i₁ j₁ : I}
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (gz : Global V z a) (gw : Global V w b)
    {U₁ U₂ : Finset I}
    (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hU₂ : ActiveGroup V z w b (delta d b) U₂)
    (hdisj : Disjoint U₁ U₂) (huniv : U₁ ∪ U₂ = Finset.univ)
    (hc1 : U₁.card = 3) (hc2 : U₂.card = 3)
    (hmatch : ∀ r ∈ U₁, ∃ s ∈ U₂, V.valuation (w r - w s) < b) : False := by
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hcard1⟩ := Finset.card_eq_three.mp hc1
  obtain ⟨b₁, hb1, hw1⟩ := hmatch a₁ (by rw [hcard1]; simp)
  obtain ⟨b₂, hb2, hw2⟩ := hmatch a₂ (by rw [hcard1]; simp)
  obtain ⟨b₃, hb3, hw3⟩ := hmatch a₃ (by rw [hcard1]; simp)
  have hsep_b : ∀ {x y bx by' : I}, x ∈ U₁ → y ∈ U₁ → x ≠ y →
      V.valuation (w x - w bx) < b → V.valuation (w y - w by') < b → bx ≠ by' := by
    intro x y bx by' hx hy xy h1 h2 heq; subst by'
    rw [V.valuation.map_sub_swap (w y) (w bx)] at h2
    exact (V.valuation.map_add_lt h1 h2).ne
      (by rw [sub_add_sub_cancel]; exact no_duplicate_in_active M H le_rfl gz gw hU₁ hx hy xy)
  have hb12 : b₁ ≠ b₂ := hsep_b (by rw [hcard1]; simp) (by rw [hcard1]; simp) ha12 hw1 hw2
  have hb13 : b₁ ≠ b₃ := hsep_b (by rw [hcard1]; simp) (by rw [hcard1]; simp) ha13 hw1 hw3
  have hb23 : b₂ ≠ b₃ := hsep_b (by rw [hcard1]; simp) (by rw [hcard1]; simp) ha23 hw2 hw3
  have hcard2 : U₂ = {b₁, b₂, b₃} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hb12, hb13]), Finset.card_pair hb23, hc2])).symm
  have hδa : delta d b < a := delta_lt_a H M.large
  have hG : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃ :=
    ⟨ha12, ha13, ha23, hb12, hb13, hb23, hcard1 ▸ hcard2 ▸ hdisj, hcard1 ▸ hcard2 ▸ huniv,
     fun x hx y hy => (hU₁.close (hcard1.symm ▸ hx) (hcard1.symm ▸ hy)).trans_lt hδa,
     fun x hx y hy => (hU₂.close (hcard2.symm ▸ hx) (hcard2.symm ▸ hy)).trans_lt hδa,
     fun x hx y hy => by
       by_contra hne
       have hlt := (V.valuation.map_sub_le (gz x) (gz y)).lt_of_ne hne
       have heq := single_active_per_z_fibre M H le_rfl gz gw hU₁ hU₂ (hcard1.symm ▸ hx) (hcard2.symm ▸ hy) hlt
       exact Finset.disjoint_left.mp hdisj (hcard1.symm ▸ hx) (heq ▸ (hcard1.symm ▸ hx)),
     hw1, hw2, hw3,
     fun x hx y hy hxy => no_duplicate_in_active M H le_rfl gz gw hU₁ (hcard1.symm ▸ hx) (hcard1.symm ▸ hy) hxy⟩
  have hu12 : V.valuation (u a₁ a₂) = d :=
    (M.w_force_eq_peak_of_z_le_delta H (hG.hwA a₁ (by simp) a₂ (by simp) ha12)
      (hU₁.close (by rw [hcard1]; simp) (by rw [hcard1]; simp))).1
  exact hG.collapsing_col_impossible H hc strict gz gw (M.large.trans_eq hu12.symm |>.trans (le_max_left _ _))

/-- Main Theorem 2: No equal-mass 2×3 complete grid with all six corners (`AllSix`) can exist! -/
theorem equal_quiet_grid_impossible {a₁ a₂ a₃ b₁ b₂ b₃ : I}
    (G : EqualGridData V z w a b a₁ a₂ a₃ b₁ b₂ b₃)
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (hall : AllSix V z w a b) : False := by
  have ⟨hK1, hK2, hK3⟩ := G.K_le_one H hc gz gw
  have hKr : ∀ j : Fin 3, V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) ≤ 1 := fun j => by
    fin_cases j <;> simp [hK1, hK2, hK3]
  set L_A := max (V.valuation (u a₁ a₂)) (max (V.valuation (u a₁ a₃)) (V.valuation (u a₂ a₃)))
  set L_B := max (V.valuation (u b₁ b₂)) (max (V.valuation (u b₁ b₃)) (V.valuation (u b₂ b₃)))
  have hLA_lt : L_A < a * b := by
    by_contra! hge; exact G.collapsing_col_impossible H hc strict gz gw hge
  have hLB_lt : L_B < a * b := by
    by_contra! hge; exact G.flip.collapsing_col_impossible H hc strict gz gw hge
  -- All 3 row edges satisfy Lead V (u a_j b_j ^ 3) (1 / 2) (hence V(u a_j b_j) = 1)!
  have ⟨hza, _, hz_add⟩ := G.z_center H
  have hrow_cube (j : Fin 3) : Lead V (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3) (1 / 2 : ℂ) := by
    have haj : ![a₁, a₂, a₃] j ∈ ({a₁, a₂, a₃} : Finset I) := by fin_cases j <;> simp
    have hbj : ![b₁, b₂, b₃] j ∈ ({b₁, b₂, b₃} : Finset I) := by fin_cases j <;> simp
    have htot := H.E.left.2 (![a₁, a₂, a₃] j); rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
    have h2z_val : V.valuation (2 * z (![a₁, a₂, a₃] j)) = a := by
      rw [map_mul, val_two H.hv, one_mul, hza _ haj]
    have h2z_ne : 2 * z (![a₁, a₂, a₃] j) ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq h2z_val.symm)
    have hc2 : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
      rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
    have hnum : (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 - constC (1 / 2 : ℂ)) * (2 * z (![a₁, a₂, a₃] j)) =
        u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 * (z (![a₁, a₂, a₃] j) + z (![b₁, b₂, b₃] j)) -
        (force u z (![a₁, a₂, a₃] j) a₁ + force u z (![a₁, a₂, a₃] j) a₂ + force u z (![a₁, a₂, a₃] j) a₃) -
        ∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
      have h1 : constC (1 / 2 : ℂ) * (2 * z (![a₁, a₂, a₃] j)) = z (![a₁, a₂, a₃] j) := by
        calc constC (1 / 2 : ℂ) * (2 * z (![a₁, a₂, a₃] j)) = ((2 : K) * constC (1 / 2 : ℂ)) * z (![a₁, a₂, a₃] j) := by ring
          _ = z (![a₁, a₂, a₃] j) := by rw [hc2, one_mul]
      have hsumB : force u z (![a₁, a₂, a₃] j) b₁ + force u z (![a₁, a₂, a₃] j) b₂ +
          force u z (![a₁, a₂, a₃] j) b₃ =
          force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) +
          ∑ k ∈ Finset.univ.erase j, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
        calc force u z (![a₁, a₂, a₃] j) b₁ + force u z (![a₁, a₂, a₃] j) b₂ +
              force u z (![a₁, a₂, a₃] j) b₃
            = ∑ k : Fin 3, force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k) := by
              rw [Fin.sum_univ_three]; rfl
          _ = _ := (Finset.add_sum_erase Finset.univ
              (fun k : Fin 3 => force u z (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] k)) (Finset.mem_univ j)).symm
      unfold force at hsumB ⊢; linear_combination htot - hsumB - h1
    have hcol_z_lt (k : Fin 3) : V.valuation (force u z (![a₁, a₂, a₃] j) (![a₁, a₂, a₃] k)) < a := by
      by_cases hkj : k = j
      · subst hkj; simp [force, H.ap]
      · have hne : ![a₁, a₂, a₃] j ≠ ![a₁, a₂, a₃] k := by
          fin_cases j <;> fin_cases k <;> simp [G.a12, G.a13, G.a23, G.a12.symm, G.a13.symm, G.a23.symm] at hkj ⊢
        have hmul := force_z_mul_w V H.E hne
        rw [G.hwA _ haj _ (by fin_cases k <;> simp) hne] at hmul
        have hu_le : V.valuation (u (![a₁, a₂, a₃] j) (![a₁, a₂, a₃] k)) ≤ L_A := by
          dsimp only [L_A]; fin_cases j <;> fin_cases k <;> simp [H.E.symm] at hkj ⊢
        exact lt_of_mul_lt_mul_right ((hmul.le.trans hu_le).trans_lt hLA_lt) H.bp.le
    have hlt_a : V.valuation ((u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 - constC (1 / 2 : ℂ)) * (2 * z (![a₁, a₂, a₃] j))) < a := by
      rw [hnum]
      apply V.valuation.map_sub_lt (V.valuation.map_sub_lt _ _) _
      · rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hKr j))).trans_lt (hz_add _ haj _ hbj)
      · exact V.valuation.map_add_lt (V.valuation.map_add_lt (hcol_z_lt 0) (hcol_z_lt 1)) (hcol_z_lt 2)
      · apply smallSumFin3 H.ap; intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rw [force, map_mul, map_pow, G.hzAB _ haj _ (by fin_cases k <;> simp)]
        exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (G.u_diag_lt1 H j k hkj.symm) (by decide : 3 ≠ 0))
    change V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j) ^ 3 - constC (1 / 2 : ℂ)) < 1
    rw [map_mul, h2z_val] at hlt_a
    exact lt_of_mul_lt_mul_right (hlt_a.trans_eq (one_mul a).symm) H.ap.le
  obtain ⟨r2, hr2_pos, hr2_cube⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 2)
  obtain ⟨r3, hr3_pos, hr3_cube⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 3)
  obtain ⟨uR1, huR1_c, hLuR1⟩ := (hrow_cube 0).root3
  obtain ⟨uR2, huR2_c, hLuR2⟩ := (hrow_cube 1).root3
  obtain ⟨uR3, huR3_c, hLuR3⟩ := (hrow_cube 2).root3
  have huR_norm (x : ℂ) (hx : x ^ 3 = 1 / 2) : ‖x‖ = r2⁻¹ := by
    apply (pow_left_inj₀ (norm_nonneg _) (inv_pos.mpr hr2_pos).le (by decide : 3 ≠ 0)).mp
    rw [← norm_pow, hx, inv_pow, hr2_cube]; norm_num
  have huR_val (j : Fin 3) : V.valuation (u (![a₁, a₂, a₃] j) (![b₁, b₂, b₃] j)) = 1 := by
    have h1 := (hrow_cube j).unit H.hv (by norm_num)
    rw [map_pow] at h1
    exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rw [h1, one_pow])
  -- Helper: a column with L ≤ 1 MUST be regular (all 3 edges have V(u) = 1), because AllSix forbids V(w) < b!
  have hcol_reg_of_le1 : ∀ (X₁ X₂ X₃ Y₁ Y₂ Y₃ : I) (GX : EqualGridData V z w a b X₁ X₂ X₃ Y₁ Y₂ Y₃)
      (hK : ∀ j : Fin 3, V.valuation (u (![X₁, X₂, X₃] j) (![Y₁, Y₂, Y₃] j)) ≤ 1),
      max (V.valuation (u X₁ X₂)) (max (V.valuation (u X₁ X₃)) (V.valuation (u X₂ X₃))) ≤ 1 →
      V.valuation (u X₁ X₂) = 1 ∧ V.valuation (u X₁ X₃) = 1 ∧ V.valuation (u X₂ X₃) = 1 := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ GX hK hle1
    have h12 : V.valuation (u X₁ X₂) ≤ 1 := (le_max_left _ _).trans hle1
    have h13 : V.valuation (u X₁ X₃) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hle1
    have h23 : V.valuation (u X₂ X₃) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hle1
    -- If any edge has V(u) < 1, its z-gap is > b⁻¹, so by ultrametric triangle inequality a second edge has V(u) < 1,
    -- making their common vertex have w-row valuation < b, contradicting AllSix!
    have hno_two (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (h1 : V.valuation (u (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j)) < 1)
        (h2 : V.valuation (u (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] k)) < 1) : False := by
      have htot := H.E.right.2 (![X₁, X₂, X₃] i); rw [GX.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
      have hfw_ext (l : Fin 3) : V.valuation (force u w (![X₁, X₂, X₃] i) (![Y₁, Y₂, Y₃] l)) < b := by
        have hxi : ![X₁, X₂, X₃] i ∈ ({X₁, X₂, X₃} : Finset I) := by fin_cases i <;> simp
        have hyl : ![Y₁, Y₂, Y₃] l ∈ ({Y₁, Y₂, Y₃} : Finset I) := by fin_cases l <;> simp
        have hmul := force_w_mul_z V H.E (GX.ne_ab hxi hyl)
        rw [GX.hzAB _ hxi _ hyl] at hmul
        have hu_l : V.valuation (u (![X₁, X₂, X₃] i) (![Y₁, Y₂, Y₃] l)) ≤ 1 := by
          by_cases hil : i = l
          · subst hil; exact hK i
          · exact (GX.u_diag_lt1 H i l hil).le
        exact lt_of_mul_lt_mul_right ((hmul.le.trans hu_l).trans_lt (H.large.trans_eq (mul_comm a b))) H.ap.le
      have hlt_b : V.valuation (w (![X₁, X₂, X₃] i)) < b := by
        rw [← htot]
        have hrew : (u (![X₁, X₂, X₃] i) X₁ ^ 3 * (w (![X₁, X₂, X₃] i) - w X₁) +
            u (![X₁, X₂, X₃] i) X₂ ^ 3 * (w (![X₁, X₂, X₃] i) - w X₂) +
            u (![X₁, X₂, X₃] i) X₃ ^ 3 * (w (![X₁, X₂, X₃] i) - w X₃)) =
            force u w (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] j) + force u w (![X₁, X₂, X₃] i) (![X₁, X₂, X₃] k) := by
          unfold force
          have hX0 : ![X₁, X₂, X₃] 0 = X₁ := rfl
          have hX1 : ![X₁, X₂, X₃] 1 = X₂ := rfl
          have hX2 : ![X₁, X₂, X₃] 2 = X₃ := rfl
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl <;>
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;>
            first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
              (rw [hX0, hX1, hX2]; ring)
        rw [hrew]
        refine V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_)
          (V.valuation.map_add_lt (V.valuation.map_add_lt (hfw_ext 0) (hfw_ext 1)) (hfw_ext 2))
        · rw [force, map_mul, map_pow]
          exact (mul_le_mul_of_nonneg_left (V.valuation.map_sub_le (gw _) (gw _)) zero_le).trans_lt
            (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le h1 (by decide : 3 ≠ 0)))
        · rw [force, map_mul, map_pow]
          exact (mul_le_mul_of_nonneg_left (V.valuation.map_sub_le (gw _) (gw _)) zero_le).trans_lt
            (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le h2 (by decide : 3 ≠ 0)))
      exact hlt_b.ne (hall (![X₁, X₂, X₃] i)).2
    have hlt_imp_z (x y : I) (hx : x ∈ ({X₁, X₂, X₃} : Finset I)) (hy : y ∈ ({X₁, X₂, X₃} : Finset I))
        (hxy : x ≠ y) (hu : V.valuation (u x y) < 1) : b⁻¹ < V.valuation (z x - z y) := by
      have hm := Cancellation.metric H.E V hxy
      rw [GX.hwA x hx y hy hxy] at hm
      have h1 : V.valuation (u x y) ^ 2 * b⁻¹ < 1 * b⁻¹ :=
        mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 2 ≠ 0)) (inv_pos.mpr H.bp)
      rw [one_mul] at h1
      have h2 : V.valuation (u x y) ^ 2 * V.valuation (z x - z y) = b⁻¹ := by
        apply mul_right_cancel₀ H.bp.ne'; rw [inv_mul_cancel₀ H.bp.ne']; exact hm
      have h3 : V.valuation (u x y) ^ 2 * b⁻¹ < V.valuation (u x y) ^ 2 * V.valuation (z x - z y) := h1.trans_eq h2.symm
      exact lt_of_mul_lt_mul_left h3 zero_le
    have hle_imp_z (x y : I) (hx : x ∈ ({X₁, X₂, X₃} : Finset I)) (hy : y ∈ ({X₁, X₂, X₃} : Finset I))
        (hxy : x ≠ y) (hu : V.valuation (u x y) = 1) : V.valuation (z x - z y) = b⁻¹ := by
      have hm := Cancellation.metric H.E V hxy
      rw [hu, one_pow, one_mul, GX.hwA x hx y hy hxy] at hm
      exact eq_inv_of_mul_eq_one_left hm
    refine ⟨h12.eq_or_lt.resolve_right fun hlt => ?_,
            h13.eq_or_lt.resolve_right fun hlt => ?_,
            h23.eq_or_lt.resolve_right fun hlt => ?_⟩
    · by_cases h13' : V.valuation (u X₁ X₃) < 1
      · exact hno_two 0 1 2 (by decide) (by decide) (by decide) hlt h13'
      · by_cases h23' : V.valuation (u X₂ X₃) < 1
        · exact hno_two 1 0 2 (by decide) (by decide) (by decide) (by rwa [H.E.symm]) h23'
        · have hz12 := hlt_imp_z X₁ X₂ (by simp) (by simp) GX.a12 hlt
          have hz13 := hle_imp_z X₁ X₃ (by simp) (by simp) GX.a13 (le_antisymm h13 (le_of_not_gt h13'))
          have hz23 := hle_imp_z X₂ X₃ (by simp) (by simp) GX.a23 (le_antisymm h23 (le_of_not_gt h23'))
          rw [show z X₁ - z X₂ = (z X₁ - z X₃) - (z X₂ - z X₃) by ring] at hz12
          exact hz12.not_ge (V.valuation.map_sub_le hz13.le hz23.le)
    · by_cases h12' : V.valuation (u X₁ X₂) < 1
      · exact hno_two 0 1 2 (by decide) (by decide) (by decide) h12' hlt
      · by_cases h23' : V.valuation (u X₂ X₃) < 1
        · exact hno_two 2 0 1 (by decide) (by decide) (by decide) (by rwa [H.E.symm]) (by rwa [H.E.symm])
        · have hz13 := hlt_imp_z X₁ X₃ (by simp) (by simp) GX.a13 hlt
          have hz12 := hle_imp_z X₁ X₂ (by simp) (by simp) GX.a12 (le_antisymm h12 (le_of_not_gt h12'))
          have hz23 := hle_imp_z X₂ X₃ (by simp) (by simp) GX.a23 (le_antisymm h23 (le_of_not_gt h23'))
          rw [show z X₁ - z X₃ = (z X₁ - z X₂) + (z X₂ - z X₃) by ring] at hz13
          exact hz13.not_ge (V.valuation.map_add_le hz12.le hz23.le)
    · by_cases h12' : V.valuation (u X₁ X₂) < 1
      · exact hno_two 1 0 2 (by decide) (by decide) (by decide) (by rwa [H.E.symm]) hlt
      · by_cases h13' : V.valuation (u X₁ X₃) < 1
        · exact hno_two 2 0 1 (by decide) (by decide) (by decide) (by rwa [H.E.symm]) (by rwa [H.E.symm])
        · have hz23 := hlt_imp_z X₂ X₃ (by simp) (by simp) GX.a23 hlt
          have hz12 := hle_imp_z X₁ X₂ (by simp) (by simp) GX.a12 (le_antisymm h12 (le_of_not_gt h12'))
          have hz13 := hle_imp_z X₁ X₃ (by simp) (by simp) GX.a13 (le_antisymm h13 (le_of_not_gt h13'))
          rw [show z X₂ - z X₃ = (z X₁ - z X₃) - (z X₁ - z X₂) by ring] at hz23
          exact hz23.not_ge (V.valuation.map_sub_le hz13.le hz12.le)
  -- Energy decomposition helper: 2 c = 2*(uR1+uR2+uR3) + sectionEnergy(A,A) + sectionEnergy(B,B) + o(1)!
  have henergy_split : V.valuation (constC (c : ℂ) -
      ((u a₁ b₁ + u a₂ b₂ + u a₃ b₃) + (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) + (u b₂ b₃ + u b₃ b₁ + u b₁ b₂))) < 1 := by
    have hE2 := H.E.energy
    have h2eq : (2 : K) * (constC (c : ℂ) -
        ((u a₁ b₁ + u a₂ b₂ + u a₃ b₃) + (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) + (u b₂ b₃ + u b₃ b₁ + u b₁ b₂))) =
        2 * (u a₁ b₂ + u a₁ b₃ + u a₂ b₁ + u a₂ b₃ + u a₃ b₁ + u a₃ b₂) := by
      rw [mul_sub, ← hE2, G.sum_univ]
      have hinner : ∀ x : I, ∑ y : I, m 1 x * m 1 y * u x y =
          (u x a₁ + u x a₂ + u x a₃) + (u x b₁ + u x b₂ + u x b₃) := fun x => by
        rw [G.sum_univ]; simp only [m_one_eq, one_mul]
      simp_rw [hinner]
      simp only [H.E.diag]
      rw [H.E.symm a₁ a₃, H.E.symm a₂ a₁, H.E.symm a₃ a₂,
        H.E.symm b₁ b₃, H.E.symm b₂ b₁, H.E.symm b₃ b₂,
        H.E.symm b₁ a₁, H.E.symm b₂ a₂, H.E.symm b₃ a₃,
        H.E.symm b₂ a₁, H.E.symm b₃ a₁, H.E.symm b₁ a₂,
        H.E.symm b₃ a₂, H.E.symm b₁ a₃, H.E.symm b₂ a₃]
      ring
    have hlt2 : V.valuation ((2 : K) * (constC (c : ℂ) -
        ((u a₁ b₁ + u a₂ b₂ + u a₃ b₃) + (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) + (u b₂ b₃ + u b₃ b₁ + u b₁ b₂)))) < 1 := by
      rw [h2eq, map_mul, val_two H.hv, one_mul]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
        (V.valuation.map_add_lt (V.valuation.map_add_lt
          (G.u_diag_lt1 H 0 1 (by decide)) (G.u_diag_lt1 H 0 2 (by decide)))
          (G.u_diag_lt1 H 1 0 (by decide))) (G.u_diag_lt1 H 1 2 (by decide)))
          (G.u_diag_lt1 H 2 0 (by decide))) (G.u_diag_lt1 H 2 1 (by decide))
    rwa [map_mul, val_two H.hv, one_mul] at hlt2
  have hcol_sec_eq : ∀ (X₁ X₂ X₃ : I) (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h23 : X₂ ≠ X₃),
      sectionEnergy 1 u {X₁, X₂, X₃} {X₁, X₂, X₃} = 2 * (u X₂ X₃ + u X₃ X₁ + u X₁ X₂) := by
    intro X₁ X₂ X₃ h12 h13 h23
    unfold sectionEnergy Cut.pair
    have hX1 : X₁ ∉ ({X₂, X₃} : Finset I) := by simp [h12, h13]
    simp_rw [Finset.sum_insert hX1, Finset.sum_pair h23]
    simp only [m_one_eq, one_mul, H.E.diag]
    rw [H.E.symm X₁ X₃, H.E.symm X₂ X₁, H.E.symm X₃ X₂]; ring
  have hdom (L : V.ValueGroup) (hL : 1 < L) : (1 : V.ValueGroup) / a < L ^ 3 * b := by
    rw [div_lt_iff₀ H.ap, mul_assoc]
    calc (1 : V.ValueGroup) < L ^ 3 := one_lt_pow₀ hL (by decide)
      _ < L ^ 3 * (b * a) := lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hL) 3) (by rw [mul_comm]; exact H.large)
  have hc_gt : (33 : ℝ) / 4 < c := equal_c_gt hc strict
  have hr2_gt : (5 : ℝ) / 4 < r2 := cbrt2_gt hr2_pos hr2_cube
  have hr3_gt : (36 : ℝ) / 25 < r3 := cbrt3_gt hr3_pos hr3_cube
  have hrows_norm : ‖uR1 + uR2 + uR3‖ ≤ 3 * r2⁻¹ := by
    calc ‖uR1 + uR2 + uR3‖ ≤ ‖uR1 + uR2‖ + ‖uR3‖ := norm_add_le _ _
      _ ≤ (‖uR1‖ + ‖uR2‖) + ‖uR3‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 3 * r2⁻¹ := by rw [huR_norm uR1 huR1_c, huR_norm uR2 huR2_c, huR_norm uR3 huR3_c]; ring
  -- Split on whether L_A > 1 and/or L_B > 1!
  have hkill_one_coll_one_reg : ∀ (X₁ X₂ X₃ Y₁ Y₂ Y₃ : I)
      (GX : EqualGridData V z w a b X₁ X₂ X₃ Y₁ Y₂ Y₃)
      (hKX : ∀ j : Fin 3, V.valuation (u (![X₁, X₂, X₃] j) (![Y₁, Y₂, Y₃] j)) ≤ 1)
      (hLX_le : max (V.valuation (u X₁ X₂)) (max (V.valuation (u X₁ X₃)) (V.valuation (u X₂ X₃))) ≤ 1)
      (hLY_gt : 1 < max (V.valuation (u Y₁ Y₂)) (max (V.valuation (u Y₁ Y₃)) (V.valuation (u Y₂ Y₃))))
      (hLR : Lead V (u X₁ Y₁ + u X₂ Y₂ + u X₃ Y₃) (uR1 + uR2 + uR3))
      (hen_GX : V.valuation (constC (c : ℂ) -
        ((u X₁ Y₁ + u X₂ Y₂ + u X₃ Y₃) + (u X₂ X₃ + u X₃ X₁ + u X₁ X₂) +
          (u Y₂ Y₃ + u Y₃ Y₁ + u Y₁ Y₂))) < 1),
      False := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ GX hKX hLX_le hLY_gt hLR hen_GX
    set LY := max (V.valuation (u Y₁ Y₂)) (max (V.valuation (u Y₁ Y₃)) (V.valuation (u Y₂ Y₃)))
    have huX := hcol_reg_of_le1 X₁ X₂ X₃ Y₁ Y₂ Y₃ GX hKX hLX_le
    have ⟨hTY, _, _, hzclY⟩ := GX.flip.col_cancelling_info H gw 1 le_rfl
      (fun j => by rw [H.E.symm]; exact hKX j) LY rfl hLY_gt (hdom LY hLY_gt)
    have hEY_lt : V.valuation (u Y₂ Y₃ + u Y₃ Y₁ + u Y₁ Y₂) < 1 := by
      have h1 := GX.flip.col_energy_lt1 H gw LY hLY_gt (fun j => by rw [H.E.symm]; exact hKX j) hzclY
      rw [hcol_sec_eq Y₁ Y₂ Y₃ GX.b12 GX.b13 GX.b23, map_mul, val_two H.hv, one_mul] at h1
      exact h1
    obtain ⟨r₁₂, r₂₃, r₃₁, hr12_im, hr23_im, hr31_im, hprod1,
      hn12, hn23, hn31, hn12i, hn23i, hn31i, _, _, _, hLw12Y, hLw23Y, hLw31Y⟩ :=
      equal_triple_ratios_le_six hTY
    -- Transfer W-gap leads from Y to X (since w X_j - w Y_j < b)!
    have hw_tr (i j k l : Fin 3) (hkl : k ≠ l) (r : ℂ)
        (hL : Lead V ((w (![Y₁, Y₂, Y₃] i) - w (![Y₁, Y₂, Y₃] j)) / (w (![Y₁, Y₂, Y₃] k) - w (![Y₁, Y₂, Y₃] l))) r) :
        Lead V ((w (![X₁, X₂, X₃] i) - w (![X₁, X₂, X₃] j)) / (w (![X₁, X₂, X₃] k) - w (![X₁, X₂, X₃] l))) r := by
      have hXkl : V.valuation (w (![X₁, X₂, X₃] k) - w (![X₁, X₂, X₃] l)) = b :=
        GX.hwA _ (by fin_cases k <;> simp) _ (by fin_cases l <;> simp) (by
          fin_cases k <;> fin_cases l <;> simp [GX.a12, GX.a13, GX.a23, GX.a12.symm, GX.a13.symm, GX.a23.symm] at hkl ⊢)
      have hYkl : V.valuation (w (![Y₁, Y₂, Y₃] k) - w (![Y₁, Y₂, Y₃] l)) = b := GX.hwB k l hkl
      have hXne : w (![X₁, X₂, X₃] k) - w (![X₁, X₂, X₃] l) ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hXkl.symm)
      have hYne : w (![Y₁, Y₂, Y₃] k) - w (![Y₁, Y₂, Y₃] l) ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hYkl.symm)
      apply hL.transfer
      have hrew : (w (![X₁, X₂, X₃] i) - w (![X₁, X₂, X₃] j)) / (w (![X₁, X₂, X₃] k) - w (![X₁, X₂, X₃] l)) -
          (w (![Y₁, Y₂, Y₃] i) - w (![Y₁, Y₂, Y₃] j)) / (w (![Y₁, Y₂, Y₃] k) - w (![Y₁, Y₂, Y₃] l)) =
          (((w (![X₁, X₂, X₃] i) - w (![Y₁, Y₂, Y₃] i)) - (w (![X₁, X₂, X₃] j) - w (![Y₁, Y₂, Y₃] j))) -
            ((w (![Y₁, Y₂, Y₃] i) - w (![Y₁, Y₂, Y₃] j)) / (w (![Y₁, Y₂, Y₃] k) - w (![Y₁, Y₂, Y₃] l))) *
            ((w (![X₁, X₂, X₃] k) - w (![Y₁, Y₂, Y₃] k)) - (w (![X₁, X₂, X₃] l) - w (![Y₁, Y₂, Y₃] l)))) /
          (w (![X₁, X₂, X₃] k) - w (![X₁, X₂, X₃] l)) := by
        field_simp [hXne, hYne]; ring
      rw [hrew, V.valuation.map_div, hXkl, div_lt_one₀ H.bp]
      have hwi (m : Fin 3) : V.valuation (w (![X₁, X₂, X₃] m) - w (![Y₁, Y₂, Y₃] m)) < b := by
        fin_cases m <;> simp [GX.hw1, GX.hw2, GX.hw3]
      apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (hwi i) (hwi j))
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hL.bound H.hv)).trans_lt (V.valuation.map_sub_lt (hwi k) (hwi l))
    have hr31_ne : r₃₁ ≠ 0 := fun e => hr31_im (by rw [e]; simp)
    have hr23_ne : r₂₃ ≠ 0 := fun e => hr23_im (by rw [e]; simp)
    have hLp1 : Lead V ((w X₂ - w X₃) / (w X₁ - w X₂)) r₃₁⁻¹ := by
      have h1 := hLw31Y.inv H.hv hr31_ne; rw [inv_div] at h1
      exact hw_tr 1 2 0 1 (by decide) r₃₁⁻¹ h1
    have hLp2 : Lead V ((w X₃ - w X₁) / (w X₁ - w X₂)) r₂₃ := hw_tr 2 0 0 1 (by decide) r₂₃ hLw23Y
    have hp_sum : r₃₁⁻¹ + r₂₃ + 1 = 0 := by
      have hLs : Lead V ((w X₂ - w X₃) / (w X₁ - w X₂) + (w X₃ - w X₁) / (w X₁ - w X₂) + 1) (r₃₁⁻¹ + r₂₃ + 1) :=
        (hLp1.add hLp2).add (Lead.one V)
      have hwX12 : w X₁ - w X₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq (GX.hwA X₁ (by simp) X₂ (by simp) GX.a12).symm)
      have hz0 : (w X₂ - w X₃) / (w X₁ - w X₂) + (w X₃ - w X₁) / (w X₁ - w X₂) + 1 = 0 := by field_simp [hwX12]; ring
      rw [hz0] at hLs; exact Lead.unique hLs (Lead.zero (by simp)) H.hv
    obtain ⟨k₀, y₁, y₂, y₃, _, _, _, hk1, hk2, hk3, hysum, hLX_sum⟩ :=
      GX.regular_col_extract H hKX huX.1 huX.2.1 huX.2.2 (inv_ne_zero hr31_ne) hr23_ne hp_sum hLp1 hLp2 hr3_pos hr3_cube
    have hp_rat : ∀ i j : Fin 3, ‖![r₃₁⁻¹, r₂₃, (1 : ℂ)] i‖ ≤ 6 * ‖![r₃₁⁻¹, r₂₃, (1 : ℂ)] j‖ := by
      have hr12_ne : r₁₂ ≠ 0 := fun e => hr12_im (by rw [e]; simp)
      have h12_eq : r₁₂ = (r₂₃ * r₃₁)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hprod1)
      intro i j
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
      · change ‖r₃₁⁻¹‖ ≤ 6 * ‖r₃₁⁻¹‖; linarith [norm_nonneg r₃₁⁻¹]
      · change ‖r₃₁⁻¹‖ ≤ 6 * ‖r₂₃‖
        have h1 : ‖r₃₁⁻¹‖ = ‖r₁₂‖ * ‖r₂₃‖ := by
          rw [norm_inv, h12_eq, norm_inv, norm_mul]
          field_simp [norm_ne_zero_iff.mpr hr23_ne, norm_ne_zero_iff.mpr hr31_ne]
        rw [h1]; nlinarith [norm_nonneg r₂₃]
      · change ‖r₃₁⁻¹‖ ≤ 6 * ‖(1 : ℂ)‖; rw [norm_one]; linarith
      · change ‖r₂₃‖ ≤ 6 * ‖r₃₁⁻¹‖
        have h1 : ‖r₂₃‖ = ‖r₁₂⁻¹‖ * ‖r₃₁⁻¹‖ := by
          rw [h12_eq, inv_inv, norm_mul, norm_inv]
          field_simp [norm_ne_zero_iff.mpr hr31_ne]
        rw [h1]; nlinarith [norm_nonneg r₃₁⁻¹]
      · change ‖r₂₃‖ ≤ 6 * ‖r₂₃‖; linarith [norm_nonneg r₂₃]
      · change ‖r₂₃‖ ≤ 6 * ‖(1 : ℂ)‖; rw [norm_one]; linarith
      · change ‖(1 : ℂ)‖ ≤ 6 * ‖r₃₁⁻¹‖; rw [norm_one]
        have : 1 = ‖r₃₁‖ * ‖r₃₁⁻¹‖ := by rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr31_ne)]
        nlinarith [norm_nonneg r₃₁⁻¹]
      · change ‖(1 : ℂ)‖ ≤ 6 * ‖r₂₃‖; rw [norm_one]
        have : 1 = ‖r₂₃⁻¹‖ * ‖r₂₃‖ := by rw [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr23_ne)]
        nlinarith [norm_nonneg r₂₃]
      · change ‖(1 : ℂ)‖ ≤ 6 * ‖(1 : ℂ)‖; rw [norm_one]; norm_num
    have hX_bd : ‖y₁ + y₂ + y₃‖ ≤ 7 :=
      equal_one_regular_bound (inv_ne_zero hr31_ne) hr23_ne one_ne_zero hk1 hk2 hk3 hp_rat hysum
    -- Compare total energy c with rows + X + 0!
    have hL_tot : Lead V (constC (c : ℂ)) ((uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃)) := by
      have hL0 : Lead V ((u X₁ Y₁ + u X₂ Y₂ + u X₃ Y₃) + (u X₂ X₃ + u X₃ X₁ + u X₁ X₂) +
          (u Y₂ Y₃ + u Y₃ Y₁ + u Y₁ Y₂)) ((uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃)) := by
        simpa only [add_zero] using (hLR.add hLX_sum).add (Lead.zero hEY_lt)
      exact hL0.transfer hen_GX
    have heq_c : (c : ℂ) = (uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃) :=
      Lead.unique (Lead.exact_value V (c : ℂ)) hL_tot H.hv
    have hc_le : c ≤ 3 * r2⁻¹ + r3⁻¹ * 7 := by
      have hn := congrArg norm heq_c
      rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at hn
      rw [hn]
      calc ‖(uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃)‖
          ≤ ‖uR1 + uR2 + uR3‖ + ‖(r3 : ℂ)⁻¹ * (y₁ + y₂ + y₃)‖ := norm_add_le _ _
        _ ≤ 3 * r2⁻¹ + r3⁻¹ * 7 := by
            have hnr3 : ‖(r3 : ℂ)⁻¹‖ = r3⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]
            rw [norm_mul, hnr3]
            nlinarith [inv_pos.mpr hr3_pos]
    have hr2_inv : r2⁻¹ < 4 / 5 := by rw [inv_lt_comm₀ hr2_pos (by norm_num)]; linarith
    have hr3_inv : r3⁻¹ < 25 / 36 := by rw [inv_lt_comm₀ hr3_pos (by norm_num)]; linarith
    linarith
  by_cases hA_gt : 1 < L_A
  · by_cases hB_gt : 1 < L_B
    · -- Both A and B collapse (1 < L_A, L_B < a * b) → both internal energies < 1, only rows survive!
      have ⟨_, _, _, hzclA⟩ := G.col_cancelling_info H gw 1 le_rfl hKr L_A rfl hA_gt (hdom L_A hA_gt)
      have ⟨_, _, _, hzclB⟩ := G.flip.col_cancelling_info H gw 1 le_rfl
        (fun j => by rw [H.E.symm]; exact hKr j) L_B rfl hB_gt (hdom L_B hB_gt)
      have hEA_lt : V.valuation (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) < 1 := by
        have h1 := G.col_energy_lt1 H gw L_A hA_gt hKr hzclA
        rwa [hcol_sec_eq a₁ a₂ a₃ G.a12 G.a13 G.a23, map_mul, val_two H.hv, one_mul] at h1
      have hEB_lt : V.valuation (u b₂ b₃ + u b₃ b₁ + u b₁ b₂) < 1 := by
        have h1 := G.flip.col_energy_lt1 H gw L_B hB_gt (fun j => by rw [H.E.symm]; exact hKr j) hzclB
        rwa [hcol_sec_eq b₁ b₂ b₃ G.b12 G.b13 G.b23, map_mul, val_two H.hv, one_mul] at h1
      have hL_tot : Lead V (constC (c : ℂ)) (uR1 + uR2 + uR3) := by
        have hL0 : Lead V ((u a₁ b₁ + u a₂ b₂ + u a₃ b₃) + (u a₂ a₃ + u a₃ a₁ + u a₁ a₂) +
            (u b₂ b₃ + u b₃ b₁ + u b₁ b₂)) (uR1 + uR2 + uR3) := by
          have hLR : Lead V (u a₁ b₁ + u a₂ b₂ + u a₃ b₃) (uR1 + uR2 + uR3) := (hLuR1.add hLuR2).add hLuR3
          simpa only [add_zero] using (hLR.add (Lead.zero hEA_lt)).add (Lead.zero hEB_lt)
        exact hL0.transfer henergy_split
      have heq_c : (c : ℂ) = uR1 + uR2 + uR3 := Lead.unique (Lead.exact_value V (c : ℂ)) hL_tot H.hv
      have hc_le : c ≤ 3 * r2⁻¹ := by
        have hn := congrArg norm heq_c
        rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at hn
        exact hn.le.trans hrows_norm
      have hr2_inv : r2⁻¹ < 4 / 5 := by rw [inv_lt_comm₀ hr2_pos (by norm_num)]; linarith
      linarith
    · push Not at hB_gt
      exact hkill_one_coll_one_reg b₁ b₂ b₃ a₁ a₂ a₃ G.flip (fun j => by rw [H.E.symm]; exact hKr j) hB_gt hA_gt
        (by rw [H.E.symm b₁ a₁, H.E.symm b₂ a₂, H.E.symm b₃ a₃]; exact (hLuR1.add hLuR2).add hLuR3)
        (by rw [H.E.symm b₁ a₁, H.E.symm b₂ a₂, H.E.symm b₃ a₃]; convert henergy_split using 2; ring)
  · push Not at hA_gt
    by_cases hB_gt : 1 < L_B
    · exact hkill_one_coll_one_reg a₁ a₂ a₃ b₁ b₂ b₃ G hKr hA_gt hB_gt ((hLuR1.add hLuR2).add hLuR3) henergy_split
    · push Not at hB_gt
      -- BOTH A and B are regular! Apply diag_extract_p + regular_col_extract + equal_regular_col_bound!
      have huA := hcol_reg_of_le1 a₁ a₂ a₃ b₁ b₂ b₃ G hKr hA_gt
      have huB := hcol_reg_of_le1 b₁ b₂ b₃ a₁ a₂ a₃ G.flip (fun j => by rw [H.E.symm]; exact hKr j) hB_gt
      obtain ⟨p₁, p₂, hp1_ne, hp2_ne, hp_sum, hLp1A, hLp2A, ht1, ht2, ht3⟩ :=
        G.diag_extract_p H huA huB ⟨huR_val 0, huR_val 1, huR_val 2⟩
      -- Transfer W-gap leads from A to B (since w a_j - w b_j < b)!
      have hw_trAB (i j : Fin 3) (r : ℂ) (hL : Lead V ((w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) / (w a₁ - w a₂)) r) :
          Lead V ((w (![b₁, b₂, b₃] i) - w (![b₁, b₂, b₃] j)) / (w b₁ - w b₂)) r := by
        have hwA12 : V.valuation (w a₁ - w a₂) = b := G.hwA a₁ (by simp) a₂ (by simp) G.a12
        have hwB12 : V.valuation (w b₁ - w b₂) = b := G.hwB 0 1 (by decide)
        have hAne : w a₁ - w a₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hwA12.symm)
        have hBne : w b₁ - w b₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hwB12.symm)
        apply hL.transfer
        have hrew : (w (![b₁, b₂, b₃] i) - w (![b₁, b₂, b₃] j)) / (w b₁ - w b₂) -
            (w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) / (w a₁ - w a₂) =
            (((w (![b₁, b₂, b₃] i) - w (![a₁, a₂, a₃] i)) - (w (![b₁, b₂, b₃] j) - w (![a₁, a₂, a₃] j))) -
              ((w (![a₁, a₂, a₃] i) - w (![a₁, a₂, a₃] j)) / (w a₁ - w a₂)) *
              ((w b₁ - w a₁) - (w b₂ - w a₂))) / (w b₁ - w b₂) := by
          field_simp [hAne, hBne]; ring
        rw [hrew, V.valuation.map_div, hwB12, div_lt_one₀ H.bp]
        have hwi (m : Fin 3) : V.valuation (w (![b₁, b₂, b₃] m) - w (![a₁, a₂, a₃] m)) < b := by
          rw [V.valuation.map_sub_swap]; fin_cases m <;> simp [G.hw1, G.hw2, G.hw3]
        apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (hwi i) (hwi j))
        rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (hL.bound H.hv)).trans_lt (V.valuation.map_sub_lt (hwi 0) (hwi 1))
      have hLp1B := hw_trAB 1 2 p₁ hLp1A
      have hLp2B := hw_trAB 2 0 p₂ hLp2A
      obtain ⟨kA, yA1, yA2, yA3, hyA1, hyA2, hyA3, hkA1, hkA2, hkA3, hsumA, hLA_sum⟩ :=
        G.regular_col_extract H hKr huA.1 huA.2.1 huA.2.2 hp1_ne hp2_ne hp_sum hLp1A hLp2A hr3_pos hr3_cube
      obtain ⟨kB, yB1, yB2, yB3, hyB1, hyB2, hyB3, hkB1, hkB2, hkB3, hsumB, hLB_sum⟩ :=
        G.flip.regular_col_extract H (fun j => by rw [H.E.symm]; exact hKr j)
          huB.1 huB.2.1 huB.2.2 hp1_ne hp2_ne hp_sum hLp1B hLp2B hr3_pos hr3_cube
      have hbdA : ‖yA1 + yA2 + yA3‖ ≤ 42 / 10 :=
        equal_regular_col_bound hyA1 hyA2 hyA3 hp1_ne hp2_ne one_ne_zero hp_sum hkA1 hkA2 hkA3 hsumA ht1 ht2 ht3
      have hbdB : ‖yB1 + yB2 + yB3‖ ≤ 42 / 10 :=
        equal_regular_col_bound hyB1 hyB2 hyB3 hp1_ne hp2_ne one_ne_zero hp_sum hkB1 hkB2 hkB3 hsumB ht1 ht2 ht3
      have hL_tot : Lead V (constC (c : ℂ))
          ((uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (yA1 + yA2 + yA3) + (r3 : ℂ)⁻¹ * (yB1 + yB2 + yB3)) :=
        ((((hLuR1.add hLuR2).add hLuR3).add hLA_sum).add hLB_sum).transfer henergy_split
      have heq_c : (c : ℂ) = (uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (yA1 + yA2 + yA3) + (r3 : ℂ)⁻¹ * (yB1 + yB2 + yB3) :=
        Lead.unique (Lead.exact_value V (c : ℂ)) hL_tot H.hv
      have hc_le : c ≤ 3 * r2⁻¹ + r3⁻¹ * (42 / 10) + r3⁻¹ * (42 / 10) := by
        have hn := congrArg norm heq_c
        rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at hn
        rw [hn]
        calc ‖(uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (yA1 + yA2 + yA3) + (r3 : ℂ)⁻¹ * (yB1 + yB2 + yB3)‖
            ≤ ‖(uR1 + uR2 + uR3) + (r3 : ℂ)⁻¹ * (yA1 + yA2 + yA3)‖ + ‖(r3 : ℂ)⁻¹ * (yB1 + yB2 + yB3)‖ :=
              norm_add_le _ _
          _ ≤ (‖uR1 + uR2 + uR3‖ + ‖(r3 : ℂ)⁻¹ * (yA1 + yA2 + yA3)‖) + ‖(r3 : ℂ)⁻¹ * (yB1 + yB2 + yB3)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ 3 * r2⁻¹ + r3⁻¹ * (42 / 10) + r3⁻¹ * (42 / 10) := by
              have hnr3 : ‖(r3 : ℂ)⁻¹‖ = r3⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]
              rw [norm_mul, norm_mul, hnr3]
              nlinarith [inv_pos.mpr hr3_pos]
      have hr2_inv : r2⁻¹ < 4 / 5 := by rw [inv_lt_comm₀ hr2_pos (by norm_num)]; linarith
      have hr3_inv : r3⁻¹ < 25 / 36 := by rw [inv_lt_comm₀ hr3_pos (by norm_num)]; linarith
      linarith

end EqualGridData

end
end Six.Radial
#print axioms Six.Radial.EqualGridData.equal_parallel_three_fibres_impossible
#print axioms Six.Radial.EqualGridData.equal_quiet_grid_impossible

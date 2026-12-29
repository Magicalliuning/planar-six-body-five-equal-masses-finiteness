import HeavyTriangle
/-! Cancelling triples for light sixth mass `0 < μ < 1, μ ≠ 1/4` (§16 of `body.tex`):
1. For `1/4 < μ`, `dPoly_im_ne_zero_of_triple_gt_quarter` and `cyclicPoly_im_ne_zero_of_triple_gt_quarter`
   show that NO collinear cancellation can occur (using `(x^2 - x + 1)(x + 1)^4 ≥ 16 x^3` for `x > 0`).
2. For ALL `0 < μ, μ ≠ 1/4`, `triple_z_noncancel_ne_quarter` shows that at NO vertex of a
   cancelling triple can the leading internal `z`-forces cancel below `U₀^3 * d₀`.
3. For `1/4 < μ < 1`, `noncollinear_triple_gt_quarter` and `triple_z_forces_prop_gt_quarter`
   give the full §2/§16 nonreal ratio and transverse bounds (including `ArgOutsideSixth` when
   `i ≠ 5 ∧ j ≠ 5` via `(B₁, B₂, B₃) = (μ, μ, 1)` vs `(1, 1, μ)`!). -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

private lemma dPoly_im_ne_zero_of_lt_four {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (heq : B₁ = B₂) (h₃ : 0 < B₃) (hlt16 : B₃ ^ 2 < 16 * B₁ ^ 2)
    {D : ℂ} (hp : dPoly B₁ B₂ B₃ D = 0) : D.im ≠ 0 := by
  subst B₂
  intro him
  obtain ⟨hn, _⟩ := dPoly_ne_zero_neg_one h₁ h₁ h₃ hp
  have hD : D = (D.re : ℂ) := Complex.ext rfl (by simpa using him)
  set x : ℝ := D.re
  have hx0 : x ≠ 0 := fun h => hn (by rw [hD, h]; simp)
  have hreal : B₁ ^ 2 * x ^ 3 * (x + 1) ^ 3 + B₁ ^ 2 * (x + 1) ^ 3 - B₃ ^ 2 * x ^ 3 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [← hD]
    simpa only [dPoly] using hp
  have hfac : B₁ ^ 2 * (x ^ 2 - x + 1) * (x + 1) ^ 4 = B₃ ^ 2 * x ^ 3 := by
    linear_combination hreal
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hRHS : B₃ ^ 2 * x ^ 3 < 0 := by
      have hx3n : x ^ 3 < 0 := by nlinarith [sq_pos_of_neg hxneg]
      nlinarith [sq_pos_of_pos h₃]
    have hLHS : 0 ≤ B₁ ^ 2 * (x ^ 2 - x + 1) * (x + 1) ^ 4 := by
      have hq : 0 ≤ x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
      positivity
    linarith
  · have h16 : 16 * x ^ 3 ≤ (x ^ 2 - x + 1) * (x + 1) ^ 4 := by
      have hid : (x ^ 2 - x + 1) * (x + 1) ^ 4 - 16 * x ^ 3 =
          (x - 1) ^ 2 * (x ^ 4 + 5 * x ^ 3 + 12 * x ^ 2 + 5 * x + 1) := by ring
      have hpoly : 0 ≤ x ^ 4 + 5 * x ^ 3 + 12 * x ^ 2 + 5 * x + 1 := by positivity
      have hmul := mul_nonneg (sq_nonneg (x - 1)) hpoly
      linarith
    have hLHS : 16 * B₁ ^ 2 * x ^ 3 ≤ B₁ ^ 2 * (x ^ 2 - x + 1) * (x + 1) ^ 4 := by
      nlinarith [sq_pos_of_pos h₁]
    have hRHS : B₃ ^ 2 * x ^ 3 < 16 * B₁ ^ 2 * x ^ 3 :=
      mul_lt_mul_of_pos_right hlt16 (pow_pos hxpos 3)
    linarith

lemma dPoly_im_ne_zero_of_gt_quarter_triple {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃)
    (ht : (B₁ = B₂ ∧ B₃ ^ 2 < 16 * B₁ ^ 2) ∨
          (B₂ = B₃ ∧ B₁ ^ 2 < 16 * B₂ ^ 2) ∨
          (B₃ = B₁ ∧ B₂ ^ 2 < 16 * B₃ ^ 2))
    {D : ℂ} (hp : dPoly B₁ B₂ B₃ D = 0) : D.im ≠ 0 := by
  obtain ⟨hn, _⟩ := dPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  rcases ht with ⟨e, lt16⟩ | ⟨e, lt16⟩ | ⟨e, lt16⟩
  · exact dPoly_im_ne_zero_of_lt_four h₁ e h₃ lt16 hp
  · have him := dPoly_im_ne_zero_of_lt_four h₃ e.symm h₁ (by rwa [← e]) (dPoly_perm_13 hp)
    intro hD; apply him; simp [hD]
  · have him := dPoly_im_ne_zero_of_lt_four h₃ e h₂ lt16 (dPoly_perm_13 (dPoly_inv_symm hn hp))
    intro hD; apply him; simp [Complex.inv_im, hD]

lemma cyclicPoly_im_ne_zero_of_no_real_dPoly {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃)
    (hnr : ∀ D : ℂ, dPoly B₁ B₂ B₃ D = 0 → D.im ≠ 0)
    {v : ℂ} (hp : cyclicPoly B₁ B₂ B₃ v = 0) : v.im ≠ 0 := by
  intro him
  obtain ⟨vn, vp⟩ := cyclicPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  obtain ⟨a, c, hsum, ha3, hc3⟩ := exists_cube_sum_of_cyclicPoly h₁ h₂ h₃ hp
  have hv_re : v = (v.re : ℂ) := Complex.ext rfl (by simpa using him)
  have ha3_im : (a ^ 3).im = 0 := by
    rw [ha3, hv_re, show (((B₁ / B₂ : ℝ) : ℂ) ^ 2) = (((B₁ / B₂) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_div, Complex.ofReal_im]
  have hc3_im : (c ^ 3).im = 0 := by
    rw [hc3, hv_re, show (((B₃ / B₂ : ℝ) : ℂ) ^ 2) = (((B₃ / B₂) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (v.re : ℂ) + 1 = ((v.re + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_im]
  have him_sum : a.im + c.im = 0 := by
    have := congrArg Complex.im hsum; simpa using this
  have hre_sum : a.re + 1 + c.re = 0 := by
    have := congrArg Complex.re hsum; simpa using this
  have ha3_im' : a.im * (3 * a.re ^ 2 - a.im ^ 2) = 0 := by
    have : (a ^ 3).im = a.im * (3 * a.re ^ 2 - a.im ^ 2) := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
    linarith
  by_cases haim : a.im = 0
  · have hcim : c.im = 0 := by linarith
    have hc_eq : c = -(a + 1) := by linear_combination hsum
    have ha_ne : a ≠ 0 := fun h => by
      rw [h, zero_pow (by decide : 3 ≠ 0)] at ha3
      exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (div_pos h₁ h₂).ne')) vn ha3.symm
    have hc_ne : c ≠ 0 := fun h => by
      rw [h, zero_pow (by decide : 3 ≠ 0)] at hc3
      exact neg_ne_zero.mpr (div_ne_zero
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (div_pos h₃ h₂).ne')) vp) hc3.symm
    have hd : dPoly B₁ B₂ B₃ a = 0 := by
      have hB₂ : (B₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
      have hB₁ : (B₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
      have hB₃ : (B₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₃.ne'
      have ha1 : a + 1 = -c := by linear_combination hc_eq
      have hmul : dPoly B₁ B₂ B₃ a =
          -((B₂ : ℂ) ^ 2 * a ^ 3 * c ^ 3) *
            (((B₁ / B₂ : ℝ) : ℂ) ^ 2 / a ^ 3 + 1 - (-(((B₃ / B₂ : ℝ) : ℂ) ^ 2 / c ^ 3))) := by
        unfold dPoly; rw [ha1]; push_cast; field_simp; ring
      rw [hmul, ha3, hc3]
      have hvan : ((B₁ / B₂ : ℝ) : ℂ) ^ 2 / (((B₁ / B₂ : ℝ) : ℂ) ^ 2 / v) + 1 -
          (-(((B₃ / B₂ : ℝ) : ℂ) ^ 2 / (-(((B₃ / B₂ : ℝ) : ℂ) ^ 2 / (v + 1))))) = 0 := by
        push_cast; field_simp; ring
      rw [hvan, mul_zero]
    exact hnr a hd haim
  · have hcone_a : 3 * a.re ^ 2 - a.im ^ 2 = 0 := (mul_eq_zero.mp ha3_im').resolve_left haim
    have hcim : c.im ≠ 0 := fun h => haim (by linarith)
    have hc3_im' : c.im * (3 * c.re ^ 2 - c.im ^ 2) = 0 := by
      have : (c ^ 3).im = c.im * (3 * c.re ^ 2 - c.im ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
      linarith
    have hcone_c : 3 * c.re ^ 2 - c.im ^ 2 = 0 := (mul_eq_zero.mp hc3_im').resolve_left hcim
    have him2 : a.im ^ 2 = c.im ^ 2 := by rw [show c.im = -a.im by linarith]; ring
    have hre2 : a.re ^ 2 = c.re ^ 2 := by linarith only [hcone_a, hcone_c, him2]
    have hre_cases : a.re = c.re ∨ a.re = -c.re := sq_eq_sq_iff_eq_or_eq_neg.mp hre2
    rcases hre_cases with heq | hneg
    · have hare : a.re = -1 / 2 := by linarith
      have ha_im2 : a.im ^ 2 = 3 / 4 := by nlinarith
      have ha3_one : a ^ 3 = 1 := by
        apply Complex.ext
        · have : (a ^ 3).re = a.re ^ 3 - 3 * a.re * a.im ^ 2 := by
            simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
          rw [this, hare, ha_im2]; norm_num
        · exact ha3_im
      have hcre : c.re = -1 / 2 := by linarith
      have hc_im2 : c.im ^ 2 = 3 / 4 := by nlinarith
      have hc3_one : c ^ 3 = 1 := by
        apply Complex.ext
        · have : (c ^ 3).re = c.re ^ 3 - 3 * c.re * c.im ^ 2 := by
            simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
          rw [this, hcre, hc_im2]; norm_num
        · exact hc3_im
      have hv1 : v = ((B₁ / B₂ : ℝ) : ℂ) ^ 2 := by
        rw [ha3_one] at ha3
        have : v * 1 = v * (((B₁ / B₂ : ℝ) : ℂ) ^ 2 / v) := congrArg (v * ·) ha3
        rw [mul_one, mul_div_cancel₀ _ vn] at this; exact this
      have hv2 : v + 1 = -((B₃ / B₂ : ℝ) : ℂ) ^ 2 := by
        rw [hc3_one] at hc3
        have : (v + 1) * 1 = (v + 1) * (-(((B₃ / B₂ : ℝ) : ℂ) ^ 2 / (v + 1))) :=
          congrArg ((v + 1) * ·) hc3
        rw [mul_one, mul_neg, mul_div_cancel₀ _ vp] at this; exact this
      have hsum_pos : ((B₁ / B₂) ^ 2 + (B₃ / B₂) ^ 2 + 1 : ℝ) = 0 := by
        apply Complex.ofReal_injective
        have h1 : (((B₁ / B₂) ^ 2 + (B₃ / B₂) ^ 2 + 1 : ℝ) : ℂ) =
            ((B₁ / B₂ : ℝ) : ℂ) ^ 2 + ((B₃ / B₂ : ℝ) : ℂ) ^ 2 + 1 := by push_cast; rfl
        rw [h1, Complex.ofReal_zero]; linear_combination hv2 - hv1
      have : 0 < (B₁ / B₂) ^ 2 + (B₃ / B₂) ^ 2 + 1 := by positivity
      linarith
    · linarith

private lemma triple_masses_gt_quarter {μ : ℝ} (hμ : 1 / 4 < μ) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (mass μ j * mass μ k = mass μ k * mass μ i ∧
      (mass μ i * mass μ j) ^ 2 < 16 * (mass μ j * mass μ k) ^ 2) ∨
    (mass μ k * mass μ i = mass μ i * mass μ j ∧
      (mass μ j * mass μ k) ^ 2 < 16 * (mass μ k * mass μ i) ^ 2) ∨
    (mass μ i * mass μ j = mass μ j * mass μ k ∧
      (mass μ k * mass μ i) ^ 2 < 16 * (mass μ i * mass μ j) ^ 2) := by
  have h16 : (1 : ℝ) < 16 * μ ^ 2 := by nlinarith
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [mass]

/-- For any `0 < μ, μ ≠ 1/4`, any three distinct bodies have two equal masses with the
common mass not equal to `4` times the third mass. -/
lemma triple_masses_ne_quarter {μ : ℝ} (hne : μ ≠ 1 / 4) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (mass μ i = mass μ j ∧ mass μ i ≠ 4 * mass μ k) ∨
    (mass μ j = mass μ k ∧ mass μ j ≠ 4 * mass μ i) ∨
    (mass μ k = mass μ i ∧ mass μ k ≠ 4 * mass μ j) := by
  have h4 : (1 : ℝ) ≠ 4 * μ := fun h => hne (by linarith)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [mass]

/-- Exact §2/§16 noncancellation for `D = d₁/d₂` for ALL `μ > 0, μ ≠ 1/4`:
requires only two equal masses with `m_eq ≠ 4 * m_third` (no `D.im ≠ 0` needed!). -/
lemma dPoly_no_fourth_prop_ne_quarter {m₁ m₂ m₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (ht : (m₁ = m₂ ∧ m₁ ≠ 4 * m₃) ∨ (m₂ = m₃ ∧ m₂ ≠ 4 * m₁) ∨ (m₃ = m₁ ∧ m₃ ≠ 4 * m₂))
    {D : ℂ} (hp : dPoly (m₂ * m₃) (m₃ * m₁) (m₁ * m₂) D = 0) :
    (m₃ : ℂ) ^ 2 * (D + 1) ^ 4 ≠ (m₂ : ℂ) ^ 2 ∧
    (m₁ : ℂ) ^ 2 * D ^ 4 ≠ (m₃ : ℂ) ^ 2 * (D + 1) ^ 4 ∧
    (m₁ : ℂ) ^ 2 * D ^ 4 ≠ (m₂ : ℂ) ^ 2 := by
  have hstd : ∀ {a b : ℝ} (_ : 0 < a) (_ : 0 < b) (_ : a ≠ 4 * b) {w : ℂ},
      dPoly b b a w = 0 →
      w ^ 4 ≠ 1 ∧ (b : ℂ) ^ 2 * (w + 1) ^ 4 ≠ (a : ℂ) ^ 2 ∧
      (a : ℂ) ^ 2 * w ^ 4 ≠ (b : ℂ) ^ 2 * (w + 1) ^ 4 := by
    intro a b ha hb hne4 w hw
    obtain ⟨wn, _⟩ := dPoly_ne_zero_neg_one hb hb ha hw
    have han : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hno1 : ∀ {u : ℂ}, dPoly b b a u = 0 → u ^ 4 ≠ 1 := by
      intro u hu hu4
      obtain ⟨hun, hup⟩ := dPoly_ne_zero_neg_one hb hb ha hu
      have hf : (u - 1) * (u + 1) * (u ^ 2 + 1) = 0 := by linear_combination hu4
      have hu2 : u ^ 2 = -1 := by
        rcases mul_eq_zero.mp hf with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exfalso
            have hu1 : u = 1 := sub_eq_zero.mp h
            rw [hu1] at hu
            unfold dPoly at hu
            have hreal : 16 * b ^ 2 - a ^ 2 = 0 := by
              apply Complex.ofReal_injective; push_cast; linear_combination hu
            have : (4 * b - a) * (4 * b + a) = 0 := by linarith
            rcases mul_eq_zero.mp this with h0 | h0
            · exact hne4 (by linarith)
            · linarith
          · exact (hup h).elim
        · exact eq_neg_of_add_eq_zero_left h
      have hlin : (4 * (b : ℂ) ^ 2 + (a : ℂ) ^ 2) * u = 0 := by
        unfold dPoly at hu
        have hu3 : u ^ 3 = -u := by linear_combination u * hu2
        rw [hu3] at hu
        have hstep : (b : ℂ) ^ 2 * ((-u + 1) * (u + 1) ^ 3) - (a : ℂ) ^ 2 * (-u) = 0 := by
          linear_combination hu
        have h2 : (-u + 1) * (u + 1) ^ 3 = 4 * u := by
          calc (-u + 1) * (u + 1) ^ 3 = (1 - u ^ 2) * (u ^ 2 + 2 * u + 1) := by ring
            _ = (1 - (-1)) * (-1 + 2 * u + 1) := by rw [hu2]
            _ = 4 * u := by ring
        rw [h2] at hstep
        linear_combination hstep
      have hpos : (4 * b ^ 2 + a ^ 2 : ℝ) ≠ 0 := by positivity
      have hposC : 4 * (b : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
        rw [show 4 * (b : ℂ) ^ 2 + (a : ℂ) ^ 2 = ((4 * b ^ 2 + a ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hpos
      exact hun ((mul_eq_zero.mp hlin).resolve_left hposC)
    have hno2 : ∀ {u : ℂ}, dPoly b b a u = 0 → (b : ℂ) ^ 2 * (u + 1) ^ 4 ≠ (a : ℂ) ^ 2 := by
      intro u hu h4
      have hfac : ((u + 1) - 2) * ((u + 1) ^ 2 - 2 * (u + 1) + 2) = 0 := by
        have hstep : (a : ℂ) ^ 2 * ((u + 1) ^ 2 - 3 * (u + 1) + 3 - u ^ 3) = 0 := by
          unfold dPoly at hu
          linear_combination hu - (u ^ 2 - u + 1) * h4
        have h0 := (mul_eq_zero.mp hstep).resolve_left (pow_ne_zero 2 han)
        linear_combination -h0
      rcases mul_eq_zero.mp hfac with h | h
      · have hu1 : u = 1 := by linear_combination h
        exact hno1 hu (by rw [hu1]; norm_num)
      · have hu2 : u ^ 2 = -1 := by linear_combination h
        exact hno1 hu (by linear_combination (u ^ 2 - 1) * hu2)
    refine ⟨hno1 hw, hno2 hw, ?_⟩
    intro h3
    apply hno2 (dPoly_inv_symm wn hw)
    have h1 : (b : ℂ) ^ 2 * (w⁻¹ + 1) ^ 4 = (b : ℂ) ^ 2 * (w + 1) ^ 4 / w ^ 4 := by
      field_simp; ring
    rw [h1, div_eq_iff (pow_ne_zero 4 wn)]
    exact h3.symm
  have hscale : ∀ {a b c : ℝ} (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) {w : ℂ},
      dPoly (b * c) (c * a) (a * b) w = 0 → a = b → dPoly c c a w = 0 := by
    intro a b c ha hb hc w hw hab; subst b
    have := dPoly_scale (inv_ne_zero ha.ne') hw
    have e1 : a⁻¹ * (a * c) = c := inv_mul_cancel_left₀ ha.ne' c
    have e2 : a⁻¹ * (c * a) = c := by rw [mul_comm c a]; exact e1
    have e3 : a⁻¹ * (a * a) = a := inv_mul_cancel_left₀ ha.ne' a
    rwa [e1, e2, e3] at this
  have hm₁c : (m₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₁.ne'
  have hm₂c : (m₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₂.ne'
  have hm₃c : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₃.ne'
  obtain ⟨Dn, _⟩ := dPoly_ne_zero_neg_one (mul_pos hm₂ hm₃) (mul_pos hm₃ hm₁) (mul_pos hm₁ hm₂) hp
  rcases ht with ⟨e, hne⟩ | ⟨e, hne⟩ | ⟨e, hne⟩
  · subst m₂
    obtain ⟨h1, h2, h3⟩ := hstd hm₁ hm₃ hne (hscale hm₁ hm₁ hm₃ hp rfl)
    exact ⟨h2, h3, fun eq => h1 (mul_left_cancel₀ (pow_ne_zero 2 hm₁c) (by rwa [mul_one]))⟩
  · subst m₃
    have h' : dPoly m₁ m₁ m₂ (-(D + 1)) = 0 := by
      have hp' := dPoly_perm_13 hp
      have := dPoly_scale (inv_ne_zero hm₂.ne') hp'
      have e1 : m₂⁻¹ * (m₁ * m₂) = m₁ := by rw [mul_comm m₁ m₂]; exact inv_mul_cancel_left₀ hm₂.ne' m₁
      have e2 : m₂⁻¹ * (m₂ * m₁) = m₁ := inv_mul_cancel_left₀ hm₂.ne' m₁
      have e3 : m₂⁻¹ * (m₂ * m₂) = m₂ := inv_mul_cancel_left₀ hm₂.ne' m₂
      rwa [e1, e2, e3] at this
    obtain ⟨h1, h2, h3⟩ := hstd hm₂ hm₁ hne h'
    refine ⟨?_, ?_, ?_⟩
    · intro eq; apply h1
      rw [show (-(D + 1)) ^ 4 = (D + 1) ^ 4 by ring]
      exact mul_left_cancel₀ (pow_ne_zero 2 hm₂c) (by rwa [mul_one])
    · intro eq; apply h3
      rw [show (-(D + 1)) ^ 4 = (D + 1) ^ 4 by ring,
          show (-(D + 1) + 1) ^ 4 = D ^ 4 by ring]
      exact eq.symm
    · intro eq; apply h2
      rwa [show (-(D + 1) + 1) ^ 4 = D ^ 4 by ring]
  · subst m₁
    have h' : dPoly m₂ m₂ m₃ (-(D⁻¹ + 1)) = 0 := by
      have hp' := dPoly_perm_13 (dPoly_inv_symm Dn hp)
      have := dPoly_scale (inv_ne_zero hm₃.ne') hp'
      have e1 : m₃⁻¹ * (m₂ * m₃) = m₂ := by rw [mul_comm m₂ m₃]; exact inv_mul_cancel_left₀ hm₃.ne' m₂
      have e2 : m₃⁻¹ * (m₃ * m₂) = m₂ := inv_mul_cancel_left₀ hm₃.ne' m₂
      have e3 : m₃⁻¹ * (m₃ * m₃) = m₃ := inv_mul_cancel_left₀ hm₃.ne' m₃
      rwa [e1, e2, e3] at this
    obtain ⟨h1, h2, h3⟩ := hstd hm₃ hm₂ hne h'
    have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 Dn
    have he1 : (-(D⁻¹ + 1)) ^ 4 = (D + 1) ^ 4 / D ^ 4 := by field_simp; ring
    have he2 : (-(D⁻¹ + 1) + 1) ^ 4 = 1 / D ^ 4 := by field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · intro eq; apply h3
      rw [he1, he2]; field_simp; exact eq
    · intro eq; apply h1
      rw [he1, div_eq_one_iff_eq hD4]
      exact (mul_left_cancel₀ (pow_ne_zero 2 hm₃c) eq).symm
    · intro eq; apply h2
      rw [he2]; field_simp; linear_combination -eq

/-- §17 algebraic bound: for ANY `μ > 0` and ANY nonreal root `v` of `cyclicPoly μ μ 1 v = 0`,
we have `1 / 20 ≤ ‖v - 2‖`.
Purely algebraic proof via `s = a⁻¹` (`s^3 = v`), `u = s + s⁻¹`, and
`u^3 + 3 u^2 - 4 = (1 + s)^3 (1 + s^(-3)) = μ^(-2) ∈ ℝ_{>0}`. -/
theorem cyclicPoly_special_dist_two_ge_twentieth {μ : ℝ} (hμ : 0 < μ)
    {v : ℂ} (hp : cyclicPoly μ μ 1 v = 0) (hvim : v.im ≠ 0) :
    (1 : ℝ) / 20 ≤ ‖v - 2‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨vn, vp⟩ := cyclicPoly_ne_zero_neg_one hμ hμ one_pos hp
  obtain ⟨a, c, hsum, ha3, hc3⟩ := exists_cube_sum_of_cyclicPoly hμ hμ one_pos hp
  have ha3' : a ^ 3 = v⁻¹ := by
    rw [ha3, div_self hμ.ne']; simp [one_div]
  have ha_ne : a ≠ 0 := fun h => by
    rw [h, zero_pow (by decide : 3 ≠ 0)] at ha3'
    exact inv_ne_zero vn ha3'.symm
  set s : ℂ := a⁻¹ with hs_def
  have hs_ne : s ≠ 0 := inv_ne_zero ha_ne
  have hs3 : s ^ 3 = v := by
    rw [hs_def, inv_pow, ha3', inv_inv]
  have hc_eq : c = -(s + 1) / s := by
    have : a = s⁻¹ := (inv_inv a).symm
    rw [this] at hsum
    have : c = -(s⁻¹ + 1) := by linear_combination hsum
    rw [this]; field_simp; ring
  have hF_eq : (s + 1) ^ 3 * (s ^ 3 + 1) / s ^ 3 = ((1 / μ ^ 2 : ℝ) : ℂ) := by
    have h1 : (-(s + 1) / s) ^ 3 = -(((1 / μ : ℝ) : ℂ) ^ 2 / (s ^ 3 + 1)) := by
      rw [← hc_eq, hc3, hs3]
    have hs3p1 : s ^ 3 + 1 ≠ 0 := by rwa [hs3]
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have h2 : (s + 1) ^ 3 / s ^ 3 = (1 / (μ : ℂ) ^ 2) / (s ^ 3 + 1) := by
      have h1' : -((s + 1) ^ 3 / s ^ 3) = -((1 / (μ : ℂ) ^ 2) / (s ^ 3 + 1)) := by
        calc -((s + 1) ^ 3 / s ^ 3) = (-(s + 1) / s) ^ 3 := by ring
          _ = -(((1 / μ : ℝ) : ℂ) ^ 2 / (s ^ 3 + 1)) := h1
          _ = -((1 / (μ : ℂ) ^ 2) / (s ^ 3 + 1)) := by push_cast; ring
      exact neg_inj.mp h1'
    push_cast
    rw [div_eq_iff (pow_ne_zero 3 hs_ne)]
    have h2' := congrArg (· * (s ^ 3 * (s ^ 3 + 1))) h2
    have hL : (s + 1) ^ 3 / s ^ 3 * (s ^ 3 * (s ^ 3 + 1)) = (s + 1) ^ 3 * (s ^ 3 + 1) := by
      field_simp
    have hR : 1 / (μ : ℂ) ^ 2 / (s ^ 3 + 1) * (s ^ 3 * (s ^ 3 + 1)) = 1 / (μ : ℂ) ^ 2 * s ^ 3 := by
      field_simp
    rw [hL, hR] at h2'
    exact h2'
  set u : ℂ := s + s⁻¹ with hu_def
  have hFu : u ^ 3 + 3 * u ^ 2 - 4 = ((1 / μ ^ 2 : ℝ) : ℂ) := by
    rw [← hF_eq, hu_def]; field_simp; ring
  have hFu_im : (u ^ 3 + 3 * u ^ 2 - 4).im = 0 := by
    rw [hFu, Complex.ofReal_im]
  have hFu_re : 0 < (u ^ 3 + 3 * u ^ 2 - 4).re := by
    rw [hFu, Complex.ofReal_re]; positivity
  -- Extract elementary real bounds on `x = s.re`, `y = s.im`, `r2 = x^2 + y^2` from `‖s^3 - 2‖ < 1/20`.
  set x : ℝ := s.re
  set y : ℝ := s.im
  set r2 : ℝ := Complex.normSq s
  have hr2_def : r2 = x ^ 2 + y ^ 2 := by
    simp only [r2, Complex.normSq_apply, sq]; ring
  have hr2_pos : 0 < r2 := Complex.normSq_pos.mpr hs_ne
  have hv_re : v.re = 4 * x ^ 3 - 3 * r2 * x := by
    rw [← hs3, hr2_def]
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, x, y]; ring
  have hv_im : v.im = y * (3 * x ^ 2 - y ^ 2) := by
    rw [← hs3]
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, x, y]; ring
  have hy_ne : y ≠ 0 := fun h => hvim (by rw [hv_im, h, zero_mul])
  have hvre_abs : |v.re - 2| < 1 / 20 := by
    have h1 : |v.re - 2| ≤ ‖v - 2‖ := by
      simpa using Complex.abs_re_le_norm (v - 2)
    exact h1.trans_lt hlt
  have hvre_lo : (39 : ℝ) / 20 < v.re := by linarith [(abs_lt.mp hvre_abs).1]
  have hvnorm_lo : (39 : ℝ) / 20 < ‖v‖ := by
    have : ‖(2 : ℂ)‖ - ‖v - 2‖ ≤ ‖v‖ := by
      have := norm_sub_norm_le (2 : ℂ) v
      rw [norm_sub_rev] at this; linarith
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hvnorm_hi : ‖v‖ < (41 : ℝ) / 20 := by
    have : ‖v‖ ≤ ‖(2 : ℂ)‖ + ‖v - 2‖ := by
      simpa using norm_add_le (2 : ℂ) (v - 2)
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hr2_cube : r2 ^ 3 = ‖v‖ ^ 2 := by
    rw [← hs3, Complex.norm_pow, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul,
      Complex.sq_norm]
  have hr2_lo : (156 : ℝ) / 100 < r2 := by
    have h1 : ((156 : ℝ) / 100) ^ 3 < r2 ^ 3 := by
      rw [hr2_cube]; nlinarith only [hvnorm_lo, norm_nonneg v]
    by_contra hle; push Not at hle
    have : r2 ^ 3 ≤ ((156 : ℝ) / 100) ^ 3 := pow_le_pow_left₀ hr2_pos.le hle 3
    linarith
  have hr2_hi : r2 < (162 : ℝ) / 100 := by
    have h1 : r2 ^ 3 < ((162 : ℝ) / 100) ^ 3 := by
      rw [hr2_cube]; nlinarith only [hvnorm_hi, norm_nonneg v]
    by_contra hge; push Not at hge
    have : ((162 : ℝ) / 100) ^ 3 ≤ r2 ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  -- Compute `u.re` and `u.im` explicitly:
  have hu_re : u.re = x * (1 + r2⁻¹) := by
    have h1 : (s + s⁻¹).re = s.re + s⁻¹.re := Complex.add_re s s⁻¹
    have h2 : s⁻¹.re = s.re / Complex.normSq s := Complex.inv_re s
    rw [hu_def, h1, h2]; change x + x / r2 = x * (1 + r2⁻¹); ring
  have hu_im : u.im = y * (1 - r2⁻¹) := by
    have h1 : (s + s⁻¹).im = s.im + s⁻¹.im := Complex.add_im s s⁻¹
    have h2 : s⁻¹.im = -s.im / Complex.normSq s := Complex.inv_im s
    rw [hu_def, h1, h2]; change y + -y / r2 = y * (1 - r2⁻¹); ring
  have hFu_im_exp : (u ^ 3 + 3 * u ^ 2 - 4).im = u.im * (3 * u.re ^ 2 + 6 * u.re - u.im ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, Complex.sub_im, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hFu_re_exp : (u ^ 3 + 3 * u ^ 2 - 4).re =
      (u.re - 1) * (u.re + 2) ^ 2 - 3 * u.im ^ 2 * (u.re + 1) := by
    simp only [pow_succ, pow_zero, one_mul, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hinv_lo : (100 : ℝ) / 162 < r2⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hr2_pos]; linarith
  have hinv_hi : r2⁻¹ < (100 : ℝ) / 156 := by
    rw [inv_lt_comm₀ hr2_pos (by norm_num)]; linarith
  rcases lt_or_ge 0 x with hxpos | hxnonpos
  · -- Real cube-root branch: `x > 0` forces `x > 6/5`, so `Im(u^3 + 3 u^2 - 4) ≠ 0`!
    have hx_gt : (6 : ℝ) / 5 < x := by
      by_contra hle; push Not at hle
      have hx2 : x ^ 2 ≤ ((6 : ℝ) / 5) ^ 2 := by nlinarith only [hxpos, hle]
      have h1 : 4 * x ^ 3 - 3 * r2 * x ≤ x * (4 * ((6 : ℝ) / 5) ^ 2 - 3 * ((156 : ℝ) / 100)) := by
        nlinarith only [hxpos, hx2, hr2_lo]
      nlinarith only [hv_re, hvre_lo, h1, hle]
    have hy2_lt : y ^ 2 < (18 : ℝ) / 100 := by nlinarith only [hr2_def, hr2_hi, hx_gt]
    have huim_ne : u.im ≠ 0 := by
      rw [hu_im]; exact mul_ne_zero hy_ne (by linarith only [hinv_hi])
    have hure_gt : (19 : ℝ) / 10 < u.re := by rw [hu_re]; nlinarith only [hx_gt, hinv_lo]
    have huim2_lt : u.im ^ 2 < (18 : ℝ) / 100 := by
      rw [hu_im, mul_pow]
      have h1 : (1 - r2⁻¹) ^ 2 < 1 := by nlinarith only [hinv_lo, hinv_hi]
      nlinarith only [h1, hy2_lt, sq_nonneg y]
    have hfac_pos : 0 < 3 * u.re ^ 2 + 6 * u.re - u.im ^ 2 := by nlinarith only [hure_gt, huim2_lt]
    rw [hFu_im_exp] at hFu_im
    exact mul_ne_zero huim_ne hfac_pos.ne' hFu_im
  · -- Complex cube-root branches `ω, ω^2`: `x ≤ 0` forces `-4/5 < x < -1/2`, so `Re(u^3 + 3 u^2 - 4) < 0`!
    set t : ℝ := -x
    have ht_nn : 0 ≤ t := by linarith only [hxnonpos]
    have hv_t : (39 : ℝ) / 20 < 3 * r2 * t - 4 * t ^ 3 := by
      have : 4 * x ^ 3 - 3 * r2 * x = 3 * r2 * t - 4 * t ^ 3 := by unfold t; ring
      linarith only [hv_re, hvre_lo, this]
    have ht_lo : (1 : ℝ) / 2 < t := by
      by_contra hle; push Not at hle
      have h1 : 3 * r2 * t - 4 * t ^ 3 ≤ 3 * ((162 : ℝ) / 100) * t - 4 * t ^ 3 := by
        nlinarith only [hr2_hi, ht_nn]
      have hid : (193 : ℝ) / 100 - (3 * ((162 : ℝ) / 100) * t - 4 * t ^ 3) =
          (1 / 2 - t) * (193 / 50 - 2 * t - 4 * t ^ 2) := by ring
      have h2 : 3 * ((162 : ℝ) / 100) * t - 4 * t ^ 3 ≤ (193 : ℝ) / 100 := by
        have hpos : 0 ≤ 193 / 50 - 2 * t - 4 * t ^ 2 := by nlinarith only [ht_nn, hle]
        nlinarith only [hid, hle, hpos]
      linarith only [hv_t, h1, h2]
    have ht_hi : t < (4 : ℝ) / 5 := by
      by_contra hge; push Not at hge
      have h1 : 3 * r2 * t - 4 * t ^ 3 ≤ 3 * ((162 : ℝ) / 100) * t - 4 * t ^ 3 := by
        nlinarith only [hr2_hi, ht_nn]
      have hid : (184 : ℝ) / 100 - (3 * ((162 : ℝ) / 100) * t - 4 * t ^ 3) =
          (t - 4 / 5) * (4 * (t - 4 / 5) ^ 2 + 48 / 5 * (t - 4 / 5) + 141 / 50) := by ring
      have h2 : 3 * ((162 : ℝ) / 100) * t - 4 * t ^ 3 ≤ (184 : ℝ) / 100 := by
        nlinarith only [hid, hge, sq_nonneg (t - 4 / 5)]
      linarith only [hv_t, h1, h2]
    have hx_lo : -(4 : ℝ) / 5 < x := by linarith only [ht_hi]
    have hx_hi : x < -(1 : ℝ) / 2 := by linarith only [ht_lo]
    have hure_lo : -(132 : ℝ) / 100 < u.re := by rw [hu_re]; nlinarith only [hx_lo, hxnonpos, hinv_lo, hinv_hi]
    have hure_hi : u.re < -(80 : ℝ) / 100 := by rw [hu_re]; nlinarith only [hx_hi, hxnonpos, hinv_lo, hinv_hi]
    have hy2_lt : y ^ 2 < (137 : ℝ) / 100 := by nlinarith only [hr2_def, hr2_hi, hx_hi]
    have huim2_lt : u.im ^ 2 < (21 : ℝ) / 100 := by
      rw [hu_im, mul_pow]
      have h1 : (1 - r2⁻¹) ^ 2 < ((39 : ℝ) / 100) ^ 2 := by nlinarith only [hinv_lo, hinv_hi]
      nlinarith only [h1, hy2_lt, sq_nonneg y]
    have hpart1 : (u.re - 1) * (u.re + 2) ^ 2 < -(80 : ℝ) / 100 := by
      have h1 : ((68 : ℝ) / 100) ^ 2 < (u.re + 2) ^ 2 := by nlinarith only [hure_lo]
      nlinarith only [h1, hure_hi]
    have hpart2 : -(3 * u.im ^ 2 * (u.re + 1)) < (25 : ℝ) / 100 := by
      nlinarith only [huim2_lt, hure_lo, sq_nonneg u.im]
    rw [hFu_re_exp] at hFu_re
    linarith only [hFu_re, hpart1, hpart2]

namespace CancellingTriple
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {i j k : I}

/-- §16 noncancellation: at NO vertex of a cancelling triple from `(1,1,1,1,1,μ)`
with ANY `0 < μ, μ ≠ 1/4` can the leading internal `z`-forces cancel below `U₀^3 * d₀`. -/
theorem triple_z_noncancel_ne_quarter (h : CancellingTriple μ c V u z w i j k) (hne : μ ≠ 1 / 4) :
    let U₀ := V.valuation (u j k)
    let d₀ := V.valuation (z j - z k)
    V.valuation (zNet μ u z i j k) = U₀ ^ 3 * d₀ ∧
    V.valuation (zNet μ u z j k i) = U₀ ^ 3 * d₀ ∧
    V.valuation (zNet μ u z k i j) = U₀ ^ 3 * d₀ := by
  have hs := h.scales
  set U₀ := V.valuation (u j k)
  set e₀ := V.valuation (w j - w k)
  set d₀ := V.valuation (z j - z k)
  have hup : 0 < U₀ := hs.1
  have hep : 0 < e₀ := hs.2.1
  have hdp : 0 < d₀ := hs.2.2.1
  have hu_ki : V.valuation (u k i) = U₀ := hs.2.2.2.1
  have hu_ij : V.valuation (u i j) = U₀ := hs.2.2.2.2.1
  have hw_ki : V.valuation (w k - w i) = e₀ := hs.2.2.2.2.2.1
  have hw_ij : V.valuation (w i - w j) = e₀ := hs.2.2.2.2.2.2.1
  have hz_ki : V.valuation (z k - z i) = d₀ := hs.2.2.2.2.2.2.2.1
  have hz_ij : V.valuation (z i - z j) = d₀ := hs.2.2.2.2.2.2.2.2.1
  have hF_scale : V.valuation (u k i ^ 3 * (w k - w i)) = V.valuation (force u w j k) := by
    rw [force, map_mul, map_mul, map_pow, map_pow, hu_ki, hw_ki]
  have hZ_scale : V.valuation (u k i ^ 3 * (z k - z i)) = U₀ ^ 3 * d₀ := by
    rw [map_mul, map_pow, hu_ki, hz_ki]
  have hZ_pos : 0 < U₀ ^ 3 * d₀ := mul_pos (pow_pos hup 3) hdp
  obtain ⟨D₀, _, _, _, _, _, hDD₀, _, hD₀_poly, _, _⟩ := h.residue_lifts
  have hmi : 0 < mass μ i := mass_pos_of_pos h.hm i
  have hmj : 0 < mass μ j := mass_pos_of_pos h.hm j
  have hmk : 0 < mass μ k := mass_pos_of_pos h.hm k
  obtain ⟨hn1, hn2, hn3⟩ := dPoly_no_fourth_prop_ne_quarter hmi hmj hmk
    (triple_masses_ne_quarter hne h.ij h.ik h.jk) hD₀_poly
  let mkV (x : K) (hx : V.valuation x ≤ 1) : V := ⟨x, (V.valuation_le_one_iff _).mp hx⟩
  let u₁ : V := mkV (u j k / u k i) (by rw [V.valuation.map_div, hu_ki, div_self hup.ne'])
  let u₃ : V := mkV (u i j / u k i) (by rw [V.valuation.map_div, hu_ij, hu_ki, div_self hup.ne'])
  let d₁ : V := mkV ((z j - z k) / (z k - z i)) (by rw [V.valuation.map_div, hz_ki, div_self hdp.ne'])
  let d₃ : V := mkV ((z i - z j) / (z k - z i)) (by rw [V.valuation.map_div, hz_ij, hz_ki, div_self hdp.ne'])
  let p₁ : V := mkV ((w j - w k) / (w k - w i)) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  let p₃ : V := mkV ((w i - w j) / (w k - w i)) (by rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
  let M₁ : V := ⟨m μ i, h.hv _⟩
  let M₂ : V := ⟨m μ j, h.hv _⟩
  let M₃ : V := ⟨m μ k, h.hv _⟩
  have huki_ne : u k i ≠ 0 := V.valuation.pos_iff.mp (hup.trans_eq hu_ki.symm)
  have hwki_ne : w k - w i ≠ 0 := V.valuation.pos_iff.mp (hep.trans_eq hw_ki.symm)
  have hzki_ne : z k - z i ≠ 0 := V.valuation.pos_iff.mp (hdp.trans_eq hz_ki.symm)
  have hD₁_eq : residue V d₁ = baseMap h.hv D₀ := hDD₀
  have hD_sum : residue V d₁ + 1 + residue V d₃ = 0 := by
    have hV : d₁ + 1 + d₃ = 0 := Subtype.ext (by
      change (z j - z k) / (z k - z i) + 1 + (z i - z j) / (z k - z i) = 0
      field_simp; ring)
    simpa only [map_add, map_one, map_zero] using congrArg (residue V) hV
  have hD₃_eq : residue V d₃ = baseMap h.hv (-(D₀ + 1)) := by
    rw [map_neg, map_add, map_one]; linear_combination hD_sum - hD₁_eq
  have hmet₁ : residue V u₁ ^ 2 * residue V d₁ * residue V p₁ = 1 := by
    have hV : u₁ ^ 2 * d₁ * p₁ = 1 := Subtype.ext (by
      change (u j k / u k i) ^ 2 * ((z j - z k) / (z k - z i)) * ((w j - w k) / (w k - w i)) = 1
      rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
        h.E.dist j k h.jk, h.E.dist k i h.ik.symm, div_one])
    simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV
  have hmet₃ : residue V u₃ ^ 2 * residue V d₃ * residue V p₃ = 1 := by
    have hV : u₃ ^ 2 * d₃ * p₃ = 1 := Subtype.ext (by
      change (u i j / u k i) ^ 2 * ((z i - z j) / (z k - z i)) * ((w i - w j) / (w k - w i)) = 1
      rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
        h.E.dist i j h.ij, h.E.dist k i h.ik.symm, div_one])
    simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV
  have hci : residue V M₂ * residue V u₃ ^ 3 * residue V p₃ = residue V M₃ := by
    have hV : residue V (M₂ * u₃ ^ 3 * p₃ - M₃) = 0 := by
      rw [res_zero]
      change V.valuation (m μ j * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) - m μ k) < 1
      have hrewrite : m μ j * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) - m μ k =
          (m μ j * force u w i j + m μ k * force u w i k) / (u k i ^ 3 * (w k - w i)) := by
        unfold force; rw [h.E.symm i k]; field_simp; ring
      have hF_pos : 0 < V.valuation (force u w j k) := by
        rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep
      rw [hrewrite, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
      have e := h.cancel_i
      rw [h.force_eq.1, max_self, ← h.force_eq.1, ← h.force_eq.2] at e
      exact e
    simp only [map_sub, map_mul, map_pow] at hV; exact sub_eq_zero.mp hV
  have hcj : residue V M₃ * residue V u₁ ^ 3 * residue V p₁ =
      residue V M₁ * residue V u₃ ^ 3 * residue V p₃ := by
    have hV : residue V (M₃ * u₁ ^ 3 * p₁ - M₁ * u₃ ^ 3 * p₃) = 0 := by
      rw [res_zero]
      change V.valuation (m μ k * (u j k / u k i) ^ 3 * ((w j - w k) / (w k - w i)) -
        m μ i * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i))) < 1
      have hrewrite : m μ k * (u j k / u k i) ^ 3 * ((w j - w k) / (w k - w i)) -
          m μ i * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) =
          (m μ k * force u w j k + m μ i * force u w j i) / (u k i ^ 3 * (w k - w i)) := by
        unfold force; rw [h.E.symm j i]; field_simp; ring
      have hF_pos : 0 < V.valuation (force u w j k) := by
        rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep
      rw [hrewrite, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
      have e := h.cancel_j
      rw [force_flip h.E.swap V i j, h.force_eq.2, max_self] at e
      rwa [h.force_eq.2]
    simp only [map_sub, map_mul, map_pow] at hV; exact sub_eq_zero.mp hV
  have hU₁_rel : residue V M₂ * residue V u₁ = residue V M₁ * residue V d₁ := by
    have h1 : residue V M₂ * residue V u₁ ^ 3 * residue V p₁ = residue V M₁ := by
      have hm₃_ne : residue V M₃ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr hmk.ne')
      apply mul_left_cancel₀ hm₃_ne
      calc residue V M₃ * (residue V M₂ * residue V u₁ ^ 3 * residue V p₁)
          = residue V M₂ * (residue V M₃ * residue V u₁ ^ 3 * residue V p₁) := by ring
        _ = residue V M₂ * (residue V M₁ * residue V u₃ ^ 3 * residue V p₃) := by rw [hcj]
        _ = residue V M₁ * (residue V M₂ * residue V u₃ ^ 3 * residue V p₃) := by ring
        _ = residue V M₁ * residue V M₃ := by rw [hci]
        _ = residue V M₃ * residue V M₁ := by ring
    linear_combination residue V d₁ * h1 - residue V M₂ * residue V u₁ * hmet₁
  have hU₃_rel : residue V M₂ * residue V u₃ = residue V M₃ * residue V d₃ := by
    linear_combination residue V d₃ * hci - residue V M₂ * residue V u₃ * hmet₃
  have hm₁c : (mass μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmi.ne'
  have hm₂c : (mass μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmj.ne'
  have hm₃c : (mass μ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmk.ne'
  have hm₂_ne : residue V M₂ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr hm₂c
  have hU₁_eq : residue V u₁ = baseMap h.hv ((mass μ i : ℂ) * D₀ / (mass μ j : ℂ)) := by
    apply mul_left_cancel₀ hm₂_ne
    rw [hU₁_rel, hD₁_eq]
    change baseMap h.hv (mass μ i : ℂ) * baseMap h.hv D₀ =
      baseMap h.hv (mass μ j : ℂ) * baseMap h.hv ((mass μ i : ℂ) * D₀ / (mass μ j : ℂ))
    rw [← map_mul, ← map_mul]; congr 1; field_simp
  have hU₃_eq : residue V u₃ = baseMap h.hv ((mass μ k : ℂ) * (-(D₀ + 1)) / (mass μ j : ℂ)) := by
    apply mul_left_cancel₀ hm₂_ne
    rw [hU₃_rel, hD₃_eq]
    change baseMap h.hv (mass μ k : ℂ) * baseMap h.hv (-(D₀ + 1)) =
      baseMap h.hv (mass μ j : ℂ) * baseMap h.hv ((mass μ k : ℂ) * (-(D₀ + 1)) / (mass μ j : ℂ))
    rw [← map_mul, ← map_mul]; congr 1; field_simp
  have hval_of_res_ne : ∀ (x : V), residue V x ≠ 0 → V.valuation (x : K) = 1 := fun x hx =>
    le_antisymm ((V.valuation_le_one_iff _).mpr x.property)
      (le_of_not_gt fun hlt => hx ((res_zero x).mpr hlt))
  refine ⟨?_, ?_, ?_⟩
  · have hres_ne : residue V (M₂ * u₃ ^ 3 * d₃ - M₃) ≠ 0 := by
      simp only [map_sub, map_mul, map_pow, hU₃_eq, hD₃_eq]
      change baseMap h.hv (mass μ j : ℂ) *
          baseMap h.hv ((mass μ k : ℂ) * (-(D₀ + 1)) / (mass μ j : ℂ)) ^ 3 *
          baseMap h.hv (-(D₀ + 1)) - baseMap h.hv (mass μ k : ℂ) ≠ 0
      intro h0
      have hC : baseMap h.hv ((mass μ k : ℂ) * ((mass μ k : ℂ) ^ 2 * (D₀ + 1) ^ 4 - (mass μ j : ℂ) ^ 2)) = 0 := by
        have hLHS : baseMap h.hv ((mass μ k : ℂ) * ((mass μ k : ℂ) ^ 2 * (D₀ + 1) ^ 4 - (mass μ j : ℂ) ^ 2)) =
            baseMap h.hv (mass μ j : ℂ) ^ 2 * (baseMap h.hv (mass μ j : ℂ) *
              baseMap h.hv ((mass μ k : ℂ) * (-(D₀ + 1)) / (mass μ j : ℂ)) ^ 3 *
              baseMap h.hv (-(D₀ + 1)) - baseMap h.hv (mass μ k : ℂ)) := by
          simp only [← map_pow, ← map_mul, ← map_sub]; congr 1; field_simp
        rw [hLHS, h0, mul_zero]
      have hC0 := (baseMap h.hv).injective (hC.trans (map_zero _).symm)
      exact hn1 (sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left hm₃c))
    have h1 := hval_of_res_ne (M₂ * u₃ ^ 3 * d₃ - M₃) hres_ne
    have hrewrite : ((M₂ * u₃ ^ 3 * d₃ - M₃ : V) : K) =
        zNet μ u z i j k / (u k i ^ 3 * (z k - z i)) := by
      change m μ j * (u i j / u k i) ^ 3 * ((z i - z j) / (z k - z i)) - m μ k =
        (m μ j * force u z i j + m μ k * force u z i k) / (u k i ^ 3 * (z k - z i))
      unfold force; rw [h.E.symm i k]; field_simp; ring
    rw [hrewrite, V.valuation.map_div, hZ_scale, div_eq_one_iff_eq hZ_pos.ne'] at h1
    exact h1
  · have hres_ne : residue V (M₃ * u₁ ^ 3 * d₁ - M₁ * u₃ ^ 3 * d₃) ≠ 0 := by
      simp only [map_sub, map_mul, map_pow, hU₁_eq, hD₁_eq, hU₃_eq, hD₃_eq]
      change baseMap h.hv (mass μ k : ℂ) *
          baseMap h.hv ((mass μ i : ℂ) * D₀ / (mass μ j : ℂ)) ^ 3 * baseMap h.hv D₀ -
          baseMap h.hv (mass μ i : ℂ) *
          baseMap h.hv ((mass μ k : ℂ) * (-(D₀ + 1)) / (mass μ j : ℂ)) ^ 3 *
          baseMap h.hv (-(D₀ + 1)) ≠ 0
      intro h0
      have hC : baseMap h.hv ((mass μ i : ℂ) * (mass μ k : ℂ) *
          ((mass μ i : ℂ) ^ 2 * D₀ ^ 4 - (mass μ k : ℂ) ^ 2 * (D₀ + 1) ^ 4)) = 0 := by
        have hLHS : baseMap h.hv ((mass μ i : ℂ) * (mass μ k : ℂ) *
            ((mass μ i : ℂ) ^ 2 * D₀ ^ 4 - (mass μ k : ℂ) ^ 2 * (D₀ + 1) ^ 4)) =
            baseMap h.hv (mass μ j : ℂ) ^ 3 * (baseMap h.hv (mass μ k : ℂ) *
              baseMap h.hv ((mass μ i : ℂ) * D₀ / (mass μ j : ℂ)) ^ 3 * baseMap h.hv D₀ -
              baseMap h.hv (mass μ i : ℂ) *
              baseMap h.hv ((mass μ k : ℂ) * (-(D₀ + 1)) / (mass μ j : ℂ)) ^ 3 *
              baseMap h.hv (-(D₀ + 1))) := by
          simp only [← map_pow, ← map_mul, ← map_sub]; congr 1; field_simp
        rw [hLHS, h0, mul_zero]
      have hC0 := (baseMap h.hv).injective (hC.trans (map_zero _).symm)
      exact hn2 (sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left (mul_ne_zero hm₁c hm₃c)))
    have h1 := hval_of_res_ne (M₃ * u₁ ^ 3 * d₁ - M₁ * u₃ ^ 3 * d₃) hres_ne
    have hrewrite : ((M₃ * u₁ ^ 3 * d₁ - M₁ * u₃ ^ 3 * d₃ : V) : K) =
        zNet μ u z j k i / (u k i ^ 3 * (z k - z i)) := by
      change m μ k * (u j k / u k i) ^ 3 * ((z j - z k) / (z k - z i)) -
        m μ i * (u i j / u k i) ^ 3 * ((z i - z j) / (z k - z i)) =
        (m μ k * force u z j k + m μ i * force u z j i) / (u k i ^ 3 * (z k - z i))
      unfold force; rw [h.E.symm j i]; field_simp; ring
    rw [hrewrite, V.valuation.map_div, hZ_scale, div_eq_one_iff_eq hZ_pos.ne'] at h1
    exact h1
  · have hres_ne : residue V (M₁ - M₂ * u₁ ^ 3 * d₁) ≠ 0 := by
      simp only [map_sub, map_mul, map_pow, hU₁_eq, hD₁_eq]
      change baseMap h.hv (mass μ i : ℂ) - baseMap h.hv (mass μ j : ℂ) *
          baseMap h.hv ((mass μ i : ℂ) * D₀ / (mass μ j : ℂ)) ^ 3 * baseMap h.hv D₀ ≠ 0
      intro h0
      have hC : baseMap h.hv ((mass μ i : ℂ) *
          ((mass μ j : ℂ) ^ 2 - (mass μ i : ℂ) ^ 2 * D₀ ^ 4)) = 0 := by
        have hLHS : baseMap h.hv ((mass μ i : ℂ) *
            ((mass μ j : ℂ) ^ 2 - (mass μ i : ℂ) ^ 2 * D₀ ^ 4)) =
            baseMap h.hv (mass μ j : ℂ) ^ 2 * (baseMap h.hv (mass μ i : ℂ) -
              baseMap h.hv (mass μ j : ℂ) *
              baseMap h.hv ((mass μ i : ℂ) * D₀ / (mass μ j : ℂ)) ^ 3 * baseMap h.hv D₀) := by
          simp only [← map_pow, ← map_mul, ← map_sub]; congr 1; field_simp
        rw [hLHS, h0, mul_zero]
      have hC0 := (baseMap h.hv).injective (hC.trans (map_zero _).symm)
      exact hn3 (sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left hm₁c)).symm
    have h1 := hval_of_res_ne (M₁ - M₂ * u₁ ^ 3 * d₁) hres_ne
    have hrewrite : ((M₁ - M₂ * u₁ ^ 3 * d₁ : V) : K) =
        zNet μ u z k i j / (u k i ^ 3 * (z k - z i)) := by
      change m μ i - m μ j * (u j k / u k i) ^ 3 * ((z j - z k) / (z k - z i)) =
        (m μ i * force u z k i + m μ j * force u z k j) / (u k i ^ 3 * (z k - z i))
      unfold force; rw [h.E.symm k j]; field_simp; ring
    rw [hrewrite, V.valuation.map_div, hZ_scale, div_eq_one_iff_eq hZ_pos.ne'] at h1
    exact h1

/-- §16 noncollinearity + bounds for a cancelling triple with `1/4 < μ`. -/
theorem noncollinear_triple_gt_quarter (h : CancellingTriple μ c V u z w i j k) (hμ : 1 / 4 < μ) :
    ∃ (D₀ v₀ : ℂ),
      Lead V ((z j - z k) / (z k - z i)) D₀ ∧
      Lead V ((w j - w k) / (w k - w i)) v₀ ∧
      D₀.im ≠ 0 ∧ v₀.im ≠ 0 ∧
      dPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) D₀ = 0 ∧
      cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 ∧
      (i ≠ 5 ∧ j ≠ 5 ∧ k ≠ 5 → ArgOutsideSixth v₀ ∧ 1 ≤ ‖v₀ - 2‖ ∧ ‖v₀‖ ≤ 6) ∧
      (i ≠ 5 ∧ j ≠ 5 ∧ k = 5 → (1 : ℝ) / 20 ≤ ‖v₀ - 2‖) := by
  obtain ⟨D₀, v₀, _, _, hLd, hLp, _, _, hDp, hvp, _⟩ := h.residue_lifts
  have hmi : 0 < mass μ i := mass_pos_of_pos h.hm i
  have hmj : 0 < mass μ j := mass_pos_of_pos h.hm j
  have hmk : 0 < mass μ k := mass_pos_of_pos h.hm k
  have hB₁ : 0 < mass μ j * mass μ k := mul_pos hmj hmk
  have hB₂ : 0 < mass μ k * mass μ i := mul_pos hmk hmi
  have hB₃ : 0 < mass μ i * mass μ j := mul_pos hmi hmj
  have hBt := triple_masses_gt_quarter hμ h.ij h.ik h.jk
  have hDim : D₀.im ≠ 0 := dPoly_im_ne_zero_of_gt_quarter_triple hB₁ hB₂ hB₃ hBt hDp
  have hvim : v₀.im ≠ 0 := cyclicPoly_im_ne_zero_of_no_real_dPoly hB₁ hB₂ hB₃
    (fun D hD => dPoly_im_ne_zero_of_gt_quarter_triple hB₁ hB₂ hB₃ hBt hD) hvp
  refine ⟨D₀, v₀, hLd, hLp, hDim, hvim, hDp, hvp, ?_, ?_⟩
  · rintro ⟨hi5, hj5, hk5⟩
    have emi : mass μ i = 1 := by unfold mass; simp [show i.val < 5 by have := i.isLt; have : i.val ≠ 5 := fun e => hi5 (Fin.ext e); omega]
    have emj : mass μ j = 1 := by unfold mass; simp [show j.val < 5 by have := j.isLt; have : j.val ≠ 5 := fun e => hj5 (Fin.ext e); omega]
    have emk : mass μ k = 1 := by unfold mass; simp [show k.val < 5 by have := k.isLt; have : k.val ≠ 5 := fun e => hk5 (Fin.ext e); omega]
    rw [emi, emj, emk, one_mul] at hvp
    exact ⟨cyclicPoly_arg_outside_sixth one_pos rfl one_pos le_rfl hvp,
      cyclicPoly_dist_two_ge_one one_pos rfl one_pos le_rfl hvp,
      cyclicPoly_light_norm_le_six one_pos hvp⟩
  · rintro ⟨hi5, hj5, hk5⟩
    have emi : mass μ i = 1 := by unfold mass; simp [show i.val < 5 by have := i.isLt; have : i.val ≠ 5 := fun e => hi5 (Fin.ext e); omega]
    have emj : mass μ j = 1 := by unfold mass; simp [show j.val < 5 by have := j.isLt; have : j.val ≠ 5 := fun e => hj5 (Fin.ext e); omega]
    have emk : mass μ k = μ := by rw [hk5]; unfold mass; simp
    rw [emi, emj, emk, one_mul, mul_one, one_mul] at hvp
    exact cyclicPoly_special_dist_two_ge_twentieth h.hm hvp hvim

/-- §16 proportionality of leading mass-weighted net internal `z`-forces for `1/4 < μ`. -/
theorem triple_z_forces_prop_gt_quarter (h : CancellingTriple μ c V u z w i j k) (hμ : 1 / 4 < μ) :
    let cF := u k i ^ 3 * (z k - z i)
    let cw := w k - w i
    ∃ (gi gj gk pi pj pk : V) (lam : ResidueField V) (r₁₂ r₂₃ r₃₁ : ℂ),
      (gi : K) = zNet μ u z i j k / cF ∧
      (gj : K) = zNet μ u z j k i / cF ∧
      (gk : K) = zNet μ u z k i j / cF ∧
      (pi : K) = (w j - w k) / cw ∧
      (pj : K) = (w k - w i) / cw ∧
      (pk : K) = (w i - w j) / cw ∧
      residue V gi ≠ 0 ∧ residue V gj ≠ 0 ∧ residue V gk ≠ 0 ∧
      residue V pi ≠ 0 ∧ residue V pj ≠ 0 ∧ residue V pk ≠ 0 ∧
      lam ≠ 0 ∧
      baseMap h.hv (mass μ i : ℂ) * residue V gi = lam * residue V pi ∧
      baseMap h.hv (mass μ j : ℂ) * residue V gj = lam * residue V pj ∧
      baseMap h.hv (mass μ k : ℂ) * residue V gk = lam * residue V pk ∧
      r₁₂.im ≠ 0 ∧ r₂₃.im ≠ 0 ∧ r₃₁.im ≠ 0 ∧
      Lead V ((m μ i * zNet μ u z i j k) / (m μ j * zNet μ u z j k i)) r₁₂ ∧
      Lead V ((m μ j * zNet μ u z j k i) / (m μ k * zNet μ u z k i j)) r₂₃ ∧
      Lead V ((m μ k * zNet μ u z k i j) / (m μ i * zNet μ u z i j k)) r₃₁ := by
  have hs := h.scales
  have hznc := h.triple_z_noncancel_ne_quarter hμ.ne'
  set U₀ := V.valuation (u j k)
  set e₀ := V.valuation (w j - w k)
  set d₀ := V.valuation (z j - z k)
  have hup : 0 < U₀ := hs.1
  have hep : 0 < e₀ := hs.2.1
  have hdp : 0 < d₀ := hs.2.2.1
  have hu_ki : V.valuation (u k i) = U₀ := hs.2.2.2.1
  have hu_ij : V.valuation (u i j) = U₀ := hs.2.2.2.2.1
  have hw_ki : V.valuation (w k - w i) = e₀ := hs.2.2.2.2.2.1
  have hw_ij : V.valuation (w i - w j) = e₀ := hs.2.2.2.2.2.2.1
  have hz_ki : V.valuation (z k - z i) = d₀ := hs.2.2.2.2.2.2.2.1
  have hZ_scale : V.valuation (u k i ^ 3 * (z k - z i)) = U₀ ^ 3 * d₀ := by
    rw [map_mul, map_pow, hu_ki, hz_ki]
  have hZ_pos : 0 < U₀ ^ 3 * d₀ := mul_pos (pow_pos hup 3) hdp
  have huki_ne : u k i ≠ 0 := V.valuation.pos_iff.mp (hup.trans_eq hu_ki.symm)
  have hzki_ne : z k - z i ≠ 0 := V.valuation.pos_iff.mp (hdp.trans_eq hz_ki.symm)
  have hwki_ne : w k - w i ≠ 0 := V.valuation.pos_iff.mp (hep.trans_eq hw_ki.symm)
  let cF := u k i ^ 3 * (z k - z i)
  let cw := w k - w i
  let mkV (x : K) (hx : V.valuation x ≤ 1) : V := ⟨x, (V.valuation_le_one_iff _).mp hx⟩
  let gi : V := mkV (zNet μ u z i j k / cF) (by rw [V.valuation.map_div, hznc.1, hZ_scale, div_self hZ_pos.ne'])
  let gj : V := mkV (zNet μ u z j k i / cF) (by rw [V.valuation.map_div, hznc.2.1, hZ_scale, div_self hZ_pos.ne'])
  let gk : V := mkV (zNet μ u z k i j / cF) (by rw [V.valuation.map_div, hznc.2.2, hZ_scale, div_self hZ_pos.ne'])
  let pi : V := mkV ((w j - w k) / cw) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  let pj : V := mkV ((w k - w i) / cw) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  let pk : V := mkV ((w i - w j) / cw) (by rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
  have hunit_res : ∀ (x : V), V.valuation (x : K) = 1 → residue V x ≠ 0 := fun x hx h0 =>
    ((res_zero x).mp h0).ne hx
  have hgi_ne : residue V gi ≠ 0 := hunit_res gi (by show V.valuation (zNet μ u z i j k / cF) = 1; rw [V.valuation.map_div, hznc.1, hZ_scale, div_self hZ_pos.ne'])
  have hgj_ne : residue V gj ≠ 0 := hunit_res gj (by show V.valuation (zNet μ u z j k i / cF) = 1; rw [V.valuation.map_div, hznc.2.1, hZ_scale, div_self hZ_pos.ne'])
  have hgk_ne : residue V gk ≠ 0 := hunit_res gk (by show V.valuation (zNet μ u z k i j / cF) = 1; rw [V.valuation.map_div, hznc.2.2, hZ_scale, div_self hZ_pos.ne'])
  have hpi_ne : residue V pi ≠ 0 := hunit_res pi (by show V.valuation ((w j - w k) / cw) = 1; rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  have hpj_ne : residue V pj ≠ 0 := hunit_res pj (by show V.valuation ((w k - w i) / cw) = 1; rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  have hpk_ne : residue V pk ≠ 0 := hunit_res pk (by show V.valuation ((w i - w j) / cw) = 1; rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
  let M₁ : V := ⟨m μ i, h.hv _⟩
  let M₂ : V := ⟨m μ j, h.hv _⟩
  let M₃ : V := ⟨m μ k, h.hv _⟩
  have hmi : 0 < mass μ i := mass_pos_of_pos h.hm i
  have hmj : 0 < mass μ j := mass_pos_of_pos h.hm j
  have hmk : 0 < mass μ k := mass_pos_of_pos h.hm k
  have hM₂_ne : residue V M₂ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr hmj.ne')
  have hmom : M₁ * gi + M₂ * gj + M₃ * gk = 0 := Subtype.ext (by
    change m μ i * (zNet μ u z i j k / cF) + m μ j * (zNet μ u z j k i / cF) +
      m μ k * (zNet μ u z k i j / cF) = 0
    have L : Laws (m μ) z w u := cut_laws h.E (Equiv.refl _)
    unfold zNet
    rw [L.flip j i, L.flip k i, L.flip k j]
    ring)
  have hmom_res : residue V M₁ * residue V gi + residue V M₂ * residue V gj +
      residue V M₃ * residue V gk = 0 := by
    simpa only [map_add, map_mul, map_zero] using congrArg (residue V) hmom
  have hP_sum : residue V pi + residue V pj + residue V pk = 0 := by
    have hV : pi + pj + pk = 0 := Subtype.ext (by
      change (w j - w k) / cw + (w k - w i) / cw + (w i - w j) / cw = 0
      field_simp; ring)
    simpa only [map_add, map_zero] using congrArg (residue V) hV
  have hwork_exact : m μ i * zNet μ u z i j k * (w i - w k) +
      m μ j * zNet μ u z j k i * (w j - w k) =
      m μ i * m μ j * u i j + m μ j * m μ k * u j k + m μ k * m μ i * u k i := by
    have L : Laws (m μ) z w u := cut_laws h.E (Equiv.refl _)
    unfold zNet
    have w_ij := L.work i j h.ij
    have w_ik := L.work i k h.ik
    have w_jk := L.work j k h.jk
    rw [L.flip j i, h.E.symm k i]
    linear_combination m μ i * m μ j * w_ij + m μ i * m μ k * w_ik + m μ j * m μ k * w_jk
  have hwork_res : residue V M₁ * residue V gi * (-residue V pj) +
      residue V M₂ * residue V gj * residue V pi = 0 := by
    have hV : residue V (M₁ * gi * (-pj) + M₂ * gj * pi) = 0 := by
      rw [res_zero]
      change V.valuation (m μ i * (zNet μ u z i j k / cF) * (-((w k - w i) / cw)) +
        m μ j * (zNet μ u z j k i / cF) * ((w j - w k) / cw)) < 1
      have hrew : m μ i * (zNet μ u z i j k / cF) * (-((w k - w i) / cw)) +
          m μ j * (zNet μ u z j k i / cF) * ((w j - w k) / cw) =
          (m μ i * zNet μ u z i j k * (w i - w k) +
            m μ j * zNet μ u z j k i * (w j - w k)) / (cF * cw) := by
        field_simp; ring
      rw [hrew, hwork_exact]
      have hmet : u k i ^ 2 * (z k - z i) * (w k - w i) = 1 := by
        simpa only [mul_assoc] using h.E.dist k i h.ik.symm
      have hden : cF * cw = u k i := by
        unfold cF cw; linear_combination u k i * hmet
      rw [hden]
      have hscaled : (m μ i * m μ j * u i j + m μ j * m μ k * u j k + m μ k * m μ i * u k i) / u k i =
          m μ i * m μ j * (u i j / u k i) + m μ j * m μ k * (u j k / u k i) + m μ k * m μ i := by
        field_simp
      rw [hscaled]
      let u₁ : V := mkV (u j k / u k i) (by rw [V.valuation.map_div, hu_ki, div_self hup.ne'])
      let u₃ : V := mkV (u i j / u k i) (by rw [V.valuation.map_div, hu_ij, hu_ki, div_self hup.ne'])
      let d₁ : V := mkV ((z j - z k) / (z k - z i)) (by rw [V.valuation.map_div, hz_ki, div_self hdp.ne'])
      let d₃ : V := mkV ((z i - z j) / (z k - z i)) (by rw [V.valuation.map_div, hs.2.2.2.2.2.2.2.2.1, hz_ki, div_self hdp.ne'])
      let p₁ : V := mkV ((w j - w k) / cw) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
      let p₃ : V := mkV ((w i - w j) / cw) (by rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
      have hD_sum : residue V d₁ + 1 + residue V d₃ = 0 := by
        have hV' : d₁ + 1 + d₃ = 0 := Subtype.ext (by
          change (z j - z k) / (z k - z i) + 1 + (z i - z j) / (z k - z i) = 0
          field_simp; ring)
        simpa only [map_add, map_one, map_zero] using congrArg (residue V) hV'
      have hF_scale : V.valuation (u k i ^ 3 * (w k - w i)) = V.valuation (force u w j k) := by
        rw [force, map_mul, map_mul, map_pow, map_pow, hu_ki, hw_ki]
      have hF_pos : 0 < V.valuation (force u w j k) := by
        rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep
      have hci : residue V M₂ * residue V u₃ ^ 3 * residue V p₃ = residue V M₃ := by
        have hV' : residue V (M₂ * u₃ ^ 3 * p₃ - M₃) = 0 := by
          rw [res_zero]
          change V.valuation (m μ j * (u i j / u k i) ^ 3 * ((w i - w j) / cw) - m μ k) < 1
          have hrw : m μ j * (u i j / u k i) ^ 3 * ((w i - w j) / cw) - m μ k =
              (m μ j * force u w i j + m μ k * force u w i k) / (u k i ^ 3 * (w k - w i)) := by
            unfold force cw; rw [h.E.symm i k]; field_simp; ring
          rw [hrw, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
          have e := h.cancel_i; rw [h.force_eq.1, max_self, ← h.force_eq.1, ← h.force_eq.2] at e; exact e
        simp only [map_sub, map_mul, map_pow] at hV'; exact sub_eq_zero.mp hV'
      have hcj : residue V M₃ * residue V u₁ ^ 3 * residue V p₁ =
          residue V M₁ * residue V u₃ ^ 3 * residue V p₃ := by
        have hV' : residue V (M₃ * u₁ ^ 3 * p₁ - M₁ * u₃ ^ 3 * p₃) = 0 := by
          rw [res_zero]
          change V.valuation (m μ k * (u j k / u k i) ^ 3 * ((w j - w k) / cw) -
            m μ i * (u i j / u k i) ^ 3 * ((w i - w j) / cw)) < 1
          have hrw : m μ k * (u j k / u k i) ^ 3 * ((w j - w k) / cw) -
              m μ i * (u i j / u k i) ^ 3 * ((w i - w j) / cw) =
              (m μ k * force u w j k + m μ i * force u w j i) / (u k i ^ 3 * (w k - w i)) := by
            unfold force cw; rw [h.E.symm j i]; field_simp; ring
          rw [hrw, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
          have e := h.cancel_j; rw [force_flip h.E.swap V i j, h.force_eq.2, max_self] at e; rwa [h.force_eq.2]
        simp only [map_sub, map_mul, map_pow] at hV'; exact sub_eq_zero.mp hV'
      have hmet₁ : residue V u₁ ^ 2 * residue V d₁ * residue V p₁ = 1 := by
        have hV' : u₁ ^ 2 * d₁ * p₁ = 1 := Subtype.ext (by
          change (u j k / u k i) ^ 2 * ((z j - z k) / (z k - z i)) * ((w j - w k) / cw) = 1
          rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
            h.E.dist j k h.jk, h.E.dist k i h.ik.symm, div_one])
        simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV'
      have hmet₃ : residue V u₃ ^ 2 * residue V d₃ * residue V p₃ = 1 := by
        have hV' : u₃ ^ 2 * d₃ * p₃ = 1 := Subtype.ext (by
          change (u i j / u k i) ^ 2 * ((z i - z j) / (z k - z i)) * ((w i - w j) / cw) = 1
          rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
            h.E.dist i j h.ij, h.E.dist k i h.ik.symm, div_one])
        simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV'
      have hB₁_eq : residue V M₂ * residue V M₃ * residue V u₁ ^ 3 * residue V p₁ =
          residue V M₃ * residue V M₁ := by
        calc _ = residue V M₂ * (residue V M₃ * residue V u₁ ^ 3 * residue V p₁) := by ring
          _ = residue V M₂ * (residue V M₁ * residue V u₃ ^ 3 * residue V p₃) := by rw [hcj]
          _ = residue V M₁ * (residue V M₂ * residue V u₃ ^ 3 * residue V p₃) := by ring
          _ = residue V M₃ * residue V M₁ := by rw [hci]; ring
      have hB₃_eq : residue V M₁ * residue V M₂ * residue V u₃ ^ 3 * residue V p₃ =
          residue V M₃ * residue V M₁ := by
        calc _ = residue V M₁ * (residue V M₂ * residue V u₃ ^ 3 * residue V p₃) := by ring
          _ = residue V M₃ * residue V M₁ := by rw [hci]; ring
      have h1 : residue V M₂ * residue V M₃ * residue V u₁ =
          residue V M₃ * residue V M₁ * residue V d₁ := by
        linear_combination residue V d₁ * hB₁_eq -
          residue V M₂ * residue V M₃ * residue V u₁ * hmet₁
      have h3 : residue V M₁ * residue V M₂ * residue V u₃ =
          residue V M₃ * residue V M₁ * residue V d₃ := by
        linear_combination residue V d₃ * hB₃_eq -
          residue V M₁ * residue V M₂ * residue V u₃ * hmet₃
      apply (res_zero (M₁ * M₂ * u₃ + M₂ * M₃ * u₁ + M₃ * M₁)).mp
      simp only [map_add, map_mul]
      rw [h1, h3]
      calc residue V M₃ * residue V M₁ * residue V d₃ +
              residue V M₃ * residue V M₁ * residue V d₁ + residue V M₃ * residue V M₁
          = residue V M₃ * residue V M₁ * (residue V d₁ + 1 + residue V d₃) := by ring
        _ = 0 := by rw [hD_sum, mul_zero]
    simp only [map_add, map_mul, map_neg] at hV
    exact hV
  let lam : ResidueField V := residue V M₂ * residue V gj / residue V pj
  have hlam_ne : lam ≠ 0 := div_ne_zero (mul_ne_zero hM₂_ne hgj_ne) hpj_ne
  have hprop_j : residue V M₂ * residue V gj = lam * residue V pj := by
    unfold lam; field_simp
  have hprop_i : residue V M₁ * residue V gi = lam * residue V pi := by
    unfold lam; field_simp; linear_combination -hwork_res
  have hprop_k : residue V M₃ * residue V gk = lam * residue V pk := by
    linear_combination hmom_res - hprop_i - hprop_j - lam * hP_sum
  obtain ⟨_, v₀, _, hLp, _, hvim, _, hvp, _, _⟩ := h.noncollinear_triple_gt_quarter hμ
  have hB₁_pos : 0 < mass μ j * mass μ k := mul_pos hmj hmk
  have hB₂_pos : 0 < mass μ k * mass μ i := mul_pos hmk hmi
  have hB₃_pos : 0 < mass μ i * mass μ j := mul_pos hmi hmj
  obtain ⟨hv0_ne, hv0_p1⟩ := cyclicPoly_ne_zero_neg_one hB₁_pos hB₂_pos hB₃_pos hvp
  have hpi_res : residue V pi = baseMap h.hv v₀ := by
    obtain ⟨_, v₀', _, _, _, hLp', _, hres', _, _, _⟩ := h.residue_lifts
    have heq : v₀' = v₀ := hLp'.unique hLp h.hv
    rwa [heq] at hres'
  have hpj_res : residue V pj = 1 := by
    have : pj = 1 := Subtype.ext (div_self hwki_ne)
    rw [this, map_one]
  have hpk_res : residue V pk = baseMap h.hv (-(v₀ + 1)) := by
    rw [map_neg, map_add, map_one]; linear_combination hP_sum - hpi_res - hpj_res
  let r₁₂ : ℂ := v₀
  let r₂₃ : ℂ := (-(v₀ + 1))⁻¹
  let r₃₁ : ℂ := -(v₀ + 1) / v₀
  have hr₁₂_im : r₁₂.im ≠ 0 := hvim
  have hr₂₃_im : r₂₃.im ≠ 0 := by
    unfold r₂₃
    intro h0
    rw [Complex.inv_im, Complex.neg_im, Complex.add_im, Complex.one_im, add_zero, neg_neg,
      div_eq_zero_iff] at h0
    rcases h0 with h1 | h1
    · exact hvim h1
    · exact hv0_p1 (Complex.normSq_eq_zero.mp (by rwa [Complex.normSq_neg] at h1))
  have hr₃₁_im : r₃₁.im ≠ 0 := by
    unfold r₃₁
    have heq : -(v₀ + 1) / v₀ = -1 - v₀⁻¹ := by field_simp; ring
    rw [heq]
    intro h0
    rw [Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.inv_im, neg_zero, zero_sub,
      neg_div, neg_neg, div_eq_zero_iff] at h0
    rcases h0 with h1 | h1
    · exact hvim h1
    · exact hv0_ne (Complex.normSq_eq_zero.mp h1)
  have hlead_pair : ∀ {ga gb pa pb : V} {xa xb : K} {ma mb : ℝ} {r : ℂ}
      (hga : (ga : K) = xa / cF) (hgb : (gb : K) = xb / cF)
      (hga_res : baseMap h.hv (ma : ℂ) * residue V ga = lam * residue V pa)
      (hgb_res : baseMap h.hv (mb : ℂ) * residue V gb = lam * residue V pb)
      (hgb_ne : residue V gb ≠ 0) (hpb_ne : residue V pb ≠ 0)
      (hmb_pos : 0 < mb)
      (hr : residue V pa / residue V pb = baseMap h.hv r),
      Lead V ((realK ma * xa) / (realK mb * xb)) r := by
    intro ga gb pa pb xa xb ma mb r hga hgb hgar hgbr hgbn hpbn hmbp hr
    let Ma : V := ⟨realK ma, h.hv _⟩
    let Mb : V := ⟨realK mb, h.hv _⟩
    have hMbn : residue V Mb ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr hmbp.ne')
    have hval_den : V.valuation ((Mb * gb : V) : K) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).mpr (Mb * gb).property)
        (le_of_not_gt fun hlt => (mul_ne_zero hMbn hgbn) ((res_zero _).mpr hlt))
    have hmem : (Ma * ga : V).val / (Mb * gb : V).val ∈ V :=
      (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, hval_den, div_one]
        exact (V.valuation_le_one_iff _).mpr (Ma * ga).property)
    let q : V := ⟨(Ma * ga : V).val / (Mb * gb : V).val, hmem⟩
    have hq_res : residue V q = baseMap h.hv r := by
      have hmul : q * (Mb * gb) = Ma * ga := Subtype.ext (by
        have hdn : (Mb * gb : V).val ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hval_den.symm)
        change ((Ma * ga : V).val / (Mb * gb : V).val) * (Mb * gb : V).val = (Ma * ga : V).val
        exact div_mul_cancel₀ _ hdn)
      have hrm := congrArg (residue V) hmul
      simp only [map_mul] at hrm
      apply mul_right_cancel₀ (mul_ne_zero hMbn hgbn)
      rw [hrm]
      change baseMap h.hv (ma : ℂ) * residue V ga = baseMap h.hv r * (baseMap h.hv (mb : ℂ) * residue V gb)
      rw [hgar, hgbr, ← mul_assoc, mul_comm (baseMap h.hv r) lam, mul_assoc, ← hr,
        div_mul_cancel₀ _ hpbn]
    have hq_eq : (q : K) = (realK ma * xa) / (realK mb * xb) := by
      change (realK ma * (ga : K)) / (realK mb * (gb : K)) = _
      rw [hga, hgb]
      have hcfn : cF ≠ 0 := V.valuation.pos_iff.mp (hZ_pos.trans_eq hZ_scale.symm)
      field_simp
    simpa only [hq_eq] using lead_of_residue_eq_baseMap h.hv hq_res
  refine ⟨gi, gj, gk, pi, pj, pk, lam, r₁₂, r₂₃, r₃₁,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hgi_ne, hgj_ne, hgk_ne, hpi_ne, hpj_ne, hpk_ne, hlam_ne,
    hprop_i, hprop_j, hprop_k, hr₁₂_im, hr₂₃_im, hr₃₁_im, ?_, ?_, ?_⟩
  · exact hlead_pair rfl rfl hprop_i hprop_j hgj_ne hpj_ne hmj (by rw [hpi_res, hpj_res, div_one])
  · exact hlead_pair rfl rfl hprop_j hprop_k hgk_ne hpk_ne hmk (by rw [hpj_res, hpk_res, one_div, ← map_inv₀])
  · exact hlead_pair rfl rfl hprop_k hprop_i hgi_ne hpi_ne hmi (by rw [hpk_res, hpi_res, ← map_div₀])

end CancellingTriple

end
end Six.Radial
#print axioms Six.Radial.dPoly_no_fourth_prop_ne_quarter
#print axioms Six.Radial.cyclicPoly_special_dist_two_ge_twentieth
#print axioms Six.Radial.CancellingTriple.triple_z_noncancel_ne_quarter
#print axioms Six.Radial.CancellingTriple.noncollinear_triple_gt_quarter
#print axioms Six.Radial.CancellingTriple.triple_z_forces_prop_gt_quarter

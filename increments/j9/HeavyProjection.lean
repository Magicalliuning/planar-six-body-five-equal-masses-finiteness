import LeadingValues
/-! Pure real/complex energy bounds for the `μ > 1` large active group proof:
1. Single-link bound: `5^(1/3) * μ^(2/3) < 5 * (μ + 2) / (μ + 5)^(1/3)`.
2. Triple-link bound: `(2 + 4^(1/3)) * μ^(2/3) < 5 * (μ + 2) / (μ + 5)^(1/3)`.
3. Three-coordinate projection inequality table (§13 of `body.tex`) for
   weight/force rows `(μ, 1, 4) / (μ, 1, 1)` and `(1, 1, μ + 3) / (1, 1, μ)`
   (plus monotonicity in the force coefficients `dᵢ`). -/
namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

private lemma cube_47_gap {μ c : ℝ} (hm : 0 < μ) (_hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    47 * μ ^ 2 * (5 + μ) < (5 + μ) * c ^ 3 := by
  have poly : 47 * μ ^ 2 * (5 + μ) < (5 * (2 + μ)) ^ 3 := by
    have : (5 * (2 + μ)) ^ 3 - 47 * μ ^ 2 * (5 + μ) =
        78 * μ ^ 3 + 515 * μ ^ 2 + 1500 * μ + 1000 := by ring
    nlinarith [sq_nonneg μ, mul_pos hm (sq_pos_of_pos hm)]
  exact poly.trans strict

lemma cbrt_gap_bound {μ c t r : ℝ} (hm : 0 < μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (tp : 0 < t) (ht : t ^ 3 = μ) (rp : 0 < r) (hr : r ^ 3 = 4) :
    (2 + r) * t ^ 2 < c := by
  have hr_lt : r < 8 / 5 := by
    apply (pow_lt_pow_iff_left₀ rp.le (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [hr]; norm_num
  have h2r : (2 + r) ^ 3 < 47 := by
    have h1 : (2 + r) ^ 3 < (18 / 5 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide : 3 ≠ 0)
    exact h1.trans (by norm_num)
  have hcube : ((2 + r) * t ^ 2) ^ 3 < c ^ 3 := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 5 + μ by linarith)
    have ht6 : (t ^ 2) ^ 3 = μ ^ 2 := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht]
    rw [mul_pow, ht6]
    have hle : (5 + μ) * ((2 + r) ^ 3 * μ ^ 2) < 47 * μ ^ 2 * (5 + μ) := by
      have : (5 + μ) * μ ^ 2 > 0 := by positivity
      nlinarith
    exact hle.trans (cube_47_gap hm hc strict)
  exact (pow_lt_pow_iff_left₀ (by positivity) hc.le (by decide : 3 ≠ 0)).mp hcube

lemma single_link_real_bound {μ c m₁ m₂ : ℝ} (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (h1 : m₁ = μ ∧ m₂ = 1 ∨ m₁ = 1 ∧ m₂ = μ ∨ m₁ = 1 ∧ m₂ = 1)
    {x : ℝ} (hx : 0 ≤ x)
    (hx_cube : x ^ 3 ≤ (5 + μ - m₁) / ((5 + μ) * m₂)) :
    m₁ * m₂ * x < c := by
  have hmp : 0 < μ := zero_lt_one.trans_le hm
  obtain ⟨t, tp, ht⟩ := positive_cube_root hmp
  obtain ⟨r, rp, hr⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 4)
  have hbound : (m₁ * m₂ * x) ^ 3 ≤ 47 * μ ^ 2 := by
    have hmul : (m₁ * m₂ * x) ^ 3 ≤ m₁ ^ 3 * m₂ ^ 2 * ((5 + μ - m₁) / (5 + μ)) := by
      rw [mul_pow, mul_pow]
      have h1' : (m₁ ^ 3 * m₂ ^ 3) * x ^ 3 ≤
          (m₁ ^ 3 * m₂ ^ 3) * ((5 + μ - m₁) / ((5 + μ) * m₂)) :=
        mul_le_mul_of_nonneg_left hx_cube (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity)
      have hm2_pos : 0 < m₂ := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
      have : m₁ ^ 3 * m₂ ^ 3 * ((5 + μ - m₁) / ((5 + μ) * m₂)) =
          m₁ ^ 3 * m₂ ^ 2 * ((5 + μ - m₁) / (5 + μ)) := by field_simp
      exact h1'.trans_eq this
    rcases h1 with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
    · rw [hm1, hm2] at hmul ⊢
      refine hmul.trans ?_
      have : μ ^ 3 * 1 ^ 2 * ((5 + μ - μ) / (5 + μ)) = 5 * μ ^ 3 / (5 + μ) := by ring
      rw [this, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg μ]
    · rw [hm1, hm2] at hmul ⊢
      refine hmul.trans ?_
      have : 1 ^ 3 * μ ^ 2 * ((5 + μ - 1) / (5 + μ)) = μ ^ 2 * ((4 + μ) / (5 + μ)) := by ring
      rw [this]
      have hfrac : (4 + μ) / (5 + μ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [sq_nonneg μ]
    · rw [hm1, hm2] at hmul ⊢
      refine hmul.trans ?_
      have hμ2 : 1 ≤ μ ^ 2 := by nlinarith
      have hfrac : (5 + μ - 1) / (5 + μ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
  have hlt : (m₁ * m₂ * x) ^ 3 < c ^ 3 := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 5 + μ by linarith)
    exact (mul_le_mul_of_nonneg_left hbound (by linarith)).trans_lt
      (by linarith [cube_47_gap hmp hc strict])
  have hnn : 0 ≤ m₁ * m₂ * x := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
  exact (pow_lt_pow_iff_left₀ hnn hc.le (by decide : 3 ≠ 0)).mp hlt

lemma triple_link_real_bound {μ c mB mC mE L : ℝ} (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (_hL : mB + mC + L = 5 + μ)
    (hcases : (mB = μ ∧ mC = 1 ∧ mE = 1 ∧ L = 4) ∨
              (mB = 1 ∧ mC = μ ∧ mE = 1 ∧ L = 4) ∨
              (mB = 1 ∧ mC = 1 ∧ mE = μ ∧ L = μ + 3) ∨
              (mB = 1 ∧ mC = 1 ∧ mE = 1 ∧ L = μ + 3))
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (h1 : x₁ ^ 3 ≤ L / ((5 + μ) * mE))
    (h2 : x₂ ^ 3 ≤ L / ((5 + μ) * mE))
    (h3 : x₃ ^ 3 ≤ 1 / (mB + mC)) :
    mB * mE * x₁ + mC * mE * x₂ + mB * mC * x₃ < c := by
  have hmp : 0 < μ := zero_lt_one.trans_le hm
  obtain ⟨t, tp, ht⟩ := positive_cube_root hmp
  obtain ⟨r, rp, hr⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 4)
  have ht2_gt1 : 1 ≤ t ^ 2 := by
    have ht1 : 1 ≤ t := (pow_le_pow_iff_left₀ zero_le_one tp.le (by decide : 3 ≠ 0)).mp
      (by rw [one_pow, ht]; exact hm)
    nlinarith
  have hMpos : 0 < 5 + μ := by linarith
  have hsum_le : mB * mE * x₁ + mC * mE * x₂ + mB * mC * x₃ ≤ (2 + r) * t ^ 2 := by
    rcases hcases with ⟨hmB, hmC, hmE, hLv⟩ | ⟨hmB, hmC, hmE, hLv⟩ |
        ⟨hmB, hmC, hmE, hLv⟩ | ⟨hmB, hmC, hmE, hLv⟩
    · -- mB = μ, mC = 1, mE = 1, L = 4
      simp only [hmB, hmC, hmE, hLv] at h1 h2 h3 ⊢
      have hb1 : μ * 1 * x₁ ≤ r * t ^ 2 := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, mul_pow, show (t ^ 2) ^ 3 = μ ^ 2 by
            rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht], hr, one_pow, mul_one]
        calc μ ^ 3 * x₁ ^ 3 ≤ μ ^ 3 * (4 / ((5 + μ) * 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * μ ^ 2 * (μ / (5 + μ)) := by ring
          _ ≤ 4 * μ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMpos).mpr (by linarith)) (by positivity)
          _ = 4 * μ ^ 2 := mul_one _
      have hb2 : 1 * 1 * x₂ ≤ 1 := by
        apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
        simp only [one_mul, one_pow]
        exact h2.trans ((div_le_one (by positivity)).mpr (by linarith))
      have hb3 : μ * 1 * x₃ ≤ t ^ 2 := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, show (t ^ 2) ^ 3 = μ ^ 2 by
            rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht], one_pow, mul_one]
        calc μ ^ 3 * x₃ ^ 3 ≤ μ ^ 3 * (1 / (μ + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = μ ^ 2 * (μ / (μ + 1)) := by ring
          _ ≤ μ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
          _ = μ ^ 2 := mul_one _
      linarith
    · -- mB = 1, mC = μ, mE = 1, L = 4
      simp only [hmB, hmC, hmE, hLv] at h1 h2 h3 ⊢
      have hb1 : 1 * 1 * x₁ ≤ 1 := by
        apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
        simp only [one_mul, one_pow]
        exact h1.trans ((div_le_one (by positivity)).mpr (by linarith))
      have hb2 : μ * 1 * x₂ ≤ r * t ^ 2 := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, mul_pow, show (t ^ 2) ^ 3 = μ ^ 2 by
            rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht], hr, one_pow, mul_one]
        calc μ ^ 3 * x₂ ^ 3 ≤ μ ^ 3 * (4 / ((5 + μ) * 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 4 * μ ^ 2 * (μ / (5 + μ)) := by ring
          _ ≤ 4 * μ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMpos).mpr (by linarith)) (by positivity)
          _ = 4 * μ ^ 2 := mul_one _
      have hb3 : 1 * μ * x₃ ≤ t ^ 2 := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, show (t ^ 2) ^ 3 = μ ^ 2 by
            rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht], one_pow, one_mul]
        calc μ ^ 3 * x₃ ^ 3 ≤ μ ^ 3 * (1 / (1 + μ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = μ ^ 2 * (μ / (1 + μ)) := by ring
          _ ≤ μ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
          _ = μ ^ 2 := mul_one _
      linarith
    · -- mB = 1, mC = 1, mE = μ, L = μ + 3
      simp only [hmB, hmC, hmE, hLv] at h1 h2 h3 ⊢
      have hbe (x : ℝ) (hx : 0 ≤ x) (hxc : x ^ 3 ≤ (μ + 3) / ((5 + μ) * μ)) :
          1 * μ * x ≤ t ^ 2 := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, show (t ^ 2) ^ 3 = μ ^ 2 by
            rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht], one_pow, one_mul]
        calc μ ^ 3 * x ^ 3 ≤ μ ^ 3 * ((μ + 3) / ((5 + μ) * μ)) :=
              mul_le_mul_of_nonneg_left hxc (by positivity)
          _ = μ ^ 2 * ((μ + 3) / (5 + μ)) := by field_simp
          _ ≤ μ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMpos).mpr (by linarith)) (by positivity)
          _ = μ ^ 2 := mul_one _
      have hb1 := hbe x₁ hx₁ h1
      have hb2 := hbe x₂ hx₂ h2
      have hb3 : 1 * 1 * x₃ ≤ 1 := by
        apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
        simp only [one_mul, one_pow]
        exact h3.trans ((div_le_one (by norm_num)).mpr (by norm_num))
      have hr1 : 1 < r := (pow_lt_pow_iff_left₀ zero_le_one rp.le (by decide : 3 ≠ 0)).mp
        (by rw [one_pow, hr]; norm_num)
      nlinarith
    · -- mB = 1, mC = 1, mE = 1, L = μ + 3
      simp only [hmB, hmC, hmE, hLv] at h1 h2 h3 ⊢
      have hbe (x : ℝ) (hx : 0 ≤ x) (hxc : x ^ 3 ≤ (μ + 3) / ((5 + μ) * 1)) :
          1 * 1 * x ≤ 1 := by
        apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
        simp only [one_mul, one_pow]
        exact hxc.trans ((div_le_one (by positivity)).mpr (by linarith))
      have hb1 := hbe x₁ hx₁ h1
      have hb2 := hbe x₂ hx₂ h2
      have hb3 : 1 * 1 * x₃ ≤ 1 := by
        apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
        simp only [one_mul, one_pow]
        exact h3.trans ((div_le_one (by norm_num)).mpr (by norm_num))
      have hr1 : 1 < r := (pow_lt_pow_iff_left₀ zero_le_one rp.le (by decide : 3 ≠ 0)).mp
        (by rw [one_pow, hr]; norm_num)
      nlinarith
  exact hsum_le.trans_lt (cbrt_gap_bound hmp hc strict tp ht rp hr)

private lemma proj_poly_aux (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (a b c di dj dk : ℝ)
    (hdata : (a = 1 + s ∧ b = 1 ∧ c = 4 ∧ di = 1 + s ∧ dj = 1 ∧ dk = 1) ∨
             (a = 1 + s ∧ b = 4 ∧ c = 1 ∧ di = 1 + s ∧ dj = 1 ∧ dk = 1) ∨
             (a = 1 ∧ b = 1 + s ∧ c = 4 ∧ di = 1 ∧ dj = 1 + s ∧ dk = 1) ∨
             (a = 1 ∧ b = 4 ∧ c = 1 + s ∧ di = 1 ∧ dj = 1 ∧ dk = 1 + s) ∨
             (a = 4 ∧ b = 1 + s ∧ c = 1 ∧ di = 1 ∧ dj = 1 + s ∧ dk = 1) ∨
             (a = 4 ∧ b = 1 ∧ c = 1 + s ∧ di = 1 ∧ dj = 1 ∧ dk = 1 + s) ∨
             (a = 1 ∧ b = 1 ∧ c = s + 4 ∧ di = 1 ∧ dj = 1 ∧ dk = 1 + s) ∨
             (a = 1 ∧ b = s + 4 ∧ c = 1 ∧ di = 1 ∧ dj = 1 + s ∧ dk = 1) ∨
             (a = s + 4 ∧ b = 1 ∧ c = 1 ∧ di = 1 + s ∧ dj = 1 ∧ dk = 1)) :
    0 < (5 * (3 + s)) ^ 3 * (1 + v) ^ 4 *
        (a * (b * (1 + v) + c * (1 + 2 * v)) * (1 + 2 * v) ^ 2) ^ 2 -
        (a * b * (1 + v) ^ 2 + a * c * (1 + 2 * v) ^ 2 + b * c * v ^ 2) ^ 3 *
        (di * (dj * (1 + 2 * v) ^ 2 + dk * (1 + v) ^ 2)) ^ 2 := by
  rcases hdata with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    (ring_nf; positivity)

private lemma proj_poly_pos {a b c di dj dk μ h : ℝ}
    (hm : 1 ≤ μ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hdata : (a = μ ∧ b = 1 ∧ c = 4 ∧ di = μ ∧ dj = 1 ∧ dk = 1) ∨
             (a = μ ∧ b = 4 ∧ c = 1 ∧ di = μ ∧ dj = 1 ∧ dk = 1) ∨
             (a = 1 ∧ b = μ ∧ c = 4 ∧ di = 1 ∧ dj = μ ∧ dk = 1) ∨
             (a = 1 ∧ b = 4 ∧ c = μ ∧ di = 1 ∧ dj = 1 ∧ dk = μ) ∨
             (a = 4 ∧ b = μ ∧ c = 1 ∧ di = 1 ∧ dj = μ ∧ dk = 1) ∨
             (a = 4 ∧ b = 1 ∧ c = μ ∧ di = 1 ∧ dj = 1 ∧ dk = μ) ∨
             (a = 1 ∧ b = 1 ∧ c = μ + 3 ∧ di = 1 ∧ dj = 1 ∧ dk = μ) ∨
             (a = 1 ∧ b = μ + 3 ∧ c = 1 ∧ di = 1 ∧ dj = μ ∧ dk = 1) ∨
             (a = μ + 3 ∧ b = 1 ∧ c = 1 ∧ di = μ ∧ dj = 1 ∧ dk = 1)) :
    (a * b + a * c * (1 + h) ^ 2 + b * c * h ^ 2) ^ 3 *
      (di * (dj * (1 + h) ^ 2 + dk)) ^ 2 <
    (5 * (2 + μ)) ^ 3 * (1 + h) ^ 4 * (a * (b + c * (1 + h))) ^ 2 := by
  let s := μ - 1
  have hs : 0 ≤ s := sub_nonneg.mpr hm
  have hμ : μ = 1 + s := by ring
  by_cases hh : h = 1
  · subst h
    rcases hdata with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      (rw [← sub_pos, hμ]; ring_nf; positivity)
  · have hlt : h < 1 := h1.lt_of_ne hh
    have h1h : 0 < 1 - h := sub_pos.mpr hlt
    let v := h / (1 - h)
    have hv : 0 ≤ v := div_nonneg h0 h1h.le
    have h1v : 0 < 1 + v := by positivity
    have h_eq : h = v / (1 + v) := by
      unfold v; field_simp; ring
    have hpos : 0 < (5 * (2 + μ)) ^ 3 * (1 + v) ^ 4 *
        (a * (b * (1 + v) + c * (1 + 2 * v)) * (1 + 2 * v) ^ 2) ^ 2 -
        (a * b * (1 + v) ^ 2 + a * c * (1 + 2 * v) ^ 2 + b * c * v ^ 2) ^ 3 *
        (di * (dj * (1 + 2 * v) ^ 2 + dk * (1 + v) ^ 2)) ^ 2 := by
      rw [hμ, show 2 + (1 + s) = 3 + s by ring]
      apply proj_poly_aux s v hs hv a b c di dj dk
      rw [hμ, show 1 + s + 3 = s + 4 by ring] at hdata
      exact hdata
    have hid : (5 * (2 + μ)) ^ 3 * (1 + h) ^ 4 * (a * (b + c * (1 + h))) ^ 2 -
        (a * b + a * c * (1 + h) ^ 2 + b * c * h ^ 2) ^ 3 *
        (di * (dj * (1 + h) ^ 2 + dk)) ^ 2 =
        ((5 * (2 + μ)) ^ 3 * (1 + v) ^ 4 *
          (a * (b * (1 + v) + c * (1 + 2 * v)) * (1 + 2 * v) ^ 2) ^ 2 -
         (a * b * (1 + v) ^ 2 + a * c * (1 + 2 * v) ^ 2 + b * c * v ^ 2) ^ 3 *
          (di * (dj * (1 + 2 * v) ^ 2 + dk * (1 + v) ^ 2)) ^ 2) / (1 + v) ^ 10 := by
      rw [h_eq]; field_simp; ring
    have : 0 < (5 * (2 + μ)) ^ 3 * (1 + h) ^ 4 * (a * (b + c * (1 + h))) ^ 2 -
        (a * b + a * c * (1 + h) ^ 2 + b * c * h ^ 2) ^ 3 *
        (di * (dj * (1 + h) ^ 2 + dk)) ^ 2 := by
      rw [hid]; exact div_pos hpos (pow_pos h1v 10)
    linarith

private lemma fin3_univ_eq {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  fin_cases p <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma fin3_erase_eq {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (Finset.univ : Finset (Fin 3)).erase i = {j, k} := by
  ext p; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases p <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma fin3_perm {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

set_option maxHeartbeats 400000 in
/-- §13 projection impossibility: three complex coordinates `ξ₁, ξ₂, ξ₃` with
weights `(w₁, w₂, w₃)` summing to `5 + μ`, force coefficients `dᵢ * dⱼ`,
zero weighted mean, weighted square sum `c > 0`, and antisymmetric inverse-square
force rows cannot satisfy `(5 * (2 + μ))^3 < (5 + μ) * c^3`. -/
theorem heavy_projection_impossible {μ c : ℝ} (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (mB mC mE L : ℝ)
    (hdata : (mB = μ ∧ mC = 1 ∧ mE = 1 ∧ L = 4) ∨
             (mB = 1 ∧ mC = μ ∧ mE = 1 ∧ L = 4) ∨
             (mB = 1 ∧ mC = 1 ∧ mE = μ ∧ L = μ + 3) ∨
             (mB = 1 ∧ mC = 1 ∧ mE = 1 ∧ L = μ + 3))
    (ξ : Fin 3 → ℂ) (u : Fin 3 → Fin 3 → ℂ)
    (hmean : (mB : ℂ) * ξ 0 + (mC : ℂ) * ξ 1 + (L : ℂ) * ξ 2 = 0)
    (hsq : (mB : ℂ) * ξ 0 ^ 2 + (mC : ℂ) * ξ 1 ^ 2 + (L : ℂ) * ξ 2 ^ 2 = (c : ℂ))
    (hmet : ∀ p q : Fin 3, p ≠ q → u p q ^ 2 * (ξ p - ξ q) ^ 2 = 1)
    (_hsym : ∀ p q : Fin 3, u p q = u q p)
    (hrow : ∀ p : Fin 3,
      (![mB, mC, L] p : ℂ) * ξ p =
        ∑ q ∈ Finset.univ.erase p,
          (![mB, mC, mE] p * ![mB, mC, mE] q : ℂ) * u p q ^ 3 * (ξ p - ξ q)) :
    False := by
  let w : Fin 3 → ℝ := ![mB, mC, L]
  let d : Fin 3 → ℝ := ![mB, mC, mE]
  have hM : w 0 + w 1 + w 2 = 5 + μ := by
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hdata with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h4] <;> ring
  have hw_pos (p : Fin 3) : 0 < w p := by
    fin_cases p <;> simp only [w] <;>
      (rcases hdata with ⟨h1, h2, _, h4⟩ | ⟨h1, h2, _, h4⟩ |
          ⟨h1, h2, _, h4⟩ | ⟨h1, h2, _, h4⟩ <;> simp [h1, h2, h4] <;> linarith)
  have hd_pos (p : Fin 3) : 0 < d p := by
    rcases hdata with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
        ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
      (fin_cases p <;> simp only [d, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2, h3] <;> linarith)
  -- Raise `d` monotonically to `d'` matching Row 1 or Row 2 of §13 table
  let d' : Fin 3 → ℝ := if mB = μ ∨ mC = μ then ![mB, mC, 1] else ![1, 1, μ]
  have hd_le (p : Fin 3) : d p ≤ d' p := by
    simp only [d, d']
    split_ifs with h
    · rcases hdata with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
          ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
      · fin_cases p <;> simp [h1, h2, h3]
      · fin_cases p <;> simp [h1, h2, h3]
      · have hμ1 : μ = 1 := by rcases h with h | h <;> linarith
        fin_cases p <;> simp [h1, h2, h3, hμ1]
      · fin_cases p <;> simp [h1, h2, h3]
    · rcases hdata with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩ |
          ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
      · exact (h (.inl h1)).elim
      · exact (h (.inr h2)).elim
      · fin_cases p <;> simp [h1, h2, h3]
      · fin_cases p <;> simp [h1, h2, h3]; linarith
  -- Take real parts and sort
  let x : Fin 3 → ℝ := fun p => (ξ p).re
  have hmean_re : w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = 0 := by
    have h := congrArg Complex.re hmean
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    exact h
  have hc_le : c ≤ w 0 * x 0 ^ 2 + w 1 * x 1 ^ 2 + w 2 * x 2 ^ 2 := by
    have h := congrArg Complex.re hsq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sq] at h
    have h0 : 0 ≤ (ξ 0).im * (ξ 0).im := mul_self_nonneg _
    have h1 : 0 ≤ (ξ 1).im * (ξ 1).im := mul_self_nonneg _
    have h2 : 0 ≤ (ξ 2).im * (ξ 2).im := mul_self_nonneg _
    have hw0 := (hw_pos 0).le; have hw1 := (hw_pos 1).le; have hw2 := (hw_pos 2).le
    simp only [w, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sq] at hw0 hw1 hw2 ⊢
    nlinarith
  -- Helper proving contradiction from any ordered permutation `(i, j, k)` with `g₁ ≥ g₂`
  have kill_ordered (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (hord : σ * x i ≤ σ * x j ∧ σ * x j ≤ σ * x k)
      (hgap : σ * x k - σ * x j ≤ σ * x j - σ * x i)
      (htab : (w i = μ ∧ w j = 1 ∧ w k = 4 ∧ d' i = μ ∧ d' j = 1 ∧ d' k = 1) ∨
              (w i = μ ∧ w j = 4 ∧ w k = 1 ∧ d' i = μ ∧ d' j = 1 ∧ d' k = 1) ∨
              (w i = 1 ∧ w j = μ ∧ w k = 4 ∧ d' i = 1 ∧ d' j = μ ∧ d' k = 1) ∨
              (w i = 1 ∧ w j = 4 ∧ w k = μ ∧ d' i = 1 ∧ d' j = 1 ∧ d' k = μ) ∨
              (w i = 4 ∧ w j = μ ∧ w k = 1 ∧ d' i = 1 ∧ d' j = μ ∧ d' k = 1) ∨
              (w i = 4 ∧ w j = 1 ∧ w k = μ ∧ d' i = 1 ∧ d' j = 1 ∧ d' k = μ) ∨
              (w i = 1 ∧ w j = 1 ∧ w k = μ + 3 ∧ d' i = 1 ∧ d' j = 1 ∧ d' k = μ) ∨
              (w i = 1 ∧ w j = μ + 3 ∧ w k = 1 ∧ d' i = 1 ∧ d' j = μ ∧ d' k = 1) ∨
              (w i = μ + 3 ∧ w j = 1 ∧ w k = 1 ∧ d' i = μ ∧ d' j = 1 ∧ d' k = 1)) : False := by
    let yi := σ * x i; let yj := σ * x j; let yk := σ * x k
    have hsum_eq : w i * yi + w j * yj + w k * yk = 0 := by
      have huniv : ∑ p : Fin 3, w p * x p = w i * x i + w j * x j + w k * x k := by
        have hfin := fin3_univ_eq ij ik jk
        rw [hfin, Finset.sum_insert (by simp [ij, ik]), Finset.sum_pair jk]; ring
      have h0 : ∑ p : Fin 3, w p * x p = 0 := by
        rw [Fin.sum_univ_three]; exact hmean_re
      have : w i * x i + w j * x j + w k * x k = 0 := huniv.symm.trans h0
      calc w i * yi + w j * yj + w k * yk = σ * (w i * x i + w j * x j + w k * x k) := by ring
        _ = 0 := by rw [this, mul_zero]
    have hM_eq : w i + w j + w k = 5 + μ := by
      have huniv : ∑ p : Fin 3, w p = w i + w j + w k := by
        have hfin := fin3_univ_eq ij ik jk
        rw [hfin, Finset.sum_insert (by simp [ij, ik]), Finset.sum_pair jk]; ring
      exact huniv.symm.trans ((Fin.sum_univ_three w).trans hM)
    have hsq_eq : w i * yi ^ 2 + w j * yj ^ 2 + w k * yk ^ 2 =
        w 0 * x 0 ^ 2 + w 1 * x 1 ^ 2 + w 2 * x 2 ^ 2 := by
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have huniv : ∑ p : Fin 3, w p * x p ^ 2 = w i * x i ^ 2 + w j * x j ^ 2 + w k * x k ^ 2 := by
        have hfin := fin3_univ_eq ij ik jk
        rw [hfin, Finset.sum_insert (by simp [ij, ik]), Finset.sum_pair jk]; ring
      calc w i * yi ^ 2 + w j * yj ^ 2 + w k * yk ^ 2
          = σ ^ 2 * (w i * x i ^ 2 + w j * x j ^ 2 + w k * x k ^ 2) := by ring
        _ = w i * x i ^ 2 + w j * x j ^ 2 + w k * x k ^ 2 := by rw [hσ2, one_mul]
        _ = ∑ p : Fin 3, w p * x p ^ 2 := huniv.symm
        _ = w 0 * x 0 ^ 2 + w 1 * x 1 ^ 2 + w 2 * x 2 ^ 2 := Fin.sum_univ_three _
    let g := yj - yi
    have hg_nn : 0 ≤ g := sub_nonneg.mpr hord.1
    have hg_pos : 0 < g := hg_nn.lt_of_ne' fun hg0 => by
      have hjk0 : yk - yj = 0 := le_antisymm (hgap.trans_eq hg0) (sub_nonneg.mpr hord.2)
      have hj_eq : yj = yi := sub_eq_zero.mp hg0
      have hk_eq : yk = yi := (sub_eq_zero.mp hjk0).trans hj_eq
      rw [hj_eq, hk_eq] at hsum_eq
      have hyi0 : yi = 0 := by
        have hMp : 0 < 5 + μ := by linarith
        nlinarith [hM_eq]
      rw [hj_eq, hk_eq, hyi0] at hsq_eq
      nlinarith [hc_le, hsq_eq]
    let h := (yk - yj) / g
    have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hord.2) hg_pos.le
    have hh1 : h ≤ 1 := (div_le_one hg_pos).mpr hgap
    have hyk_yi : yk - yi = (1 + h) * g := by
      have hg_ne : g ≠ 0 := hg_pos.ne'
      have : h * g = yk - yj := by dsimp only [h]; exact div_mul_cancel₀ _ hg_ne
      dsimp only [g] at this ⊢; linarith
    have hyk_yj : yk - yj = h * g := by dsimp only [h]; exact (div_mul_cancel₀ _ hg_pos.ne').symm
    -- Variance bound: `(5 + μ) * c ≤ B * g^2`
    have hvar : (5 + μ) * c ≤
        (w i * w j + w i * w k * (1 + h) ^ 2 + w j * w k * h ^ 2) * g ^ 2 := by
      have hid : (w i + w j + w k) * (w i * yi ^ 2 + w j * yj ^ 2 + w k * yk ^ 2) =
          w i * w j * (yj - yi) ^ 2 + w i * w k * (yk - yi) ^ 2 +
          w j * w k * (yk - yj) ^ 2 + (w i * yi + w j * yj + w k * yk) ^ 2 := by ring
      rw [hM_eq, hsum_eq, zero_pow (by decide : 2 ≠ 0), add_zero, hsq_eq] at hid
      have hrhs : w i * w j * g ^ 2 + w i * w k * ((1 + h) * g) ^ 2 + w j * w k * (h * g) ^ 2 =
          (w i * w j + w i * w k * (1 + h) ^ 2 + w j * w k * h ^ 2) * g ^ 2 := by ring
      calc (5 + μ) * c ≤ (5 + μ) * (w 0 * x 0 ^ 2 + w 1 * x 1 ^ 2 + w 2 * x 2 ^ 2) :=
            mul_le_mul_of_nonneg_left hc_le (by linarith)
        _ = w i * w j * g ^ 2 + w i * w k * ((1 + h) * g) ^ 2 + w j * w k * (h * g) ^ 2 := by
            rw [hid, ← hyk_yi, ← hyk_yj]
        _ = (w i * w j + w i * w k * (1 + h) ^ 2 + w j * w k * h ^ 2) * g ^ 2 := hrhs
    -- Force bound at index `i`: `w i * (w j + w k * (1 + h)) * g^3 ≤ (5 + μ) * d' i * (d' j + d' k / (1 + h)^2)`
    have hyi_neg : w i * (w j + w k * (1 + h)) * g = (5 + μ) * (w i * (-yi)) := by
      have : -(w i + w j + w k) * yi = w j * (yj - yi) + w k * (yk - yi) := by
        linarith only [hsum_eq]
      rw [hM_eq, hyk_yi] at this
      calc w i * (w j + w k * (1 + h)) * g
          = w i * (w j * (yj - yi) + w k * ((1 + h) * g)) := by dsimp only [g]; ring
        _ = w i * (-(5 + μ) * yi) := by rw [← this]
        _ = (5 + μ) * (w i * (-yi)) := by ring
    have hterm_le (q : Fin 3) (iq : i ≠ q) (δ : ℝ) (hδ : 0 < δ)
        (hgap_q : δ ≤ |x i - x q|) :
        ‖(d i * d q : ℂ) * u i q ^ 3 * (ξ i - ξ q)‖ ≤ d' i * d' q / δ ^ 2 := by
      have hmet' := congrArg (‖·‖) (hmet i q iq)
      simp only [norm_mul, norm_pow, norm_one] at hmet'
      have hnorm_gap : δ ≤ ‖ξ i - ξ q‖ := by
        have := Complex.abs_re_le_norm (ξ i - ξ q)
        rw [Complex.sub_re] at this
        exact hgap_q.trans this
      have hnorm_u : ‖u i q‖ * ‖ξ i - ξ q‖ = 1 := by
        have hsq1 : (‖u i q‖ * ‖ξ i - ξ q‖) ^ 2 = 1 := by rw [mul_pow]; exact hmet'
        exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith [mul_nonneg (norm_nonneg (u i q)) (norm_nonneg (ξ i - ξ q))])
      have hterm : ‖(d i * d q : ℂ) * u i q ^ 3 * (ξ i - ξ q)‖ = d i * d q * ‖u i q‖ ^ 2 := by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hd_pos i), abs_of_pos (hd_pos q)]
        calc d i * d q * ‖u i q‖ ^ 3 * ‖ξ i - ξ q‖
            = d i * d q * ‖u i q‖ ^ 2 * (‖u i q‖ * ‖ξ i - ξ q‖) := by ring
          _ = d i * d q * ‖u i q‖ ^ 2 := by rw [hnorm_u, mul_one]
      have hu2 : ‖u i q‖ ^ 2 ≤ (δ ^ 2)⁻¹ := by
        have h1 : ‖u i q‖ ^ 2 * δ ^ 2 ≤ 1 := by
          calc ‖u i q‖ ^ 2 * δ ^ 2 ≤ ‖u i q‖ ^ 2 * ‖ξ i - ξ q‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hnorm_gap 2) (sq_nonneg _)
            _ = (‖u i q‖ * ‖ξ i - ξ q‖) ^ 2 := by ring
            _ = 1 := by rw [hnorm_u, one_pow]
        rwa [← one_div, le_div_iff₀ (pow_pos hδ 2)]
      rw [hterm, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul (hd_le i) (hd_le q) (hd_pos q).le ((hd_pos i).le.trans (hd_le i)))
        hu2 (sq_nonneg _) (by have := (hd_pos i).le.trans (hd_le i); have := (hd_pos q).le.trans (hd_le q); positivity)
    have hforce : w i * (w j + w k * (1 + h)) * (1 + h) ^ 2 * g ^ 3 ≤
        (5 + μ) * (d' i * (d' j * (1 + h) ^ 2 + d' k)) := by
      have herase := fin3_erase_eq ij ik jk
      have hr := hrow i
      rw [herase, Finset.sum_pair jk] at hr
      have hnr : ‖(w i : ℂ) * ξ i‖ =
          ‖(d i * d j : ℂ) * u i j ^ 3 * (ξ i - ξ j) +
           (d i * d k : ℂ) * u i k ^ 3 * (ξ i - ξ k)‖ := congrArg (‖·‖) hr
      have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hgj : g ≤ |x i - x j| := by
        have : |σ * (x i - x j)| = |x i - x j| := by rw [abs_mul, habs_σ, one_mul]
        rw [← this, mul_sub]
        have heq : σ * x i - σ * x j = -g := by dsimp only [g, yi, yj]; ring
        rw [heq, abs_neg, abs_of_pos hg_pos]
      have hgk : (1 + h) * g ≤ |x i - x k| := by
        have : |σ * (x i - x k)| = |x i - x k| := by rw [abs_mul, habs_σ, one_mul]
        have heq : σ * x i - σ * x k = -((1 + h) * g) := by
          change yi - yk = -((1 + h) * g); linarith [hyk_yi]
        exact (calc (1 + h) * g = |-((1 + h) * g)| := by rw [abs_neg, abs_of_pos (by positivity)]
          _ = |σ * (x i - x k)| := by rw [← heq, mul_sub]
          _ = |x i - x k| := this).le
      have hlhs : w i * (-yi) ≤ ‖(w i : ℂ) * ξ i‖ := by
        have h1 : |w i * x i| ≤ ‖(w i : ℂ) * ξ i‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i),
            abs_mul, abs_of_pos (hw_pos i)]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hw_pos i).le
        have h2 : w i * (-yi) ≤ |w i * x i| := by
          have hab : |w i * x i| = |w i * yi| := calc
            |w i * x i| = |σ| * |w i * x i| := by rw [habs_σ, one_mul]
            _ = |σ * (w i * x i)| := (abs_mul _ _).symm
            _ = |w i * yi| := by congr 1; dsimp only [yi]; ring
          rw [hab, show w i * (-yi) = -(w i * yi) by ring]
          exact neg_le_abs _
        exact h2.trans h1
      have htri : w i * (-yi) ≤ d' i * d' j / g ^ 2 + d' i * d' k / ((1 + h) * g) ^ 2 := by
        refine (hlhs.trans_eq hnr).trans ((norm_add_le _ _).trans ?_)
        exact add_le_add (hterm_le j ij g hg_pos hgj) (hterm_le k ik ((1 + h) * g) (by positivity) hgk)
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ (5 + μ) * (1 + h) ^ 2 * g ^ 2 by positivity)
      have h1' : (5 + μ) * (1 + h) ^ 2 * g ^ 2 * (w i * (-yi)) =
          w i * (w j + w k * (1 + h)) * (1 + h) ^ 2 * g ^ 3 := by
        calc (5 + μ) * (1 + h) ^ 2 * g ^ 2 * (w i * (-yi))
            = (1 + h) ^ 2 * g ^ 2 * ((5 + μ) * (w i * (-yi))) := by ring
          _ = (1 + h) ^ 2 * g ^ 2 * (w i * (w j + w k * (1 + h)) * g) := by rw [← hyi_neg]
          _ = w i * (w j + w k * (1 + h)) * (1 + h) ^ 2 * g ^ 3 := by ring
      have h2' : (5 + μ) * (1 + h) ^ 2 * g ^ 2 *
          (d' i * d' j / g ^ 2 + d' i * d' k / ((1 + h) * g) ^ 2) =
          (5 + μ) * (d' i * (d' j * (1 + h) ^ 2 + d' k)) := by
        have hg_ne : g ≠ 0 := hg_pos.ne'
        have h1h_ne : 1 + h ≠ 0 := by positivity
        have ht1 : (1 + h) ^ 2 * g ^ 2 * (d' i * d' j / g ^ 2) = d' i * d' j * (1 + h) ^ 2 := by
          rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hg_ne)]; ring
        have ht2 : (1 + h) ^ 2 * g ^ 2 * (d' i * d' k / ((1 + h) * g) ^ 2) = d' i * d' k := by
          rw [mul_pow, mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 h1h_ne) (pow_ne_zero 2 hg_ne))]
        calc (5 + μ) * (1 + h) ^ 2 * g ^ 2 *
              (d' i * d' j / g ^ 2 + d' i * d' k / ((1 + h) * g) ^ 2)
            = (5 + μ) * ((1 + h) ^ 2 * g ^ 2 * (d' i * d' j / g ^ 2) +
                (1 + h) ^ 2 * g ^ 2 * (d' i * d' k / ((1 + h) * g) ^ 2)) := by ring
          _ = (5 + μ) * (d' i * d' j * (1 + h) ^ 2 + d' i * d' k) := by rw [ht1, ht2]
          _ = (5 + μ) * (d' i * (d' j * (1 + h) ^ 2 + d' k)) := by ring
      rwa [h1', h2'] at hmul
    -- Combine `hvar` (cubed) and `hforce` (squared) to cancel `g^6` and contradict `strict` + `proj_poly_pos`
    set B := w i * w j + w i * w k * (1 + h) ^ 2 + w j * w k * h ^ 2
    set A := d' i * (d' j * (1 + h) ^ 2 + d' k)
    set D := w i * (w j + w k * (1 + h))
    have hB_pos : 0 < B := by have := hw_pos i; have := hw_pos j; have := hw_pos k; positivity
    have hA_pos : 0 < A := by
      have hi' : 0 < d' i := (hd_pos i).trans_le (hd_le i)
      have hj' : 0 < d' j := (hd_pos j).trans_le (hd_le j)
      have hk' : 0 < d' k := (hd_pos k).trans_le (hd_le k)
      positivity
    have hD_pos : 0 < D := by have := hw_pos i; have := hw_pos j; have := hw_pos k; positivity
    have hc3 : (5 + μ) ^ 3 * c ^ 3 ≤ B ^ 3 * g ^ 6 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (5 + μ) * c) hvar 3
      simpa only [mul_pow, ← pow_mul] using this
    have hg6 : D ^ 2 * (1 + h) ^ 4 * g ^ 6 ≤ (5 + μ) ^ 2 * A ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ D * (1 + h) ^ 2 * g ^ 3) hforce 2
      simpa only [mul_pow, ← pow_mul] using this
    have hcomb : (5 + μ) ^ 3 * c ^ 3 * (D ^ 2 * (1 + h) ^ 4) ≤ (5 + μ) ^ 2 * B ^ 3 * A ^ 2 := by
      calc (5 + μ) ^ 3 * c ^ 3 * (D ^ 2 * (1 + h) ^ 4)
          ≤ B ^ 3 * g ^ 6 * (D ^ 2 * (1 + h) ^ 4) := mul_le_mul_of_nonneg_right hc3 (by positivity)
        _ = B ^ 3 * (D ^ 2 * (1 + h) ^ 4 * g ^ 6) := by
              rw [mul_assoc (B ^ 3), mul_comm (g ^ 6)]
        _ ≤ B ^ 3 * ((5 + μ) ^ 2 * A ^ 2) := mul_le_mul_of_nonneg_left hg6 (by positivity)
        _ = (5 + μ) ^ 2 * B ^ 3 * A ^ 2 := by
              rw [← mul_assoc, mul_comm (B ^ 3) ((5 + μ) ^ 2)]
    have hfin : (5 + μ) * c ^ 3 * (D ^ 2 * (1 + h) ^ 4) ≤ B ^ 3 * A ^ 2 := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (5 + μ) ^ 2 by positivity)
      calc (5 + μ) ^ 2 * ((5 + μ) * c ^ 3 * (D ^ 2 * (1 + h) ^ 4))
          = (5 + μ) ^ 3 * c ^ 3 * (D ^ 2 * (1 + h) ^ 4) := by
              rw [show (5 + μ) ^ 2 * ((5 + μ) * c ^ 3 * (D ^ 2 * (1 + h) ^ 4)) =
                    ((5 + μ) ^ 2 * (5 + μ)) * c ^ 3 * (D ^ 2 * (1 + h) ^ 4) by
                    simp only [mul_assoc]]
              rw [show (5 + μ) ^ 2 * (5 + μ) = (5 + μ) ^ 3 by ring]
        _ ≤ (5 + μ) ^ 2 * B ^ 3 * A ^ 2 := hcomb
        _ = (5 + μ) ^ 2 * (B ^ 3 * A ^ 2) := by rw [mul_assoc]
    have hstrict' : (5 * (2 + μ)) ^ 3 * (1 + h) ^ 4 * D ^ 2 <
        (5 + μ) * c ^ 3 * (D ^ 2 * (1 + h) ^ 4) := by
      calc (5 * (2 + μ)) ^ 3 * (1 + h) ^ 4 * D ^ 2
          = (5 * (2 + μ)) ^ 3 * (D ^ 2 * (1 + h) ^ 4) := by
              rw [mul_assoc, mul_comm ((1 + h) ^ 4)]
        _ < (5 + μ) * c ^ 3 * (D ^ 2 * (1 + h) ^ 4) :=
              mul_lt_mul_of_pos_right strict (by positivity)
    have hpoly := proj_poly_pos hm hh0 hh1 htab
    exact (hpoly.trans hstrict').not_ge hfin
  -- Pick a sorted permutation of `(x 0, x 1, x 2)` and orient so largest gap comes first
  have htab_of (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      (w i = μ ∧ w j = 1 ∧ w k = 4 ∧ d' i = μ ∧ d' j = 1 ∧ d' k = 1) ∨
      (w i = μ ∧ w j = 4 ∧ w k = 1 ∧ d' i = μ ∧ d' j = 1 ∧ d' k = 1) ∨
      (w i = 1 ∧ w j = μ ∧ w k = 4 ∧ d' i = 1 ∧ d' j = μ ∧ d' k = 1) ∨
      (w i = 1 ∧ w j = 4 ∧ w k = μ ∧ d' i = 1 ∧ d' j = 1 ∧ d' k = μ) ∨
      (w i = 4 ∧ w j = μ ∧ w k = 1 ∧ d' i = 1 ∧ d' j = μ ∧ d' k = 1) ∨
      (w i = 4 ∧ w j = 1 ∧ w k = μ ∧ d' i = 1 ∧ d' j = 1 ∧ d' k = μ) ∨
      (w i = 1 ∧ w j = 1 ∧ w k = μ + 3 ∧ d' i = 1 ∧ d' j = 1 ∧ d' k = μ) ∨
      (w i = 1 ∧ w j = μ + 3 ∧ w k = 1 ∧ d' i = 1 ∧ d' j = μ ∧ d' k = 1) ∨
      (w i = μ + 3 ∧ w j = 1 ∧ w k = 1 ∧ d' i = μ ∧ d' j = 1 ∧ d' k = 1) := by
    have hperm := fin3_perm ij ik jk
    have hrow_eq : (w 0 = μ ∧ w 1 = 1 ∧ w 2 = 4 ∧ d' 0 = μ ∧ d' 1 = 1 ∧ d' 2 = 1) ∨
                   (w 0 = 1 ∧ w 1 = μ ∧ w 2 = 4 ∧ d' 0 = 1 ∧ d' 1 = μ ∧ d' 2 = 1) ∨
                   (w 0 = 1 ∧ w 1 = 1 ∧ w 2 = μ + 3 ∧ d' 0 = 1 ∧ d' 1 = 1 ∧ d' 2 = μ) := by
      by_cases hμ1 : μ = 1
      · left
        rcases hdata with ⟨h1, h2, _, h4⟩ | ⟨h1, h2, _, h4⟩ |
            ⟨h1, h2, _, h4⟩ | ⟨h1, h2, _, h4⟩ <;>
          simp [w, d', h1, h2, h4, hμ1] <;> norm_num
      · rcases hdata with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · left; simp [w, d', h1, h2, h4]
        · right; left; simp [w, d', h1, h2, h4]
        · right; right; simp [w, d', h1, h2, h4, Ne.symm hμ1]
        · right; right; simp [w, d', h1, h2, h4, Ne.symm hμ1]
    rcases hrow_eq with ⟨w0, w1, w2, d0, d1, d2⟩ | ⟨w0, w1, w2, d0, d1, d2⟩ |
        ⟨w0, w1, w2, d0, d1, d2⟩ <;>
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [w0, w1, w2, d0, d1, d2]
  have kill_any (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (h1 : x i ≤ x j) (h2 : x j ≤ x k) : False := by
    by_cases hg : x k - x j ≤ x j - x i
    · exact kill_ordered i j k ij ik jk 1 (.inl rfl)
        ⟨by linarith, by linarith⟩ (by linarith) (htab_of i j k ij ik jk)
    · exact kill_ordered k j i jk.symm ik.symm ij.symm (-1) (.inr rfl)
        ⟨by linarith, by linarith⟩ (by linarith) (htab_of k j i jk.symm ik.symm ij.symm)
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 1) (x 2) with h12 | h21
    · exact kill_any 0 1 2 (by decide) (by decide) (by decide) h01 h12
    · rcases le_total (x 0) (x 2) with h02 | h20
      · exact kill_any 0 2 1 (by decide) (by decide) (by decide) h02 h21
      · exact kill_any 2 0 1 (by decide) (by decide) (by decide) h20 h01
  · rcases le_total (x 0) (x 2) with h02 | h20
    · exact kill_any 1 0 2 (by decide) (by decide) (by decide) h10 h02
    · rcases le_total (x 1) (x 2) with h12 | h21
      · exact kill_any 1 2 0 (by decide) (by decide) (by decide) h12 h20
      · exact kill_any 2 1 0 (by decide) (by decide) (by decide) h21 h10

end
end Six.Radial
#print axioms Six.Radial.single_link_real_bound
#print axioms Six.Radial.triple_link_real_bound
#print axioms Six.Radial.heavy_projection_impossible

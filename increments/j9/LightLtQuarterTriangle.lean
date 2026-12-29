import LightTriangle
/-! Real-root classification and universal proportionality for `0 < μ, μ ≠ 1/4` (§16–17 of `body.tex`):
1. `cyclicPoly_special_real_root_char`: any real root `v` of `cyclicPoly μ μ 1 v = 0`
   (`0 < μ`) satisfies `v = (s^3 : ℂ)` for some real `s > 0` with `(s + s⁻¹ - 1)(s + s⁻¹ + 2)^2 = 1/μ^2`,
   hence `v.re > 0`, and for `μ ≠ 1/4`, `v.re ≠ 1` (and for `μ > 1/4`, impossible).
2. `cyclicPoly_special_real_root_unique`: any two real roots `v₁, v₂` of `cyclicPoly μ μ 1 v = 0`
   satisfy `v₂ = v₁ ∨ v₂ = v₁⁻¹`.
3. `cyclicPoly_special_transverse_dist_ge_twentieth`: for ALL `0 < μ`, if
   `cyclicPoly μ μ 1 vx = 0`, `cyclicPoly μ μ 1 vy = 0`, and `(vx - 2) * (vy - 2) = 5 + μ`,
   then `1 / 20 ≤ ‖vx - 2‖ ∧ 1 / 20 ≤ ‖vy - 2‖` (covering BOTH nonreal and collinear pairs!).
4. `CancellingTriple.triple_z_forces_prop_ne_quarter`: for ALL `0 < μ, μ ≠ 1/4`,
   `(m_i g_i, m_j g_j, m_k g_k) = lam * (p_i, p_j, p_k)` with all nonzero, AND the three
   quotients `residue V p_a / m_a` are pairwise distinct (even when collinear for `0 < μ < 1/4`!). -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

/-- Any real root `v` of `cyclicPoly μ μ 1 v = 0` (`μ > 0`) comes from a real positive `s`
with `v = s^3` and `(s + s⁻¹ - 1)(s + s⁻¹ + 2)^2 = 1/μ^2`. -/
lemma cyclicPoly_special_real_root_char {μ : ℝ} (hμ : 0 < μ)
    {v : ℂ} (hp : cyclicPoly μ μ 1 v = 0) (hvim : v.im = 0) :
    ∃ s : ℝ, 0 < s ∧ v = ((s ^ 3 : ℝ) : ℂ) ∧
      (s + s⁻¹ - 1) * (s + s⁻¹ + 2) ^ 2 = 1 / μ ^ 2 := by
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
  have hFu_im : (u ^ 3 + 3 * u ^ 2 - 4).im = 0 := by rw [hFu, Complex.ofReal_im]
  have hFu_re : (u ^ 3 + 3 * u ^ 2 - 4).re = 1 / μ ^ 2 := by rw [hFu, Complex.ofReal_re]
  set x : ℝ := s.re
  set y : ℝ := s.im
  set r2 : ℝ := Complex.normSq s
  have hr2_def : r2 = x ^ 2 + y ^ 2 := by
    simp only [r2, Complex.normSq_apply, sq]; ring
  have hr2_pos : 0 < r2 := Complex.normSq_pos.mpr hs_ne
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
  have hy_zero : y = 0 := by
    by_contra hy_ne
    have hv_im_exp : v.im = y * (3 * x ^ 2 - y ^ 2) := by
      rw [← hs3]
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, x, y]; ring
    have hy2 : y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - y ^ 2) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hy_ne
      linarith
    have hr2_4x2 : r2 = 4 * x ^ 2 := by linarith
    have hx_ne : x ≠ 0 := fun h => hy_ne (by nlinarith)
    rw [hFu_im_exp] at hFu_im
    rcases mul_eq_zero.mp hFu_im with huim0 | hquad
    · have hr2_1 : r2 = 1 := by
        rw [hu_im] at huim0
        have : 1 - r2⁻¹ = 0 := (mul_eq_zero.mp huim0).resolve_left hy_ne
        have : r2⁻¹ = 1 := by linarith
        exact inv_eq_one.mp this
      have hx2 : x ^ 2 = 1 / 4 := by linarith
      have hure2 : u.re ^ 2 = 1 := by rw [hu_re, hr2_1]; nlinarith
      rw [hFu_re_exp, huim0] at hFu_re
      have hpos : (0 : ℝ) < 1 / μ ^ 2 := by positivity
      have hle : (u.re - 1) * (u.re + 2) ^ 2 ≤ 0 := by
        rcases sq_eq_one_iff.mp hure2 with h | h <;> rw [h] <;> norm_num
      linarith
    · have hcalc : 3 * u.re ^ 2 + 6 * u.re - u.im ^ 2 = 3 + 6 * x + 3 / (2 * x) := by
        simp only [hu_re, hu_im, mul_pow, hy2, hr2_4x2]; field_simp; ring
      rw [hcalc] at hquad
      have hmul : 12 * x ^ 2 + 6 * x + 3 = 0 := by
        have := congrArg (· * (2 * x)) hquad
        rw [zero_mul] at this
        have hL : (3 + 6 * x + 3 / (2 * x)) * (2 * x) = 12 * x ^ 2 + 6 * x + 3 := by
          field_simp; ring
        linarith
      have : 0 < 12 * x ^ 2 + 6 * x + 3 := by nlinarith [sq_nonneg (2 * x + 1 / 2)]
      linarith
  have hs_real : s = (x : ℂ) := Complex.ext rfl (by simpa using hy_zero)
  have hx_ne : x ≠ 0 := fun h => hs_ne (by rw [hs_real, h]; simp)
  have hr2_x2 : r2 = x ^ 2 := by rw [hr2_def, hy_zero]; ring
  have huim0 : u.im = 0 := by rw [hu_im, hy_zero, zero_mul]
  have hure_eq : u.re = x + x⁻¹ := by
    rw [hu_re, hr2_x2]; field_simp
  have hpoly_eq : (x + x⁻¹ - 1) * (x + x⁻¹ + 2) ^ 2 = 1 / μ ^ 2 := by
    rw [hFu_re_exp, huim0, hure_eq] at hFu_re; linarith
  have hx_pos : 0 < x := by
    rcases lt_or_gt_of_ne hx_ne with hxneg | hxpos
    · exfalso
      have hle : x + x⁻¹ ≤ -2 := by
        have hsq : 0 ≤ (x + 1) ^ 2 := sq_nonneg (x + 1)
        have : x + x⁻¹ + 2 = (x + 1) ^ 2 / x := by field_simp; ring
        have hdiv : (x + 1) ^ 2 / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos hsq hxneg.le
        linarith
      have hpos : (0 : ℝ) < 1 / μ ^ 2 := by positivity
      have hnp : (x + x⁻¹ - 1) * (x + x⁻¹ + 2) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x + x⁻¹ + 2)]
      linarith
    · exact hxpos
  have hv_eq : v = ((x ^ 3 : ℝ) : ℂ) := by
    rw [← hs3, hs_real]; push_cast; rfl
  exact ⟨x, hx_pos, hv_eq, hpoly_eq⟩

/-- Uniqueness up to inversion of real roots of `cyclicPoly μ μ 1 v = 0`. -/
lemma cyclicPoly_special_real_root_unique {μ : ℝ} (hμ : 0 < μ)
    {v₁ v₂ : ℂ} (hp₁ : cyclicPoly μ μ 1 v₁ = 0) (hp₂ : cyclicPoly μ μ 1 v₂ = 0)
    (hi₁ : v₁.im = 0) (hi₂ : v₂.im = 0) :
    v₂ = v₁ ∨ v₂ = v₁⁻¹ := by
  obtain ⟨s₁, hs₁, hv₁, hq₁⟩ := cyclicPoly_special_real_root_char hμ hp₁ hi₁
  obtain ⟨s₂, hs₂, hv₂, hq₂⟩ := cyclicPoly_special_real_root_char hμ hp₂ hi₂
  set u₁ : ℝ := s₁ + s₁⁻¹
  set u₂ : ℝ := s₂ + s₂⁻¹
  have hu₁ : 0 < u₁ := add_pos hs₁ (inv_pos.mpr hs₁)
  have hu₂ : 0 < u₂ := add_pos hs₂ (inv_pos.mpr hs₂)
  have hdiff : (u₁ - u₂) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 + 3 * u₁ + 3 * u₂) = 0 := by
    have : (u₁ - 1) * (u₁ + 2) ^ 2 = (u₂ - 1) * (u₂ + 2) ^ 2 := hq₁.trans hq₂.symm
    linear_combination this
  have hpos : 0 < u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 + 3 * u₁ + 3 * u₂ := by positivity
  have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  have hfac : (s₁ - s₂) * (s₁ * s₂ - 1) = 0 := by
    have : s₁ + s₁⁻¹ - (s₂ + s₂⁻¹) = 0 := sub_eq_zero.mpr hu_eq
    have hmul := congrArg (· * (s₁ * s₂)) this
    rw [zero_mul] at hmul
    have hL : (s₁ + s₁⁻¹ - (s₂ + s₂⁻¹)) * (s₁ * s₂) = (s₁ - s₂) * (s₁ * s₂ - 1) := by
      field_simp; ring
    linarith
  rcases mul_eq_zero.mp hfac with hs | hinv
  · left; rw [hv₁, hv₂, sub_eq_zero.mp hs]
  · right
    have hs₂_eq : s₂ = s₁⁻¹ := eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hinv)
    rw [hv₁, hv₂, hs₂_eq, inv_pow]; push_cast; rfl

/-- Universal §17 bound for special intersection (`o = 5`) for ALL `0 < μ`:
covers BOTH nonreal roots AND real collinear roots (when `0 < μ < 1/4`)! -/
theorem cyclicPoly_special_transverse_dist_ge_twentieth {μ : ℝ} (hμ : 0 < μ)
    {vx vy : ℂ} (hpx : cyclicPoly μ μ 1 vx = 0) (hpy : cyclicPoly μ μ 1 vy = 0)
    (hprod : (vx - 2) * (vy - 2) = ((5 + μ : ℝ) : ℂ)) :
    (1 : ℝ) / 20 ≤ ‖vx - 2‖ ∧ (1 : ℝ) / 20 ≤ ‖vy - 2‖ := by
  have hMpos : (0 : ℝ) < 5 + μ := by linarith
  have hdx_ne : vx - 2 ≠ 0 := fun h => by
    rw [h, zero_mul] at hprod
    exact Complex.ofReal_ne_zero.mpr hMpos.ne' hprod.symm
  have hdy_ne : vy - 2 ≠ 0 := fun h => by
    rw [h, mul_zero] at hprod
    exact Complex.ofReal_ne_zero.mpr hMpos.ne' hprod.symm
  by_cases hxim : vx.im = 0
  · have hyim : vy.im = 0 := by
      have h1 : vy - 2 = ((5 + μ : ℝ) : ℂ) / (vx - 2) := eq_div_of_mul_eq hdx_ne (by rw [mul_comm]; exact hprod)
      have hvxr : vx - 2 = ((vx.re - 2 : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hxim])
      rw [hvxr, ← Complex.ofReal_div] at h1
      have : (vy - 2).im = 0 := by rw [h1, Complex.ofReal_im]
      simpa using this
    obtain ⟨sx, hsx, hvx, _⟩ := cyclicPoly_special_real_root_char hμ hpx hxim
    obtain ⟨sy, hsy, hvy, _⟩ := cyclicPoly_special_real_root_char hμ hpy hyim
    have huniq := cyclicPoly_special_real_root_unique hμ hpx hpy hxim hyim
    set rx : ℝ := sx ^ 3
    set ry : ℝ := sy ^ 3
    have hrx_pos : 0 < rx := pow_pos hsx 3
    have hry_pos : 0 < ry := pow_pos hsy 3
    have hprodR : (rx - 2) * (ry - 2) = 5 + μ := by
      apply Complex.ofReal_injective
      calc (((rx - 2) * (ry - 2) : ℝ) : ℂ) = (vx - 2) * (vy - 2) := by rw [hvx, hvy]; push_cast; rfl
        _ = ((5 + μ : ℝ) : ℂ) := hprod
    rcases huniq with heq | hinv
    · have hry_eq : ry = rx := Complex.ofReal_injective (by rw [← hvx, ← hvy]; exact heq)
      rw [hry_eq] at hprodR
      have hsq : (rx - 2) ^ 2 = 5 + μ := by linarith
      have habs : 2 ≤ |rx - 2| := by
        have h4 : (2 : ℝ) ^ 2 ≤ |rx - 2| ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg (rx - 2)]
      have hnx : ‖vx - 2‖ = |rx - 2| := by
        rw [hvx, show ((rx : ℝ) : ℂ) - 2 = ((rx - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      have hny : ‖vy - 2‖ = |rx - 2| := by
        rw [heq, hnx]
      exact ⟨by linarith, by linarith⟩
    · exfalso
      have hry_eq : ry = rx⁻¹ := Complex.ofReal_injective (by
        rw [← hvy, hinv, hvx]; push_cast; rfl)
      rw [hry_eq] at hprodR
      have hsum_ge2 : 2 ≤ rx + rx⁻¹ := by
        have hsq : 0 ≤ (rx - 1) ^ 2 := sq_nonneg (rx - 1)
        have hid : rx + rx⁻¹ - 2 = (rx - 1) ^ 2 / rx := by field_simp; ring
        have hnn : 0 ≤ (rx - 1) ^ 2 / rx := div_nonneg hsq hrx_pos.le
        linarith
      have hprod_le1 : (rx - 2) * (rx⁻¹ - 2) ≤ 1 := by
        have hid : (rx - 2) * (rx⁻¹ - 2) = 5 - 2 * (rx + rx⁻¹) := by field_simp; ring
        linarith
      linarith
  · have hyim : vy.im ≠ 0 := by
      intro h0
      have h1 : vx - 2 = ((5 + μ : ℝ) : ℂ) / (vy - 2) := eq_div_of_mul_eq hdy_ne hprod
      have hvyr : vy - 2 = ((vy.re - 2 : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
      rw [hvyr, ← Complex.ofReal_div] at h1
      have : (vx - 2).im = 0 := by rw [h1, Complex.ofReal_im]
      exact hxim (by simpa using this)
    exact ⟨cyclicPoly_special_dist_two_ge_twentieth hμ hpx hxim,
           cyclicPoly_special_dist_two_ge_twentieth hμ hpy hyim⟩

namespace CancellingTriple
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {i j k : I}

/-- Universal §16 proportionality for ALL `0 < μ, μ ≠ 1/4` (both collinear and noncollinear!):
`(m_i g_i, m_j g_j, m_k g_k) = lam * (p_i, p_j, p_k)` with all nonzero, AND the three
mass-normalized cyclic ratios `p_a / m_a` are pairwise distinct! -/
theorem triple_z_forces_prop_ne_quarter (h : CancellingTriple μ c V u z w i j k) (hne : μ ≠ 1 / 4) :
    let cF := u k i ^ 3 * (z k - z i)
    let cw := w k - w i
    ∃ (gi gj gk pi pj pk : V) (lam : ResidueField V) (v₀ : ℂ),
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
      residue V pi = baseMap h.hv v₀ ∧
      residue V pj = 1 ∧
      residue V pk = baseMap h.hv (-(v₀ + 1)) ∧
      Lead V ((w j - w k) / (w k - w i)) v₀ ∧
      cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 ∧
      (v₀ / (mass μ i : ℂ) ≠ 1 / (mass μ j : ℂ) ∧
       1 / (mass μ j : ℂ) ≠ -(v₀ + 1) / (mass μ k : ℂ) ∧
       -(v₀ + 1) / (mass μ k : ℂ) ≠ v₀ / (mass μ i : ℂ)) := by
  have hs := h.scales
  have hznc := h.triple_z_noncancel_ne_quarter hne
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
  obtain ⟨_, v₀, _, _, _, hLp, _, hres, _, hvp, _⟩ := h.residue_lifts
  have hpi_res : residue V pi = baseMap h.hv v₀ := hres
  have hpj_res : residue V pj = 1 := by
    have : pj = 1 := Subtype.ext (div_self hwki_ne)
    rw [this, map_one]
  have hpk_res : residue V pk = baseMap h.hv (-(v₀ + 1)) := by
    rw [map_neg, map_add, map_one]; linear_combination hP_sum - hpi_res - hpj_res
  -- Prove pairwise distinctness of `(v₀ / m_i, 1 / m_j, -(v₀ + 1) / m_k)`:
  have hm₁c : (mass μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmi.ne'
  have hm₂c : (mass μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmj.ne'
  have hm₃c : (mass μ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmk.ne'
  have hdist : v₀ / (mass μ i : ℂ) ≠ 1 / (mass μ j : ℂ) ∧
      1 / (mass μ j : ℂ) ≠ -(v₀ + 1) / (mass μ k : ℂ) ∧
      -(v₀ + 1) / (mass μ k : ℂ) ≠ v₀ / (mass μ i : ℂ) := by
    by_cases hvim : v₀.im = 0
    · -- Collinear case: MUST contain `5` (since all-ordinary has `v₀.im ≠ 0`), and `μ < 1/4`!
      have hm_one : ∀ x : I, x ≠ 5 → mass μ x = 1 := fun x hx => by
        unfold mass; simp [show x.val < 5 by have := x.isLt; have : x.val ≠ 5 := fun e => hx (Fin.ext e); omega]
      have hμne : μ ≠ 0 := h.hm.ne'
      by_cases hk5 : k = 5
      · have emi := hm_one i (hk5 ▸ h.ik)
        have emj := hm_one j (hk5 ▸ h.jk)
        have emk : mass μ k = μ := by rw [hk5]; simp [mass]
        rw [emi, emj, emk, one_mul, mul_one, one_mul] at hvp
        obtain ⟨s, hs, hv_eq, hq⟩ := cyclicPoly_special_real_root_char h.hm hvp hvim
        have hs_ne1 : s ≠ 1 := fun h1 => by
          rw [h1, inv_one] at hq
          norm_num at hq
          have h16 : 16 * μ ^ 2 = 1 := by field_simp [hμne] at hq; linarith
          have : (4 * μ - 1) * (4 * μ + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · exact hne (by linarith)
          · linarith [h.hm]
        have hs3_ne1 : s ^ 3 ≠ 1 := fun h1 => hs_ne1 (by
          have : (s - 1) * (s ^ 2 + s + 1) = 0 := by linarith
          have hpos : 0 < s ^ 2 + s + 1 := by positivity
          linarith [(mul_eq_zero.mp this).resolve_right hpos.ne'])
        rw [emi, emj, emk, hv_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro e; apply hs3_ne1; apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
        · intro e
          have hR : (1 : ℝ) = -(s ^ 3 + 1) / μ := by
            apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
          have : μ = -(s ^ 3 + 1) := by field_simp [hμne] at hR; linarith
          have : 0 < s ^ 3 + 1 := by positivity
          linarith [h.hm]
        · intro e
          have hR : -(s ^ 3 + 1) / μ = s ^ 3 := by
            apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
          have : -(s ^ 3 + 1) = μ * s ^ 3 := by field_simp [hμne] at hR; linarith
          have : 0 < s ^ 3 := by positivity
          nlinarith [h.hm]
      · by_cases hi5 : i = 5
        · have emj := hm_one j (hi5 ▸ h.ij.symm)
          have emk := hm_one k (hi5 ▸ h.ik.symm)
          have emi : mass μ i = μ := by rw [hi5]; simp [mass]
          rw [emi, emj, emk, one_mul, mul_one, one_mul] at hvp
          have hvp' : cyclicPoly μ μ 1 (-(v₀ + 1)) = 0 := cyclicPoly_perm_13 hvp
          have him' : (-(v₀ + 1)).im = 0 := by simp [hvim]
          obtain ⟨s, hs, hv_eq, hq⟩ := cyclicPoly_special_real_root_char h.hm hvp' him'
          have hs_ne1 : s ≠ 1 := fun h1 => by
            rw [h1, inv_one] at hq
            norm_num at hq
            have h16 : 16 * μ ^ 2 = 1 := by field_simp [hμne] at hq; linarith
            have : (4 * μ - 1) * (4 * μ + 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h0 | h0
            · exact hne (by linarith)
            · linarith [h.hm]
          have hs3_ne1 : s ^ 3 ≠ 1 := fun h1 => hs_ne1 (by
            have : (s - 1) * (s ^ 2 + s + 1) = 0 := by linarith
            have hpos : 0 < s ^ 2 + s + 1 := by positivity
            linarith [(mul_eq_zero.mp this).resolve_right hpos.ne'])
          have hv0_eq : v₀ = ((-(s ^ 3 + 1) : ℝ) : ℂ) := by
            push_cast at hv_eq ⊢; linear_combination -hv_eq
          rw [emi, emj, emk, hv_eq, hv0_eq]
          refine ⟨?_, ?_, ?_⟩
          · intro e
            have hR : -(s ^ 3 + 1) / μ = 1 := by
              apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
            have : -(s ^ 3 + 1) = μ := by field_simp [hμne] at hR; linarith
            have : 0 < s ^ 3 + 1 := by positivity
            linarith [h.hm]
          · intro e; apply hs3_ne1; apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e.symm
          · intro e
            have hR : s ^ 3 = -(s ^ 3 + 1) / μ := by
              apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
            have : μ * s ^ 3 = -(s ^ 3 + 1) := by field_simp [hμne] at hR; linarith
            have : 0 < s ^ 3 := by positivity
            nlinarith [h.hm]
        · by_cases hj5 : j = 5
          · have emi := hm_one i (hj5 ▸ h.ij)
            have emk := hm_one k (hj5 ▸ h.jk.symm)
            have emj : mass μ j = μ := by rw [hj5]; simp [mass]
            rw [emi, emj, emk, one_mul, mul_one, one_mul] at hvp
            obtain ⟨vn, _⟩ := cyclicPoly_ne_zero_neg_one h.hm one_pos h.hm hvp
            have hvp' : cyclicPoly μ μ 1 (-(v₀⁻¹ + 1)) = 0 :=
              cyclicPoly_perm_13 (cyclicPoly_inv_symm vn hvp)
            have him' : (-(v₀⁻¹ + 1)).im = 0 := by simp [Complex.inv_im, hvim]
            obtain ⟨s, hs, hv_eq, hq⟩ := cyclicPoly_special_real_root_char h.hm hvp' him'
            have hs_ne1 : s ≠ 1 := fun h1 => by
              rw [h1, inv_one] at hq
              norm_num at hq
              have h16 : 16 * μ ^ 2 = 1 := by field_simp [hμne] at hq; linarith
              have : (4 * μ - 1) * (4 * μ + 1) = 0 := by linarith
              rcases mul_eq_zero.mp this with h0 | h0
              · exact hne (by linarith)
              · linarith [h.hm]
            have hs3_ne1 : s ^ 3 ≠ 1 := fun h1 => hs_ne1 (by
              have : (s - 1) * (s ^ 2 + s + 1) = 0 := by linarith
              have hpos : 0 < s ^ 2 + s + 1 := by positivity
              linarith [(mul_eq_zero.mp this).resolve_right hpos.ne'])
            have hv0_inv : v₀⁻¹ = ((-(s ^ 3 + 1) : ℝ) : ℂ) := by
              push_cast at hv_eq ⊢; linear_combination -hv_eq
            have hsp1_pos : (0 : ℝ) < s ^ 3 + 1 := by positivity
            have hv0_eq : v₀ = ((-(s ^ 3 + 1)⁻¹ : ℝ) : ℂ) := by
              have := congrArg (·⁻¹) hv0_inv
              rw [inv_inv] at this; rw [this]
              have : ((-(s ^ 3 + 1) : ℝ) : ℂ)⁻¹ = ((-(s ^ 3 + 1)⁻¹ : ℝ) : ℂ) := by
                rw [← Complex.ofReal_inv, inv_neg]
              exact this
            have hvp1_eq : -(v₀ + 1) = ((-(s ^ 3 / (s ^ 3 + 1)) : ℝ) : ℂ) := by
              rw [hv0_eq]
              have : -(((-(s ^ 3 + 1)⁻¹ : ℝ) : ℂ) + 1) = ((-(s ^ 3 / (s ^ 3 + 1)) : ℝ) : ℂ) := by
                have hR : -(-(s ^ 3 + 1)⁻¹ + 1) = -(s ^ 3 / (s ^ 3 + 1)) := by
                  field_simp [hsp1_pos.ne']; ring
                calc -(((-(s ^ 3 + 1)⁻¹ : ℝ) : ℂ) + 1) = ((-(-(s ^ 3 + 1)⁻¹ + 1) : ℝ) : ℂ) := by push_cast; rfl
                  _ = ((-(s ^ 3 / (s ^ 3 + 1)) : ℝ) : ℂ) := by rw [hR]
              exact this
            rw [emi, emj, emk, hvp1_eq, hv0_eq]
            refine ⟨?_, ?_, ?_⟩
            · intro e
              have hR : -(s ^ 3 + 1)⁻¹ = 1 / μ := by
                apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
              have : 0 < (s ^ 3 + 1)⁻¹ := inv_pos.mpr hsp1_pos
              have : 0 < 1 / μ := div_pos one_pos h.hm
              linarith
            · intro e
              have hR : 1 / μ = -(s ^ 3 / (s ^ 3 + 1)) := by
                apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
              have : 0 < 1 / μ := div_pos one_pos h.hm
              have : 0 < s ^ 3 / (s ^ 3 + 1) := div_pos (by positivity) hsp1_pos
              linarith
            · intro e
              have hR : -(s ^ 3 / (s ^ 3 + 1)) = -(s ^ 3 + 1)⁻¹ := by
                apply Complex.ofReal_injective; push_cast at e ⊢; simpa using e
              apply hs3_ne1
              have : s ^ 3 / (s ^ 3 + 1) = 1 / (s ^ 3 + 1) := by linarith [one_div (s ^ 3 + 1)]
              field_simp [hsp1_pos.ne'] at this; linarith
          · exfalso
            have emi := hm_one i hi5
            have emj := hm_one j hj5
            have emk := hm_one k hk5
            rw [emi, emj, emk, one_mul] at hvp
            exact cyclicPoly_im_ne_zero_of_eq_ge one_pos rfl one_pos le_rfl hvp hvim
    · -- Noncollinear case: `v₀.im ≠ 0` immediately gives all three pairwise distinct!
      refine ⟨?_, ?_, ?_⟩
      · intro e
        have : v₀ = ((mass μ i / mass μ j : ℝ) : ℂ) := by
          push_cast; field_simp at e ⊢; linear_combination e
        exact hvim (by rw [this, Complex.ofReal_im])
      · intro e
        have : v₀ = ((-(mass μ k / mass μ j + 1) : ℝ) : ℂ) := by
          push_cast; field_simp at e ⊢; linear_combination e
        exact hvim (by rw [this, Complex.ofReal_im])
      · intro e
        have hm_sum : (mass μ i : ℂ) + (mass μ k : ℂ) ≠ 0 := by
          exact_mod_cast (add_pos hmi hmk).ne'
        have : v₀ = ((-(mass μ i / (mass μ i + mass μ k)) : ℝ) : ℂ) := by
          push_cast; field_simp at e ⊢; linear_combination -e
        exact hvim (by rw [this, Complex.ofReal_im])
  exact ⟨gi, gj, gk, pi, pj, pk, lam, v₀,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hgi_ne, hgj_ne, hgk_ne, hpi_ne, hpj_ne, hpk_ne, hlam_ne,
    hprop_i, hprop_j, hprop_k, hpi_res, hpj_res, hpk_res, hLp, hvp, hdist⟩

end CancellingTriple

end
end Six.Radial
#print axioms Six.Radial.cyclicPoly_special_real_root_char
#print axioms Six.Radial.cyclicPoly_special_real_root_unique
#print axioms Six.Radial.cyclicPoly_special_transverse_dist_ge_twentieth
#print axioms Six.Radial.CancellingTriple.triple_z_forces_prop_ne_quarter

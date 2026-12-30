import TripleMass
/-! Exclude the remaining outer-triple configuration T = {e₁, e₂, l}
with all three inverse distances bounded by 1 and the complementary
four-label box contributing strictly small potential energy. -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup}

lemma heavy_inertia_lower (hm : 0 < μ) (h : UnitForce μ q) :
    μ * (1 + μ / 5) * ‖q 5‖ ^ 2 ≤ inertia μ q := by
  let E : Finset I := Finset.univ.erase 5
  have hEcard : E.card = 5 := by simp [E]
  have hsum : ∑ i ∈ E, q i = -(μ • q 5) := by
    have e := Finset.sum_erase_add Finset.univ (fun i => mass μ i • q i) (Finset.mem_univ (5 : I))
    rw [h.2.1, Disk.last_mass] at e
    have eqE : ∑ i ∈ E, mass μ i • q i = ∑ i ∈ E, q i :=
      Finset.sum_congr rfl fun i hi => by
        rw [ordinary μ (Finset.mem_erase.mp hi).1, one_smul]
    rw [eqE] at e
    exact eq_neg_of_add_eq_zero_left e
  have hnorm : μ * ‖q 5‖ ≤ ∑ i ∈ E, ‖q i‖ := by
    have := norm_sum_le E q
    rw [hsum, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hm] at this
    exact this
  have hcs : (∑ i ∈ E, ‖q i‖) ^ 2 ≤ 5 * ∑ i ∈ E, ‖q i‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun i => ‖q i‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hEcard] at this
    exact this
  have hsq : μ ^ 2 * ‖q 5‖ ^ 2 ≤ 5 * ∑ i ∈ E, ‖q i‖ ^ 2 := by
    nlinarith only [hnorm, hcs, mul_nonneg hm.le (norm_nonneg (q 5))]
  have hin : inertia μ q = ∑ i ∈ E, ‖q i‖ ^ 2 + μ * ‖q 5‖ ^ 2 := by
    unfold inertia
    rw [← Finset.sum_erase_add Finset.univ (fun i => mass μ i * ‖q i‖ ^ 2) (Finset.mem_univ (5 : I)),
      Disk.last_mass]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [ordinary μ (Finset.mem_erase.mp hi).1, one_mul]
  rw [hin]
  nlinarith only [hsq]

private lemma outer_charge_gap (hm : 0 < μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    {p : ℝ} (hp : 0 < p) (p3 : p ^ 3 = 1 + μ) (e₁ e₂ : I) :
    charge μ p e₁ e₂ < c := by
  obtain ⟨v, vp, v3⟩ := positive_cube_root hm
  obtain ⟨f, fp, f3⟩ := positive_cube_root (by positivity : 0 < 5 + μ)
  have large : 5 * (2 + μ) < f * c := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow f c, f3]
  have h2 : charge μ p e₁ e₂ ≤ 1 + v ^ 2 := by
    unfold charge
    split
    · have vp' : v ≤ p := by
        apply (pow_le_pow_iff_left₀ vp.le hp.le (by decide : 3 ≠ 0)).mp
        rw [v3, p3]; linarith
      have bound : μ * p⁻¹ ≤ v ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hp, ← v3]
        nlinarith only [vp', sq_nonneg v]
      linarith only [bound]
    · linarith only [sq_nonneg v]
  have U1 : 3 * f ≤ 7 + μ := by
    linarith only [f3, mul_nonneg (sq_nonneg (f - 1)) (by positivity : 0 ≤ f + 2)]
  have U2 : 3 * f * v ^ 2 ≤ 5 + 3 * μ := by
    linarith only [f3, v3, mul_nonneg (sq_nonneg (f - v)) (by positivity : 0 ≤ f + 2 * v)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3 * f)
  linarith only [U1, U2, large, hm,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * f)]

private lemma outer_complex_bound {M N L : ℝ} {α β γ : ℂ}
    (hm : 0 < μ) (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (h1 : ((M + N : ℝ) : ℂ) * α ^ 3 + (L : ℂ) * β ^ 3 = 1)
    (h2 : ((M + N : ℝ) : ℂ) * α ^ 3 + (L : ℂ) * γ ^ 3 = 1)
    (hE : ((M * N : ℝ) : ℂ) * α + (L : ℂ) * ((M : ℂ) * β + (N : ℂ) * γ) = (c : ℂ))
    (hM : ((M + N : ℝ) : ℂ) * α ^ 2 * ((M : ℂ) * γ ^ 2 + (N : ℂ) * β ^ 2) =
      ((M * N : ℝ) : ℂ) * β ^ 2 * γ ^ 2)
    (hβ : β ≠ 0)
    (cases : (M = 1 ∧ N = 1 ∧ L = 1) ∨
      (M = 1 ∧ N = 1 ∧ L = μ) ∨
      (M = μ ∧ N = 1 ∧ L = 1 ∧
        μ * (1 + μ / 5) * ‖α / ((1 + μ : ℝ) : ℂ) + β‖ ≤ c)) : False := by
  have cube_c : ∀ {x y : ℂ}, x ^ 3 = y ^ 3 → x ≠ 0 →
      ∃ ω : ℂ, y = ω * x ∧ ω ^ 3 = 1 ∧ ‖ω‖ = 1 ∧ (ω = 1 ∨ ω ^ 2 + ω + 1 = 0) := by
    intro x y hxy hx
    let ω := y / x
    have hω3 : ω ^ 3 = 1 := by
      unfold ω; rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hx)]; exact hxy.symm
    have hωn : ‖ω‖ = 1 := by
      have : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, hω3, norm_one]
      nlinarith only [this, norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
    by_cases h1' : ω = 1
    · exact ⟨ω, (div_mul_cancel₀ y hx).symm, hω3, hωn, .inl h1'⟩
    · exact ⟨ω, (div_mul_cancel₀ y hx).symm, hω3, hωn, .inr (third_root hω3 h1').1⟩
  have c_norm : c = ‖((M * N : ℝ) : ℂ) * α + (L : ℂ) * ((M : ℂ) * β + (N : ℂ) * γ)‖ := by
    rw [hE, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have not_le_of_cube {t : ℝ} (ht : (5 + μ) * t ^ 3 ≤ (5 * (2 + μ)) ^ 3) : c ≤ t → False := by
    intro hle
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hle 3) (by positivity : 0 ≤ 5 + μ)
    linarith only [strict, ht, this]
  have c_lt_five : c ≤ 5 → False := not_le_of_cube (by nlinarith only [hm, sq_nonneg μ])
  have hβγ3 : β ^ 3 = γ ^ 3 := by
    have : (L : ℂ) * (β ^ 3 - γ ^ 3) = 0 := by linear_combination h1 - h2
    have hL : (L : ℂ) ≠ 0 := by
      rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩
      · norm_num
      · exact Complex.ofReal_ne_zero.mpr hm.ne'
      · norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hL)
  obtain ⟨ω, hγeq, hω3, hωn, hωc⟩ := cube_c hβγ3 hβ
  have rev_tri : ‖β‖ ^ 3 - ‖((M + N : ℝ) : ℂ) * α ^ 3‖ * ‖(L : ℂ)‖⁻¹ ≤ 1 * ‖(L : ℂ)‖⁻¹ := by
    have hLpos : 0 < ‖(L : ℂ)‖ := by
      rw [norm_pos_iff]
      rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩
      · norm_num
      · exact Complex.ofReal_ne_zero.mpr hm.ne'
      · norm_num
    have htri : ‖(L : ℂ) * β ^ 3‖ ≤ 1 + ‖((M + N : ℝ) : ℂ) * α ^ 3‖ := by
      have t := norm_add_le (1 : ℂ) (-(((M + N : ℝ) : ℂ) * α ^ 3))
      rw [show (1 : ℂ) + -(((M + N : ℝ) : ℂ) * α ^ 3) = (L : ℂ) * β ^ 3 by linear_combination -h1,
        norm_one, norm_neg] at t
      exact t
    have : ‖(L : ℂ)‖ * ‖β‖ ^ 3 - ‖((M + N : ℝ) : ℂ) * α ^ 3‖ ≤ 1 := by
      rw [norm_mul, norm_pow] at htri; linarith only [htri]
    have hdiv := mul_le_mul_of_nonneg_right this (inv_pos.mpr hLpos).le
    rw [sub_mul, mul_comm ‖(L : ℂ)‖, mul_assoc, mul_inv_cancel₀ hLpos.ne', mul_one] at hdiv
    exact hdiv
  rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hLμ⟩ | ⟨hMμ, rfl, rfl, hheavy⟩
  · -- Pattern 1: M = N = L = 1
    push_cast at h1 hE hM c_norm rev_tri
    rcases hωc with rfl | hpoly
    · rw [one_mul] at hγeq; subst γ
      have hα2 : 4 * α ^ 2 = β ^ 2 := by
        have : (4 * α ^ 2 - β ^ 2) * β ^ 2 = 0 := by linear_combination hM
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hβ))
      have hαn : 2 * ‖α‖ = ‖β‖ := by
        have := congrArg norm hα2
        rw [norm_mul, norm_pow, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num] at this
        nlinarith only [this, norm_nonneg α, norm_nonneg β]
      have hβ3 : (3 / 4 : ℝ) * ‖β‖ ^ 3 ≤ 1 := by
        have hα3 : 8 * ‖α‖ ^ 3 = ‖β‖ ^ 3 := by
          calc 8 * ‖α‖ ^ 3 = (2 * ‖α‖) ^ 3 := by ring
            _ = ‖β‖ ^ 3 := by rw [hαn]
        have hrt : ‖β‖ ^ 3 - 2 * ‖α‖ ^ 3 ≤ 1 := by
          rw [norm_mul, norm_pow, norm_one, inv_one, mul_one, mul_one,
            show ‖(1 + 1 : ℂ)‖ = 2 by norm_num] at rev_tri
          exact rev_tri
        linarith only [hrt, hα3]
      have hβle : ‖β‖ ≤ 2 := by
        nlinarith only [hβ3, norm_nonneg β, sq_nonneg (‖β‖ - 2)]
      apply c_lt_five
      rw [c_norm, show 1 * 1 * α + 1 * (1 * β + 1 * β) = α + 2 * β by ring]
      have := norm_add_le α (2 * β)
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
      linarith only [this, hαn, hβle]
    · subst γ
      have hα2 : 2 * α ^ 2 = -ω * β ^ 2 := by
        have hM' : 2 * α ^ 2 * (ω ^ 2 + 1) * β ^ 2 = ω ^ 2 * β ^ 4 := by linear_combination hM
        rw [show ω ^ 2 + 1 = -ω by linear_combination hpoly] at hM'
        have : (2 * α ^ 2 + ω * β ^ 2) * (-ω * β ^ 2) = 0 := by linear_combination hM'
        have hnz : -ω * β ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr fun h => by
          rw [h, norm_zero] at hωn; norm_num at hωn) (pow_ne_zero 2 hβ)
        linear_combination (mul_eq_zero.mp this).resolve_right hnz
      have hαn : 2 * ‖α‖ ^ 2 = ‖β‖ ^ 2 := by
        have := congrArg norm hα2
        rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, hωn, one_mul,
          show ‖(2 : ℂ)‖ = 2 by norm_num] at this
        exact this
      have hα_s : 4 * ‖α‖ ≤ 3 * ‖β‖ := by nlinarith only [hαn, norm_nonneg α, norm_nonneg β]
      have hβ3 : (1 / 8 : ℝ) * ‖β‖ ^ 3 ≤ 1 := by
        rw [norm_one, inv_one, mul_one, norm_mul, norm_pow,
          show ‖(1 + 1 : ℂ)‖ = 2 by norm_num] at rev_tri
        have h3 : (4 * ‖α‖) ^ 3 ≤ (3 * ‖β‖) ^ 3 := pow_le_pow_left₀ (by positivity) hα_s 3
        nlinarith only [rev_tri, h3, pow_nonneg (norm_nonneg β) 3]
      have hβle : ‖β‖ ≤ 2 := by
        nlinarith only [hβ3, norm_nonneg β, sq_nonneg (‖β‖ - 2)]
      apply c_lt_five
      rw [c_norm, show 1 * 1 * α + 1 * (1 * β + 1 * (ω * β)) = α + (1 * β + 1 * (ω * β)) by ring]
      have h1' : ‖α + (1 * β + 1 * (ω * β))‖ ≤ ‖α‖ + ‖(1 + ω) * β‖ := by
        simpa only [one_mul, add_mul] using norm_add_le α ((1 + ω) * β)
      have h1w : ‖1 + ω‖ = 1 := by
        rw [show 1 + ω = -ω ^ 2 by linear_combination hpoly, norm_neg, norm_pow, hωn, one_pow]
      have h1'' : ‖α + (1 * β + 1 * (ω * β))‖ ≤ ‖α‖ + ‖β‖ := by
        simpa only [one_mul, norm_mul, h1w] using h1'
      linarith only [h1'', hα_s, hβle, norm_nonneg β]
  · -- Pattern 2: M = N = 1, L = μ
    rw [hLμ] at h1 h2 hE c_norm rev_tri
    push_cast at h1 hE hM c_norm rev_tri
    rcases hωc with rfl | hpoly
    · rw [one_mul] at hγeq; subst γ
      have hα2 : 4 * α ^ 2 = β ^ 2 := by
        have : (4 * α ^ 2 - β ^ 2) * β ^ 2 = 0 := by linear_combination hM
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hβ))
      have h2α : 2 * α = β ∨ 2 * α = -β := by
        have : (2 * α - β) * (2 * α + β) = 0 := by linear_combination hα2
        exact (mul_eq_zero.mp this).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      have hc3_le : 2 * c ^ 3 ≤ (4 * μ + 1) ^ 2 := by
        rcases h2α with hpos | hneg
        · have hβ3 : ((4 * μ + 1 : ℝ) : ℂ) * β ^ 3 = 4 := by
            push_cast
            linear_combination 4 * h1 - (4 * α ^ 2 + 2 * α * β + β ^ 2) * hpos
          have hc_eq : (2 * c : ℂ) = ((4 * μ + 1 : ℝ) : ℂ) * β := by
            push_cast; linear_combination -2 * hE + hpos
          have h1n : (4 * μ + 1) * ‖β‖ ^ 3 = 4 := by
            have := congrArg norm hβ3
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith), show ‖(4 : ℂ)‖ = 4 by norm_num] at this
            exact this
          have hcn : 2 * c = (4 * μ + 1) * ‖β‖ := by
            have := congrArg norm hc_eq
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
              Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num,
              abs_of_pos hc, abs_of_pos (by linarith : 0 < 4 * μ + 1)] at this
            exact this
          have hcube : (2 * c) ^ 3 = (4 * μ + 1) ^ 2 * ((4 * μ + 1) * ‖β‖ ^ 3) := by
            rw [hcn]; ring
          rw [h1n] at hcube
          linarith only [hcube]
        · have hβ3 : ((4 * μ - 1 : ℝ) : ℂ) * β ^ 3 = 4 := by
            push_cast
            linear_combination 4 * h1 - (4 * α ^ 2 - 2 * α * β + β ^ 2) * hneg
          have hc_eq : (2 * c : ℂ) = ((4 * μ - 1 : ℝ) : ℂ) * β := by
            push_cast; linear_combination -2 * hE + hneg
          have h1n : |4 * μ - 1| * ‖β‖ ^ 3 = 4 := by
            have := congrArg norm hβ3
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              show ‖(4 : ℂ)‖ = 4 by norm_num] at this
            exact this
          have hcn : 2 * c = |4 * μ - 1| * ‖β‖ := by
            have := congrArg norm hc_eq
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ‖(2 : ℂ)‖ = 2 by norm_num, abs_of_pos hc] at this
            exact this
          have hcube : (2 * c) ^ 3 = (4 * μ - 1) ^ 2 * (|4 * μ - 1| * ‖β‖ ^ 3) := by
            rw [hcn]
            calc
              (|4 * μ - 1| * ‖β‖) ^ 3 = |4 * μ - 1| ^ 2 * (|4 * μ - 1| * ‖β‖ ^ 3) := by ring
              _ = (4 * μ - 1) ^ 2 * (|4 * μ - 1| * ‖β‖ ^ 3) := by rw [sq_abs]
          rw [h1n] at hcube
          nlinarith only [hcube, hm]
      have hbad : (5 + μ) * (2 * c ^ 3) ≤ (5 + μ) * (4 * μ + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hc3_le (by positivity)
      nlinarith only [strict, hbad, hm, sq_nonneg μ, pow_nonneg hm.le 3]
    · subst γ
      have hα2 : 2 * α ^ 2 = -ω * β ^ 2 := by
        have hM' : 2 * α ^ 2 * (ω ^ 2 + 1) * β ^ 2 = ω ^ 2 * β ^ 4 := by linear_combination hM
        rw [show ω ^ 2 + 1 = -ω by linear_combination hpoly] at hM'
        have : (2 * α ^ 2 + ω * β ^ 2) * (-ω * β ^ 2) = 0 := by linear_combination hM'
        have hnz : -ω * β ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr fun h => by
          rw [h, norm_zero] at hωn; norm_num at hωn) (pow_ne_zero 2 hβ)
        exact (mul_eq_zero.mp this).resolve_right hnz |> fun h => by linear_combination h
      let s := -(ω * α / β)
      have hs2 : s ^ 2 = -(1 / 2 : ℂ) := by
        unfold s
        rw [neg_sq, div_pow, mul_pow]
        have : ω ^ 2 * α ^ 2 = -(1 / 2 : ℂ) * β ^ 2 := by
          linear_combination (1 / 2) * ω ^ 2 * hα2 - (1 / 2) * β ^ 2 * hω3
        rw [this, mul_div_cancel_right₀ _ (pow_ne_zero 2 hβ)]
      have hs_re : s.re = 0 := by
        have him := congrArg Complex.im hs2
        have hre := congrArg Complex.re hs2
        simp only [sq, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
          Complex.one_im, Complex.one_re, Complex.div_ofNat_im, Complex.div_ofNat_re,
          zero_div, neg_zero] at him hre
        by_cases hr : s.re = 0
        · exact hr
        · have hi : s.im = 0 := by
            have : s.re * s.im = 0 := by linarith only [him]
            exact (mul_eq_zero.mp this).resolve_left hr
          rw [hi] at hre; nlinarith only [hre, sq_nonneg s.re]
      have hs_im : s.im ^ 2 = 1 / 2 := by
        have hre := congrArg Complex.re hs2
        simp only [sq, Complex.mul_re, hs_re, zero_mul, zero_sub, Complex.neg_re,
          Complex.div_ofNat_re, Complex.one_re] at hre
        linarith only [hre]
      have hfac : ((μ : ℂ) + s) * β ^ 3 = 1 := by
        unfold s
        have h1' : ((μ : ℂ) + -(ω * α / β)) * β ^ 3 = (μ : ℂ) * β ^ 3 - ω * α * β ^ 2 := by
          field_simp; ring
        rw [h1']
        have hmul' : -ω * α * β ^ 2 = 2 * α ^ 3 := by
          linear_combination -α * hα2
        linear_combination h1 + hmul'
      have hnorm_fac : (μ ^ 2 + 1 / 2) * ‖β‖ ^ 6 = 1 := by
        have := congrArg (fun t : ℂ => ‖t‖ ^ 2) hfac
        rw [norm_mul, norm_pow, mul_pow, norm_one, one_pow,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          hs_re, add_zero, zero_add] at this
        nlinarith only [this, hs_im]
      have hα_le : ‖α‖ ≤ ‖β‖ := by
        have hαn : 2 * ‖α‖ ^ 2 = ‖β‖ ^ 2 := by
          have := congrArg norm hα2
          rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, hωn, one_mul,
            show ‖(2 : ℂ)‖ = 2 by norm_num] at this
          exact this
        nlinarith only [hαn, norm_nonneg α, norm_nonneg β]
      have hc_le : c ≤ (μ + 1) * ‖β‖ := by
        rw [c_norm]
        have h1' : ‖α + (μ : ℂ) * (1 * β + 1 * (ω * β))‖ ≤ ‖α‖ + μ * ‖(1 + ω) * β‖ := by
          have t := norm_add_le α ((μ : ℂ) * ((1 + ω) * β))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm] at t
          simpa only [one_mul, add_mul] using t
        have h1w : ‖1 + ω‖ = 1 := by
          rw [show 1 + ω = -ω ^ 2 by linear_combination hpoly, norm_neg, norm_pow, hωn, one_pow]
        rw [norm_mul, h1w, one_mul] at h1'
        have h1'' : ‖1 * 1 * α + (μ : ℂ) * (1 * β + 1 * (ω * β))‖ ≤ ‖α‖ + μ * ‖β‖ := by
          simpa only [one_mul, mul_one] using h1'
        linarith only [h1'', hα_le]
      have hc6 : c ^ 6 ≤ 3 * (μ + 1) ^ 4 := by
        have hp6 := pow_le_pow_left₀ hc.le hc_le 6
        rw [mul_pow] at hp6
        have hlb : (μ + 1) ^ 2 ≤ 3 * (μ ^ 2 + 1 / 2) := by
          nlinarith only [sq_nonneg (2 * μ - 1)]
        have := mul_le_mul_of_nonneg_left hp6 (by positivity : 0 ≤ μ ^ 2 + 1 / 2)
        have hrew : (μ ^ 2 + 1 / 2) * ((μ + 1) ^ 6 * ‖β‖ ^ 6) = (μ + 1) ^ 6 := by
          rw [mul_left_comm, hnorm_fac, mul_one]
        rw [hrew] at this
        have hstep : (μ + 1) ^ 2 * c ^ 6 ≤ 3 * (μ + 1) ^ 6 := by
          have hmul := mul_le_mul_of_nonneg_right hlb (pow_nonneg hc.le 6)
          linarith only [this, hmul]
        nlinarith only [hstep, show 0 < (μ + 1) ^ 2 by positivity]
      have hbad : (5 + μ) ^ 2 * c ^ 6 > (5 * (2 + μ)) ^ 6 := by
        have hsq := pow_lt_pow_left₀ strict (by positivity) (by decide : 2 ≠ 0)
        calc (5 + μ) ^ 2 * c ^ 6 = ((5 + μ) * c ^ 3) ^ 2 := by ring
          _ > ((5 * (2 + μ)) ^ 3) ^ 2 := hsq
          _ = (5 * (2 + μ)) ^ 6 := by ring
      have hub : (5 + μ) ^ 2 * (3 * (μ + 1) ^ 4) ≤ (5 * (2 + μ)) ^ 6 := by
        nlinarith only [hm, sq_nonneg μ, pow_nonneg hm.le 3, pow_nonneg hm.le 4,
          pow_nonneg hm.le 5, pow_nonneg hm.le 6]
      linarith only [hbad, hub, mul_le_mul_of_nonneg_left hc6 (by positivity : 0 ≤ (5 + μ) ^ 2)]
  · -- Pattern 3: M = μ, N = 1, L = 1
    rw [hMμ] at h1 h2 hE hM c_norm rev_tri
    push_cast at h1 hE hM c_norm rev_tri
    subst γ
    have hα2 : ((μ + 1 : ℝ) : ℂ) * α ^ 2 * ((μ : ℂ) + ω) = (μ : ℂ) * β ^ 2 := by
      push_cast
      have hM' : (μ + 1) * α ^ 2 * ((μ : ℂ) + ω) * β ^ 2 = (μ : ℂ) * β ^ 4 := by
        linear_combination ω * hM - ((μ : ℂ) + 1) * α ^ 2 * (μ : ℂ) * β ^ 2 * hω3 +
          (μ : ℂ) * β ^ 4 * hω3
      have : ((μ + 1) * α ^ 2 * ((μ : ℂ) + ω) - (μ : ℂ) * β ^ 2) * β ^ 2 = 0 := by
        linear_combination hM'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hβ))
    have hμω_sq : μ ^ 2 - μ + 1 ≤ ‖(μ : ℂ) + ω‖ ^ 2 := by
      rcases hωc with rfl | hpoly
      · rw [show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith only [hm]
      · have hre : ω.re = -1 / 2 := by
          have := congrArg Complex.re hpoly
          have him := third_root hω3 (by
            intro h; subst ω; norm_num at hpoly)
          have hi := congrArg Complex.im hpoly
          simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
            Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at this hi
          have hnz_im : ω.im ≠ 0 := him.2
          have : ω.im * (2 * ω.re + 1) = 0 := by linarith only [hi]
          have : 2 * ω.re + 1 = 0 := (mul_eq_zero.mp this).resolve_left hnz_im
          linarith only [this]
        have him2 : ω.im ^ 2 = 3 / 4 := by
          have := Complex.normSq_eq_norm_sq ω
          rw [hωn, one_pow, Complex.normSq_apply] at this
          nlinarith only [this, hre]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hre]
        nlinarith only [him2]
    have hμω_ub : ‖(μ : ℂ) + ω‖ ≤ μ + 1 := by
      have := norm_add_le (μ : ℂ) ω
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, hωn] at this
      exact this
    have hαn2 : (μ + 1) * ‖α‖ ^ 2 * ‖(μ : ℂ) + ω‖ = μ * ‖β‖ ^ 2 := by
      have := congrArg norm hα2
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm] at this
      exact this
    have hμω_pos : 0 < ‖(μ : ℂ) + ω‖ := by
      have hsq : 0 < ‖(μ : ℂ) + ω‖ ^ 2 := by nlinarith only [hμω_sq, sq_nonneg (μ - 1 / 2)]
      nlinarith only [hsq, norm_nonneg ((μ : ℂ) + ω)]
    have hq_pos : 0 < μ ^ 2 - μ + 1 := by nlinarith only [sq_nonneg (μ - 1 / 2)]
    have hα_ratio {k : ℝ} (hk : 0 ≤ k) (hpoly' : μ ^ 2 ≤ k ^ 4 * (μ + 1) ^ 2 * (μ ^ 2 - μ + 1)) :
        ‖α‖ ≤ k * ‖β‖ := by
      have : ‖α‖ ^ 4 ≤ (k * ‖β‖) ^ 4 := by
        have h1' : (μ + 1) ^ 2 * ‖α‖ ^ 4 * (μ ^ 2 - μ + 1) ≤ μ ^ 2 * ‖β‖ ^ 4 := by
          calc
            _ ≤ (μ + 1) ^ 2 * ‖α‖ ^ 4 * ‖(μ : ℂ) + ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hμω_sq (by positivity)
            _ = ((μ + 1) * ‖α‖ ^ 2 * ‖(μ : ℂ) + ω‖) ^ 2 := by ring
            _ = (μ * ‖β‖ ^ 2) ^ 2 := by rw [hαn2]
            _ = _ := by ring
        have h2' : μ ^ 2 * ‖β‖ ^ 4 ≤ (μ + 1) ^ 2 * (k * ‖β‖) ^ 4 * (μ ^ 2 - μ + 1) := by
          rw [mul_pow]
          nlinarith only [hpoly', pow_nonneg (norm_nonneg β) 4]
        nlinarith only [h1', h2', mul_pos (show 0 < (μ + 1) ^ 2 by positivity) hq_pos]
      exact (pow_le_pow_iff_left₀ (norm_nonneg α) (mul_nonneg hk (norm_nonneg β))
        (by decide : 4 ≠ 0)).mp this
    have hterm_ub {r : ℝ} (hr : 0 ≤ r)
        (hcond : μ ^ 6 ≤ r ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1)) :
        (μ + 1) * ‖α‖ ^ 3 ≤ r * ‖β‖ ^ 3 := by
      have hsq1 : (μ + 1) ^ 2 * ‖α‖ ^ 4 * (μ ^ 2 - μ + 1) ≤ μ ^ 2 * ‖β‖ ^ 4 := by
        calc
          _ ≤ (μ + 1) ^ 2 * ‖α‖ ^ 4 * ‖(μ : ℂ) + ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hμω_sq (by positivity)
          _ = ((μ + 1) * ‖α‖ ^ 2 * ‖(μ : ℂ) + ω‖) ^ 2 := by ring
          _ = (μ * ‖β‖ ^ 2) ^ 2 := by rw [hαn2]
          _ = _ := by ring
      have hc3 := pow_le_pow_left₀ (by positivity) hsq1 3
      have hfac_eq : (μ + 1) ^ 2 * (μ ^ 2 - μ + 1) ^ 3 = (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
        ring
      have h12 : (μ + 1) ^ 4 * ‖α‖ ^ 12 * ((μ + 1) ^ 2 * (μ ^ 2 - μ + 1) ^ 3) ≤
          r ^ 4 * ‖β‖ ^ 12 * ((μ + 1) ^ 2 * (μ ^ 2 - μ + 1) ^ 3) := by
        calc
          (μ + 1) ^ 4 * ‖α‖ ^ 12 * ((μ + 1) ^ 2 * (μ ^ 2 - μ + 1) ^ 3)
              = ((μ + 1) ^ 2 * ‖α‖ ^ 4 * (μ ^ 2 - μ + 1)) ^ 3 := by ring
          _ ≤ (μ ^ 2 * ‖β‖ ^ 4) ^ 3 := hc3
          _ = μ ^ 6 * ‖β‖ ^ 12 := by ring
          _ ≤ (r ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1)) * ‖β‖ ^ 12 :=
            mul_le_mul_of_nonneg_right hcond (by positivity)
          _ = r ^ 4 * ‖β‖ ^ 12 * ((μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1)) := by ring
          _ = r ^ 4 * ‖β‖ ^ 12 * ((μ + 1) ^ 2 * (μ ^ 2 - μ + 1) ^ 3) := by rw [hfac_eq]
      have hpos : 0 < (μ + 1) ^ 2 * (μ ^ 2 - μ + 1) ^ 3 :=
        mul_pos (by positivity) (pow_pos hq_pos 3)
      have h4 : ((μ + 1) * ‖α‖ ^ 3) ^ 4 ≤ (r * ‖β‖ ^ 3) ^ 4 := by
        calc
          ((μ + 1) * ‖α‖ ^ 3) ^ 4 = (μ + 1) ^ 4 * ‖α‖ ^ 12 := by ring
          _ ≤ r ^ 4 * ‖β‖ ^ 12 := le_of_mul_le_mul_right h12 hpos
          _ = (r * ‖β‖ ^ 3) ^ 4 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp h4
    have hβ_ub {r B : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B) (hrB : 1 ≤ (1 - r) * B ^ 3)
        (hcond : μ ^ 6 ≤ r ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1)) : ‖β‖ ≤ B := by
      have ht := hterm_ub hr hcond
      rw [norm_one, inv_one, mul_one, norm_mul, norm_pow,
        show ‖((μ : ℂ) + 1)‖ = μ + 1 by
          rw [show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]] at rev_tri
      have h3 : (1 - r) * ‖β‖ ^ 3 ≤ (1 - r) * B ^ 3 := by linarith only [rev_tri, ht, hrB]
      exact (pow_le_pow_iff_left₀ (norm_nonneg β) hB (by decide : 3 ≠ 0)).mp
        (le_of_mul_le_mul_left h3 (sub_pos.mpr hr1))
    have hβ_lb {r b₀ : ℝ} (hr : 0 ≤ r) (hb₀ : 0 ≤ b₀) (hrb : (1 + r) * b₀ ^ 3 ≤ 1)
        (hcond : μ ^ 6 ≤ r ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1)) : b₀ ≤ ‖β‖ := by
      have ht := hterm_ub hr hcond
      have htri : 1 ≤ (μ + 1) * ‖α‖ ^ 3 + ‖β‖ ^ 3 := by
        have := norm_add_le (((μ : ℂ) + 1) * α ^ 3) (β ^ 3)
        rw [show ((μ : ℂ) + 1) * α ^ 3 + β ^ 3 = 1 by linear_combination h1,
          norm_one, norm_mul, norm_pow, norm_pow,
          show ‖((μ : ℂ) + 1)‖ = μ + 1 by
            rw [show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]] at this
        exact this
      have h3 : (1 + r) * b₀ ^ 3 ≤ (1 + r) * ‖β‖ ^ 3 := by linarith only [htri, ht, hrb]
      exact (pow_le_pow_iff_left₀ hb₀ (norm_nonneg β) (by decide : 3 ≠ 0)).mp
        (le_of_mul_le_mul_left h3 (by linarith))
    have hc_le_fn : c ≤ μ * ‖α‖ + (μ + 1) * ‖β‖ := by
      rw [c_norm]
      have h1' : ‖(μ : ℂ) * α + ((μ : ℂ) * β + ω * β)‖ ≤
          μ * ‖α‖ + ‖(μ : ℂ) + ω‖ * ‖β‖ := by
        calc ‖(μ : ℂ) * α + ((μ : ℂ) * β + ω * β)‖
            ≤ ‖(μ : ℂ) * α‖ + ‖((μ : ℂ) + ω) * β‖ := by
              rw [show (μ : ℂ) * β + ω * β = ((μ : ℂ) + ω) * β by ring]; exact norm_add_le ..
          _ = μ * ‖α‖ + ‖(μ : ℂ) + ω‖ * ‖β‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
      have h1'' : c ≤ μ * ‖α‖ + ‖(μ : ℂ) + ω‖ * ‖β‖ := by
        rw [c_norm, show (μ : ℂ) * 1 * α + 1 * ((μ : ℂ) * β + 1 * (ω * β)) =
          (μ : ℂ) * α + ((μ : ℂ) * β + ω * β) by ring]
        exact h1'
      have t2 := mul_le_mul_of_nonneg_right hμω_ub (norm_nonneg β)
      have h1''' : ‖(μ : ℂ) * 1 * α + 1 * ((μ : ℂ) * β + 1 * (ω * β))‖ ≤
          μ * ‖α‖ + ‖(μ : ℂ) + ω‖ * ‖β‖ := by rwa [← c_norm]
      exact le_trans h1''' (by linarith only [t2])
    have hq_ge : (3 / 4 : ℝ) * μ ^ 2 ≤ μ ^ 2 - μ + 1 := by nlinarith only [sq_nonneg (μ - 2)]
    have hα_univ : ‖α‖ ≤ (3 / 4 : ℝ) * ‖β‖ := by
      apply hα_ratio (by norm_num)
      have h2m : (μ + 1) ^ 2 ≤ 4 * (μ ^ 2 - μ + 1) := by nlinarith only [sq_nonneg (μ - 1)]
      have h4m : 4 * μ ≤ (μ + 1) ^ 2 := by nlinarith only [sq_nonneg (μ - 1)]
      nlinarith only [h2m, h4m, hm, sq_nonneg (μ + 1)]
    have hcond_2 : μ ≤ 2 → μ ^ 6 ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
      intro h2
      by_cases h1' : μ ≤ 1
      · have hq3 : (3 / 4 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [sq_nonneg (μ - 1 / 2)]
        have hp3 : μ ^ 3 ≤ 1 := pow_le_one₀ hm.le h1'
        have hm6 : 4 * μ ^ 6 ≤ (μ ^ 3 + 1) ^ 2 := by
          nlinarith only [hp3, pow_nonneg hm.le 3, sq_nonneg (μ ^ 3 - 1)]
        nlinarith only [hq3, hm6, pow_nonneg hm.le 6]
      · by_cases h54 : μ ≤ 5 / 4
        · have h1gt : 1 < μ := lt_of_not_ge h1'
          have hq1 : (1 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [h1gt]
          have h3 : (189 : ℝ) * μ ^ 3 ≤ 125 * (μ ^ 3 + 1) := by
            have : μ ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hm.le h54 3
            linarith only [this]
          have h6 : (189 * μ ^ 3) ^ 2 ≤ (125 * (μ ^ 3 + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
          calc μ ^ 6 = (189 * μ ^ 3) ^ 2 / 189 ^ 2 := by ring
            _ ≤ (125 * (μ ^ 3 + 1)) ^ 2 / 189 ^ 2 := div_le_div_of_nonneg_right h6 (by norm_num)
            _ ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
                have hconst : (125 : ℝ) ^ 2 / 189 ^ 2 ≤ (7 / 8 : ℝ) ^ 4 * 1 := by norm_num
                calc (125 * (μ ^ 3 + 1)) ^ 2 / 189 ^ 2
                    = ((125 : ℝ) ^ 2 / 189 ^ 2) * (μ ^ 3 + 1) ^ 2 := by ring
                  _ ≤ ((7 / 8 : ℝ) ^ 4 * 1) * (μ ^ 3 + 1) ^ 2 :=
                      mul_le_mul_of_nonneg_right hconst (by positivity)
                  _ = (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * 1 := by ring
                  _ ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
                      mul_le_mul_of_nonneg_left hq1 (by positivity)
        · by_cases h32 : μ ≤ 3 / 2
          · have hq1 : (21 / 16 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [h54]
            have h3' : (35 : ℝ) * μ ^ 3 ≤ 27 * (μ ^ 3 + 1) := by
              have : μ ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hm.le h32 3
              linarith only [this]
            have h6 : (35 * μ ^ 3) ^ 2 ≤ (27 * (μ ^ 3 + 1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h3' 2
            calc μ ^ 6 = (35 * μ ^ 3) ^ 2 / 35 ^ 2 := by ring
              _ ≤ (27 * (μ ^ 3 + 1)) ^ 2 / 35 ^ 2 := div_le_div_of_nonneg_right h6 (by norm_num)
              _ ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
                  have hconst : (27 : ℝ) ^ 2 / 35 ^ 2 ≤ (7 / 8 : ℝ) ^ 4 * (21 / 16) := by norm_num
                  calc (27 * (μ ^ 3 + 1)) ^ 2 / 35 ^ 2
                      = ((27 : ℝ) ^ 2 / 35 ^ 2) * (μ ^ 3 + 1) ^ 2 := by ring
                    _ ≤ ((7 / 8 : ℝ) ^ 4 * (21 / 16)) * (μ ^ 3 + 1) ^ 2 :=
                        mul_le_mul_of_nonneg_right hconst (by positivity)
                    _ = (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (21 / 16) := by ring
                    _ ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
                        mul_le_mul_of_nonneg_left hq1 (by positivity)
          · have hq1 : (7 / 4 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [h32]
            have h3 : (9 : ℝ) * μ ^ 3 ≤ 8 * (μ ^ 3 + 1) := by
              have : μ ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hm.le h2 3
              linarith only [this]
            have h6 : (9 * μ ^ 3) ^ 2 ≤ (8 * (μ ^ 3 + 1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h3 2
            calc μ ^ 6 = (9 * μ ^ 3) ^ 2 / 9 ^ 2 := by ring
              _ ≤ (8 * (μ ^ 3 + 1)) ^ 2 / 9 ^ 2 := div_le_div_of_nonneg_right h6 (by norm_num)
              _ ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
                  have hconst : (8 : ℝ) ^ 2 / 9 ^ 2 ≤ (7 / 8 : ℝ) ^ 4 * (7 / 4) := by norm_num
                  calc (8 * (μ ^ 3 + 1)) ^ 2 / 9 ^ 2
                      = ((8 : ℝ) ^ 2 / 9 ^ 2) * (μ ^ 3 + 1) ^ 2 := by ring
                    _ ≤ ((7 / 8 : ℝ) ^ 4 * (7 / 4)) * (μ ^ 3 + 1) ^ 2 :=
                        mul_le_mul_of_nonneg_right hconst (by positivity)
                    _ = (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (7 / 4) := by ring
                    _ ≤ (7 / 8 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
                        mul_le_mul_of_nonneg_left hq1 (by positivity)
    by_cases hμ2 : μ ≤ 2
    · have hβ : ‖β‖ ≤ 2 := hβ_ub (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hcond_2 hμ2)
      have hc' : c ≤ 2 * ((7 / 4 : ℝ) * μ + 1) := by
        nlinarith only [hc_le_fn, hα_univ, hβ, hm, norm_nonneg β]
      apply not_le_of_cube _ hc'
      nlinarith only [hm, hμ2, sq_nonneg μ, pow_nonneg hm.le 3]
    push Not at hμ2
    by_cases hμ4 : μ ≤ 4
    · have hcond4 : μ ^ 6 ≤ (4 / 5 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
        have h1' : μ ^ 6 ≤ (μ ^ 3 + 1) ^ 2 := by nlinarith only [pow_nonneg hm.le 3]
        have h2' : (3 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [hμ2]
        nlinarith only [h1', h2', pow_nonneg hm.le 6]
      have hβ : ‖β‖ ≤ 7 / 4 := hβ_ub (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond4
      have hα23 : ‖α‖ ≤ (2 / 3 : ℝ) * ‖β‖ := by
        apply hα_ratio (by norm_num)
        have hq2 : (3 / 4 : ℝ) * μ ^ 2 ≤ μ ^ 2 - μ + 1 := hq_ge
        have : (1 : ℝ) ≤ (2 / 3 : ℝ) ^ 4 * (μ + 1) ^ 2 * (3 / 4 : ℝ) := by
          nlinarith only [hμ2]
        nlinarith only [hq2, this, sq_nonneg μ]
      have hc' : c ≤ (7 / 4 : ℝ) * ((5 / 3 : ℝ) * μ + 1) := by
        nlinarith only [hc_le_fn, hα23, hβ, hm, norm_nonneg β]
      apply not_le_of_cube _ hc'
      nlinarith only [hm, hμ2, hμ4, sq_nonneg μ, pow_nonneg hm.le 3,
        mul_nonneg (sub_nonneg.mpr hμ2.le) (sub_nonneg.mpr hμ4)]
    push Not at hμ4
    have h1_sq : μ ^ 6 ≤ (μ ^ 3 + 1) ^ 2 := by nlinarith only [pow_nonneg hm.le 3]
    by_cases hμ6 : μ ≤ 6
    · have hcond6 : μ ^ 6 ≤ (3 / 5 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
        have h2' : (13 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [hμ4]
        have hprod : μ ^ 6 * 13 ≤ (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
          mul_le_mul h1_sq h2' (by norm_num) (by positivity)
        have hconst : (1 : ℝ) ≤ (3 / 5 : ℝ) ^ 4 * 13 := by norm_num
        nlinarith only [hprod, hconst, pow_nonneg hm.le 6]
      have hβ : ‖β‖ ≤ 7 / 5 := hβ_ub (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond6
      have hα23 : ‖α‖ ≤ (2 / 3 : ℝ) * ‖β‖ := by
        apply hα_ratio (by norm_num)
        have hstep : (2 / 3 : ℝ) ^ 4 * (μ + 1) ^ 2 * ((3 / 4 : ℝ) * μ ^ 2) ≤
            (2 / 3 : ℝ) ^ 4 * (μ + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
          mul_le_mul_of_nonneg_left hq_ge (by positivity)
        have hge : (1 : ℝ) ≤ (2 / 3 : ℝ) ^ 4 * (μ + 1) ^ 2 * (3 / 4 : ℝ) := by
          nlinarith only [hμ4]
        nlinarith only [hstep, hge, sq_nonneg μ]
      have hc' : c ≤ (7 / 5 : ℝ) * ((5 / 3 : ℝ) * μ + 1) := by
        nlinarith only [hc_le_fn, hα23, hβ, hm, norm_nonneg β]
      apply not_le_of_cube _ hc'
      nlinarith only [hm, hμ4, hμ6, sq_nonneg μ, pow_nonneg hm.le 3,
        mul_nonneg (sub_nonneg.mpr hμ4.le) (sub_nonneg.mpr hμ6)]
    push Not at hμ6
    by_cases hμ10 : μ ≤ 10
    · have hcond610 : μ ^ 6 ≤ (1 / 2 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
        have h2' : (31 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [hμ6]
        have hprod : μ ^ 6 * 31 ≤ (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
          mul_le_mul h1_sq h2' (by norm_num) (by positivity)
        have hconst : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ 4 * 31 := by norm_num
        nlinarith only [hprod, hconst, pow_nonneg hm.le 6]
      have hβ : ‖β‖ ≤ 4 / 3 := hβ_ub (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond610
      have hα35 : ‖α‖ ≤ (3 / 5 : ℝ) * ‖β‖ := by
        apply hα_ratio (by norm_num)
        have hstep : (3 / 5 : ℝ) ^ 4 * (μ + 1) ^ 2 * ((3 / 4 : ℝ) * μ ^ 2) ≤
            (3 / 5 : ℝ) ^ 4 * (μ + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
          mul_le_mul_of_nonneg_left hq_ge (by positivity)
        have hge : (1 : ℝ) ≤ (3 / 5 : ℝ) ^ 4 * (μ + 1) ^ 2 * (3 / 4 : ℝ) := by
          nlinarith only [hμ6]
        nlinarith only [hstep, hge, sq_nonneg μ]
      have hc' : c ≤ (4 / 3 : ℝ) * ((8 / 5 : ℝ) * μ + 1) := by
        nlinarith only [hc_le_fn, hα35, hβ, hm, norm_nonneg β]
      apply not_le_of_cube _ hc'
      nlinarith only [hm, hμ6, hμ10, sq_nonneg μ, pow_nonneg hm.le 3,
        mul_nonneg (sub_nonneg.mpr hμ6.le) (sub_nonneg.mpr hμ10)]
    · -- μ > 10: hheavy kills it!
      push Not at hμ10
      have hcond10 : μ ^ 6 ≤ (2 / 5 : ℝ) ^ 4 * (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) := by
        have h2' : (91 : ℝ) ≤ μ ^ 2 - μ + 1 := by nlinarith only [hμ10]
        have hprod : μ ^ 6 * 91 ≤ (μ ^ 3 + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
          mul_le_mul h1_sq h2' (by norm_num) (by positivity)
        have hconst : (1 : ℝ) ≤ (2 / 5 : ℝ) ^ 4 * 91 := by norm_num
        nlinarith only [hprod, hconst, pow_nonneg hm.le 6]
      have hβu : ‖β‖ ≤ 6 / 5 := hβ_ub (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond10
      have hβl : 17 / 20 ≤ ‖β‖ := hβ_lb (by norm_num) (by norm_num) (by norm_num) hcond10
      have hαh : ‖α‖ ≤ (1 / 2 : ℝ) * ‖β‖ := by
        apply hα_ratio (by norm_num)
        have hstep : (1 / 2 : ℝ) ^ 4 * (μ + 1) ^ 2 * ((3 / 4 : ℝ) * μ ^ 2) ≤
            (1 / 2 : ℝ) ^ 4 * (μ + 1) ^ 2 * (μ ^ 2 - μ + 1) :=
          mul_le_mul_of_nonneg_left hq_ge (by positivity)
        have hge : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ 4 * (μ + 1) ^ 2 * (3 / 4 : ℝ) := by
          nlinarith only [hμ10]
        nlinarith only [hstep, hge, sq_nonneg μ]
      have hc_lt : c < 2 * μ := by
        nlinarith only [hc_le_fn, hαh, hβu, hμ10, norm_nonneg β]
      have h5_lb : (3 / 4 : ℝ) ≤ ‖α / ((1 + μ : ℝ) : ℂ) + β‖ := by
        have htri : ‖β‖ ≤ ‖α / ((1 + μ : ℝ) : ℂ) + β‖ + ‖α‖ / (1 + μ) := by
          have t := norm_add_le (α / ((1 + μ : ℝ) : ℂ) + β) (-(α / ((1 + μ : ℝ) : ℂ)))
          rw [show (α / ((1 + μ : ℝ) : ℂ) + β) + -(α / ((1 + μ : ℝ) : ℂ)) = β by ring,
            norm_neg, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + μ)] at t
          exact t
        have hdiv : ‖α‖ / (1 + μ) ≤ (1 / 10 : ℝ) := by
          rw [div_le_iff₀ (by linarith : 0 < 1 + μ)]
          linarith only [hαh, hβu, hμ10]
        linarith only [htri, hβl, hdiv]
      have hc_ge : (9 / 4 : ℝ) * μ ≤ c := by
        have h1' : (3 / 4 : ℝ) * (μ * (1 + μ / 5)) ≤
            μ * (1 + μ / 5) * ‖α / ((1 + μ : ℝ) : ℂ) + β‖ := by
          nlinarith only [h5_lb, show 0 ≤ μ * (1 + μ / 5) by positivity]
        nlinarith only [h1', hheavy, hμ10]
      linarith only [hc_lt, hc_ge, hm]

/- The non-global exclusion needs only the physical moment bound
and the two energy inequalities. In particular, it does not depend
on the angular ratios or the signs of individual complex distances. -/
structure EnergySource (μ : ℝ) (q : Config) : Prop where
  physical : UnitForce μ q
  positive : 0 < inertia μ q
  lower : (5*(2+μ))^3 < (5+μ)*inertia μ q^3

lemma EnergySource.of_config (hm : 0 < μ) (h : UnitForce μ q) : EnergySource μ q :=
  ⟨h,inertia_pos hm h.1,energy_cube hm h⟩

private lemma outer_triple_lead_absurd (F : EnergySource μ q)
    (H : Window μ (inertia μ q) u z w V a b) (G : Global V z a)
    (h5 : z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ))
    {e₁ e₂ l : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (S_en : V.valuation (sectionEnergy μ u (box V z w a b) (box V z w a b)) < 1)
    (u12_le : V.valuation (u e₁ e₂) ≤ 1) (u1l_eq : V.valuation (u e₁ l) = 1)
    (u2l_eq : V.valuation (u e₂ l) = 1) : False := by
  let S := box V z w a b
  let T : Finset I := {e₁, e₂, l}
  let c := inertia μ q
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun h => out₁ (h ▸ hl)
  have e₂l : e₂ ≠ l := fun h => out₂ (h ▸ hl)
  have wl : V.valuation (w l) ≤ b := (box_mem.mp hl).2
  have g₁l : V.valuation (w e₁ - w l) = B := V.valuation.map_sub_eq_of_lt_left (wl.trans_lt gt₁)
  have g₂l : V.valuation (w e₂ - w l) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wl.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have ze1l : V.valuation (z e₁ - z l) = B⁻¹ := by
    have m := Cancellation.metric H.E V e₁l
    rw [u1l_eq, one_pow, one_mul, g₁l] at m
    exact eq_inv_of_mul_eq_one_left m
  have ze2l : V.valuation (z e₂ - z l) = B⁻¹ := by
    have m := Cancellation.metric H.E V e₂l
    rw [u2l_eq, one_pow, one_mul, g₂l] at m
    exact eq_inv_of_mul_eq_one_left m
  have u12_eq : V.valuation (u e₁ e₂) = 1 := by
    apply u12_le.antisymm
    have z12 : V.valuation (z e₁ - z e₂) ≤ B⁻¹ := by
      rw [show z e₁ - z e₂ = (z e₁ - z l) - (z e₂ - z l) by ring]
      exact (V.valuation.map_sub ..).trans (max_le ze1l.le ze2l.le)
    have m := Cancellation.metric H.E V ne
    rw [wgap] at m
    by_contra! lt
    have : V.valuation (u e₁ e₂) ^ 2 * (V.valuation (z e₁ - z e₂) * B) < 1 * (B⁻¹ * B) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (pow_lt_one₀ zero_le lt (by decide))
        (mul_le_mul_of_nonneg_right z12 Bpos.le) zero_le (mul_pos (inv_pos.mpr Bpos) Bpos)
    rw [mul_assoc] at m
    rw [m, inv_mul_cancel₀ Bpos.ne', one_mul] at this
    exact lt_irrefl _ this
  -- Energy of T equals 2c in residue
  have cross_small : V.valuation (sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I)) < 1 := by
    apply smallSum one_pos
    intro s hs
    apply smallSum one_pos
    intro e he
    have hsS : s ∈ S := Finset.mem_of_mem_erase hs
    have hsl : s ≠ l := (Finset.mem_erase.mp hs).1
    have he_out : e ∉ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact he.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
    rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
    exact (outer_to_top H G he_out (full s hsS hsl)).2.2.1
  have hT_en : V.valuation (sectionEnergy μ u T T - realK (2 * c)) < 1 := by
    have hsplit : sectionEnergy μ u T T - realK (2 * c) =
        -(sectionEnergy μ u S S +
          (sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I) +
           sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I))) := by
      have sym (x y : I) : Cut.pair (m μ) u x y = Cut.pair (m μ) u y x := by
        rw [Cut.pair, Cut.pair, H.E.symm x y, mul_comm (m μ x)]
      have htot := energy_partition H.E pair
      have hT_eq : sectionEnergy μ u T T =
          sectionEnergy μ u ({e₁, e₂} : Finset I) ({e₁, e₂} : Finset I) +
          (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) +
          (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) := by
        have hnl : l ∉ ({e₁, e₂} : Finset I) := by simp [e₁l.symm, e₂l.symm]
        have hTeq : T = insert l ({e₁, e₂} : Finset I) := by
          ext t; simp only [T, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [sectionEnergy, hTeq, Finset.sum_insert hnl, Finset.sum_insert hnl,
          Finset.sum_pair ne, Finset.sum_pair ne]
        simp_rw [Finset.sum_insert hnl, Finset.sum_pair ne]
        simp only [Cut.pair, H.E.diag, mul_zero, zero_add, add_zero, H.E.symm l e₁, H.E.symm l e₂,
          sectionEnergy, Finset.sum_pair ne]
        ring
      have hcr : sectionEnergy μ u S ({e₁, e₂} : Finset I) =
          sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I) +
          (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) := by
        rw [sectionEnergy, ← Finset.sum_erase_add _ _ hl, Finset.sum_pair ne,
          sym l e₁, sym l e₂, sectionEnergy]
      have hcr' : sectionEnergy μ u ({e₁, e₂} : Finset I) S =
          sectionEnergy μ u S ({e₁, e₂} : Finset I) := by
        rw [sectionEnergy, sectionEnergy, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sym ..
      have htot' : sectionEnergy μ u S S + sectionEnergy μ u ({e₁, e₂} : Finset I) ({e₁, e₂} : Finset I) +
          (sectionEnergy μ u S ({e₁, e₂} : Finset I) + sectionEnergy μ u S ({e₁, e₂} : Finset I)) =
          realK (2 * c) := htot
      linear_combination hT_eq + htot' - hcr - hcr
    rw [hsplit, V.valuation.map_neg]
    exact V.valuation.map_add_lt S_en (V.valuation.map_add_lt cross_small cross_small)
  have hT_expand : sectionEnergy μ u T T =
      2 * (m μ e₁ * m μ e₂ * u e₁ e₂ + m μ l * (m μ e₁ * u e₁ l + m μ e₂ * u e₂ l)) := by
    have hnl : l ∉ ({e₁, e₂} : Finset I) := by simp [e₁l.symm, e₂l.symm]
    have hTeq : T = insert l ({e₁, e₂} : Finset I) := by
      ext t; simp only [T, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [sectionEnergy, hTeq, Finset.sum_insert hnl, Finset.sum_insert hnl,
      Finset.sum_pair ne, Finset.sum_pair ne]
    simp_rw [Finset.sum_insert hnl, Finset.sum_pair ne]
    simp only [Cut.pair, H.E.diag, mul_zero, zero_add, H.E.symm e₂ e₁, H.E.symm l e₁, H.E.symm l e₂]
    ring
  have wpair : V.valuation (m μ e₁ * w e₁ + m μ e₂ * w e₂) < B := by
    have e := Finset.sum_add_sum_compl S (fun s => m μ s * w s)
    rw [pair, Finset.sum_pair ne, H.E.right.1] at e
    rw [eq_neg_of_add_eq_zero_right e, V.valuation.map_neg]
    refine (V.valuation.map_sum_le fun s hs => ?_).trans_lt gt₁
    rw [map_mul, mval H.hv H.hm, one_mul]
    exact (box_mem.mp hs).2
  have w_row_small {x y : I} (hx : x ∈ ({e₁, e₂} : Finset I)) (hy : y ∈ ({e₁, e₂} : Finset I))
      (xy : x ≠ y) (wx : V.valuation (w x) = B) (wxy : V.valuation (w x - w y) = B)
      (wxl : V.valuation (w x - w l) = B) :
      V.valuation ((realK (mass μ x) + realK (mass μ y)) * u x y ^ 3 +
        realK (mass μ l) * u x l ^ 3 - 1) < 1 := by
    have xout : x ∉ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
    have xl : x ≠ l := fun h => xout (h ▸ hl)
    have yl : y ≠ l := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      exact hy.elim (fun h' => out₁ (h' ▸ h ▸ hl)) (fun h' => out₂ (h' ▸ h ▸ hl))
    have res : V.valuation (w x - (m μ y * force u w x y + m μ l * force u w x l)) < B := by
      refine (two_error H.E.swap H.hm H.hv H.bp yl (fun t ty tl => ?_)).trans gt₁
      by_cases tx : t = x
      · rw [tx, force, sub_self, mul_zero, map_zero]; exact H.bp
      have tS : t ∈ S := Finset.notMem_compl.mp (by
        rw [pair]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto)
      exact (outer_to_top H G xout (full t tS tl)).2.2.2.1
    have sc := triple_scalar_small H.hm H.hv Bpos wxy (wl.trans_lt gt₁)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (xy rfl).elim
        · exact wpair
        · rwa [add_comm]
        · exact (xy rfl).elim)
    have h1' : V.valuation (m μ y * force u w x y + m μ l * force u w x l - w x) < B := by
      rwa [← neg_sub, V.valuation.map_neg] at res
    have hdiv : V.valuation (m μ y * u x y ^ 3 * (w x - w y) + m μ l * u x l ^ 3 * (w x - w l) - w x) < B := by
      have h' : m μ y * u x y ^ 3 * (w x - w y) + m μ l * u x l ^ 3 * (w x - w l) - w x =
          m μ y * force u w x y + m μ l * force u w x l - w x := by unfold force; ring
      rwa [h']
    have hpw : V.valuation ((w x - w l) / (w x - w y) -
        realK (mass μ y) / (realK (mass μ x) + realK (mass μ y))) < 1 := by
      have mu : V.valuation (realK (mass μ x) + realK (mass μ y)) = 1 := by
        rw [real_mass, real_mass]
        have := mass_unit (S := {x, y}) H.hm H.hv (by simp)
        rwa [Finset.sum_pair xy] at this
      have : (realK (mass μ x) + realK (mass μ y)) *
          (frac w x y l - realK (mass μ y) / (realK (mass μ x) + realK (mass μ y))) =
          (realK (mass μ x) + realK (mass μ y)) * frac w x y l - realK (mass μ y) := by
        have nz : realK (mass μ x) + realK (mass μ y) ≠ 0 := by
          intro h; rw [h, map_zero] at mu; exact zero_ne_one mu
        field_simp
      rw [← this, map_mul, mu, one_mul] at sc
      exact sc
    have hwx_div : V.valuation (w x / (w x - w y) -
        realK (mass μ y) / (realK (mass μ x) + realK (mass μ y))) < 1 := by
      have : w x / (w x - w y) - frac w x y l = w l / (w x - w y) := by
        unfold frac; ring
      have sm : V.valuation (w l / (w x - w y)) < 1 := by
        rw [V.valuation.map_div, wxy, div_lt_one₀ Bpos]; exact wl.trans_lt gt₁
      rw [show w x / (w x - w y) - realK (mass μ y) / (realK (mass μ x) + realK (mass μ y)) =
          (w x / (w x - w y) - frac w x y l) +
          (frac w x y l - realK (mass μ y) / (realK (mass μ x) + realK (mass μ y))) by ring]
      exact V.valuation.map_add_lt (this ▸ sm) hpw
    have hdivB : V.valuation (m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l -
        w x / (w x - w y)) < 1 := by
      have nz : w x - w y ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wxy.symm)
      have h' : V.valuation ((m μ y * u x y ^ 3 * (w x - w y) + m μ l * u x l ^ 3 * (w x - w l) - w x) / (w x - w y)) < 1 := by
        rw [V.valuation.map_div, wxy, div_lt_one₀ Bpos]; exact hdiv
      rwa [show (m μ y * u x y ^ 3 * (w x - w y) + m μ l * u x l ^ 3 * (w x - w l) - w x) / (w x - w y) =
          m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l - w x / (w x - w y) by
        unfold frac; field_simp] at h'
    have hcomb := V.valuation.map_sub_lt hdivB hwx_div
    have hmul_u := scale_small H.hv (mass μ x + mass μ y) hcomb
    -- wait: we want (m_x + m_y) * u^3 + m_l * u_xl^3 - 1
    have hmu : V.valuation (realK (mass μ x) + realK (mass μ y)) = 1 := by
      rw [real_mass, real_mass]
      have := mass_unit (S := {x, y}) H.hm H.hv (by simp)
      rwa [Finset.sum_pair xy] at this
    have hmu_nz : realK (mass μ x) + realK (mass μ y) ≠ 0 := by
      intro h; rw [h, map_zero] at hmu; exact zero_ne_one hmu
    have hlin : V.valuation ((realK (mass μ x) + realK (mass μ y)) *
        (m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l) - realK (mass μ y)) < 1 := by
      have h1'' : V.valuation (m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l -
          realK (mass μ y) / (realK (mass μ x) + realK (mass μ y))) < 1 := by
        simpa [sub_sub_sub_cancel_right] using V.valuation.map_add_lt hdivB hwx_div
      have := congrArg V.valuation (show (realK (mass μ x) + realK (mass μ y)) *
          (m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l -
            realK (mass μ y) / (realK (mass μ x) + realK (mass μ y))) =
          (realK (mass μ x) + realK (mass μ y)) *
            (m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l) - realK (mass μ y) by
        field_simp)
      rwa [← this, map_mul, hmu, one_mul]
    have hl_err : V.valuation (m μ l * u x l ^ 3 *
        ((realK (mass μ x) + realK (mass μ y)) * frac w x y l - realK (mass μ y))) < 1 := by
      rw [map_mul, map_mul, map_pow, mval H.hv H.hm, one_mul]
      have uxle : V.valuation (u x l) ≤ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim (fun h => (h ▸ u1l_eq).le) (fun h => (h ▸ u2l_eq).le)
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le uxle)).trans_lt sc
    have hsub := V.valuation.map_sub_lt hlin hl_err
    have hmy : V.valuation (realK (mass μ y)) = 1 := by
      rw [real_mass]; exact mval H.hv H.hm y
    have hrew : (realK (mass μ x) + realK (mass μ y)) *
        (m μ y * u x y ^ 3 + m μ l * u x l ^ 3 * frac w x y l) - realK (mass μ y) -
        m μ l * u x l ^ 3 *
          ((realK (mass μ x) + realK (mass μ y)) * frac w x y l - realK (mass μ y)) =
        realK (mass μ y) * ((realK (mass μ x) + realK (mass μ y)) * u x y ^ 3 +
          realK (mass μ l) * u x l ^ 3 - 1) := by
      rw [real_mass, real_mass, real_mass]; ring
    rw [hrew, map_mul, hmy, one_mul] at hsub
    exact hsub
  have hw1 := w_row_small (by simp) (by simp) ne rfl wgap g₁l
  have hw2 := w_row_small (by simp) (by simp) ne.symm weq.symm ((V.valuation.map_sub_swap ..).trans wgap) g₂l
  rw [H.E.symm e₂ e₁, add_comm (realK (mass μ e₂))] at hw2
  -- Helper: w_row_small at any x,y in {e₁, e₂}
  have hM_val_small : V.valuation (((realK (mass μ e₁) + realK (mass μ e₂)) *
      u e₁ e₂ ^ 2 * (realK (mass μ e₁) * u e₂ l ^ 2 + realK (mass μ e₂) * u e₁ l ^ 2)) -
      realK (mass μ e₁) * realK (mass μ e₂) * u e₁ l ^ 2 * u e₂ l ^ 2) < 1 := by
    have wn : w e₁ - w e₂ ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wgap.symm)
    have zn : z e₁ - z e₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V ne)
    have met1 : (u e₁ l / u e₁ e₂) ^ 2 * (frac w e₁ e₂ l * frac z e₁ e₂ l) = 1 :=
      frac_metric H.E.swap ne e₁l
    have met2 : (u e₂ l / u e₁ e₂) ^ 2 * ((1 - frac w e₁ e₂ l) * (1 - frac z e₁ e₂ l)) = 1 := by
      have h := frac_metric H.E.swap ne.symm e₂l
      rw [ratioU, H.E.symm e₂ e₁, frac_compl wn l, frac_compl zn l] at h
      exact h
    let M := realK (mass μ e₁)
    let N := realK (mass μ e₂)
    let p := frac w e₁ e₂ l
    let qz := frac z e₁ e₂ l
    have hM_u : V.valuation M = 1 := by rw [show M = realK (mass μ e₁) from rfl, real_mass]; exact mval H.hv H.hm e₁
    have hN_u : V.valuation N = 1 := by rw [show N = realK (mass μ e₂) from rfl, real_mass]; exact mval H.hv H.hm e₂
    have hMN_u : V.valuation (M + N) = 1 := by
      have := mass_unit (S := {e₁, e₂}) H.hm H.hv (by simp)
      rw [Finset.sum_pair ne] at this
      rwa [show M = m μ e₁ from real_mass .., show N = m μ e₂ from real_mass ..]
    have hsc : V.valuation ((M + N) * p - N) < 1 :=
      triple_scalar_small H.hm H.hv Bpos wgap (wl.trans_lt gt₁) wpair
    have hp_u : V.valuation p = 1 := by
      rw [show p = (w e₁ - w l) / (w e₁ - w e₂) from rfl, V.valuation.map_div, g₁l, wgap,
        div_self Bpos.ne']
    have hp'_u : V.valuation (1 - p) = 1 := by
      rw [show 1 - p = frac w e₂ e₁ l from (frac_compl wn l).symm, frac, V.valuation.map_div,
        g₂l, (V.valuation.map_sub_swap ..).trans wgap, div_self Bpos.ne']
    have hq_u : V.valuation qz = 1 := by
      have e := congrArg V.valuation met1
      rw [map_mul, map_pow, V.valuation.map_div, u1l_eq, u12_eq, div_one, one_pow, one_mul,
        map_mul, hp_u, one_mul, map_one] at e
      exact e
    have hq'_u : V.valuation (1 - qz) = 1 := by
      have e := congrArg V.valuation met2
      rw [map_mul, map_pow, V.valuation.map_div, u2l_eq, u12_eq, div_one, one_pow, one_mul,
        map_mul, hp'_u, one_mul, map_one] at e
      exact e
    have h2_eq : M * N * u e₁ l ^ 2 * u e₂ l ^ 2 -
        (M + N) * u e₁ e₂ ^ 2 * (M * u e₂ l ^ 2 + N * u e₁ l ^ 2) =
        u e₁ l ^ 2 * u e₂ l ^ 2 * (N - (M + N) * qz) * ((M + N) * p - N) := by
      have e1 : (M + N) * u e₁ e₂ ^ 2 = (M + N) * p * qz * u e₁ l ^ 2 := by
        have h := congrArg (fun t => (M + N) * u e₁ e₂ ^ 2 * t) met1
        simp only [mul_one] at h
        have nz12 : u e₁ e₂ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u12_eq.symm)
        field_simp at h
        linear_combination h.symm
      have e2 : (M + N) * u e₁ e₂ ^ 2 = (M + N) * (1 - p) * (1 - qz) * u e₂ l ^ 2 := by
        have h := congrArg (fun t => (M + N) * u e₁ e₂ ^ 2 * t) met2
        simp only [mul_one] at h
        have nz12 : u e₁ e₂ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u12_eq.symm)
        field_simp at h
        linear_combination h.symm
      linear_combination -(M * u e₂ l ^ 2) * e1 - (N * u e₁ l ^ 2) * e2
    have hneg : V.valuation (M * N * u e₁ l ^ 2 * u e₂ l ^ 2 -
        (M + N) * u e₁ e₂ ^ 2 * (M * u e₂ l ^ 2 + N * u e₁ l ^ 2)) < 1 := by
      rw [h2_eq, map_mul]
      have hbd : V.valuation (u e₁ l ^ 2 * u e₂ l ^ 2 * (N - (M + N) * qz)) ≤ 1 := by
        rw [map_mul, map_mul, map_pow, map_pow, u1l_eq, u2l_eq, one_pow, mul_one, one_mul]
        exact V.valuation.map_sub_le hN_u.le (by rw [map_mul, hMN_u, hq_u, mul_one])
      exact (mul_le_of_le_one_left zero_le hbd).trans_lt hsc
    rwa [← neg_sub, V.valuation.map_neg] at hneg
  -- Eliminate ratios to extract exact complex limits α, β, γ via Lead.root2 & Lead.root3
  have hβ_cube : ∃ ω : ℂ, ω ^ 3 = 1 ∧ Lead V (u e₂ l / u e₁ l) ω := by
    have hdiff : V.valuation (realK (mass μ l) * (u e₂ l ^ 3 - u e₁ l ^ 3)) < 1 := by
      have := V.valuation.map_sub_lt hw2 hw1
      convert this using 2; ring
    have ml_u : V.valuation (realK (mass μ l)) = 1 := by
      rw [real_mass]; exact mval H.hv H.hm l
    rw [map_mul, ml_u, one_mul] at hdiff
    have hnz : u e₁ l ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u1l_eq.symm)
    have hrat : Lead V ((u e₂ l / u e₁ l) ^ 3) 1 := by
      rw [Lead, map_one, div_pow, show u e₂ l ^ 3 / u e₁ l ^ 3 - 1 =
          (u e₂ l ^ 3 - u e₁ l ^ 3) / u e₁ l ^ 3 by field_simp,
        V.valuation.map_div, map_pow, u1l_eq, one_pow, div_one]
      exact hdiff
    exact hrat.root3
  obtain ⟨ω, hω3, hω_lead⟩ := hβ_cube
  have hα_ratio_lead : ∃ s : ℂ, s ^ 2 * ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) *
      ((mass μ e₁ : ℂ) * ω ^ 2 + (mass μ e₂ : ℂ)) =
      ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) * ω ^ 2 ∧
      Lead V (u e₁ e₂ / u e₁ l) s := by
    have hM_nz : u e₁ l ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u1l_eq.symm)
    have hdiv : V.valuation (((realK (mass μ e₁) + realK (mass μ e₂)) *
        (u e₁ e₂ / u e₁ l) ^ 2 *
        (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) -
        realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2) < 1 := by
      have heq : (((realK (mass μ e₁) + realK (mass μ e₂)) *
          (u e₁ e₂ / u e₁ l) ^ 2 *
          (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) -
          realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2) =
          (((realK (mass μ e₁) + realK (mass μ e₂)) * u e₁ e₂ ^ 2 *
            (realK (mass μ e₁) * u e₂ l ^ 2 + realK (mass μ e₂) * u e₁ l ^ 2)) -
            realK (mass μ e₁) * realK (mass μ e₂) * u e₁ l ^ 2 * u e₂ l ^ 2) / u e₁ l ^ 4 := by
        field_simp
      rw [heq, V.valuation.map_div, map_pow, u1l_eq, one_pow, div_one]
      exact hM_val_small
    have hcoeff_lead : Lead V (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))
        ((mass μ e₁ : ℂ) * ω ^ 2 + (mass μ e₂ : ℂ)) :=
      ((Lead.exact_value V (mass μ e₁ : ℂ)).mul (hω_lead.pow H.hv 2) H.hv).add
        (Lead.exact_value V (mass μ e₂ : ℂ))
    have hdenom_nz : ((mass μ e₁ : ℂ) * ω ^ 2 + (mass μ e₂ : ℂ)) ≠ 0 := by
      intro hz
      have hrhs_lead : Lead V (realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2)
          (((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) * ω ^ 2) := by
        have h := (Lead.exact_value V ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ)).mul (hω_lead.pow H.hv 2) H.hv
        rwa [show constC ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) = realK (mass μ e₁) * realK (mass μ e₂) by
          change realK (mass μ e₁ * mass μ e₂) = _; exact map_mul realK _ _] at h
      have hlhs_sm : V.valuation ((realK (mass μ e₁) + realK (mass μ e₂)) *
          (u e₁ e₂ / u e₁ l) ^ 2 *
          (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) < 1 := by
        rw [map_mul, map_mul, map_pow, V.valuation.map_div, u12_eq, u1l_eq, div_one, one_pow, mul_one]
        have hMN_u : V.valuation (realK (mass μ e₁) + realK (mass μ e₂)) = 1 := by
          have := mass_unit (S := {e₁, e₂}) H.hm H.hv (by simp)
          rw [Finset.sum_pair ne] at this
          rwa [← real_mass, ← real_mass] at this
        rw [hMN_u, one_mul]
        exact (hcoeff_lead.small_iff H.hv).mpr hz
      have hsub := V.valuation.map_sub_lt hlhs_sm hdiv
      rw [sub_sub_cancel] at hsub
      have hω0 : ω ≠ 0 := fun h => by rw [h, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
      have := (hrhs_lead.small_iff H.hv).mp hsub
      have : ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos (mass_pos H.hm e₁) (mass_pos H.hm e₂)).ne'
      exact mul_ne_zero this (pow_ne_zero 2 hω0) ‹_›
    let C₀ : ℂ := ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) * ω ^ 2 /
      (((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * ((mass μ e₁ : ℂ) * ω ^ 2 + (mass μ e₂ : ℂ)))
    have hMN0 : ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (add_pos (mass_pos H.hm e₁) (mass_pos H.hm e₂)).ne'
    have hlead_sq : Lead V ((u e₁ e₂ / u e₁ l) ^ 2) C₀ := by
      have hA_eq : realK (mass μ e₁) + realK (mass μ e₂) =
          constC ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) := by
        change _ = realK (mass μ e₁ + mass μ e₂); exact (map_add realK _ _).symm
      have hB_eq : realK (mass μ e₁) * realK (mass μ e₂) =
          constC ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) := by
        change _ = realK (mass μ e₁ * mass μ e₂); exact (map_mul realK _ _).symm
      have hA_lead : Lead V ((realK (mass μ e₁) + realK (mass μ e₂)) *
          (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂)))
          (((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * ((mass μ e₁ : ℂ) * ω ^ 2 + (mass μ e₂ : ℂ))) := by
        rw [hA_eq]
        exact (Lead.exact_value V ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ)).mul hcoeff_lead H.hv
      have hB_lead : Lead V (realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2)
          (((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) * ω ^ 2) := by
        rw [hB_eq]
        exact (Lead.exact_value V ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ)).mul (hω_lead.pow H.hv 2) H.hv
      have hA_u : V.valuation ((realK (mass μ e₁) + realK (mass μ e₂)) *
          (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) = 1 :=
        hA_lead.unit H.hv (mul_ne_zero hMN0 hdenom_nz)
      have hA_nz : (realK (mass μ e₁) + realK (mass μ e₂)) *
          (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂)) ≠ 0 :=
        V.valuation.pos_iff.mp (zero_lt_one.trans_eq hA_u.symm)
      have htr : Lead V ((realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2) /
          ((realK (mass μ e₁) + realK (mass μ e₂)) *
            (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂)))) C₀ :=
        hB_lead.div hA_lead H.hv (mul_ne_zero hMN0 hdenom_nz)
      apply htr.transfer
      have hrew_sub : (u e₁ e₂ / u e₁ l) ^ 2 -
          (realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2) /
          ((realK (mass μ e₁) + realK (mass μ e₂)) *
            (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) =
          (((realK (mass μ e₁) + realK (mass μ e₂)) *
            (u e₁ e₂ / u e₁ l) ^ 2 *
            (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) -
            realK (mass μ e₁) * realK (mass μ e₂) * (u e₂ l / u e₁ l) ^ 2) /
          ((realK (mass μ e₁) + realK (mass μ e₂)) *
            (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) := by
        rw [sub_div, show (realK (mass μ e₁) + realK (mass μ e₂)) *
            (u e₁ e₂ / u e₁ l) ^ 2 *
            (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂)) =
            (u e₁ e₂ / u e₁ l) ^ 2 *
            ((realK (mass μ e₁) + realK (mass μ e₂)) *
              (realK (mass μ e₁) * (u e₂ l / u e₁ l) ^ 2 + realK (mass μ e₂))) by ring,
          mul_div_cancel_right₀ _ hA_nz]
      rw [hrew_sub, V.valuation.map_div, hA_u, div_one]
      exact hdiv
    obtain ⟨s, hs2, hs_lead⟩ := hlead_sq.root2
    refine ⟨s, ?_, hs_lead⟩
    have := congrArg (fun t => t * (((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) *
      ((mass μ e₁ : ℂ) * ω ^ 2 + (mass μ e₂ : ℂ)))) hs2
    unfold C₀ at this
    rw [div_mul_cancel₀ _ (mul_ne_zero hMN0 hdenom_nz)] at this
    linear_combination this
  obtain ⟨s, hs_eq, hs_lead⟩ := hα_ratio_lead
  have hβ_lead_ex : ∃ β : ℂ, Lead V (u e₁ l) β ∧
      (((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * s ^ 3 + (mass μ l : ℂ)) * β ^ 3 = 1 := by
    have hcoeff : Lead V ((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
        realK (mass μ l)) (((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * s ^ 3 + (mass μ l : ℂ)) := by
      have hA_eq : realK (mass μ e₁) + realK (mass μ e₂) =
          constC ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) := by
        change _ = realK (mass μ e₁ + mass μ e₂); exact (map_add realK _ _).symm
      rw [hA_eq]
      exact ((Lead.exact_value V ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ)).mul (hs_lead.pow H.hv 3) H.hv).add
        (Lead.exact_value V (mass μ l : ℂ))
    have hnz_u1l : u e₁ l ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u1l_eq.symm)
    have heq_hw1 : ((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
        realK (mass μ l)) * u e₁ l ^ 3 =
        (realK (mass μ e₁) + realK (mass μ e₂)) * u e₁ e₂ ^ 3 + realK (mass μ l) * u e₁ l ^ 3 := by
      field_simp
    have hprod_lead : Lead V (((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
        realK (mass μ l)) * u e₁ l ^ 3) 1 := by
      rw [heq_hw1, Lead]; exact hw1
    let D₀ : ℂ := ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * s ^ 3 + (mass μ l : ℂ)
    have hD0_nz : D₀ ≠ 0 := by
      intro hz
      have hsm : V.valuation (((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
          realK (mass μ l)) * u e₁ l ^ 3) < 1 := by
        rw [map_mul, map_pow, u1l_eq, one_pow, mul_one]
        exact (hcoeff.small_iff H.hv).mpr hz
      have := hprod_lead.unique (Lead.zero hsm) H.hv
      exact one_ne_zero this
    have hD0_u : V.valuation ((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
        realK (mass μ l)) = 1 := hcoeff.unit H.hv hD0_nz
    have hu1l_cube : Lead V (u e₁ l ^ 3) D₀⁻¹ := by
      have htr : Lead V (((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
          realK (mass μ l)) * u e₁ l ^ 3 /
          ((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
            realK (mass μ l))) (1 / D₀) := hprod_lead.div hcoeff H.hv hD0_nz
      have hne_c : ((realK (mass μ e₁) + realK (mass μ e₂)) * (u e₁ e₂ / u e₁ l) ^ 3 +
          realK (mass μ l)) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hD0_u.symm)
      rw [mul_div_cancel_left₀ _ hne_c, one_div] at htr
      exact htr
    obtain ⟨β, hβ3, hβ_lead⟩ := hu1l_cube.root3
    exact ⟨β, hβ_lead, by rw [hβ3, mul_inv_cancel₀ hD0_nz]⟩
  obtain ⟨β, hβ, hβ_eq⟩ := hβ_lead_ex
  have hβ0 : β ≠ 0 := fun h => by rw [h, zero_pow (by decide : 3 ≠ 0), mul_zero] at hβ_eq; exact zero_ne_one hβ_eq
  let α : ℂ := s * β
  let γ : ℂ := ω * β
  have hα : Lead V (u e₁ e₂) α := by
    have hnz : u e₁ l ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u1l_eq.symm)
    have := hs_lead.mul hβ H.hv
    rwa [div_mul_cancel₀ _ hnz] at this
  have hγ : Lead V (u e₂ l) γ := by
    have hnz : u e₁ l ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq u1l_eq.symm)
    have := hω_lead.mul hβ H.hv
    rwa [div_mul_cancel₀ _ hnz] at this
  have eq_c1 : ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * α ^ 3 + (mass μ l : ℂ) * β ^ 3 = 1 := by
    dsimp only [α]; linear_combination hβ_eq
  have eq_c2 : ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * α ^ 3 + (mass μ l : ℂ) * γ ^ 3 = 1 := by
    dsimp only [γ]; linear_combination eq_c1 + (mass μ l : ℂ) * β ^ 3 * hω3
  have eq_cM : ((mass μ e₁ + mass μ e₂ : ℝ) : ℂ) * α ^ 2 *
      ((mass μ e₁ : ℂ) * γ ^ 2 + (mass μ e₂ : ℂ) * β ^ 2) =
      ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) * β ^ 2 * γ ^ 2 := by
    dsimp only [α, γ]; linear_combination β ^ 4 * hs_eq
  have eq_cE : ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ) * α +
      (mass μ l : ℂ) * ((mass μ e₁ : ℂ) * β + (mass μ e₂ : ℂ) * γ) = (c : ℂ) := by
    have hE1 : V.valuation (realK (mass μ e₁ * mass μ e₂) * u e₁ e₂ +
        realK (mass μ l) * (realK (mass μ e₁) * u e₁ l + realK (mass μ e₂) * u e₂ l) -
        realK c) < 1 := by
      have eq2 : sectionEnergy μ u T T - realK (2 * c) =
          2 * ((realK (mass μ e₁ * mass μ e₂) * u e₁ e₂ +
            realK (mass μ l) * (realK (mass μ e₁) * u e₁ l + realK (mass μ e₂) * u e₂ l)) -
            realK c) := by
        rw [hT_expand, ← real_mass, ← real_mass, ← real_mass, map_mul realK, map_mul realK,
          show realK 2 = 2 from map_ofNat realK 2]
        ring
      rw [eq2, map_mul, val_two H.hv, one_mul] at hT_en
      exact hT_en
    have lh := ((Lead.exact_value V ((mass μ e₁ * mass μ e₂ : ℝ) : ℂ)).mul hα H.hv).add
      ((Lead.exact_value V (mass μ l : ℂ)).mul
        (((Lead.exact_value V (mass μ e₁ : ℂ)).mul hβ H.hv).add
         ((Lead.exact_value V (mass μ e₂ : ℂ)).mul hγ H.hv)) H.hv)
    exact lh.unique hE1 H.hv
  have h5_est : ∀ {x y : I} {βx : ℂ}, (x = e₁ ∧ y = e₂ ∨ x = e₂ ∧ y = e₁) →
      Lead V (u x l) βx → x = 5 → mass μ x = μ → mass μ y = 1 → mass μ l = 1 →
      μ * (1 + μ / 5) * ‖α / ((1 + μ : ℝ) : ℂ) + βx‖ ≤ c := by
    intro x y βx hxy hβx hx5 hmx hmy hml
    have xy : x ≠ y := hxy.elim (fun h => h.1 ▸ h.2 ▸ ne) (fun h => h.1 ▸ h.2 ▸ ne.symm)
    have xout : x ∉ S := hxy.elim (fun h => h.1 ▸ out₁) (fun h => h.1 ▸ out₂)
    have xl : x ≠ l := fun h => xout (h ▸ hl)
    have yl : y ≠ l := hxy.elim (fun h => h.2 ▸ e₂l) (fun h => h.2 ▸ e₁l)
    have wx : V.valuation (w x) = B := hxy.elim (fun h => h.1 ▸ rfl) (fun h => h.1 ▸ weq.symm)
    have wxl : V.valuation (w x - w l) = B := hxy.elim (fun h => h.1 ▸ g₁l) (fun h => h.1 ▸ g₂l)
    have wxy : V.valuation (w x - w y) = B :=
      hxy.elim (fun h => h.1 ▸ h.2 ▸ wgap)
        (fun h => h.1 ▸ h.2 ▸ (V.valuation.map_sub_swap ..).trans wgap)
    have hαx : Lead V (u x y) α := hxy.elim (fun h => h.1 ▸ h.2 ▸ hα)
      (fun h => by rw [h.1, h.2, H.E.symm]; exact hα)
    have hpair_x : V.valuation (m μ x * w x + m μ y * w y) < B :=
      hxy.elim (fun h => h.1 ▸ h.2 ▸ wpair)
        (fun h => by rw [h.1, h.2, add_comm]; exact wpair)
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have hrow := L.row x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y),
      ← Finset.sum_erase_add _ _ (show l ∈ Finset.univ.erase y by simp [yl.symm])] at hrow
    have hsum_eq : z x * w x =
        u x y ^ 3 * (z x - z y) * w x +
        u x l ^ 3 * (z x - z l) * w x +
        (∑ s ∈ (Finset.univ.erase y).erase l, m μ s * force u z x s) * w x := by
      have : z x = force u z x y + force u z x l +
          ∑ s ∈ (Finset.univ.erase y).erase l, m μ s * force u z x s := by
        rw [show m μ y = 1 by rw [← real_mass, hmy, map_one realK],
          show m μ l = 1 by rw [← real_mass, hml, map_one realK],
          one_mul, one_mul] at hrow
        linear_combination -hrow
      conv_lhs => rw [this]
      simp only [force, add_mul, Finset.sum_mul]
    have hsm_tail : V.valuation ((∑ s ∈ (Finset.univ.erase y).erase l,
        m μ s * force u z x s) * w x) < 1 := by
      rw [map_mul, wx]
      have hsum : V.valuation (∑ s ∈ (Finset.univ.erase y).erase l,
          m μ s * force u z x s) < B⁻¹ := by
        apply smallSum (inv_pos.mpr Bpos)
        intro s hs
        rw [map_mul, mval H.hv H.hm, one_mul]
        have sl : s ≠ l := (Finset.mem_erase.mp hs).1
        have sy : s ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        by_cases sx : s = x
        · rw [sx, force, sub_self, mul_zero, map_zero]; exact inv_pos.mpr Bpos
        have sS : s ∈ S := Finset.notMem_compl.mp (by
          rw [pair]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sx, sy])
        rw [← wx]
        exact (outer_to_top H G xout (full s sS sl)).2.2.2.2
      exact (mul_lt_mul_of_pos_right hsum Bpos).trans_eq (inv_mul_cancel₀ Bpos.ne')
    have ht1_lead : Lead V (u x y ^ 3 * (z x - z y) * w x) (α / ((1 + μ : ℝ) : ℂ)) := by
      have hwnz : w x - w y ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wxy.symm)
      have hwx_nz : w x ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wx.symm)
      have hrat : Lead V ((w x - w y) / w x) ((1 + μ : ℝ) : ℂ) := by
        have : (w x - w y) / w x - constC ((1 + μ : ℝ) : ℂ) =
            -(m μ x * w x + m μ y * w y) / w x := by
          rw [show m μ x = realK μ by rw [← real_mass, hmx],
            show m μ y = 1 by rw [← real_mass, hmy, map_one],
            show constC ((1 + μ : ℝ) : ℂ) = 1 + realK μ by
              change realK (1 + μ) = _; rw [map_add realK, map_one]]
          field_simp; ring
        rw [Lead, this, V.valuation.map_div, V.valuation.map_neg, wx, div_lt_one₀ Bpos]
        exact hpair_x
      have hrew : u x y ^ 3 * (z x - z y) * w x = u x y / ((w x - w y) / w x) := by
        have d := H.E.dist x y xy
        field_simp
        linear_combination u x y * d
      rw [hrew]
      exact hαx.div hrat H.hv (Complex.ofReal_ne_zero.mpr (show (1 + μ : ℝ) ≠ 0 by linarith [H.hm]))
    have ht2_lead : Lead V (u x l ^ 3 * (z x - z l) * w x) βx := by
      have hwnz : w x - w l ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wxl.symm)
      have hwx_nz : w x ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wx.symm)
      have hrat : Lead V ((w x - w l) / w x) 1 := by
        rw [Lead, map_one, show (w x - w l) / w x - 1 = -w l / w x by field_simp; ring,
          V.valuation.map_div, V.valuation.map_neg, wx, div_lt_one₀ Bpos]
        exact wl.trans_lt gt₁
      have hrew : u x l ^ 3 * (z x - z l) * w x = u x l / ((w x - w l) / w x) := by
        have d := H.E.dist x l xl
        field_simp
        linear_combination u x l * d
      rw [hrew, ← div_one βx]
      exact hβx.div hrat H.hv one_ne_zero
    have hlead : Lead V (z x * w x) (α / ((1 + μ : ℝ) : ℂ) + βx) := by
      rw [hsum_eq, show α / ((1 + μ : ℝ) : ℂ) + βx = (α / ((1 + μ : ℝ) : ℂ) + βx) + 0 by ring]
      exact (ht1_lead.add ht2_lead).add (Lead.zero hsm_tail)
    have hzw_le : V.valuation (z x * w x) ≤ 1 := hlead.bound H.hv
    have hzw_eq : z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ) :=
      h5.resolve_left fun hnot => hnot ((V.valuation_le_one_iff _).mp (hx5 ▸ hzw_le))
    have heq5 : α / ((1 + μ : ℝ) : ℂ) + βx = ((‖q 5‖ ^ 2 : ℝ) : ℂ) :=
      hlead.unique (by rw [hx5, hzw_eq]; exact Lead.exact_value V _) H.hv
    have hnorm : ‖α / ((1 + μ : ℝ) : ℂ) + βx‖ = ‖q 5‖ ^ 2 := by
      rw [heq5, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm]
    exact heavy_inertia_lower H.hm F.physical
  by_cases h15 : e₁ = 5
  · have hm1 : mass μ e₁ = μ := by rw [h15, Disk.last_mass]
    have hm2 : mass μ e₂ = 1 := ordinary μ fun h => ne (h15.trans h.symm)
    have hml : mass μ l = 1 := ordinary μ fun h => e₁l (h15.trans h.symm)
    rw [hm1, hm2, hml] at eq_c1 eq_c2 eq_cE
    rw [hm1, hm2] at eq_cM
    exact outer_complex_bound H.hm F.positive F.lower eq_c1 eq_c2 eq_cE eq_cM hβ0
      (.inr (.inr ⟨rfl, rfl, rfl, h5_est (.inl ⟨rfl, rfl⟩) hβ h15 hm1 hm2 hml⟩))
  · by_cases h25 : e₂ = 5
    · have hm1 : mass μ e₁ = 1 := ordinary μ h15
      have hm2 : mass μ e₂ = μ := by rw [h25, Disk.last_mass]
      have hml : mass μ l = 1 := ordinary μ fun h => e₂l (h25.trans h.symm)
      have hγ0 : γ ≠ 0 := by
        intro hz
        have : ω = 0 := (mul_eq_zero.mp hz).resolve_right hβ0
        rw [this, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
      rw [hm1, hm2, hml] at eq_c1 eq_c2 eq_cE
      rw [hm1, hm2] at eq_cM
      push_cast at eq_c1 eq_c2 eq_cE eq_cM
      exact outer_complex_bound (α := α) (β := γ) (γ := β) H.hm F.positive F.lower
        (by push_cast; linear_combination eq_c2)
        (by push_cast; linear_combination eq_c1)
        (by push_cast; linear_combination eq_cE)
        (by push_cast; linear_combination eq_cM)
        hγ0 (.inr (.inr ⟨rfl, rfl, rfl, h5_est (.inr ⟨rfl, rfl⟩) hγ h25 hm2 hm1 hml⟩))
    · by_cases hl5 : l = 5
      · have hm1 : mass μ e₁ = 1 := ordinary μ h15
        have hm2 : mass μ e₂ = 1 := ordinary μ h25
        have hml : mass μ l = μ := by rw [hl5, Disk.last_mass]
        rw [hm1, hm2, hml] at eq_c1 eq_c2 eq_cE
        rw [hm1, hm2] at eq_cM
        exact outer_complex_bound H.hm F.positive F.lower eq_c1 eq_c2 eq_cE eq_cM hβ0
          (.inr (.inl ⟨rfl, rfl, rfl⟩))
      · have hm1 : mass μ e₁ = 1 := ordinary μ h15
        have hm2 : mass μ e₂ = 1 := ordinary μ h25
        have hml : mass μ l = 1 := ordinary μ hl5
        rw [hm1, hm2, hml] at eq_c1 eq_c2 eq_cE
        rw [hm1, hm2] at eq_cM
        exact outer_complex_bound H.hm F.positive F.lower eq_c1 eq_c2 eq_cE eq_cM hβ0
          (.inl ⟨rfl, rfl, rfl⟩)

theorem outer_triple_from_energy (F : EnergySource μ q)
    (H : Window μ (inertia μ q) u z w V a b) (G : Global V z a)
    (h5 : z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ))
    {e₁ e₂ l : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (S_en : V.valuation (sectionEnergy μ u (box V z w a b) (box V z w a b)) < 1)
    (u12_le : V.valuation (u e₁ e₂) ≤ 1) (u1l_le : V.valuation (u e₁ l) ≤ 1)
    (u2l_le : V.valuation (u e₂ l) ≤ 1) : False := by
  let S := box V z w a b
  let T : Finset I := {e₁, e₂, l}
  let c := inertia μ q
  by_cases hboth : V.valuation (u e₁ l) = 1 ∧ V.valuation (u e₂ l) = 1
  · exact outer_triple_lead_absurd F H G h5 pair ne hl full S_en u12_le hboth.1 hboth.2
  -- At least one of u e₁ l, u e₂ l has valuation < 1
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun h => out₁ (h ▸ hl)
  have e₂l : e₂ ≠ l := fun h => out₂ (h ▸ hl)
  have wl : V.valuation (w l) ≤ b := (box_mem.mp hl).2
  have g₁l : V.valuation (w e₁ - w l) = B := V.valuation.map_sub_eq_of_lt_left (wl.trans_lt gt₁)
  have g₂l : V.valuation (w e₂ - w l) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wl.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have bin_of_small {x y : I} (hx : x ∈ ({e₁, e₂} : Finset I)) (hy : y ∈ ({e₁, e₂} : Finset I))
      (xy : x ≠ y) (wx : V.valuation (w x) = B) (wxy : V.valuation (w x - w y) = B)
      (uxl : V.valuation (u x l) < 1) :
      V.valuation (1 - realK (mass μ x + mass μ y) * u x y ^ 3) < 1 := by
    have xout : x ∉ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
    have yl : y ≠ l := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      exact hy.elim (fun h' => out₁ (h' ▸ h ▸ hl)) (fun h' => out₂ (h' ▸ h ▸ hl))
    have wxl : V.valuation (w x - w l) = B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => h ▸ g₁l) (fun h => h ▸ g₂l)
    have solo_x : Solo V u w B x y := by
      intro t tx ty
      by_cases tl : t = l
      · rw [tl, force, map_mul, map_pow, wxl]
        exact mul_lt_of_lt_one_left Bpos (pow_lt_one₀ zero_le uxl (by decide))
      have tS : t ∈ S := Finset.notMem_compl.mp (by
        rw [pair]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto)
      exact (outer_to_top H G xout (full t tS tl)).2.2.2.1.trans gt₁
    have err_x := solo_x.error H.E.swap H.hm H.hv Bpos xy
    have wpair : V.valuation (m μ x * w x + m μ y * w y) < B := by
      have e := Finset.sum_add_sum_compl S (fun s => m μ s * w s)
      rw [pair, Finset.sum_pair ne, H.E.right.1] at e
      have : m μ x * w x + m μ y * w y = -(∑ s ∈ S, m μ s * w s) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (xy rfl).elim
        · exact eq_neg_of_add_eq_zero_right e
        · rw [add_comm]; exact eq_neg_of_add_eq_zero_right e
        · exact (xy rfl).elim
      rw [this, V.valuation.map_neg]
      refine (V.valuation.map_sum_le fun s hs => ?_).trans_lt gt₁
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact (box_mem.mp hs).2
    have hdiff : V.valuation ((m μ x + m μ y) * w x - m μ y * (w x - w y)) < B := by
      rwa [show (m μ x + m μ y) * w x - m μ y * (w x - w y) = m μ x * w x + m μ y * w y by ring]
    have hmx_u : V.valuation (m μ x + m μ y) = 1 := by
      have := mass_unit (S := {x, y}) H.hm H.hv (by simp)
      rwa [Finset.sum_pair xy] at this
    have hmy_u : V.valuation (m μ y) = 1 := mval H.hv H.hm y
    have eq1 : (m μ x + m μ y) * (w x - m μ y * force u w x y) =
        ((m μ x + m μ y) * w x - m μ y * (w x - w y)) +
        m μ y * (w x - w y) * (1 - (m μ x + m μ y) * u x y ^ 3) := by
      unfold force; ring
    have hsub := V.valuation.map_sub_lt
      (show V.valuation ((m μ x + m μ y) * (w x - m μ y * force u w x y)) < B by
        rw [map_mul, hmx_u, one_mul]; exact err_x) hdiff
    rw [show (m μ x + m μ y) * (w x - m μ y * force u w x y) -
        ((m μ x + m μ y) * w x - m μ y * (w x - w y)) =
        m μ y * (w x - w y) * (1 - (m μ x + m μ y) * u x y ^ 3) by linear_combination eq1,
      map_mul, map_mul, hmy_u, one_mul, wxy] at hsub
    rw [show realK (mass μ x + mass μ y) = m μ x + m μ y by
      rw [← real_mass, ← real_mass]; simp only [realK, map_add]]
    exact lt_of_mul_lt_mul_left (hsub.trans_eq (mul_one B).symm) Bpos.le
  have small_of_bin {x y : I} (hx : x ∈ ({e₁, e₂} : Finset I)) (hy : y ∈ ({e₁, e₂} : Finset I))
      (xy : x ≠ y) (wx : V.valuation (w x) = B) (wxy : V.valuation (w x - w y) = B)
      (hbin : V.valuation (1 - realK (mass μ x + mass μ y) * u x y ^ 3) < 1) :
      V.valuation (u x l) < 1 := by
    have xout : x ∉ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
    have yl : y ≠ l := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      exact hy.elim (fun h' => out₁ (h' ▸ h ▸ hl)) (fun h' => out₂ (h' ▸ h ▸ hl))
    have wxl : V.valuation (w x - w l) = B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => h ▸ g₁l) (fun h => h ▸ g₂l)
    have wpair : V.valuation (m μ x * w x + m μ y * w y) < B := by
      have e := Finset.sum_add_sum_compl S (fun s => m μ s * w s)
      rw [pair, Finset.sum_pair ne, H.E.right.1] at e
      have : m μ x * w x + m μ y * w y = -(∑ s ∈ S, m μ s * w s) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (xy rfl).elim
        · exact eq_neg_of_add_eq_zero_right e
        · rw [add_comm]; exact eq_neg_of_add_eq_zero_right e
        · exact (xy rfl).elim
      rw [this, V.valuation.map_neg]
      refine (V.valuation.map_sum_le fun s hs => ?_).trans_lt gt₁
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact (box_mem.mp hs).2
    have hdiff : V.valuation ((m μ x + m μ y) * w x - m μ y * (w x - w y)) < B := by
      rwa [show (m μ x + m μ y) * w x - m μ y * (w x - w y) = m μ x * w x + m μ y * w y by ring]
    have hmx_u : V.valuation (m μ x + m μ y) = 1 := by
      have := mass_unit (S := {x, y}) H.hm H.hv (by simp)
      rwa [Finset.sum_pair xy] at this
    have hmy_u : V.valuation (m μ y) = 1 := mval H.hv H.hm y
    have hml_u : V.valuation (m μ l) = 1 := mval H.hv H.hm l
    have res : V.valuation (w x - (m μ y * force u w x y + m μ l * force u w x l)) < B :=
      (two_error H.E.swap H.hm H.hv H.bp yl (fun t ty tl => by
        by_cases tx : t = x
        · rw [tx, force, sub_self, mul_zero, map_zero]; exact H.bp
        have tS : t ∈ S := Finset.notMem_compl.mp (by
          rw [pair]; simp only [Finset.mem_insert, Finset.mem_singleton]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto)
        exact (outer_to_top H G xout (full t tS tl)).2.2.2.1)).trans gt₁
    have h1' : V.valuation (m μ y * (w x - w y) * (1 - (m μ x + m μ y) * u x y ^ 3) -
        (m μ x + m μ y) * m μ l * force u w x l) < B := by
      have hsub := V.valuation.map_sub_lt
        (show V.valuation ((m μ x + m μ y) *
          (w x - (m μ y * force u w x y + m μ l * force u w x l))) < B by
          rw [map_mul, hmx_u, one_mul]; exact res) hdiff
      convert hsub using 2; unfold force; ring
    have h2' : V.valuation (m μ y * (w x - w y) * (1 - (m μ x + m μ y) * u x y ^ 3)) < B := by
      rw [map_mul, map_mul, hmy_u, one_mul, wxy]
      rw [show realK (mass μ x + mass μ y) = m μ x + m μ y by
        rw [← real_mass, ← real_mass]; simp only [realK, map_add]] at hbin
      exact (mul_lt_mul_of_pos_left hbin Bpos).trans_eq (mul_one B)
    have h3' := V.valuation.map_sub_lt h2' h1'
    rw [sub_sub_cancel, map_mul, map_mul, hmx_u, hml_u, one_mul, one_mul, force,
      map_mul, map_pow, wxl] at h3'
    have u3 : V.valuation (u x l) ^ 3 < 1 :=
      lt_of_mul_lt_mul_right (h3'.trans_eq (one_mul B).symm) Bpos.le
    by_contra! ge
    exact u3.not_ge (one_le_pow₀ ge)
  have hbin12 : V.valuation (1 - realK (mass μ e₁ + mass μ e₂) * u e₁ e₂ ^ 3) < 1 ∧
      V.valuation (u e₁ l) < 1 ∧ V.valuation (u e₂ l) < 1 := by
    by_cases h1 : V.valuation (u e₁ l) < 1
    · have hb := bin_of_small (by simp) (by simp) ne rfl wgap h1
      have hb' : V.valuation (1 - realK (mass μ e₂ + mass μ e₁) * u e₂ e₁ ^ 3) < 1 := by
        rw [add_comm, H.E.symm e₂ e₁]; exact hb
      exact ⟨hb, h1, small_of_bin (by simp) (by simp) ne.symm weq.symm
        ((V.valuation.map_sub_swap ..).trans wgap) hb'⟩
    · have h2 : V.valuation (u e₂ l) < 1 := by
        apply u2l_le.lt_of_ne
        intro eq2
        exact hboth ⟨u1l_le.antisymm (le_of_not_gt h1), eq2⟩
      have hb := bin_of_small (by simp) (by simp) ne.symm weq.symm
        ((V.valuation.map_sub_swap ..).trans wgap) h2
      have hb' : V.valuation (1 - realK (mass μ e₁ + mass μ e₂) * u e₁ e₂ ^ 3) < 1 := by
        rw [add_comm, H.E.symm e₁ e₂]; exact hb
      exact ⟨hb', small_of_bin (by simp) (by simp) ne rfl wgap hb', h2⟩
  -- Only edge (e₁, e₂) survives! Contradict outer_charge_gap.
  obtain ⟨p, hp, p3⟩ := positive_cube_root (add_pos one_pos H.hm)
  have hrest : V.valuation (realK (2 * c) - (Cut.pair (m μ) u e₁ e₂ + Cut.pair (m μ) u e₁ e₂)) < 1 := by
    have sym (x y : I) : Cut.pair (m μ) u x y = Cut.pair (m μ) u y x := by
      rw [Cut.pair, Cut.pair, H.E.symm x y, mul_comm (m μ x)]
    have hcr : V.valuation (sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I)) < 1 := by
      apply smallSum one_pos; intro s hs; apply smallSum one_pos; intro e he
      have hsS := Finset.mem_of_mem_erase hs
      have hsl := (Finset.mem_erase.mp hs).1
      have he_out : e ∉ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        exact he.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
      rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      exact (outer_to_top H G he_out (full s hsS hsl)).2.2.1
    have hpair_sm : ∀ e ∈ ({e₁, e₂} : Finset I), V.valuation (Cut.pair (m μ) u e l) < 1 := by
      intro e he
      rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact he.elim (fun h => h ▸ hbin12.2.1) (fun h => h ▸ hbin12.2.2)
    have hsplit : realK (2 * c) - (Cut.pair (m μ) u e₁ e₂ + Cut.pair (m μ) u e₁ e₂) =
        sectionEnergy μ u S S +
        ((sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I) +
          sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I)) +
         ((Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) +
          (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l))) := by
      have htot := energy_partition H.E pair
      have hSc : sectionEnergy μ u Sᶜ Sᶜ = Cut.pair (m μ) u e₁ e₂ + Cut.pair (m μ) u e₁ e₂ := by
        rw [sectionEnergy, pair, Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne]
        simp only [Cut.pair, H.E.diag, mul_zero, zero_add, add_zero, H.E.symm e₂ e₁]
        ring
      have hcr1 : sectionEnergy μ u S Sᶜ =
          sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I) +
          (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) := by
        rw [sectionEnergy, pair, ← Finset.sum_erase_add _ _ hl, Finset.sum_pair ne,
          sym l e₁, sym l e₂, sectionEnergy]
      have htot' : sectionEnergy μ u S S + sectionEnergy μ u Sᶜ Sᶜ +
          (sectionEnergy μ u S Sᶜ + sectionEnergy μ u S Sᶜ) = realK (2 * c) := by
        rw [pair]; exact htot
      linear_combination -htot' + hSc + hcr1 + hcr1
    rw [hsplit]
    exact V.valuation.map_add_lt S_en
      (V.valuation.map_add_lt (V.valuation.map_add_lt hcr hcr)
        (V.valuation.map_add_lt
          (V.valuation.map_add_lt (hpair_sm e₁ (by simp)) (hpair_sm e₂ (by simp)))
          (V.valuation.map_add_lt (hpair_sm e₁ (by simp)) (hpair_sm e₂ (by simp)))))
  have hest := paid H.hm H.hv ne hp p3 (.inr hbin12.1)
  have htot := (hest.add hest).add (Estimate.small hrest)
  rw [add_sub_cancel] at htot
  have hcap : c ≤ charge μ p e₁ e₂ := by linarith only [Estimate.bound H.hv htot]
  exact (outer_charge_gap H.hm F.positive F.lower hp p3 e₁ e₂).not_ge hcap

theorem outer_triple_impossible (F : FamilyPoint μ q z w u)
    (H : Window μ (inertia μ q) u z w V a b) (G : Global V z a)
    (h5 : z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ))
    {e₁ e₂ l : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (S_en : V.valuation (sectionEnergy μ u (box V z w a b) (box V z w a b)) < 1)
    (u12_le : V.valuation (u e₁ e₂) ≤ 1) (u1l_le : V.valuation (u e₁ l) ≤ 1)
    (u2l_le : V.valuation (u e₂ l) ≤ 1) : False :=
  outer_triple_from_energy ⟨F.physical,F.positive,F.lower⟩ H G h5 pair ne hl full S_en
    u12_le u1l_le u2l_le

end
end Six.Radial
#print axioms Six.Radial.heavy_inertia_lower
#print axioms Six.Radial.outer_triple_impossible

#print axioms Six.Radial.outer_triple_from_energy

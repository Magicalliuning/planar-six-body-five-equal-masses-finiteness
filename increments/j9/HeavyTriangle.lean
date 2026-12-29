import UnequalGaps
import LeadingValues
import AxisRows
import Contact
import CrossResidue
/-! Heavy-mass and equal-mass cancelling triples (Jandhyala §2 and §13).
For three distinct labels whose leading w-forces cancel, the cyclic w-gap
ratio v = (w_j - w_k)/(w_k - w_i) satisfies the degree-6 polynomial over ℝ
determined by B₁ = m_j m_k, B₂ = m_k m_i, B₃ = m_i m_j, hence lifts to ℂ.
For masses (1,1,1) or (1,1,μ) with 1 ≤ μ (all permutations):
  * v₀.im ≠ 0 (no collinearity),
  * |arg v₀| > π/6 when B₁ = B₂ ≥ B₃ (giving ‖v₀ - 2‖ ≥ 1 and ‖v₀ - (1+μ)‖ ≥ (1+μ)/2),
  * ‖v₀‖ ≤ 6 for (1,1,1),
  * no leading internal z-force cancels below U₀^3 * d₀,
  * the leading mass-weighted net internal z-forces are proportional to the
    opposite cyclic w-gaps, all three nonzero, and no two in real ratio.
Standalone §13 transverse-triple ℂ inequalities are provided as well. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing Polynomial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

/-! ### Part 1: Algebraicity over `baseMap hv` -/

lemma mem_baseMap_of_eval₂_eq_zero {V : ValuationSubring K} (hv : underC V)
    {p : Polynomial ℂ} (hp : p ≠ 0) {v : ResidueField V}
    (hv0 : p.eval₂ (baseMap hv) v = 0) :
    ∃ v₀ : ℂ, v = baseMap hv v₀ ∧ p.eval v₀ = 0 := by
  let f : ℂ →+* ResidueField V := baseMap hv
  have hsp : p.Splits := IsAlgClosed.splits p
  have hfac : p = C p.leadingCoeff * (p.roots.map fun r => X - C r).prod :=
    hsp.eq_prod_roots
  have hval : f p.leadingCoeff * (p.roots.map fun r => v - f r).prod = 0 := by
    have h := congrArg (Polynomial.eval₂ f v) hfac
    rw [hv0, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map] at h
    simpa only [Function.comp_def, eval₂_sub, eval₂_X, eval₂_C] using h.symm
  have hlc : f p.leadingCoeff ≠ 0 :=
    (map_ne_zero f).mpr (leadingCoeff_ne_zero.mpr hp)
  have hprod : (p.roots.map fun r => v - f r).prod = 0 :=
    (mul_eq_zero.mp hval).resolve_left hlc
  obtain ⟨r, hr, hvr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  exact ⟨r, sub_eq_zero.mp hvr, (mem_roots hp).mp hr⟩

lemma mem_baseMap_of_eval₂_real_eq_zero {V : ValuationSubring K} (hv : underC V)
    {p : Polynomial ℝ} (hp : p ≠ 0) {v : ResidueField V}
    (hv0 : p.eval₂ ((baseMap hv).comp Complex.ofRealHom) v = 0) :
    ∃ v₀ : ℂ, v = baseMap hv v₀ ∧ p.eval₂ Complex.ofRealHom v₀ = 0 := by
  let pC : Polynomial ℂ := p.map Complex.ofRealHom
  have hpC : pC ≠ 0 := Polynomial.map_ne_zero hp
  have hval : pC.eval₂ (baseMap hv) v = 0 := by
    simpa only [pC, eval₂_map] using hv0
  obtain ⟨v₀, hvv₀, hev⟩ := mem_baseMap_of_eval₂_eq_zero hv hpC hval
  exact ⟨v₀, hvv₀, by simpa only [pC, eval_map] using hev⟩

lemma lead_of_residue_eq_baseMap {V : ValuationSubring K} (hv : underC V)
    {x : V} {v₀ : ℂ} (h : residue V x = baseMap hv v₀) :
    Lead V (x : K) v₀ := by
  let y : V := ⟨constC v₀, hv v₀⟩
  have hz : residue V (x - y) = 0 := by rw [map_sub, h]; exact sub_self _
  exact (res_zero (x - y)).mp hz

lemma mass_pos_of_pos {μ : ℝ} (hm : 0 < μ) (i : I) : 0 < mass μ i := by
  unfold mass; split_ifs <;> linarith

lemma mass_res_eq {μ : ℝ} {V : ValuationSubring K} (hv : underC V) (i : I) :
    residue V ⟨m μ i, hv (mass μ i : ℂ)⟩ = baseMap hv (mass μ i : ℂ) := rfl

lemma triple_masses_five_equal {μ : ℝ} (hμ : 1 ≤ μ) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (mass μ i = mass μ j ∧ mass μ j ≤ mass μ k) ∨
    (mass μ j = mass μ k ∧ mass μ k ≤ mass μ i) ∨
    (mass μ k = mass μ i ∧ mass μ i ≤ mass μ j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [mass]

/-! ### Part 2: Pure `ℂ` cyclic polynomials (`dPoly` and `cyclicPoly`) and bounds (§2, §13) -/

/-- Degree-6 polynomial for the cyclic `z`-gap ratio `D = (z_j - z_k)/(z_k - z_i)`
when the `w`-forces cancel, with `B₁ = m_j m_k`, `B₂ = m_k m_i`, `B₃ = m_i m_j`. -/
def dPolyR (B₁ B₂ B₃ : ℝ) : Polynomial ℝ :=
  C (B₂ ^ 2) * X ^ 3 * (X + 1) ^ 3 + C (B₁ ^ 2) * (X + 1) ^ 3 - C (B₃ ^ 2) * X ^ 3

def dPoly (B₁ B₂ B₃ : ℝ) (D : ℂ) : ℂ :=
  (B₂ : ℂ) ^ 2 * D ^ 3 * (D + 1) ^ 3 + (B₁ : ℂ) ^ 2 * (D + 1) ^ 3 - (B₃ : ℂ) ^ 2 * D ^ 3

lemma dPolyR_eval₂_eq {R : Type*} [CommRing R] (f : ℝ →+* R)
    (B₁ B₂ B₃ : ℝ) (D : R) :
    (dPolyR B₁ B₂ B₃).eval₂ f D =
      f B₂ ^ 2 * D ^ 3 * (D + 1) ^ 3 + f B₁ ^ 2 * (D + 1) ^ 3 - f B₃ ^ 2 * D ^ 3 := by
  simp only [dPolyR, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_one,
    map_pow]

lemma dPolyR_ne_zero {B₁ B₂ B₃ : ℝ} (hB₂ : B₂ ≠ 0) :
    dPolyR B₁ B₂ B₃ ≠ 0 := by
  intro h
  have h6 : (dPolyR B₁ B₂ B₃).coeff 6 = B₂ ^ 2 := by
    have hexp : dPolyR B₁ B₂ B₃ =
        C (B₂ ^ 2) * X ^ 6 + C (3 * B₂ ^ 2) * X ^ 5 + C (3 * B₂ ^ 2) * X ^ 4 +
        C (B₂ ^ 2 + B₁ ^ 2 - B₃ ^ 2) * X ^ 3 + C (3 * B₁ ^ 2) * X ^ 2 +
        C (3 * B₁ ^ 2) * X + C (B₁ ^ 2) := by
      unfold dPolyR
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [h, coeff_zero] at h6
  exact pow_ne_zero 2 hB₂ h6.symm

lemma dPoly_ne_zero_neg_one {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (_h₂ : 0 < B₂) (h₃ : 0 < B₃) {D : ℂ}
    (hp : dPoly B₁ B₂ B₃ D = 0) : D ≠ 0 ∧ D + 1 ≠ 0 := by
  constructor
  · intro hD
    rw [hD] at hp
    simp only [dPoly, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add, one_pow,
      mul_one, sub_zero] at hp
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h₁.ne') hp
  · intro hD
    have hD' : D = -1 := eq_neg_of_add_eq_zero_left hD
    rw [hD'] at hp
    unfold dPoly at hp
    rw [neg_add_cancel] at hp
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
      show (-1 : ℂ) ^ 3 = -1 by ring, mul_neg, mul_one, sub_neg_eq_add, zero_add] at hp
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h₃.ne') hp

lemma dPoly_inv_symm {B₁ B₂ B₃ : ℝ} {D : ℂ} (hD : D ≠ 0)
    (hp : dPoly B₁ B₂ B₃ D = 0) : dPoly B₂ B₁ B₃ D⁻¹ = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 6 hD)
  rw [mul_zero, ← hp]
  unfold dPoly
  field_simp
  ring

lemma dPoly_perm_13 {B₁ B₂ B₃ : ℝ} {D : ℂ}
    (hp : dPoly B₁ B₂ B₃ D = 0) : dPoly B₃ B₂ B₁ (-(D + 1)) = 0 := by
  unfold dPoly at hp ⊢
  linear_combination hp

lemma dPoly_scale {B₁ B₂ B₃ s : ℝ} (_hs : s ≠ 0) {D : ℂ}
    (hp : dPoly B₁ B₂ B₃ D = 0) : dPoly (s * B₁) (s * B₂) (s * B₃) D = 0 := by
  have : dPoly (s * B₁) (s * B₂) (s * B₃) D = (s : ℂ) ^ 2 * dPoly B₁ B₂ B₃ D := by
    unfold dPoly; push_cast; ring
  rw [this, hp, mul_zero]

lemma dPoly_im_ne_zero_of_eq_ge {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (heq : B₁ = B₂) (h₃ : 0 < B₃) (hle : B₃ ≤ B₁)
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
  have hB1p : 0 < B₁ ^ 2 := sq_pos_of_pos h₁
  have hB3p : 0 < B₃ ^ 2 := sq_pos_of_pos h₃
  have hB3le : B₃ ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ h₃.le hle 2
  have hq : 3 / 4 ≤ x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hRHS : B₃ ^ 2 * x ^ 3 < 0 := by
      have hx3n : x ^ 3 < 0 := by nlinarith [sq_pos_of_neg hxneg]
      nlinarith
    have hLHS : 0 ≤ B₁ ^ 2 * (x ^ 2 - x + 1) * (x + 1) ^ 4 := by positivity
    linarith
  · -- For x > 0: (x + 1)^4 ≥ (256/27) x^3, so LHS ≥ (64/9) B₁^2 x^3 > B₃^2 x^3.
    have ham : 256 * x ^ 3 ≤ 27 * (x + 1) ^ 4 := by
      have : 27 * (x + 1) ^ 4 - 256 * x ^ 3 =
          (x - 3) ^ 2 * (27 * x ^ 2 + 14 * x + 3) := by ring
      nlinarith [sq_nonneg (x - 3), sq_nonneg x]
    have hLHS : B₁ ^ 2 * (3 / 4) * ((256 / 27) * x ^ 3) ≤
        B₁ ^ 2 * (x ^ 2 - x + 1) * (x + 1) ^ 4 := by
      have h1 : 0 ≤ B₁ ^ 2 * (3 / 4) := by positivity
      have h2 : 0 ≤ (256 / 27) * x ^ 3 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq hB1p.le) (by linarith) h2 (by nlinarith)
    have hx3p : 0 < x ^ 3 := pow_pos hxpos 3
    have hmid : B₃ ^ 2 * x ^ 3 < B₁ ^ 2 * (3 / 4) * ((256 / 27) * x ^ 3) := by
      have h1 : B₁ ^ 2 * (3 / 4) * ((256 / 27) * x ^ 3) = (64 / 9) * (B₁ ^ 2 * x ^ 3) := by ring
      rw [h1]; nlinarith
    linarith

lemma dPoly_im_ne_zero_of_triple {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃)
    (ht : (B₁ = B₂ ∧ B₃ ≤ B₁) ∨ (B₂ = B₃ ∧ B₁ ≤ B₂) ∨ (B₃ = B₁ ∧ B₂ ≤ B₃))
    {D : ℂ} (hp : dPoly B₁ B₂ B₃ D = 0) : D.im ≠ 0 := by
  obtain ⟨hn, _⟩ := dPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  rcases ht with ⟨e, le⟩ | ⟨e, le⟩ | ⟨e, le⟩
  · exact dPoly_im_ne_zero_of_eq_ge h₁ e h₃ le hp
  · have him := dPoly_im_ne_zero_of_eq_ge h₃ e.symm h₁ (le.trans_eq e) (dPoly_perm_13 hp)
    intro hD; apply him; simp [hD]
  · have him := dPoly_im_ne_zero_of_eq_ge h₃ e h₂ (by linarith) (dPoly_perm_13 (dPoly_inv_symm hn hp))
    intro hD; apply him; simp [Complex.inv_im, hD]

/-- For ANY positive `B₁, B₂, B₃` and any nonreal root of `dPoly B₁ B₂ B₃ D = 0`,
`D ^ 3` is also nonreal. Hence no two cyclic `w`-gaps are in real ratio. -/
lemma dPoly_cube_im_ne_zero {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃)
    {D : ℂ} (hp : dPoly B₁ B₂ B₃ D = 0) (him : D.im ≠ 0) : (D ^ 3).im ≠ 0 := by
  obtain ⟨hn, _⟩ := dPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  intro hD3_im
  have ht_eq : D ^ 3 = ((D ^ 3).re : ℂ) := Complex.ext rfl (by simpa using hD3_im)
  set t : ℝ := (D ^ 3).re
  have ht0 : t ≠ 0 := fun h => pow_ne_zero 3 hn (by rw [ht_eq, h]; simp)
  have hfac : ((B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2) * (D + 1) ^ 3 = (B₃ : ℂ) ^ 2 * (t : ℂ) := by
    unfold dPoly at hp; rw [ht_eq] at hp; linear_combination hp
  have hden_ne : B₂ ^ 2 * t + B₁ ^ 2 ≠ 0 := by
    intro h0
    have h0C : (B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2 = 0 := by
      rw [show (B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2 = ((B₂ ^ 2 * t + B₁ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        h0, Complex.ofReal_zero]
    rw [h0C, zero_mul] at hfac
    exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h₃.ne'))
      (Complex.ofReal_ne_zero.mpr ht0) hfac.symm
  have hD1_eq : (D + 1) ^ 3 = ((B₃ ^ 2 * t / (B₂ ^ 2 * t + B₁ ^ 2) : ℝ) : ℂ) := by
    have hdC : (B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2 ≠ 0 := by
      rw [show (B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2 = ((B₂ ^ 2 * t + B₁ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr hden_ne
    apply mul_left_cancel₀ hdC
    rw [hfac]
    have hcr : ((B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2) *
        ((B₃ ^ 2 * t / (B₂ ^ 2 * t + B₁ ^ 2) : ℝ) : ℂ) = (B₃ : ℂ) ^ 2 * (t : ℂ) := by
      rw [show (B₂ : ℂ) ^ 2 * (t : ℂ) + (B₁ : ℂ) ^ 2 = ((B₂ ^ 2 * t + B₁ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, mul_div_cancel₀ _ hden_ne]
      push_cast; rfl
    exact hcr.symm
  have hD1_im : ((D + 1) ^ 3).im = 0 := by rw [hD1_eq]; exact Complex.ofReal_im _
  have hre3 : (D ^ 3).re = D.re ^ 3 - 3 * D.re * D.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have him3 : (D ^ 3).im = 3 * D.re ^ 2 * D.im - D.im ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have him3' : ((D + 1) ^ 3).im = 3 * (D.re + 1) ^ 2 * D.im - D.im ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]; ring
  have hre3' : ((D + 1) ^ 3).re = (D.re + 1) ^ 3 - 3 * (D.re + 1) * D.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]; ring
  have hD3_im0 : 3 * D.re ^ 2 * D.im - D.im ^ 3 = 0 := by rwa [← him3]
  have hD1_im0 : 3 * (D.re + 1) ^ 2 * D.im - D.im ^ 3 = 0 := by rwa [← him3']
  have hy1 : D.im ^ 2 = 3 * D.re ^ 2 := by
    have := (mul_eq_zero.mp (show D.im * (3 * D.re ^ 2 - D.im ^ 2) = 0 by linarith)).resolve_left him
    linarith
  have hy2 : D.im ^ 2 = 3 * (D.re + 1) ^ 2 := by
    have := (mul_eq_zero.mp (show D.im * (3 * (D.re + 1) ^ 2 - D.im ^ 2) = 0 by linarith)).resolve_left him
    linarith
  have hx : D.re = -1 / 2 := by linarith
  have hy : D.im ^ 2 = 3 / 4 := by nlinarith
  have hD3_one : D ^ 3 = 1 := Complex.ext (by rw [hre3, hx, hy]; norm_num) (by simpa [him3] using hD3_im)
  have hD1_neg : (D + 1) ^ 3 = -1 := Complex.ext (by rw [hre3', hx, hy]; norm_num) (by simpa [him3'] using hD1_im)
  unfold dPoly at hp
  rw [hD3_one, hD1_neg] at hp
  have hsum : B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2 = 0 := by
    apply Complex.ofReal_injective; push_cast; linear_combination -hp
  nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₂, sq_pos_of_pos h₃]

/-- Exact §2 noncancellation for `D = d₁/d₂` when two masses are equal and `≤` the third. -/
lemma dPoly_no_fourth_prop {m₁ m₂ m₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (ht : (m₁ = m₂ ∧ m₂ ≤ m₃) ∨ (m₂ = m₃ ∧ m₃ ≤ m₁) ∨ (m₃ = m₁ ∧ m₁ ≤ m₂))
    {D : ℂ} (hp : dPoly (m₂ * m₃) (m₃ * m₁) (m₁ * m₂) D = 0) :
    (m₃ : ℂ) ^ 2 * (D + 1) ^ 4 ≠ (m₂ : ℂ) ^ 2 ∧
    (m₁ : ℂ) ^ 2 * D ^ 4 ≠ (m₃ : ℂ) ^ 2 * (D + 1) ^ 4 ∧
    (m₁ : ℂ) ^ 2 * D ^ 4 ≠ (m₂ : ℂ) ^ 2 := by
  have hstd : ∀ {a b : ℝ} (_ : 0 < a) (_ : 0 < b) (_ : a ≤ b) {w : ℂ},
      dPoly b b a w = 0 →
      w ^ 4 ≠ 1 ∧ (b : ℂ) ^ 2 * (w + 1) ^ 4 ≠ (a : ℂ) ^ 2 ∧
      (a : ℂ) ^ 2 * w ^ 4 ≠ (b : ℂ) ^ 2 * (w + 1) ^ 4 := by
    intro a b ha hb hab w hw
    have him : w.im ≠ 0 := dPoly_im_ne_zero_of_eq_ge hb rfl ha hab hw
    obtain ⟨wn, wp⟩ := dPoly_ne_zero_neg_one hb hb ha hw
    have hbn : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have han : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hno1 : ∀ {u : ℂ}, dPoly b b a u = 0 → u ^ 4 ≠ 1 := by
      intro u hu hu4
      have hu_im : u.im ≠ 0 := dPoly_im_ne_zero_of_eq_ge hb rfl ha hab hu
      have hun : u ≠ 0 := (dPoly_ne_zero_neg_one hb hb ha hu).1
      have hf : (u - 1) * (u + 1) * (u ^ 2 + 1) = 0 := by linear_combination hu4
      have hu2 : u ^ 2 = -1 := by
        rcases mul_eq_zero.mp hf with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exfalso; apply hu_im; rw [sub_eq_zero.mp h]; simp
          · exfalso; apply hu_im; rw [eq_neg_of_add_eq_zero_left h]; simp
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
      have hu_im : u.im ≠ 0 := dPoly_im_ne_zero_of_eq_ge hb rfl ha hab hu
      have hfac : ((u + 1) - 2) * ((u + 1) ^ 2 - 2 * (u + 1) + 2) = 0 := by
        have hstep : (a : ℂ) ^ 2 * ((u + 1) ^ 2 - 3 * (u + 1) + 3 - u ^ 3) = 0 := by
          unfold dPoly at hu
          linear_combination hu - (u ^ 2 - u + 1) * h4
        have h0 := (mul_eq_zero.mp hstep).resolve_left (pow_ne_zero 2 han)
        linear_combination -h0
      rcases mul_eq_zero.mp hfac with h | h
      · apply hu_im
        have : u = 1 := by linear_combination h
        rw [this]; simp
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
  obtain ⟨Dn, Dp⟩ := dPoly_ne_zero_neg_one (mul_pos hm₂ hm₃) (mul_pos hm₃ hm₁) (mul_pos hm₁ hm₂) hp
  rcases ht with ⟨e, le⟩ | ⟨e, le⟩ | ⟨e, le⟩
  · subst m₂
    obtain ⟨h1, h2, h3⟩ := hstd hm₁ hm₃ le (hscale hm₁ hm₁ hm₃ hp rfl)
    exact ⟨h2, h3, fun eq => h1 (mul_left_cancel₀ (pow_ne_zero 2 hm₁c) (by rwa [mul_one]))⟩
  · subst m₃
    have h' : dPoly m₁ m₁ m₂ (-(D + 1)) = 0 := by
      have hp' := dPoly_perm_13 hp
      have := dPoly_scale (inv_ne_zero hm₂.ne') hp'
      have e1 : m₂⁻¹ * (m₁ * m₂) = m₁ := by rw [mul_comm m₁ m₂]; exact inv_mul_cancel_left₀ hm₂.ne' m₁
      have e2 : m₂⁻¹ * (m₂ * m₁) = m₁ := inv_mul_cancel_left₀ hm₂.ne' m₁
      have e3 : m₂⁻¹ * (m₂ * m₂) = m₂ := inv_mul_cancel_left₀ hm₂.ne' m₂
      rwa [e1, e2, e3] at this
    obtain ⟨h1, h2, h3⟩ := hstd hm₂ hm₁ le h'
    refine ⟨?_, ?_, ?_⟩
    · intro eq
      apply h1
      have : (-(D + 1)) ^ 4 = (D + 1) ^ 4 := by ring
      rw [this]
      exact mul_left_cancel₀ (pow_ne_zero 2 hm₂c) (by rwa [mul_one])
    · intro eq
      apply h3
      have e1 : (-(D + 1)) ^ 4 = (D + 1) ^ 4 := by ring
      have e2 : (-(D + 1) + 1) ^ 4 = D ^ 4 := by ring
      rw [e1, e2]; exact eq.symm
    · intro eq
      apply h2
      have e2 : (-(D + 1) + 1) ^ 4 = D ^ 4 := by ring
      rw [e2]; exact eq
  · subst m₃
    have h' : dPoly m₂ m₂ m₁ (-(D⁻¹ + 1)) = 0 := by
      have hp' := dPoly_perm_13 (dPoly_inv_symm Dn hp)
      have := dPoly_scale (inv_ne_zero hm₁.ne') hp'
      have e1 : m₁⁻¹ * (m₁ * m₂) = m₂ := inv_mul_cancel_left₀ hm₁.ne' m₂
      have e2 : m₁⁻¹ * (m₂ * m₁) = m₂ := by rw [mul_comm m₂ m₁]; exact inv_mul_cancel_left₀ hm₁.ne' m₂
      have e3 : m₁⁻¹ * (m₁ * m₁) = m₁ := inv_mul_cancel_left₀ hm₁.ne' m₁
      rwa [e1, e2, e3] at this
    obtain ⟨h1, h2, h3⟩ := hstd hm₁ hm₂ le h'
    refine ⟨?_, ?_, ?_⟩
    · intro eq
      apply h3
      have e1 : (-(D⁻¹ + 1)) ^ 4 = (D + 1) ^ 4 / D ^ 4 := by field_simp; ring
      have e2 : (-(D⁻¹ + 1) + 1) ^ 4 = 1 / D ^ 4 := by field_simp; ring
      rw [e1, e2, mul_div_assoc', mul_div_assoc',
        div_eq_div_iff (pow_ne_zero 4 Dn) (pow_ne_zero 4 Dn)]
      linear_combination (D ^ 4) * eq
    · intro eq
      apply h1
      have e1 : (-(D⁻¹ + 1)) ^ 4 = (D + 1) ^ 4 / D ^ 4 := by field_simp; ring
      rw [e1, div_eq_one_iff_eq (pow_ne_zero 4 Dn)]
      exact mul_left_cancel₀ (pow_ne_zero 2 hm₁c) (by linear_combination -eq)
    · intro eq
      apply h2
      have e2 : (-(D⁻¹ + 1) + 1) ^ 4 = 1 / D ^ 4 := by field_simp; ring
      rw [e2, mul_div_assoc', div_eq_iff (pow_ne_zero 4 Dn), mul_one]
      exact eq.symm

/-- Degree-6 polynomial satisfied by the cyclic `w`-gap ratio `v = p₁/p₂`,
where `p₁ + p₂ + p₃ = 0` and `(B₁²/p₁)^{1/3} + (B₂²/p₂)^{1/3} + (B₃²/p₃)^{1/3} = 0`. -/
def cyclicPolyR (B₁ B₂ B₃ : ℝ) : Polynomial ℝ :=
  (C (B₃ ^ 2) * X - C (B₂ ^ 2) * X * (X + 1) - C (B₁ ^ 2) * (X + 1)) ^ 3 -
    C (27 * B₁ ^ 2 * B₂ ^ 2 * B₃ ^ 2) * X ^ 2 * (X + 1) ^ 2

def cyclicPoly (B₁ B₂ B₃ : ℝ) (v : ℂ) : ℂ :=
  ((B₃ : ℂ) ^ 2 * v - (B₂ : ℂ) ^ 2 * v * (v + 1) - (B₁ : ℂ) ^ 2 * (v + 1)) ^ 3 -
    27 * (B₁ : ℂ) ^ 2 * (B₂ : ℂ) ^ 2 * (B₃ : ℂ) ^ 2 * v ^ 2 * (v + 1) ^ 2

lemma cyclicPolyR_eval₂_eq {R : Type*} [CommRing R] (f : ℝ →+* R)
    (B₁ B₂ B₃ : ℝ) (v : R) :
    (cyclicPolyR B₁ B₂ B₃).eval₂ f v =
      (f B₃ ^ 2 * v - f B₂ ^ 2 * v * (v + 1) - f B₁ ^ 2 * (v + 1)) ^ 3 -
        27 * f B₁ ^ 2 * f B₂ ^ 2 * f B₃ ^ 2 * v ^ 2 * (v + 1) ^ 2 := by
  simp only [cyclicPolyR, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_add, eval₂_C, eval₂_X, eval₂_one,
    eval₂_ofNat, map_mul, map_pow, map_ofNat]

lemma cyclicPolyR_ne_zero {B₁ B₂ B₃ : ℝ} (hB₂ : B₂ ≠ 0) :
    cyclicPolyR B₁ B₂ B₃ ≠ 0 := by
  intro h
  have h6 : (cyclicPolyR B₁ B₂ B₃).coeff 6 = -(B₂ ^ 6) := by
    have hexp : cyclicPolyR B₁ B₂ B₃ =
        C (-(B₂ ^ 6)) * X ^ 6 +
        C (3 * B₂ ^ 4 * (B₃ ^ 2 - B₂ ^ 2 - B₁ ^ 2)) * X ^ 5 +
        C (3 * B₂ ^ 4 * (-B₁ ^ 2) - 3 * B₂ ^ 2 * (B₃ ^ 2 - B₂ ^ 2 - B₁ ^ 2) ^ 2 -
            27 * B₁ ^ 2 * B₂ ^ 2 * B₃ ^ 2) * X ^ 4 +
        C ((B₃ ^ 2 - B₂ ^ 2 - B₁ ^ 2) ^ 3 -
            6 * B₂ ^ 2 * (B₃ ^ 2 - B₂ ^ 2 - B₁ ^ 2) * (-B₁ ^ 2) -
            54 * B₁ ^ 2 * B₂ ^ 2 * B₃ ^ 2) * X ^ 3 +
        C (3 * (B₃ ^ 2 - B₂ ^ 2 - B₁ ^ 2) ^ 2 * (-B₁ ^ 2) -
            3 * B₂ ^ 2 * (-B₁ ^ 2) ^ 2 - 27 * B₁ ^ 2 * B₂ ^ 2 * B₃ ^ 2) * X ^ 2 +
        C (3 * (B₃ ^ 2 - B₂ ^ 2 - B₁ ^ 2) * (-B₁ ^ 2) ^ 2) * X +
        C ((-B₁ ^ 2) ^ 3) := by
      unfold cyclicPolyR
      simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [h, coeff_zero] at h6
  exact pow_ne_zero 6 hB₂ (neg_eq_zero.mp h6.symm)

lemma cyclicPoly_zero_from_cube_sum {F : Type*} [CommRing F] {a b c : F}
    (h : a + b + c = 0) : (a ^ 3 + b ^ 3 + c ^ 3) ^ 3 = 27 * a ^ 3 * b ^ 3 * c ^ 3 := by
  have hc : c = -(a + b) := by linear_combination h
  rw [hc]; ring

lemma dPoly_to_cyclicPoly {B₁ B₂ B₃ : ℝ} (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃)
    {D : ℂ} (hp : dPoly B₁ B₂ B₃ D = 0) :
    cyclicPoly B₁ B₂ B₃ ((B₁ / B₂ : ℝ) ^ 2 / D ^ 3) = 0 := by
  obtain ⟨Dn, Dp⟩ := dPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  have hB₁ : (B₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have hB₂ : (B₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  have hB₃ : (B₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₃.ne'
  let a : ℂ := D
  let b : ℂ := 1
  let c : ℂ := -(D + 1)
  have hsum : a + b + c = 0 := by unfold a b c; ring
  have hcub := cyclicPoly_zero_from_cube_sum hsum
  have hsub : (B₃ : ℂ) ^ 2 * D ^ 3 = ((B₂ : ℂ) ^ 2 * D ^ 3 + (B₁ : ℂ) ^ 2) * (D + 1) ^ 3 := by
    unfold dPoly at hp; linear_combination -hp
  have hv_add : ((B₁ : ℂ) / B₂) ^ 2 / D ^ 3 + 1 =
      (B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3) := by
    have hden : (B₂ : ℂ) ^ 2 * D ^ 3 * (D + 1) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hB₂) (pow_ne_zero 3 Dn)) (pow_ne_zero 3 Dp)
    apply mul_left_cancel₀ hden
    field_simp
    linear_combination -hsub
  unfold cyclicPoly
  push_cast
  rw [hv_add]
  have hden : D ^ 9 * (D + 1) ^ 6 ≠ 0 := mul_ne_zero (pow_ne_zero 9 Dn) (pow_ne_zero 6 Dp)
  apply mul_left_cancel₀ hden
  rw [mul_zero]
  have hnum : D ^ 9 * (D + 1) ^ 6 *
      (((B₃ : ℂ) ^ 2 * ((B₁ : ℂ) ^ 2 / (B₂ : ℂ) ^ 2 / D ^ 3) -
          (B₂ : ℂ) ^ 2 * ((B₁ : ℂ) ^ 2 / (B₂ : ℂ) ^ 2 / D ^ 3) *
            ((B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3)) -
          (B₁ : ℂ) ^ 2 * ((B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3))) ^ 3 -
        27 * (B₁ : ℂ) ^ 2 * (B₂ : ℂ) ^ 2 * (B₃ : ℂ) ^ 2 *
          ((B₁ : ℂ) ^ 2 / (B₂ : ℂ) ^ 2 / D ^ 3) ^ 2 *
          ((B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3)) ^ 2) = 0 := by
    have hval : D ^ 9 * (D + 1) ^ 6 *
        (((B₃ : ℂ) ^ 2 * ((B₁ : ℂ) ^ 2 / (B₂ : ℂ) ^ 2 / D ^ 3) -
            (B₂ : ℂ) ^ 2 * ((B₁ : ℂ) ^ 2 / (B₂ : ℂ) ^ 2 / D ^ 3) *
              ((B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3)) -
            (B₁ : ℂ) ^ 2 * ((B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3))) ^ 3 -
          27 * (B₁ : ℂ) ^ 2 * (B₂ : ℂ) ^ 2 * (B₃ : ℂ) ^ 2 *
            ((B₁ : ℂ) ^ 2 / (B₂ : ℂ) ^ 2 / D ^ 3) ^ 2 *
            ((B₃ : ℂ) ^ 2 / ((B₂ : ℂ) ^ 2 * (D + 1) ^ 3)) ^ 2) =
        (B₁ : ℂ) ^ 6 * (B₃ : ℂ) ^ 6 / (B₂ : ℂ) ^ 6 *
          ((D ^ 3 + 1 - (D + 1) ^ 3) ^ 3 - 27 * D ^ 3 * 1 * (-(D + 1) ^ 3)) := by
      have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 Dn
      have hDp3 : (D + 1) ^ 3 ≠ 0 := pow_ne_zero 3 Dp
      field_simp
      ring
    rw [hval]
    have hc0 : (D ^ 3 + 1 - (D + 1) ^ 3) ^ 3 - 27 * D ^ 3 * 1 * (-(D + 1) ^ 3) = 0 := by
      linear_combination hcub
    rw [hc0, mul_zero]
  simpa only [mul_assoc, one_pow, mul_one, ← hv_add, div_pow] using hnum

lemma cyclicPoly_ne_zero_neg_one {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (_h₂ : 0 < B₂) (h₃ : 0 < B₃) {v : ℂ}
    (hp : cyclicPoly B₁ B₂ B₃ v = 0) : v ≠ 0 ∧ v + 1 ≠ 0 := by
  constructor
  · intro hv
    rw [hv] at hp
    unfold cyclicPoly at hp
    have h6 : (B₁ : ℂ) ^ 6 = 0 := by linear_combination -hp
    exact pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr h₁.ne') h6
  · intro hv
    have hv' : v = -1 := eq_neg_of_add_eq_zero_left hv
    rw [hv'] at hp
    unfold cyclicPoly at hp
    have h6 : (B₃ : ℂ) ^ 6 = 0 := by linear_combination -hp
    exact pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr h₃.ne') h6

lemma cyclicPoly_inv_symm {B₁ B₂ B₃ : ℝ} {v : ℂ} (hv : v ≠ 0)
    (hp : cyclicPoly B₁ B₂ B₃ v = 0) : cyclicPoly B₂ B₁ B₃ v⁻¹ = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 6 hv)
  rw [mul_zero, ← hp]
  unfold cyclicPoly
  field_simp
  ring

lemma cyclicPoly_perm_13 {B₁ B₂ B₃ : ℝ} {v : ℂ}
    (hp : cyclicPoly B₁ B₂ B₃ v = 0) : cyclicPoly B₃ B₂ B₁ (-(v + 1)) = 0 := by
  have : cyclicPoly B₃ B₂ B₁ (-(v + 1)) = cyclicPoly B₁ B₂ B₃ v := by
    unfold cyclicPoly; ring
  rw [this, hp]

lemma cyclicPoly_scale {B₁ B₂ B₃ s : ℝ} (_hs : s ≠ 0) {v : ℂ}
    (hp : cyclicPoly B₁ B₂ B₃ v = 0) : cyclicPoly (s * B₁) (s * B₂) (s * B₃) v = 0 := by
  have : cyclicPoly (s * B₁) (s * B₂) (s * B₃) v = (s : ℂ) ^ 6 * cyclicPoly B₁ B₂ B₃ v := by
    unfold cyclicPoly; push_cast; ring
  rw [this, hp, mul_zero]

lemma exists_cube_sum_of_cyclicPoly {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃) {v : ℂ}
    (hp : cyclicPoly B₁ B₂ B₃ v = 0) :
    ∃ a c : ℂ, a + 1 + c = 0 ∧
      a ^ 3 = (B₁ / B₂ : ℝ) ^ 2 / v ∧
      c ^ 3 = -((B₃ / B₂ : ℝ) ^ 2 / (v + 1)) := by
  obtain ⟨vn, vp⟩ := cyclicPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  have hB₂ : (B₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_pow_nat_eq (((B₁ / B₂ : ℝ) : ℂ) ^ 2 / v) (by decide : 0 < 3)
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (-(((B₃ / B₂ : ℝ) : ℂ) ^ 2 / (v + 1))) (by decide : 0 < 3)
  have hcube : (a₀ ^ 3 + 1 + c₀ ^ 3) ^ 3 = (3 * a₀ * c₀) ^ 3 := by
    have heq : (a₀ ^ 3 + 1 + c₀ ^ 3) ^ 3 - 27 * a₀ ^ 3 * c₀ ^ 3 = 0 := by
      have hden : (B₂ : ℂ) ^ 6 * v ^ 3 * (v + 1) ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hB₂) (pow_ne_zero 3 vn)) (pow_ne_zero 3 vp)
      apply mul_left_cancel₀ hden
      rw [mul_zero, ha₀, hc₀]
      push_cast
      have hnum : (B₂ : ℂ) ^ 6 * v ^ 3 * (v + 1) ^ 3 *
          ((((B₁ : ℂ) / B₂) ^ 2 / v + 1 + -(((B₃ : ℂ) / B₂) ^ 2 / (v + 1))) ^ 3 -
            27 * (((B₁ : ℂ) / B₂) ^ 2 / v) * (-(((B₃ : ℂ) / B₂) ^ 2 / (v + 1)))) =
          -cyclicPoly B₁ B₂ B₃ v := by
        unfold cyclicPoly
        field_simp
        ring
      rw [hnum, hp, neg_zero]
    linear_combination heq
  obtain ⟨s3, hs3⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
  let ω : ℂ := (s3 - 1) / 2
  have hωq : ω ^ 2 + ω + 1 = 0 := by unfold ω; linear_combination hs3 / 4
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hωq
  have hω6 : (ω ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, hω3, one_pow]
  have hω_prod : ∀ X Y : ℂ, X ^ 3 = Y ^ 3 → X = Y ∨ X = ω * Y ∨ X = ω ^ 2 * Y := by
    intro X Y hXY
    have hf : (X - Y) * (X - ω * Y) * (X - ω ^ 2 * Y) = 0 := by
      have hfac1 : (X - ω * Y) * (X - ω ^ 2 * Y) = X ^ 2 + X * Y + Y ^ 2 := by
        linear_combination -(X * Y) * hωq + Y ^ 2 * hω3
      rw [mul_assoc, hfac1]
      linear_combination hXY
    rcases mul_eq_zero.mp hf with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact .inl (sub_eq_zero.mp h)
      · exact .inr (.inl (sub_eq_zero.mp h))
    · exact .inr (.inr (sub_eq_zero.mp h))
  have hrel : ∃ c₁ : ℂ, c₁ ^ 3 = c₀ ^ 3 ∧ a₀ ^ 3 + 1 + c₁ ^ 3 = 3 * a₀ * c₁ := by
    rcases hω_prod _ _ hcube with h | h | h
    · exact ⟨c₀, rfl, by linear_combination h⟩
    · refine ⟨ω * c₀, by rw [mul_pow, hω3, one_mul], ?_⟩
      rw [mul_pow, hω3, one_mul]; linear_combination h
    · refine ⟨ω ^ 2 * c₀, by rw [mul_pow, hω6, one_mul], ?_⟩
      rw [mul_pow, hω6, one_mul]; linear_combination h
  obtain ⟨c₁, hc₁, hsum3⟩ := hrel
  have hfac : (a₀ + 1 + c₁) * (ω ^ 2 * a₀ + 1 + ω * c₁) * (ω * a₀ + 1 + ω ^ 2 * c₁) = 0 := by
    have hq : (ω ^ 2 * a₀ + 1 + ω * c₁) * (ω * a₀ + 1 + ω ^ 2 * c₁) =
        a₀ ^ 2 + 1 + c₁ ^ 2 - a₀ - c₁ - a₀ * c₁ := by
      linear_combination (a₀ ^ 2 + c₁ ^ 2) * hω3 + (a₀ + c₁ + a₀ * c₁) * hωq +
        (a₀ * c₁ * ω) * hω3
    rw [mul_assoc, hq]
    linear_combination hsum3
  rcases mul_eq_zero.mp hfac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨a₀, c₁, h, by simpa using ha₀, by rw [hc₁]; simpa using hc₀⟩
    · exact ⟨ω ^ 2 * a₀, ω * c₁, h, by rw [mul_pow, hω6, one_mul]; simpa using ha₀,
        by rw [mul_pow, hω3, one_mul, hc₁]; simpa using hc₀⟩
  · exact ⟨ω * a₀, ω ^ 2 * c₁, h, by rw [mul_pow, hω3, one_mul]; simpa using ha₀,
      by rw [mul_pow, hω6, one_mul, hc₁]; simpa using hc₀⟩

/-- Predicate expressing `|arg v| > π/6` without trigonometry. -/
def ArgOutsideSixth (v : ℂ) : Prop := v.re ≤ 0 ∨ v.re ^ 2 < 3 * v.im ^ 2

private lemma cube_in_three_cones {w : ℂ}
    (hre : 0 < (w ^ 3).re) (hcone : 3 * (w ^ 3).im ^ 2 ≤ (w ^ 3).re ^ 2) :
    (0 < w.re ∧ |w.im| < w.re) ∨ (w.re < 0 ∧ |w.re| < |w.im|) := by
  have hre_eq : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have him_eq : (w ^ 3).im = 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  rw [hre_eq] at hre hcone
  rw [him_eq] at hcone
  rcases lt_trichotomy w.re 0 with hx | hx | hx
  · right
    refine ⟨hx, ?_⟩
    rw [abs_of_neg hx]
    by_contra! hle
    have hy2 : w.im ^ 2 ≤ w.re ^ 2 := by
      have h1 : |w.im| ^ 2 ≤ (-w.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      simpa only [sq_abs, neg_sq] using h1
    have hx2 : 0 < w.re ^ 2 := sq_pos_of_ne_zero hx.ne
    have hlow : w.re ^ 2 < 3 * w.im ^ 2 := by nlinarith
    set s := w.im ^ 2 / w.re ^ 2
    have hs1 : 1 / 3 < s := (div_lt_div_iff₀ (by norm_num) hx2).mpr (by linarith)
    have hs2 : s ≤ 1 := (div_le_one hx2).mpr hy2
    have hpoly : (1 - 3 * s) ^ 2 < 3 * s * (3 - s) ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hpoly (pow_pos hx2 3)
    have hLHS : (1 - 3 * s) ^ 2 * (w.re ^ 2) ^ 3 = (w.re ^ 3 - 3 * w.re * w.im ^ 2) ^ 2 := by
      have : w.re ≠ 0 := hx.ne
      unfold s; field_simp
    have hRHS : 3 * s * (3 - s) ^ 2 * (w.re ^ 2) ^ 3 = 3 * (3 * w.re ^ 2 * w.im - w.im ^ 3) ^ 2 := by
      have : w.re ≠ 0 := hx.ne
      unfold s; field_simp
    linarith
  · rw [hx] at hre; norm_num at hre
  · left
    refine ⟨hx, ?_⟩
    by_contra! hle
    have hy2 : w.re ^ 2 ≤ w.im ^ 2 := by
      have h1 : w.re ^ 2 ≤ |w.im| ^ 2 := pow_le_pow_left₀ hx.le hle 2
      simpa only [sq_abs] using h1
    nlinarith

private lemma cone_inv {w : ℂ} (hre : 0 < w.re) (hcone : 3 * w.im ^ 2 ≤ w.re ^ 2) :
    0 < w⁻¹.re ∧ 3 * w⁻¹.im ^ 2 ≤ w⁻¹.re ^ 2 := by
  have hn : 0 < Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith
  rw [Complex.inv_re, Complex.inv_im]
  refine ⟨div_pos hre hn, ?_⟩
  rw [neg_div, neg_sq, div_pow, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcone (sq_nonneg _)

/-- Exact §2 argument exclusion: when `B₁ = B₂ ≥ B₃ > 0`, every root of
`cyclicPoly B₁ B₂ B₃ v = 0` satisfies `|arg v| > π/6`. -/
theorem cyclicPoly_arg_outside_sixth {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (heq : B₁ = B₂) (h₃ : 0 < B₃) (hle : B₃ ≤ B₁)
    {v : ℂ} (hp : cyclicPoly B₁ B₂ B₃ v = 0) : ArgOutsideSixth v := by
  subst B₂
  by_contra h
  unfold ArgOutsideSixth at h
  push Not at h
  obtain ⟨hv_re, hv_cone⟩ := h
  obtain ⟨a, c, hsum, ha3, hc3⟩ := exists_cube_sum_of_cyclicPoly h₁ h₁ h₃ hp
  let z : ℂ := -c
  have hz_eq : z = a + 1 := by unfold z; linear_combination -hsum
  have ha3' : a ^ 3 = v⁻¹ := by simpa [div_self h₁.ne'] using ha3
  have hts : (B₃ / B₁) ^ 2 ≤ 1 := by
    have ht1 : B₃ / B₁ ≤ 1 := (div_le_one h₁).mpr hle
    have ht0 : 0 < B₃ / B₁ := div_pos h₃ h₁
    nlinarith
  have hz3' : z ^ 3 = ((B₃ / B₁) ^ 2 : ℝ) * (v + 1)⁻¹ := by
    unfold z; rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by ring, neg_one_mul, hc3, neg_neg,
      div_eq_mul_inv]
    push_cast; rfl
  have ht2_pos : 0 < (B₃ / B₁) ^ 2 := sq_pos_of_pos (div_pos h₃ h₁)
  have hnorm_v : ‖v‖ < ‖v + 1‖ := by
    have hsq : Complex.normSq v < Complex.normSq (v + 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero]
      linarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg v, norm_nonneg (v + 1)]
  have hnorm_v1 : 1 < ‖v + 1‖ := by
    have hre1 : 1 < (v + 1).re := by simp [hv_re]
    exact hre1.trans_le (Complex.re_le_norm (v + 1))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (cyclicPoly_ne_zero_neg_one h₁ h₁ h₃ hp).1
  have hz_lt_one : ‖z‖ < 1 := by
    have h3 : ‖z‖ ^ 3 < 1 := by
      rw [← norm_pow, hz3', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht2_pos, norm_inv]
      calc (B₃ / B₁) ^ 2 * ‖v + 1‖⁻¹ ≤ 1 * ‖v + 1‖⁻¹ :=
            mul_le_mul_of_nonneg_right hts (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖v + 1‖⁻¹ := one_mul _
        _ < 1 := inv_lt_one_of_one_lt₀ hnorm_v1
    nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  have hz_lt_a : ‖z‖ < ‖a‖ := by
    have h3 : ‖z‖ ^ 3 < ‖a‖ ^ 3 := by
      rw [← norm_pow, ← norm_pow, hz3', ha3', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht2_pos, norm_inv, norm_inv]
      calc (B₃ / B₁) ^ 2 * ‖v + 1‖⁻¹ ≤ 1 * ‖v + 1‖⁻¹ :=
            mul_le_mul_of_nonneg_right hts (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖v + 1‖⁻¹ := one_mul _
        _ < ‖v‖⁻¹ := inv_strictAnti₀ hv_pos hnorm_v
    nlinarith [norm_nonneg z, norm_nonneg a, sq_nonneg ‖z‖, sq_nonneg ‖a‖, mul_nonneg (norm_nonneg z) (norm_nonneg a)]
  have ha_cone : 0 < (a ^ 3).re ∧ 3 * (a ^ 3).im ^ 2 ≤ (a ^ 3).re ^ 2 := by
    rw [ha3']; exact cone_inv hv_re hv_cone
  have hz_cone : 0 < (z ^ 3).re ∧ 3 * (z ^ 3).im ^ 2 ≤ (z ^ 3).re ^ 2 := by
    have h1 : 0 < (v + 1).re ∧ 3 * (v + 1).im ^ 2 ≤ (v + 1).re ^ 2 := by
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      exact ⟨by linarith, by nlinarith⟩
    obtain ⟨hr, hc⟩ := cone_inv h1.1 h1.2
    rw [hz3', Complex.mul_re, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    refine ⟨mul_pos ht2_pos hr, ?_⟩
    rw [mul_pow, mul_pow, ← mul_assoc, mul_comm 3, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  rcases cube_in_three_cones ha_cone.1 ha_cone.2 with ⟨har, _⟩ | ⟨har, hai⟩
  · have hsq : Complex.normSq a < Complex.normSq z := by
      rw [hz_eq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero]
      linarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg a, norm_nonneg z]
  · have hsq : Complex.normSq z < Complex.normSq a := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hare_lt : a.re < -1 / 2 := by
      rw [hz_eq] at hsq
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero] at hsq
      linarith
    have hzre_eq : z.re = a.re + 1 := by rw [hz_eq]; simp
    have hzim_eq : z.im = a.im := by rw [hz_eq]; simp
    have hzim_gt : 1 / 2 < |z.im| := by
      rw [hzim_eq]; have : 1 / 2 < |a.re| := by rw [abs_of_neg har]; linarith
      exact this.trans hai
    rcases cube_in_three_cones hz_cone.1 hz_cone.2 with ⟨_, hzi⟩ | ⟨hzr, _⟩
    · linarith
    · have har1 : a.re < -1 := by linarith
      have h1 : 1 < |z.im| := by
        rw [hzim_eq]; have : 1 < |a.re| := by rw [abs_of_neg har]; linarith
        exact this.trans hai
      exact hz_lt_one.not_ge (h1.le.trans (Complex.abs_im_le_norm z))

/-- `ArgOutsideSixth v` gives `r / 2 < ‖v - r‖` for every positive real `r`. -/
lemma norm_sub_real_gt_half {v : ℂ} (h : ArgOutsideSixth v) {r : ℝ} (hr : 0 < r) :
    r / 2 < ‖v - (r : ℂ)‖ := by
  have hsq : (r / 2) ^ 2 < Complex.normSq (v - (r : ℂ)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    rcases h with hle | hlt
    · nlinarith [sq_nonneg v.im]
    · nlinarith [sq_nonneg (v.re - 3 * r / 4)]
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (v - (r : ℂ))]

/-- When `B₁ = B₂ ≥ B₃ > 0`, every root of `cyclicPoly B₁ B₂ B₃ v = 0` is nonreal. -/
theorem cyclicPoly_im_ne_zero_of_eq_ge {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (heq : B₁ = B₂) (h₃ : 0 < B₃) (hle : B₃ ≤ B₁)
    {v : ℂ} (hp : cyclicPoly B₁ B₂ B₃ v = 0) : v.im ≠ 0 := by
  subst B₂
  intro him
  have harg := cyclicPoly_arg_outside_sixth h₁ rfl h₃ hle hp
  have hv_re_le : v.re ≤ 0 := by
    rcases harg with h | h
    · exact h
    · rw [him] at h; nlinarith
  obtain ⟨vn, vp⟩ := cyclicPoly_ne_zero_neg_one h₁ h₁ h₃ hp
  have hv_eq : v = (v.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hx_lt : v.re < 0 := lt_of_le_of_ne hv_re_le fun h0 => vn (by rw [hv_eq, h0]; simp)
  have hx_ne : v.re ≠ -1 := fun h1 => vp (by rw [hv_eq, h1]; norm_num)
  have hreal : ((B₃ ^ 2 * v.re - B₁ ^ 2 * v.re * (v.re + 1) - B₁ ^ 2 * (v.re + 1)) ^ 3 -
      27 * B₁ ^ 2 * B₁ ^ 2 * B₃ ^ 2 * v.re ^ 2 * (v.re + 1) ^ 2 : ℝ) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [← hv_eq]
    simpa only [cyclicPoly] using hp
  have hneg : B₃ ^ 2 * v.re - B₁ ^ 2 * v.re * (v.re + 1) - B₁ ^ 2 * (v.re + 1) < 0 := by
    have : -(B₃ ^ 2 * v.re - B₁ ^ 2 * v.re * (v.re + 1) - B₁ ^ 2 * (v.re + 1)) =
        B₁ ^ 2 * (v.re + 1) ^ 2 + B₃ ^ 2 * (-v.re) := by ring
    nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₃, sq_nonneg (v.re + 1)]
  have hcube_neg : (B₃ ^ 2 * v.re - B₁ ^ 2 * v.re * (v.re + 1) - B₁ ^ 2 * (v.re + 1)) ^ 3 < 0 := by
    nlinarith [sq_pos_of_neg hneg]
  have hpos : 0 < 27 * B₁ ^ 2 * B₁ ^ 2 * B₃ ^ 2 * v.re ^ 2 * (v.re + 1) ^ 2 := by
    have h1 : v.re + 1 ≠ 0 := fun h => hx_ne (eq_neg_of_add_eq_zero_left h)
    have h2 : v.re ≠ 0 := hx_lt.ne
    positivity
  linarith

/-- Noncollinearity for ALL permutations of `(B_a = B_b ≥ B_c > 0)`, covering
every triple from `(1, 1, 1, 1, 1, μ)` with `1 ≤ μ`. -/
theorem cyclicPoly_im_ne_zero_of_triple {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (h₃ : 0 < B₃)
    (ht : (B₁ = B₂ ∧ B₃ ≤ B₁) ∨ (B₂ = B₃ ∧ B₁ ≤ B₂) ∨ (B₃ = B₁ ∧ B₂ ≤ B₃))
    {v : ℂ} (hp : cyclicPoly B₁ B₂ B₃ v = 0) : v.im ≠ 0 := by
  obtain ⟨vn, _⟩ := cyclicPoly_ne_zero_neg_one h₁ h₂ h₃ hp
  rcases ht with ⟨e, le⟩ | ⟨e, le⟩ | ⟨e, le⟩
  · exact cyclicPoly_im_ne_zero_of_eq_ge h₁ e h₃ le hp
  · have him := cyclicPoly_im_ne_zero_of_eq_ge h₃ e.symm h₁ (le.trans_eq e) (cyclicPoly_perm_13 hp)
    intro hv; apply him; simp [hv]
  · have him := cyclicPoly_im_ne_zero_of_eq_ge h₃ e h₂ (by linarith) (cyclicPoly_perm_13 (cyclicPoly_inv_symm vn hp))
    intro hv; apply him; simp [Complex.inv_im, hv]

/-- For three equal masses `(B₁ = B₂ = B₃ > 0)`, every root satisfies `‖v‖ ≤ 6`. -/
theorem cyclicPoly_light_norm_le_six {B : ℝ} (hB : 0 < B) {v : ℂ}
    (hp : cyclicPoly B B B v = 0) : ‖v‖ ≤ 6 := by
  have hp1 : cyclicPoly 1 1 1 v = 0 := by
    simpa only [inv_mul_cancel₀ hB.ne'] using cyclicPoly_scale (inv_ne_zero hB.ne') hp
  have heq : (1 + v + v ^ 2) ^ 3 = -(27 * (v * (1 + v)) ^ 2) := by
    unfold cyclicPoly at hp1
    simp only [Complex.ofReal_one, one_pow, one_mul, mul_one] at hp1
    linear_combination -hp1
  by_contra! hgt
  set x : ℝ := ‖v * (1 + v)‖
  have hv1 : 5 < ‖1 + v‖ := by
    have htri := norm_sub_norm_le v (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at htri
    linarith
  have hx : 30 < x := by
    show 30 < ‖v * (1 + v)‖
    rw [norm_mul]; nlinarith
  have hlow : x - 1 ≤ ‖1 + v + v ^ 2‖ := by
    have := norm_sub_norm_le (v * (1 + v)) (-1)
    rw [show v * (1 + v) - (-1) = 1 + v + v ^ 2 by ring, norm_neg, norm_one] at this
    exact this
  have hcub : (x - 1) ^ 3 ≤ 27 * x ^ 2 := by
    calc (x - 1) ^ 3 ≤ ‖1 + v + v ^ 2‖ ^ 3 := pow_le_pow_left₀ (by linarith) hlow 3
      _ = ‖(1 + v + v ^ 2) ^ 3‖ := (norm_pow _ 3).symm
      _ = ‖-(27 * (v * (1 + v)) ^ 2)‖ := by rw [heq]
      _ = 27 * x ^ 2 := by
          rw [norm_neg, norm_mul, norm_pow]; norm_num; rw [← norm_mul]
  nlinarith [sq_nonneg x]

/-- When `B₁ = B₂ ≥ B₃ > 0`, `1 ≤ ‖v - 2‖`. -/
lemma cyclicPoly_dist_two_ge_one {B₁ B₂ B₃ : ℝ}
    (h₁ : 0 < B₁) (heq : B₁ = B₂) (h₃ : 0 < B₃) (hle : B₃ ≤ B₁)
    {v : ℂ} (hp : cyclicPoly B₁ B₂ B₃ v = 0) : 1 ≤ ‖v - 2‖ := by
  have := norm_sub_real_gt_half (cyclicPoly_arg_outside_sixth h₁ heq h₃ hle hp) (by norm_num : (0 : ℝ) < 2)
  norm_num at this
  exact this.le

/-! ### Part 2b: Standalone §13 transverse-triple `ℂ` inequalities -/

/-- §13 intersection heavy (`o = 5`): `v = 2 + δ` with `|arg v| > π/6` gives `1 ≤ ‖δ‖`. -/
theorem transverse_intersection_bound {v δ : ℂ} (hv : v = 2 + δ)
    (harg : ArgOutsideSixth v) : 1 ≤ ‖δ‖ := by
  have h := norm_sub_real_gt_half harg (by norm_num : (0 : ℝ) < 2)
  rw [hv, show (2 : ℂ) + δ - ((2 : ℝ) : ℂ) = δ by push_cast; ring] at h
  norm_num at h
  exact h.le

/-- §13 `F` heavy (`m_F = μ`, both triples light): `|arg v| > π/6` gives
`(1 + μ)/2 ≤ ‖v - (1 + μ)‖`. -/
theorem transverse_heavy_F_bound {μ : ℝ} (hμ : 0 < μ) {v : ℂ}
    (harg : ArgOutsideSixth v) : (1 + μ) / 2 ≤ ‖v - ((1 + μ : ℝ) : ℂ)‖ :=
  (norm_sub_real_gt_half harg (by linarith : 0 < 1 + μ)).le

/-- §13 `F` heavy corollary: when `v = 1 + μ + μ * δ`, `‖v‖ ≤ 6`, and `|arg v| > π/6`,
we have `‖1 + δ⁻¹‖ ≤ 14 / (1 + μ)`. -/
theorem transverse_heavy_F_ratio {μ : ℝ} (hμ : 0 < μ) {v δ : ℂ}
    (hv : v = 1 + (μ : ℂ) + (μ : ℂ) * δ) (hnorm : ‖v‖ ≤ 6)
    (harg : ArgOutsideSixth v) : ‖1 + δ⁻¹‖ ≤ 14 / (1 + μ) := by
  have hden_ge : (1 + μ) / 2 ≤ ‖v - ((1 + μ : ℝ) : ℂ)‖ :=
    transverse_heavy_F_bound hμ harg
  have hden_pos : 0 < ‖v - ((1 + μ : ℝ) : ℂ)‖ := lt_of_lt_of_le (by linarith) hden_ge
  have hdn : δ ≠ 0 := by
    intro h0; apply hden_pos.ne'
    rw [hv, h0]; push_cast; simp
  have hmn : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hid : 1 + δ⁻¹ = (v - 1) / (v - ((1 + μ : ℝ) : ℂ)) := by
    rw [hv]; push_cast; field_simp; ring
  have hnum_le : ‖v - 1‖ ≤ 7 :=
    (norm_sub_le v 1).trans (by rw [norm_one]; linarith)
  rw [hid, norm_div]
  calc ‖v - 1‖ / ‖v - ((1 + μ : ℝ) : ℂ)‖
      ≤ 7 / ((1 + μ) / 2) := div_le_div₀ (by norm_num) hnum_le (by linarith) hden_ge
    _ = 14 / (1 + μ) := by field_simp; ring

/-- §13 light transverse triple: `v = 2 + δ`, `‖v‖ ≤ 6`, and `|arg v| > π/6` give
`1 ≤ ‖δ‖ ≤ 8`. -/
theorem transverse_light_bound {v δ : ℂ} (hv : v = 2 + δ) (hnorm : ‖v‖ ≤ 6)
    (harg : ArgOutsideSixth v) : 1 ≤ ‖δ‖ ∧ ‖δ‖ ≤ 8 := by
  refine ⟨transverse_intersection_bound hv harg, ?_⟩
  have hδ : δ = v - 2 := by linear_combination -hv
  rw [hδ]
  exact (norm_sub_le v 2).trans (by norm_num; linarith)

/-! ### Part 3: Cancelling triples in `ResidueField V` (§2) -/

/-- A triple `{i, j, k}` whose two internal `w`-forces cancel at vertices `i` and `j`
below the larger of the two incident edge-force magnitudes. Newton's third law
and `UnequalGaps.triangle_gaps` then force all three `w`-gaps, all three `u`,
and all three `z`-gaps to share single valuations `e₀, U₀, d₀ > 0` with `U₀² d₀ e₀ = 1`,
and force cancellation at vertex `k` automatically. -/
structure CancellingTriple (μ c : ℝ) (V : ValuationSubring K) (u : Edges) (z w : Point)
    (i j k : I) : Prop where
  hm : 0 < μ
  hv : underC V
  E : Equations μ c u z w
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  cancel_i : V.valuation (m μ j * force u w i j + m μ k * force u w i k) <
    max (V.valuation (force u w i j)) (V.valuation (force u w i k))
  cancel_j : V.valuation (m μ k * force u w j k + m μ i * force u w j i) <
    max (V.valuation (force u w j k)) (V.valuation (force u w j i))

namespace CancellingTriple

variable {μ c : ℝ} {V : ValuationSubring K} {u : Edges} {z w : Point} {i j k : I}

private lemma eq_val_of_cancel {a b : I} {v₀ : I} (h : CancellingTriple μ c V u z w i j k)
    (hc : V.valuation (m μ a * force u w v₀ a + m μ b * force u w v₀ b) <
      max (V.valuation (force u w v₀ a)) (V.valuation (force u w v₀ b))) :
    V.valuation (force u w v₀ a) = V.valuation (force u w v₀ b) := by
  have ma : V.valuation (m μ a * force u w v₀ a) = V.valuation (force u w v₀ a) := by
    rw [map_mul, mval h.hv h.hm, one_mul]
  have mb : V.valuation (m μ b * force u w v₀ b) = V.valuation (force u w v₀ b) := by
    rw [map_mul, mval h.hv h.hm, one_mul]
  rcases lt_trichotomy (V.valuation (force u w v₀ a)) (V.valuation (force u w v₀ b)) with lt | eq | gt
  · rw [max_eq_right lt.le] at hc
    have hsum : V.valuation (m μ a * force u w v₀ a + m μ b * force u w v₀ b) =
        V.valuation (m μ b * force u w v₀ b) :=
      V.valuation.map_add_eq_of_lt_right (by rw [ma, mb]; exact lt)
    rw [mb] at hsum
    exact (hc.ne hsum).elim
  · exact eq
  · rw [max_eq_left gt.le] at hc
    have hsum : V.valuation (m μ a * force u w v₀ a + m μ b * force u w v₀ b) =
        V.valuation (m μ a * force u w v₀ a) :=
      V.valuation.map_add_eq_of_lt_left (by rw [ma, mb]; exact gt)
    rw [ma] at hsum
    exact (hc.ne hsum).elim

lemma force_eq (h : CancellingTriple μ c V u z w i j k) :
    V.valuation (force u w i j) = V.valuation (force u w i k) ∧
    V.valuation (force u w j k) = V.valuation (force u w i j) := by
  have e₁ := h.eq_val_of_cancel h.cancel_i
  have e₂ := h.eq_val_of_cancel h.cancel_j
  rw [force_flip h.E.swap V i j] at e₂
  exact ⟨e₁, e₂⟩

lemma cancel_k (h : CancellingTriple μ c V u z w i j k) :
    V.valuation (m μ i * force u w k i + m μ j * force u w k j) <
      V.valuation (force u w j k) := by
  obtain ⟨e₁, e₂⟩ := h.force_eq
  have L : Laws (m μ) w z u := cut_laws h.E.swap (Equiv.refl _)
  have hrel : m μ k * (m μ i * force u w k i + m μ j * force u w k j) =
      -(m μ i * (m μ j * force u w i j + m μ k * force u w i k) +
        m μ j * (m μ k * force u w j k + m μ i * force u w j i)) := by
    rw [L.flip k i, L.flip k j, L.flip j i]; ring
  have ci : V.valuation (m μ j * force u w i j + m μ k * force u w i k) <
      V.valuation (force u w j k) := by
    simpa [e₁, e₂] using h.cancel_i
  have cj : V.valuation (m μ k * force u w j k + m μ i * force u w j i) <
      V.valuation (force u w j k) := by
    simpa [e₂, force_flip h.E.swap V i j] using h.cancel_j
  have hval := congrArg V.valuation hrel
  rw [map_mul, mval h.hv h.hm, one_mul, V.valuation.map_neg] at hval
  rw [hval]
  apply V.valuation.map_add_lt
  · rw [map_mul, mval h.hv h.hm, one_mul]; exact ci
  · rw [map_mul, mval h.hv h.hm, one_mul]; exact cj

lemma scales (h : CancellingTriple μ c V u z w i j k) :
    let U₀ := V.valuation (u j k)
    let e₀ := V.valuation (w j - w k)
    let d₀ := V.valuation (z j - z k)
    0 < U₀ ∧ 0 < e₀ ∧ 0 < d₀ ∧
    V.valuation (u k i) = U₀ ∧ V.valuation (u i j) = U₀ ∧
    V.valuation (w k - w i) = e₀ ∧ V.valuation (w i - w j) = e₀ ∧
    V.valuation (z k - z i) = d₀ ∧ V.valuation (z i - z j) = d₀ ∧
    U₀ ^ 2 * d₀ * e₀ = 1 := by
  obtain ⟨e₁, e₂⟩ := h.force_eq
  have ek : V.valuation (force u w k i) = V.valuation (force u w k j) := by
    rw [force_flip h.E.swap V i k, force_flip h.E.swap V j k, ← e₁, e₂]
  have eji : V.valuation (force u w j i) = V.valuation (force u w j k) := by
    rw [force_flip h.E.swap V i j, e₂]
  have eik : V.valuation (force u w i k) = V.valuation (force u w i j) := e₁.symm
  have eki : V.valuation (force u w k j) = V.valuation (force u w k i) := ek.symm
  -- Triangle gaps gives all three w-gaps equal.
  have g1 := triangle_gaps h.E.swap h.ij h.ik h.jk e₁ eji
  have g2 := triangle_gaps h.E.swap h.ik h.ij h.jk.symm eik ek
  have g3 := triangle_gaps h.E.swap h.ij.symm h.jk h.ik eji e₁
  have g4 := triangle_gaps h.E.swap h.jk h.ij.symm h.ik.symm eji.symm eki
  have hw_ij_ik : V.valuation (w i - w j) = V.valuation (w i - w k) := le_antisymm g2 g1
  have hw_jk_ij : V.valuation (w j - w k) = V.valuation (w i - w j) := by
    rw [V.valuation.map_sub_swap (w j) (w i)] at g3 g4
    exact le_antisymm g3 g4
  have hw_ki : V.valuation (w k - w i) = V.valuation (w j - w k) := by
    rw [V.valuation.map_sub_swap (w k) (w i), ← hw_ij_ik, hw_jk_ij]
  have hw_ij : V.valuation (w i - w j) = V.valuation (w j - w k) := hw_jk_ij.symm
  have ep : 0 < V.valuation (w j - w k) := Cancellation.gap_pos h.E.swap V h.jk
  have dp : 0 < V.valuation (z j - z k) := Cancellation.gap_pos h.E V h.jk
  have up : 0 < V.valuation (u j k) := Cancellation.inverse_pos h.E V h.jk
  have u3_eq : ∀ {a b : I}, V.valuation (force u w a b) = V.valuation (force u w j k) →
      V.valuation (w a - w b) = V.valuation (w j - w k) →
      V.valuation (u a b) = V.valuation (u j k) := by
    intro a b hf hw
    rw [force, force, map_mul, map_mul, map_pow, map_pow, hw] at hf
    have hpow := mul_right_cancel₀ ep.ne' hf
    exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp hpow
  have hu_ki : V.valuation (u k i) = V.valuation (u j k) :=
    u3_eq (by rw [force_flip h.E.swap V i k, ← e₁, e₂]) hw_ki
  have hu_ij : V.valuation (u i j) = V.valuation (u j k) := u3_eq e₂.symm hw_ij
  have met_jk := Cancellation.metric h.E V h.jk
  have met_ki := Cancellation.metric h.E V h.ik.symm
  have met_ij := Cancellation.metric h.E V h.ij
  rw [hu_ki, hw_ki] at met_ki
  rw [hu_ij, hw_ij] at met_ij
  have hz_eq : ∀ {d : V.ValueGroup},
      V.valuation (u j k) ^ 2 * d * V.valuation (w j - w k) = 1 →
      d = V.valuation (z j - z k) := by
    intro d hd
    have h1 := hd.trans met_jk.symm
    have h2 := mul_right_cancel₀ ep.ne' h1
    exact mul_left_cancel₀ (pow_ne_zero 2 up.ne') h2
  exact ⟨up, ep, dp, hu_ki, hu_ij, hw_ki, hw_ij, hz_eq met_ki, hz_eq met_ij, met_jk⟩

/-- Key exact residue relations: both `D = (z_j - z_k)/(z_k - z_i)` and
`v = (w_j - w_k)/(w_k - w_i)` lift to `ℂ` via `baseMap hv`, satisfy `dPoly` and
`cyclicPoly` with `B₁ = m_j m_k`, `B₂ = m_k m_i`, `B₃ = m_i m_j`, and obey
`v₀ = (m_j / m_i)² / D₀³`. -/
theorem residue_lifts (h : CancellingTriple μ c V u z w i j k) :
    let dRatio := (z j - z k) / (z k - z i)
    let pRatio := (w j - w k) / (w k - w i)
    ∃ (D₀ v₀ : ℂ),
      dRatio ∈ V ∧ pRatio ∈ V ∧
      Lead V dRatio D₀ ∧ Lead V pRatio v₀ ∧
      residue V ⟨dRatio, by
        have hs := h.scales
        exact (V.valuation_le_one_iff _).mp (by
          rw [V.valuation.map_div, hs.2.2.2.2.2.2.2.1, div_self hs.2.2.1.ne'])⟩ = baseMap h.hv D₀ ∧
      residue V ⟨pRatio, by
        have hs := h.scales
        exact (V.valuation_le_one_iff _).mp (by
          rw [V.valuation.map_div, hs.2.2.2.2.2.1, div_self hs.2.1.ne'])⟩ = baseMap h.hv v₀ ∧
      dPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) D₀ = 0 ∧
      cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 ∧
      v₀ = ((mass μ j / mass μ i : ℝ) : ℂ) ^ 2 / D₀ ^ 3 := by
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
  have huki_ne : u k i ≠ 0 := V.valuation.pos_iff.mp (hup.trans_eq hu_ki.symm)
  have hwki_ne : w k - w i ≠ 0 := V.valuation.pos_iff.mp (hep.trans_eq hw_ki.symm)
  have hzki_ne : z k - z i ≠ 0 := V.valuation.pos_iff.mp (hdp.trans_eq hz_ki.symm)
  -- Normalized quantities in V.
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
  -- Residue variables.
  let U₁ := residue V u₁
  let U₃ := residue V u₃
  let D₁ := residue V d₁
  let D₃ := residue V d₃
  let P₁ := residue V p₁
  let P₃ := residue V p₃
  let m₁ := residue V M₁
  let m₂ := residue V M₂
  let m₃ := residue V M₃
  have hm₁_eq : m₁ = baseMap h.hv (mass μ i : ℂ) := rfl
  have hm₂_eq : m₂ = baseMap h.hv (mass μ j : ℂ) := rfl
  have hm₃_eq : m₃ = baseMap h.hv (mass μ k : ℂ) := rfl
  have hm₁_ne : m₁ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr (mass_pos_of_pos h.hm i).ne')
  have hm₂_ne : m₂ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr (mass_pos_of_pos h.hm j).ne')
  have hm₃_ne : m₃ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr (mass_pos_of_pos h.hm k).ne')
  -- Nonvanishing of residues (all have valuation 1).
  have hunit_res : ∀ (x : V), V.valuation (x : K) = 1 → residue V x ≠ 0 := fun x hx h0 =>
    ((res_zero x).mp h0).ne hx
  have hD₁_ne : D₁ ≠ 0 := hunit_res d₁ (by show V.valuation ((z j - z k) / (z k - z i)) = 1; rw [V.valuation.map_div, hz_ki, div_self hdp.ne'])
  have hD₃_ne : D₃ ≠ 0 := hunit_res d₃ (by show V.valuation ((z i - z j) / (z k - z i)) = 1; rw [V.valuation.map_div, hz_ij, hz_ki, div_self hdp.ne'])
  have hP₁_ne : P₁ ≠ 0 := hunit_res p₁ (by show V.valuation ((w j - w k) / (w k - w i)) = 1; rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  have hU₁_ne : U₁ ≠ 0 := hunit_res u₁ (by show V.valuation (u j k / u k i) = 1; rw [V.valuation.map_div, hu_ki, div_self hup.ne'])
  have hU₃_ne : U₃ ≠ 0 := hunit_res u₃ (by show V.valuation (u i j / u k i) = 1; rw [V.valuation.map_div, hu_ij, hu_ki, div_self hup.ne'])
  -- Linear closure: d₁ + 1 + d₃ = 0 and p₁ + 1 + p₃ = 0.
  have hD_sum : D₁ + 1 + D₃ = 0 := by
    have hV : d₁ + 1 + d₃ = 0 := Subtype.ext (by
      change (z j - z k) / (z k - z i) + 1 + (z i - z j) / (z k - z i) = 0
      field_simp; ring)
    simpa only [map_add, map_one, map_zero] using congrArg (residue V) hV
  have hP_sum : P₁ + 1 + P₃ = 0 := by
    have hV : p₁ + 1 + p₃ = 0 := Subtype.ext (by
      change (w j - w k) / (w k - w i) + 1 + (w i - w j) / (w k - w i) = 0
      field_simp; ring)
    simpa only [map_add, map_one, map_zero] using congrArg (residue V) hV
  -- Metric equations in ResidueField V: U₁² D₁ P₁ = 1, U₃² D₃ P₃ = 1.
  have hmet₁ : U₁ ^ 2 * D₁ * P₁ = 1 := by
    have hV : u₁ ^ 2 * d₁ * p₁ = 1 := Subtype.ext (by
      change (u j k / u k i) ^ 2 * ((z j - z k) / (z k - z i)) * ((w j - w k) / (w k - w i)) = 1
      rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
        h.E.dist j k h.jk, h.E.dist k i h.ik.symm, div_one])
    simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV
  have hmet₃ : U₃ ^ 2 * D₃ * P₃ = 1 := by
    have hV : u₃ ^ 2 * d₃ * p₃ = 1 := Subtype.ext (by
      change (u i j / u k i) ^ 2 * ((z i - z j) / (z k - z i)) * ((w i - w j) / (w k - w i)) = 1
      rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
        h.E.dist i j h.ij, h.E.dist k i h.ik.symm, div_one])
    simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV
  -- w-force cancellations in ResidueField V.
  have hF_scale : V.valuation (u k i ^ 3 * (w k - w i)) = V.valuation (force u w j k) := by
    rw [force, map_mul, map_mul, map_pow, map_pow, hu_ki, hw_ki]
  have hF_pos : 0 < V.valuation (force u w j k) := by
    rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep
  have hci : m₂ * U₃ ^ 3 * P₃ = m₃ := by
    have hV : residue V (M₂ * u₃ ^ 3 * p₃ - M₃) = 0 := by
      rw [res_zero]
      change V.valuation (m μ j * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) - m μ k) < 1
      have hrewrite : m μ j * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) - m μ k =
          (m μ j * force u w i j + m μ k * force u w i k) / (u k i ^ 3 * (w k - w i)) := by
        unfold force; rw [h.E.symm i k]; field_simp; ring
      rw [hrewrite, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
      have e := h.cancel_i
      rw [← h.force_eq.1, max_self, ← h.force_eq.2] at e
      exact e
    simp only [map_sub, map_mul, map_pow] at hV
    exact sub_eq_zero.mp hV
  have hcj : m₃ * U₁ ^ 3 * P₁ = m₁ * U₃ ^ 3 * P₃ := by
    have hV : residue V (M₃ * u₁ ^ 3 * p₁ - M₁ * u₃ ^ 3 * p₃) = 0 := by
      rw [res_zero]
      change V.valuation (m μ k * (u j k / u k i) ^ 3 * ((w j - w k) / (w k - w i)) -
        m μ i * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i))) < 1
      have hrewrite : m μ k * (u j k / u k i) ^ 3 * ((w j - w k) / (w k - w i)) -
          m μ i * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) =
          (m μ k * force u w j k + m μ i * force u w j i) / (u k i ^ 3 * (w k - w i)) := by
        unfold force; rw [h.E.symm j i]; field_simp; ring
      rw [hrewrite, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
      have e := h.cancel_j
      rw [force_flip h.E.swap V i j, h.force_eq.2, max_self] at e
      rwa [h.force_eq.2]
    simp only [map_sub, map_mul, map_pow] at hV
    exact sub_eq_zero.mp hV
  let B₁ := mass μ j * mass μ k
  let B₂ := mass μ k * mass μ i
  let B₃ := mass μ i * mass μ j
  let b₁ : ResidueField V := m₂ * m₃
  let b₂ : ResidueField V := m₃ * m₁
  let b₃ : ResidueField V := m₁ * m₂
  have hB₁_eq : b₁ * U₁ ^ 3 * P₁ = b₂ := by
    calc b₁ * U₁ ^ 3 * P₁ = m₂ * (m₃ * U₁ ^ 3 * P₁) := by ring
      _ = m₂ * (m₁ * U₃ ^ 3 * P₃) := by rw [hcj]
      _ = m₁ * (m₂ * U₃ ^ 3 * P₃) := by ring
      _ = m₁ * m₃ := by rw [hci]
      _ = b₂ := by ring
  have hB₃_eq : b₃ * U₃ ^ 3 * P₃ = b₂ := by
    calc b₃ * U₃ ^ 3 * P₃ = m₁ * (m₂ * U₃ ^ 3 * P₃) := by ring
      _ = m₁ * m₃ := by rw [hci]
      _ = b₂ := by ring
  have hb₁_ne : b₁ ≠ 0 := mul_ne_zero hm₂_ne hm₃_ne
  have hb₂_ne : b₂ ≠ 0 := mul_ne_zero hm₃_ne hm₁_ne
  have hb₃_ne : b₃ ≠ 0 := mul_ne_zero hm₁_ne hm₂_ne
  -- From hmet₁ and hB₁_eq: b₁ * U₁ = b₂ * D₁, and b₃ * U₃ = b₂ * D₃.
  have hU₁D₁ : b₁ * U₁ = b₂ * D₁ := by
    have : b₁ * U₁ * (U₁ ^ 2 * D₁ * P₁) = b₁ * U₁ := by rw [hmet₁, mul_one]
    linear_combination D₁ * hB₁_eq - this
  have hU₃D₃ : b₃ * U₃ = b₂ * D₃ := by
    have : b₃ * U₃ * (U₃ ^ 2 * D₃ * P₃) = b₃ * U₃ := by rw [hmet₃, mul_one]
    linear_combination D₃ * hB₃_eq - this
  -- Hence P₁ = b₁² / (b₂² * D₁³) and P₃ = b₃² / (b₂² * D₃³).
  have hP₁_rel : b₂ ^ 2 * D₁ ^ 3 * P₁ = b₁ ^ 2 := by
    have : (b₂ * D₁) ^ 2 * (b₁ * U₁ ^ 3 * P₁) = (b₁ * U₁) ^ 2 * (b₁ * U₁ ^ 3 * P₁) := by rw [hU₁D₁]
    have hmul : U₁ ^ 2 * (b₂ ^ 2 * D₁ ^ 3 * P₁) = U₁ ^ 2 * b₁ ^ 2 := by
      calc U₁ ^ 2 * (b₂ ^ 2 * D₁ ^ 3 * P₁)
          = (b₂ * D₁) ^ 2 * (U₁ ^ 2 * D₁ * P₁) := by ring
        _ = (b₂ * D₁) ^ 2 := by rw [hmet₁, mul_one]
        _ = (b₁ * U₁) ^ 2 := by rw [← hU₁D₁]
        _ = U₁ ^ 2 * b₁ ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hU₁_ne) hmul
  have hP₃_rel : b₂ ^ 2 * D₃ ^ 3 * P₃ = b₃ ^ 2 := by
    have hmul : U₃ ^ 2 * (b₂ ^ 2 * D₃ ^ 3 * P₃) = U₃ ^ 2 * b₃ ^ 2 := by
      calc U₃ ^ 2 * (b₂ ^ 2 * D₃ ^ 3 * P₃)
          = (b₂ * D₃) ^ 2 * (U₃ ^ 2 * D₃ * P₃) := by ring
        _ = (b₂ * D₃) ^ 2 := by rw [hmet₃, mul_one]
        _ = (b₃ * U₃) ^ 2 := by rw [← hU₃D₃]
        _ = U₃ ^ 2 * b₃ ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hU₃_ne) hmul
  -- Substitute P₁ + 1 + P₃ = 0 and D₃ = -(D₁ + 1) to get dPolyR B₁ B₂ B₃ D₁ = 0!
  have hd_zero : (dPolyR B₁ B₂ B₃).eval₂ ((baseMap h.hv).comp Complex.ofRealHom) D₁ = 0 := by
    rw [dPolyR_eval₂_eq]
    have hmap : ∀ (x y : I), ((baseMap h.hv).comp Complex.ofRealHom) (mass μ x * mass μ y) =
        baseMap h.hv (mass μ x : ℂ) * baseMap h.hv (mass μ y : ℂ) := fun x y => by
      simp [map_mul]
    rw [show B₁ = mass μ j * mass μ k from rfl, show B₂ = mass μ k * mass μ i from rfl,
      show B₃ = mass μ i * mass μ j from rfl, hmap, hmap, hmap, ← hm₁_eq, ← hm₂_eq, ← hm₃_eq]
    change b₂ ^ 2 * D₁ ^ 3 * (D₁ + 1) ^ 3 + b₁ ^ 2 * (D₁ + 1) ^ 3 - b₃ ^ 2 * D₁ ^ 3 = 0
    have hD₃_eq : D₃ = -(D₁ + 1) := by linear_combination hD_sum
    have hD₃3 : D₃ ^ 3 = -(D₁ + 1) ^ 3 := by rw [hD₃_eq]; ring
    calc b₂ ^ 2 * D₁ ^ 3 * (D₁ + 1) ^ 3 + b₁ ^ 2 * (D₁ + 1) ^ 3 - b₃ ^ 2 * D₁ ^ 3
        = b₂ ^ 2 * D₁ ^ 3 * (D₁ + 1) ^ 3 + (b₂ ^ 2 * D₁ ^ 3 * P₁) * (D₁ + 1) ^ 3 -
            (b₂ ^ 2 * D₃ ^ 3 * P₃) * D₁ ^ 3 := by rw [hP₁_rel, hP₃_rel]
      _ = b₂ ^ 2 * D₁ ^ 3 * (D₁ + 1) ^ 3 * (P₁ + 1 + P₃) := by rw [hD₃3]; ring
      _ = 0 := by rw [hP_sum, mul_zero]
  have hB₁_pos : 0 < B₁ := mul_pos (mass_pos_of_pos h.hm j) (mass_pos_of_pos h.hm k)
  have hB₂_pos : 0 < B₂ := mul_pos (mass_pos_of_pos h.hm k) (mass_pos_of_pos h.hm i)
  have hB₃_pos : 0 < B₃ := mul_pos (mass_pos_of_pos h.hm i) (mass_pos_of_pos h.hm j)
  obtain ⟨D₀, hDD₀, hD₀_root⟩ :=
    mem_baseMap_of_eval₂_real_eq_zero h.hv (dPolyR_ne_zero hB₂_pos.ne') hd_zero
  have hD₀_poly : dPoly B₁ B₂ B₃ D₀ = 0 := by
    rw [dPolyR_eval₂_eq] at hD₀_root; exact hD₀_root
  let v₀ : ℂ := ((mass μ j / mass μ i : ℝ) : ℂ) ^ 2 / D₀ ^ 3
  have hv₀_eq : v₀ = ((B₁ / B₂ : ℝ) : ℂ) ^ 2 / D₀ ^ 3 := by
    unfold v₀ B₁ B₂
    have hk_ne : mass μ k ≠ 0 := (mass_pos_of_pos h.hm k).ne'
    have hfrac : mass μ j * mass μ k / (mass μ k * mass μ i) = mass μ j / mass μ i := by
      field_simp
    rw [hfrac]
  have hD₀_ne : D₀ ≠ 0 := (dPoly_ne_zero_neg_one hB₁_pos hB₂_pos hB₃_pos hD₀_poly).1
  have hP₁_eq : P₁ = baseMap h.hv v₀ := by
    have hdenom : b₂ ^ 2 * D₁ ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb₂_ne) (pow_ne_zero 3 hD₁_ne)
    apply mul_left_cancel₀ hdenom
    rw [hP₁_rel, hDD₀]
    rw [show b₁ ^ 2 = baseMap h.hv ((mass μ j * mass μ k : ℝ) ^ 2) by
      simp only [b₁, hm₂_eq, hm₃_eq]; push_cast; rw [map_pow, map_mul]]
    have : b₂ ^ 2 * baseMap h.hv D₀ ^ 3 * baseMap h.hv v₀ =
        baseMap h.hv (((mass μ k * mass μ i : ℝ) ^ 2 : ℂ) * D₀ ^ 3 * v₀) := by
      simp only [b₂, hm₁_eq, hm₃_eq]; push_cast; simp only [map_mul, map_pow]
    rw [this]
    congr 1
    unfold v₀
    have hmi_ne : (mass μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos_of_pos h.hm i).ne'
    push_cast; field_simp
  have hv₀_poly : cyclicPoly B₁ B₂ B₃ v₀ = 0 := by
    rw [hv₀_eq]; exact dPoly_to_cyclicPoly hB₁_pos hB₂_pos hB₃_pos hD₀_poly
  refine ⟨D₀, v₀, d₁.property, p₁.property,
    lead_of_residue_eq_baseMap h.hv hDD₀, lead_of_residue_eq_baseMap h.hv hP₁_eq,
    hDD₀, hP₁_eq, hD₀_poly, hv₀_poly, rfl⟩

/-- §2 noncollinearity + argument exclusion + light norm bound for a cancelling triple
drawn from `(1, 1, 1, 1, 1, μ)` with `1 ≤ μ`. -/
theorem noncollinear_triple (h : CancellingTriple μ c V u z w i j k) (hμ : 1 ≤ μ) :
    ∃ (D₀ v₀ : ℂ),
      Lead V ((z j - z k) / (z k - z i)) D₀ ∧
      Lead V ((w j - w k) / (w k - w i)) v₀ ∧
      D₀.im ≠ 0 ∧ v₀.im ≠ 0 ∧
      dPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) D₀ = 0 ∧
      cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 ∧
      (i ≠ 5 ∧ j ≠ 5 → ArgOutsideSixth v₀ ∧ 1 ≤ ‖v₀ - 2‖ ∧
        (1 + μ) / 2 ≤ ‖v₀ - ((1 + μ : ℝ) : ℂ)‖) ∧
      (i ≠ 5 ∧ j ≠ 5 ∧ k ≠ 5 → ‖v₀‖ ≤ 6) := by
  obtain ⟨D₀, v₀, _, _, hLd, hLp, _, _, hDp, hvp, hv_def⟩ := h.residue_lifts
  have hmi : 0 < mass μ i := mass_pos_of_pos h.hm i
  have hmj : 0 < mass μ j := mass_pos_of_pos h.hm j
  have hmk : 0 < mass μ k := mass_pos_of_pos h.hm k
  have hB₁ : 0 < mass μ j * mass μ k := mul_pos hmj hmk
  have hB₂ : 0 < mass μ k * mass μ i := mul_pos hmk hmi
  have hB₃ : 0 < mass μ i * mass μ j := mul_pos hmi hmj
  have hmt := triple_masses_five_equal hμ h.ij h.ik h.jk
  have hBt : (mass μ j * mass μ k = mass μ k * mass μ i ∧ mass μ i * mass μ j ≤ mass μ j * mass μ k) ∨
      (mass μ k * mass μ i = mass μ i * mass μ j ∧ mass μ j * mass μ k ≤ mass μ k * mass μ i) ∨
      (mass μ i * mass μ j = mass μ j * mass μ k ∧ mass μ k * mass μ i ≤ mass μ i * mass μ j) := by
    rcases hmt with ⟨e, le⟩ | ⟨e, le⟩ | ⟨e, le⟩
    · exact .inl ⟨by rw [e]; ring, by nlinarith⟩
    · exact .inr (.inl ⟨by rw [e]; ring, by nlinarith⟩)
    · exact .inr (.inr ⟨by rw [e]; ring, by nlinarith⟩)
  have hDim : D₀.im ≠ 0 := dPoly_im_ne_zero_of_triple hB₁ hB₂ hB₃ hBt hDp
  have hvim : v₀.im ≠ 0 := cyclicPoly_im_ne_zero_of_triple hB₁ hB₂ hB₃ hBt hvp
  refine ⟨D₀, v₀, hLd, hLp, hDim, hvim, hDp, hvp, ?_, ?_⟩
  · rintro ⟨hi5, hj5⟩
    have emi : mass μ i = 1 := by unfold mass; simp [show i.val < 5 by have := i.isLt; have : i.val ≠ 5 := fun e => hi5 (Fin.ext e); omega]
    have emj : mass μ j = 1 := by unfold mass; simp [show j.val < 5 by have := j.isLt; have : j.val ≠ 5 := fun e => hj5 (Fin.ext e); omega]
    have hmk1 : 1 ≤ mass μ k := by unfold mass; split_ifs <;> linarith
    have heq : mass μ j * mass μ k = mass μ k * mass μ i := by rw [emi, emj]; ring
    have hle : mass μ i * mass μ j ≤ mass μ j * mass μ k := by rw [emi, emj]; linarith
    have harg := cyclicPoly_arg_outside_sixth hB₁ heq hB₃ hle hvp
    exact ⟨harg, cyclicPoly_dist_two_ge_one hB₁ heq hB₃ hle hvp,
      transverse_heavy_F_bound h.hm harg⟩
  · rintro ⟨hi5, hj5, hk5⟩
    have emi : mass μ i = 1 := by unfold mass; simp [show i.val < 5 by have := i.isLt; have : i.val ≠ 5 := fun e => hi5 (Fin.ext e); omega]
    have emj : mass μ j = 1 := by unfold mass; simp [show j.val < 5 by have := j.isLt; have : j.val ≠ 5 := fun e => hj5 (Fin.ext e); omega]
    have emk : mass μ k = 1 := by unfold mass; simp [show k.val < 5 by have := k.isLt; have : k.val ≠ 5 := fun e => hk5 (Fin.ext e); omega]
    rw [emi, emj, emk, one_mul] at hvp
    exact cyclicPoly_light_norm_le_six one_pos hvp

/-- Alias exposing the §2 cyclic `w`-gap ratio directly in `ℂ` via `baseMap`. -/
theorem cyclic_ratio_in_C (h : CancellingTriple μ c V u z w i j k) :
    ∃ (hp : (w j - w k) / (w k - w i) ∈ V) (v₀ : ℂ),
      residue V ⟨(w j - w k) / (w k - w i), hp⟩ = baseMap h.hv v₀ ∧
      Lead V ((w j - w k) / (w k - w i)) v₀ ∧
      cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 := by
  obtain ⟨_, v₀, _, hp, _, hLp, _, hres, _, hvp, _⟩ := h.residue_lifts
  exact ⟨hp, v₀, hres, hLp, hvp⟩

/-- Net internal `z`-force at vertex `a` from partners `b, c`. -/
def zNet (μ : ℝ) (u : Edges) (z : Point) (a b c : I) : K :=
  m μ b * force u z a b + m μ c * force u z a c

/-- §2 noncancellation: at NO vertex of a cancelling triple from `(1,1,1,1,1,μ)`
with `1 ≤ μ` can the leading internal `z`-forces cancel below `U₀^3 * d₀`. -/
theorem triple_z_noncancel (h : CancellingTriple μ c V u z w i j k) (hμ : 1 ≤ μ) :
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
  obtain ⟨hn1, hn2, hn3⟩ := dPoly_no_fourth_prop hmi hmj hmk
    (triple_masses_five_equal hμ h.ij h.ik h.jk) hD₀_poly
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

/-- §2 proportionality of leading mass-weighted net internal `z`-forces:
`(m_i g_i, m_j g_j, m_k g_k)` is a nonzero scalar multiple of the opposite cyclic
`w`-gaps `(w_j - w_k, w_k - w_i, w_i - w_j)` in `ResidueField V`, all three nonzero,
and NO two are in real ratio. -/
theorem triple_z_forces_prop (h : CancellingTriple μ c V u z w i j k) (hμ : 1 ≤ μ) :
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
  have hznc := h.triple_z_noncancel hμ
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
  obtain ⟨_, v₀, _, hLp, _, hvim, _, hvp, _, _⟩ := h.noncollinear_triple hμ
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
#print axioms Six.Radial.cyclicPoly_arg_outside_sixth
#print axioms Six.Radial.cyclicPoly_im_ne_zero_of_triple
#print axioms Six.Radial.cyclicPoly_light_norm_le_six
#print axioms Six.Radial.transverse_intersection_bound
#print axioms Six.Radial.transverse_heavy_F_bound
#print axioms Six.Radial.transverse_heavy_F_ratio
#print axioms Six.Radial.transverse_light_bound
#print axioms Six.Radial.CancellingTriple.cyclic_ratio_in_C
#print axioms Six.Radial.CancellingTriple.noncollinear_triple
#print axioms Six.Radial.CancellingTriple.triple_z_noncancel
#print axioms Six.Radial.CancellingTriple.triple_z_forces_prop

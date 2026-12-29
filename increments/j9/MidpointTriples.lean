import MidpointEstimate
import LightLtQuarterTriangle
import ZeroLargeActive
/-! Algebraic triple classification and zero-coordinate large-active exclusion at the midpoint
mass `μ = 1/4` (Jandhyala §§20, 22, 24).

At `μ = 1/4`:
1. Every `CancellingTriple (1/4) c V u z w i j k` is EITHER:
   - noncancelling in `z` (all three `zNet` valuations equal `U₀^3 * d₀`) AND noncollinear
     (`v₀.im ≠ 0`), with full proportionality of leading mass-weighted `zNet`s to opposite
     cyclic `w`-gaps; OR
   - an exact midpoint triple `IsMidpointTriple V z w x y` with `{i, j, k} = {x, y, 5}`,
     where body `5` (mass `1/4`) is the leading midpoint in BOTH `w` and `z`.
2. Any set `U` of cardinality `≥ 4` with `∀ p ∈ U, V(z p) < a` and pairwise `w`-gap `b` is
   impossible at `μ = 1/4` as well (`zero_large_active_quarter_impossible`), using
   `MidpointEstimate.midpoint_zNet_bound` transposed on `(w, z)`. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

/-! ### Part 1: Midpoint triple predicate and symmetries -/

/-- Exact leading midpoint triple with ordinary endpoints `i, j` and special midpoint `5`
(mass `1/4`) in both `w` and `z` projections. -/
def IsMidpointTriple (V : ValuationSubring K) (z w : Point) (i j : I) : Prop :=
  i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 ∧
  Lead V ((w i - w 5) / (w i - w j)) (1 / 2) ∧
  Lead V ((z i - z 5) / (z i - z j)) (1 / 2)

lemma IsMidpointTriple.swap_zw {V : ValuationSubring K} {z w : Point} {i j : I}
    (h : IsMidpointTriple V z w i j) : IsMidpointTriple V w z i j :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

private lemma lead_one_sub_half {V : ValuationSubring K} {x : K}
    (h : Lead V x (1 / 2)) : Lead V (1 - x) (1 / 2) := by
  change V.valuation ((1 - x) - constC (1 / 2 : ℂ)) < 1
  have hrew : (1 - x) - constC (1 / 2 : ℂ) = -(x - constC (1 / 2 : ℂ)) := by
    have h1 : (1 : K) = constC (1 : ℂ) := rfl
    have h2 : constC (1 : ℂ) - constC (1 / 2 : ℂ) = constC (1 / 2 : ℂ) := by
      rw [← map_sub]; congr 1; norm_num
    linear_combination h1 + h2
  rw [hrew, V.valuation.map_neg]; exact h

lemma IsMidpointTriple.swap_ij {V : ValuationSubring K} {z w : Point} {i j : I}
    (h : IsMidpointTriple V z w i j) (hw : w i - w j ≠ 0) (hz : z i - z j ≠ 0) :
    IsMidpointTriple V z w j i := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_, ?_⟩
  · have heq : (w j - w 5) / (w j - w i) = 1 - (w i - w 5) / (w i - w j) := by
      have hji : w j - w i ≠ 0 := fun e => hw (by linear_combination -e)
      field_simp [hw, hji]; ring
    rw [heq]; exact lead_one_sub_half h.2.2.2.1
  · have heq : (z j - z 5) / (z j - z i) = 1 - (z i - z 5) / (z i - z j) := by
      have hji : z j - z i ≠ 0 := fun e => hz (by linear_combination -e)
      field_simp [hz, hji]; ring
    rw [heq]; exact lead_one_sub_half h.2.2.2.2

private lemma lead_half_of_ratio_one {V : ValuationSubring K} (hv : underC V)
    {x : Point} {i j : I} (hxij : x i - x j ≠ 0) (hx5i : x 5 - x i ≠ 0)
    (hL : Lead V ((x j - x 5) / (x 5 - x i)) 1) :
    Lead V ((x i - x 5) / (x i - x j)) (1 / 2) := by
  set r : K := (x j - x 5) / (x 5 - x i)
  have hr1 : V.valuation (r - 1) < 1 := by
    simpa only [Lead, map_one] using hL
  have h2_val : V.valuation (2 : K) = 1 := by
    rw [← map_ofNat constC 2]; exact const_unit hv 2 (by norm_num)
  have hrp1_val : V.valuation (r + 1) = 1 := by
    have hadd : r + 1 = 2 + (r - 1) := by ring
    rw [hadd, V.valuation.map_add_eq_of_lt_left (hr1.trans_eq h2_val.symm), h2_val]
  have hrp1_ne : r + 1 ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hrp1_val.symm)
  have h2_ne : (2 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq h2_val.symm)
  have hfrac : (x i - x 5) / (x i - x j) = (r + 1)⁻¹ := by
    have h1 : r + 1 = (x j - x i) / (x 5 - x i) := by
      dsimp only [r]; field_simp [hx5i]; ring
    rw [h1, inv_div]
    have hji : x j - x i ≠ 0 := fun e => hxij (by linear_combination -e)
    field_simp [hxij, hji]; ring
  change V.valuation ((x i - x 5) / (x i - x j) - constC (1 / 2 : ℂ)) < 1
  have hhalf : constC (1 / 2 : ℂ) = (2 : K)⁻¹ := by
    have : constC (1 / 2 : ℂ) * (2 : K) = 1 := by
      rw [← map_ofNat constC 2, ← map_mul]; norm_num
    exact eq_inv_of_mul_eq_one_left this
  rw [hfrac, hhalf]
  have hrew : (r + 1)⁻¹ - (2 : K)⁻¹ = -(r - 1) / (2 * (r + 1)) := by
    field_simp [hrp1_ne, h2_ne]; ring
  rw [hrew, V.valuation.map_div, V.valuation.map_neg, map_mul, h2_val, hrp1_val, mul_one, div_one]
  exact hr1

lemma CancellingTriple.rotate {μ c : ℝ} {V : ValuationSubring K} {u : Edges} {z w : Point}
    {i j k : I} (h : CancellingTriple μ c V u z w i j k) :
    CancellingTriple μ c V u z w j k i := by
  refine ⟨h.hm, h.hv, h.E, h.jk, h.ij.symm, h.ik.symm, h.cancel_j, ?_⟩
  have hck := h.cancel_k
  have heq := h.force_eq
  rw [show V.valuation (force u w j k) = max (V.valuation (force u w k i)) (V.valuation (force u w k j)) by
    rw [force_flip h.E.swap V i k, force_flip h.E.swap V j k, ← heq.1, ← heq.2, max_self]] at hck
  exact hck

/-! ### Part 2: Exact `μ = 1/4` polynomial roots (`dPoly` and `cyclicPoly`) -/

/-- At `(1, 1, 1/4)`, the ONLY root of `dPoly (1/4) (1/4) 1 w = 0` where any of the three
4th-power cancellation conditions holds is `w = 1` (the exact midpoint). -/
lemma dPoly_quarter_fourth_or_one {w : ℂ} (hw : dPoly (1 / 4) (1 / 4) 1 w = 0)
    (h4 : w ^ 4 = 1 ∨ (1 / 4 : ℂ) ^ 2 * (w + 1) ^ 4 = 1 ∨ w ^ 4 = (1 / 4 : ℂ) ^ 2 * (w + 1) ^ 4) :
    w = 1 := by
  have hb : (0 : ℝ) < 1 / 4 := by norm_num
  have ha : (0 : ℝ) < 1 := one_pos
  have hno_neg1_i : ∀ {u : ℂ}, dPoly (1 / 4) (1 / 4) 1 u = 0 → u ^ 4 = 1 → u = 1 := by
    intro u hu hu4
    obtain ⟨hun, hup⟩ := dPoly_ne_zero_neg_one hb hb ha hu
    have hf : (u - 1) * (u + 1) * (u ^ 2 + 1) = 0 := by linear_combination hu4
    rcases mul_eq_zero.mp hf with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · exact sub_eq_zero.mp h11
      · exact (hup h12).elim
    · exfalso
      have hu2 : u ^ 2 = -1 := eq_neg_of_add_eq_zero_left h2
      have hu3 : u ^ 3 = -u := by linear_combination u * hu2
      unfold dPoly at hu
      rw [hu3] at hu
      have hstep : ((1 / 4 : ℝ) : ℂ) ^ 2 * ((-u + 1) * (u + 1) ^ 3) - (1 : ℂ) ^ 2 * (-u) = 0 := by
        rw [Complex.ofReal_one] at hu; linear_combination hu
      have hmid : (-u + 1) * (u + 1) ^ 3 = 4 * u := by
        calc (-u + 1) * (u + 1) ^ 3 = (1 - u ^ 2) * (u ^ 2 + 2 * u + 1) := by ring
          _ = (1 - (-1)) * (-1 + 2 * u + 1) := by rw [hu2]
          _ = 4 * u := by ring
      rw [hmid] at hstep
      have hlin : ((5 / 4 : ℝ) : ℂ) * u = 0 := by push_cast at hstep ⊢; linear_combination hstep
      exact hun ((mul_eq_zero.mp hlin).resolve_left (by norm_num))
  have hcase2 : ∀ {u : ℂ}, dPoly (1 / 4) (1 / 4) 1 u = 0 →
      (1 / 4 : ℂ) ^ 2 * (u + 1) ^ 4 = 1 → u = 1 := by
    intro u hu hq
    have hfac : ((u + 1) - 2) * ((u + 1) ^ 2 - 2 * (u + 1) + 2) = 0 := by
      unfold dPoly at hu
      have hq' : ((1 / 4 : ℝ) : ℂ) ^ 2 * (u + 1) ^ 4 = 1 := by push_cast; exact hq
      have hstep : (u + 1) ^ 2 - 3 * (u + 1) + 3 - u ^ 3 = 0 := by
        rw [Complex.ofReal_one] at hu; linear_combination hu - (u ^ 2 - u + 1) * hq'
      linear_combination -hstep
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linear_combination h1
    · have hu2 : u ^ 2 = -1 := by linear_combination h2
      exact hno_neg1_i hu (by linear_combination (u ^ 2 - 1) * hu2)
  rcases h4 with h1 | h2 | h3
  · exact hno_neg1_i hw h1
  · exact hcase2 hw h2
  · obtain ⟨wn, _⟩ := dPoly_ne_zero_neg_one hb hb ha hw
    have hinv := dPoly_inv_symm wn hw
    have hq : (1 / 4 : ℂ) ^ 2 * (w⁻¹ + 1) ^ 4 = 1 := by
      have h1 : (1 / 4 : ℂ) ^ 2 * (w⁻¹ + 1) ^ 4 = (1 / 4 : ℂ) ^ 2 * (w + 1) ^ 4 / w ^ 4 := by
        field_simp [wn]; ring
      rw [h1, div_eq_one_iff_eq (pow_ne_zero 4 wn)]
      exact h3.symm
    have hwinv := hcase2 hinv hq
    simpa using congrArg Inv.inv hwinv

/-- At `μ = 1/4`, the ONLY real root of `cyclicPoly (1/4) (1/4) 1 v = 0` is `v = 1`. -/
lemma cyclicPoly_quarter_real_eq_one {v : ℂ} (hp : cyclicPoly (1 / 4) (1 / 4) 1 v = 0)
    (hvim : v.im = 0) : v = 1 := by
  obtain ⟨s, hs, hv, heq⟩ := cyclicPoly_special_real_root_char (by norm_num : (0 : ℝ) < 1 / 4) hp hvim
  set u : ℝ := s + s⁻¹
  have hu2 : 2 ≤ u := by
    have hsq : 0 ≤ (s - 1) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
    have hrew : u - 2 = (s - 1) ^ 2 / s := by dsimp only [u]; field_simp [hs.ne']; ring
    linarith
  have hpoly : (u - 2) * (u ^ 2 + 5 * u + 10) = 0 := by
    have h16 : (u - 1) * (u + 2) ^ 2 = 16 := by
      simpa only [u, show (1 : ℝ) / (1 / 4 : ℝ) ^ 2 = 16 by norm_num] using heq
    nlinarith only [h16]
  have hpos : 0 < u ^ 2 + 5 * u + 10 := by nlinarith only [hu2]
  have hu_eq : u = 2 := by nlinarith only [hpoly, hpos]
  have hs_eq : s = 1 := by
    have h0 : (s - 1) ^ 2 = 0 := by
      have : (s - 1) ^ 2 / s = 0 := by
        have hrew : u - 2 = (s - 1) ^ 2 / s := by dsimp only [u]; field_simp [hs.ne']; ring
        linarith
      exact (div_eq_zero_iff.mp this).resolve_right hs.ne'
    nlinarith only [h0]
  rw [hv, hs_eq]; norm_num

private lemma dPoly_quarter_cube_one_eq_one {D : ℂ} (hD : dPoly (1 / 4) (1 / 4) 1 D = 0)
    (hD3 : D ^ 3 = 1) : D = 1 := by
  have hf : (D - 1) * (D ^ 2 + D + 1) = 0 := by linear_combination hD3
  rcases mul_eq_zero.mp hf with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    unfold dPoly at hD
    have hDp1 : (D + 1) ^ 3 = -1 := by
      have h1 : D + 1 = -D ^ 2 := by linear_combination h2
      rw [h1]; linear_combination -D ^ 3 * hD3 - hD3
    rw [hD3, hDp1] at hD
    norm_num at hD

/-! ### Part 3: Full dichotomy for `CancellingTriple (1/4)` -/

namespace CancellingTriple

private lemma quarter_zNet_eq_of_dPoly_ne {c : ℝ} {z w : Point} {u : Edges}
    {V : ValuationSubring K} {i j k : I}
    (h : CancellingTriple (1 / 4) c V u z w i j k)
    {D₀ : ℂ} (hDD₀ : residue V ⟨(z j - z k) / (z k - z i), by
      have hs := h.scales
      exact (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, hs.2.2.2.2.2.2.2.1, div_self hs.2.2.1.ne'])⟩ = baseMap h.hv D₀)
    (hn1 : (mass (1 / 4) k : ℂ) ^ 2 * (D₀ + 1) ^ 4 ≠ (mass (1 / 4) j : ℂ) ^ 2)
    (hn2 : (mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4 ≠ (mass (1 / 4) k : ℂ) ^ 2 * (D₀ + 1) ^ 4)
    (hn3 : (mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4 ≠ (mass (1 / 4) j : ℂ) ^ 2) :
    let U₀ := V.valuation (u j k)
    let d₀ := V.valuation (z j - z k)
    V.valuation (zNet (1 / 4) u z i j k) = U₀ ^ 3 * d₀ ∧
    V.valuation (zNet (1 / 4) u z j k i) = U₀ ^ 3 * d₀ ∧
    V.valuation (zNet (1 / 4) u z k i j) = U₀ ^ 3 * d₀ := by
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
  have hmi : 0 < mass (1 / 4) i := mass_pos_of_pos h.hm i
  have hmj : 0 < mass (1 / 4) j := mass_pos_of_pos h.hm j
  have hmk : 0 < mass (1 / 4) k := mass_pos_of_pos h.hm k
  let mkV (x : K) (hx : V.valuation x ≤ 1) : V := ⟨x, (V.valuation_le_one_iff _).mp hx⟩
  let u₁ : V := mkV (u j k / u k i) (by rw [V.valuation.map_div, hu_ki, div_self hup.ne'])
  let u₃ : V := mkV (u i j / u k i) (by rw [V.valuation.map_div, hu_ij, hu_ki, div_self hup.ne'])
  let d₁ : V := mkV ((z j - z k) / (z k - z i)) (by rw [V.valuation.map_div, hz_ki, div_self hdp.ne'])
  let d₃ : V := mkV ((z i - z j) / (z k - z i)) (by rw [V.valuation.map_div, hz_ij, hz_ki, div_self hdp.ne'])
  let p₁ : V := mkV ((w j - w k) / (w k - w i)) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  let p₃ : V := mkV ((w i - w j) / (w k - w i)) (by rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
  let M₁ : V := ⟨m (1 / 4) i, h.hv _⟩
  let M₂ : V := ⟨m (1 / 4) j, h.hv _⟩
  let M₃ : V := ⟨m (1 / 4) k, h.hv _⟩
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
      have h1 := h.E.dist j k h.jk; have h2 := h.E.dist k i h.ik.symm
      field_simp; linear_combination h1 - h2)
    simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV
  have hmet₃ : residue V u₃ ^ 2 * residue V d₃ * residue V p₃ = 1 := by
    have hV : u₃ ^ 2 * d₃ * p₃ = 1 := Subtype.ext (by
      change (u i j / u k i) ^ 2 * ((z i - z j) / (z k - z i)) * ((w i - w j) / (w k - w i)) = 1
      have h1 := h.E.dist i j h.ij; have h2 := h.E.dist k i h.ik.symm
      field_simp; linear_combination h1 - h2)
    simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV
  have hci : residue V (M₂ * u₃ ^ 3 * p₃ - M₃) = 0 := by
    rw [res_zero]
    change V.valuation (m (1 / 4) j * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) - m (1 / 4) k) < 1
    have hrew : m (1 / 4) j * (u i j / u k i) ^ 3 * ((w i - w j) / (w k - w i)) - m (1 / 4) k =
        (m (1 / 4) j * force u w i j + m (1 / 4) k * force u w i k) / (u k i ^ 3 * (w k - w i)) := by
      unfold force; rw [h.E.symm i k]; field_simp; ring
    rw [hrew, V.valuation.map_div, hF_scale, div_lt_one₀ (by rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep)]
    have he := h.force_eq
    simpa only [he.1, he.2, max_self] using h.cancel_i
  have hck : residue V (M₁ - M₂ * u₁ ^ 3 * p₁) = 0 := by
    rw [res_zero]
    change V.valuation (m (1 / 4) i - m (1 / 4) j * (u j k / u k i) ^ 3 * ((w j - w k) / (w k - w i))) < 1
    have hrew : m (1 / 4) i - m (1 / 4) j * (u j k / u k i) ^ 3 * ((w j - w k) / (w k - w i)) =
        (m (1 / 4) i * force u w k i + m (1 / 4) j * force u w k j) / (u k i ^ 3 * (w k - w i)) := by
      unfold force; rw [h.E.symm k j]; field_simp; ring
    rw [hrew, V.valuation.map_div, hF_scale, div_lt_one₀ (by rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep)]
    exact h.cancel_k
  have hU₁_rel : residue V M₂ * residue V u₁ = residue V M₁ * residue V d₁ := by
    have h1 : residue V M₁ = residue V M₂ * residue V u₁ ^ 3 * residue V p₁ :=
      sub_eq_zero.mp (by simpa only [map_sub, map_mul, map_pow] using hck)
    calc residue V M₂ * residue V u₁
        = residue V M₂ * residue V u₁ * (residue V u₁ ^ 2 * residue V d₁ * residue V p₁) := by
            rw [hmet₁, mul_one]
      _ = (residue V M₂ * residue V u₁ ^ 3 * residue V p₁) * residue V d₁ := by ring
      _ = residue V M₁ * residue V d₁ := by rw [← h1]
  have hU₃_rel : residue V M₂ * residue V u₃ = residue V M₃ * residue V d₃ := by
    have h1 : residue V M₃ = residue V M₂ * residue V u₃ ^ 3 * residue V p₃ :=
      (sub_eq_zero.mp (by simpa only [map_sub, map_mul, map_pow] using hci)).symm
    calc residue V M₂ * residue V u₃
        = residue V M₂ * residue V u₃ * (residue V u₃ ^ 2 * residue V d₃ * residue V p₃) := by
            rw [hmet₃, mul_one]
      _ = (residue V M₂ * residue V u₃ ^ 3 * residue V p₃) * residue V d₃ := by ring
      _ = residue V M₃ * residue V d₃ := by rw [← h1]
  have hm₁c : (mass (1 / 4) i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmi.ne'
  have hm₂c : (mass (1 / 4) j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmj.ne'
  have hm₃c : (mass (1 / 4) k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmk.ne'
  have hm₂_ne : residue V M₂ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr hm₂c
  have hU₁_eq : residue V u₁ = baseMap h.hv ((mass (1 / 4) i : ℂ) * D₀ / (mass (1 / 4) j : ℂ)) := by
    apply mul_left_cancel₀ hm₂_ne
    rw [hU₁_rel, hD₁_eq]
    change baseMap h.hv (mass (1 / 4) i : ℂ) * baseMap h.hv D₀ =
      baseMap h.hv (mass (1 / 4) j : ℂ) * baseMap h.hv ((mass (1 / 4) i : ℂ) * D₀ / (mass (1 / 4) j : ℂ))
    rw [← map_mul, ← map_mul]; congr 1; field_simp
  have hU₃_eq : residue V u₃ = baseMap h.hv ((mass (1 / 4) k : ℂ) * (-(D₀ + 1)) / (mass (1 / 4) j : ℂ)) := by
    apply mul_left_cancel₀ hm₂_ne
    rw [hU₃_rel, hD₃_eq]
    change baseMap h.hv (mass (1 / 4) k : ℂ) * baseMap h.hv (-(D₀ + 1)) =
      baseMap h.hv (mass (1 / 4) j : ℂ) * baseMap h.hv ((mass (1 / 4) k : ℂ) * (-(D₀ + 1)) / (mass (1 / 4) j : ℂ))
    rw [← map_mul, ← map_mul]; congr 1; field_simp
  have hval_of_res_ne : ∀ (x : V), residue V x ≠ 0 → V.valuation (x : K) = 1 := fun x hx =>
    le_antisymm ((V.valuation_le_one_iff _).mpr x.property)
      (le_of_not_gt fun hlt => hx ((res_zero x).mpr hlt))
  refine ⟨?_, ?_, ?_⟩
  · have hres_ne : residue V (M₂ * u₃ ^ 3 * d₃ - M₃) ≠ 0 := by
      simp only [map_sub, map_mul, map_pow, hU₃_eq, hD₃_eq]
      change baseMap h.hv (mass (1 / 4) j : ℂ) *
          baseMap h.hv ((mass (1 / 4) k : ℂ) * (-(D₀ + 1)) / (mass (1 / 4) j : ℂ)) ^ 3 *
          baseMap h.hv (-(D₀ + 1)) - baseMap h.hv (mass (1 / 4) k : ℂ) ≠ 0
      intro h0
      have hC : baseMap h.hv ((mass (1 / 4) k : ℂ) * ((mass (1 / 4) k : ℂ) ^ 2 * (D₀ + 1) ^ 4 - (mass (1 / 4) j : ℂ) ^ 2)) = 0 := by
        have hLHS : baseMap h.hv ((mass (1 / 4) k : ℂ) * ((mass (1 / 4) k : ℂ) ^ 2 * (D₀ + 1) ^ 4 - (mass (1 / 4) j : ℂ) ^ 2)) =
            baseMap h.hv (mass (1 / 4) j : ℂ) ^ 2 * (baseMap h.hv (mass (1 / 4) j : ℂ) *
              baseMap h.hv ((mass (1 / 4) k : ℂ) * (-(D₀ + 1)) / (mass (1 / 4) j : ℂ)) ^ 3 *
              baseMap h.hv (-(D₀ + 1)) - baseMap h.hv (mass (1 / 4) k : ℂ)) := by
          simp only [← map_pow, ← map_mul, ← map_sub]; congr 1; field_simp
        rw [hLHS, h0, mul_zero]
      have hC0 := (baseMap h.hv).injective (hC.trans (map_zero _).symm)
      exact hn1 (sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left hm₃c))
    have h1 := hval_of_res_ne (M₂ * u₃ ^ 3 * d₃ - M₃) hres_ne
    have hrewrite : ((M₂ * u₃ ^ 3 * d₃ - M₃ : V) : K) =
        zNet (1 / 4) u z i j k / (u k i ^ 3 * (z k - z i)) := by
      change m (1 / 4) j * (u i j / u k i) ^ 3 * ((z i - z j) / (z k - z i)) - m (1 / 4) k =
        (m (1 / 4) j * force u z i j + m (1 / 4) k * force u z i k) / (u k i ^ 3 * (z k - z i))
      unfold force; rw [h.E.symm i k]; field_simp; ring
    rw [hrewrite, V.valuation.map_div, hZ_scale, div_eq_one_iff_eq hZ_pos.ne'] at h1
    exact h1
  · have hres_ne : residue V (M₃ * u₁ ^ 3 * d₁ - M₁ * u₃ ^ 3 * d₃) ≠ 0 := by
      simp only [map_sub, map_mul, map_pow, hU₁_eq, hD₁_eq, hU₃_eq, hD₃_eq]
      change baseMap h.hv (mass (1 / 4) k : ℂ) *
          baseMap h.hv ((mass (1 / 4) i : ℂ) * D₀ / (mass (1 / 4) j : ℂ)) ^ 3 * baseMap h.hv D₀ -
          baseMap h.hv (mass (1 / 4) i : ℂ) *
          baseMap h.hv ((mass (1 / 4) k : ℂ) * (-(D₀ + 1)) / (mass (1 / 4) j : ℂ)) ^ 3 *
          baseMap h.hv (-(D₀ + 1)) ≠ 0
      intro h0
      have hC : baseMap h.hv ((mass (1 / 4) i : ℂ) * (mass (1 / 4) k : ℂ) *
          ((mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4 - (mass (1 / 4) k : ℂ) ^ 2 * (D₀ + 1) ^ 4)) = 0 := by
        have hLHS : baseMap h.hv ((mass (1 / 4) i : ℂ) * (mass (1 / 4) k : ℂ) *
            ((mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4 - (mass (1 / 4) k : ℂ) ^ 2 * (D₀ + 1) ^ 4)) =
            baseMap h.hv (mass (1 / 4) j : ℂ) ^ 3 * (baseMap h.hv (mass (1 / 4) k : ℂ) *
              baseMap h.hv ((mass (1 / 4) i : ℂ) * D₀ / (mass (1 / 4) j : ℂ)) ^ 3 * baseMap h.hv D₀ -
              baseMap h.hv (mass (1 / 4) i : ℂ) *
              baseMap h.hv ((mass (1 / 4) k : ℂ) * (-(D₀ + 1)) / (mass (1 / 4) j : ℂ)) ^ 3 *
              baseMap h.hv (-(D₀ + 1))) := by
          simp only [← map_pow, ← map_mul, ← map_sub]; congr 1; field_simp
        rw [hLHS, h0, mul_zero]
      have hC0 := (baseMap h.hv).injective (hC.trans (map_zero _).symm)
      exact hn2 (sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left (mul_ne_zero hm₁c hm₃c)))
    have h1 := hval_of_res_ne (M₃ * u₁ ^ 3 * d₁ - M₁ * u₃ ^ 3 * d₃) hres_ne
    have hrewrite : ((M₃ * u₁ ^ 3 * d₁ - M₁ * u₃ ^ 3 * d₃ : V) : K) =
        zNet (1 / 4) u z j k i / (u k i ^ 3 * (z k - z i)) := by
      change m (1 / 4) k * (u j k / u k i) ^ 3 * ((z j - z k) / (z k - z i)) -
          m (1 / 4) i * (u i j / u k i) ^ 3 * ((z i - z j) / (z k - z i)) =
        (m (1 / 4) k * force u z j k + m (1 / 4) i * force u z j i) / (u k i ^ 3 * (z k - z i))
      unfold force; rw [h.E.symm j i]; field_simp; ring
    rw [hrewrite, V.valuation.map_div, hZ_scale, div_eq_one_iff_eq hZ_pos.ne'] at h1
    exact h1
  · have hres_ne : residue V (M₁ - M₂ * u₁ ^ 3 * d₁) ≠ 0 := by
      simp only [map_sub, map_mul, map_pow, hU₁_eq, hD₁_eq]
      change baseMap h.hv (mass (1 / 4) i : ℂ) -
          baseMap h.hv (mass (1 / 4) j : ℂ) *
          baseMap h.hv ((mass (1 / 4) i : ℂ) * D₀ / (mass (1 / 4) j : ℂ)) ^ 3 * baseMap h.hv D₀ ≠ 0
      intro h0
      have hC : baseMap h.hv ((mass (1 / 4) i : ℂ) *
          ((mass (1 / 4) j : ℂ) ^ 2 - (mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4)) = 0 := by
        have hLHS : baseMap h.hv ((mass (1 / 4) i : ℂ) *
            ((mass (1 / 4) j : ℂ) ^ 2 - (mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4)) =
            baseMap h.hv (mass (1 / 4) j : ℂ) ^ 2 * (baseMap h.hv (mass (1 / 4) i : ℂ) -
              baseMap h.hv (mass (1 / 4) j : ℂ) *
              baseMap h.hv ((mass (1 / 4) i : ℂ) * D₀ / (mass (1 / 4) j : ℂ)) ^ 3 *
              baseMap h.hv D₀) := by
          simp only [← map_pow, ← map_mul, ← map_sub]; congr 1; field_simp
        rw [hLHS, h0, mul_zero]
      have hC0 := (baseMap h.hv).injective (hC.trans (map_zero _).symm)
      exact hn3 (sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left hm₁c)).symm
    have h1 := hval_of_res_ne (M₁ - M₂ * u₁ ^ 3 * d₁) hres_ne
    have hrewrite : ((M₁ - M₂ * u₁ ^ 3 * d₁ : V) : K) =
        zNet (1 / 4) u z k i j / (u k i ^ 3 * (z k - z i)) := by
      change m (1 / 4) i - m (1 / 4) j * (u j k / u k i) ^ 3 * ((z j - z k) / (z k - z i)) =
        (m (1 / 4) i * force u z k i + m (1 / 4) j * force u z k j) / (u k i ^ 3 * (z k - z i))
      unfold force; rw [h.E.symm k j]; field_simp; ring
    rw [hrewrite, V.valuation.map_div, hZ_scale, div_eq_one_iff_eq hZ_pos.ne'] at h1
    exact h1

private lemma quarter_dichotomy_k5 {c : ℝ} {z w : Point} {u : Edges}
    {V : ValuationSubring K} {i j : I}
    (h : CancellingTriple (1 / 4) c V u z w i j 5) :
    (let U₀ := V.valuation (u j 5)
     let d₀ := V.valuation (z j - z 5)
     (V.valuation (zNet (1 / 4) u z i j 5) = U₀ ^ 3 * d₀ ∧
      V.valuation (zNet (1 / 4) u z j 5 i) = U₀ ^ 3 * d₀ ∧
      V.valuation (zNet (1 / 4) u z 5 i j) = U₀ ^ 3 * d₀) ∧
     ∃ v₀ : ℂ, Lead V ((w j - w 5) / (w 5 - w i)) v₀ ∧ v₀.im ≠ 0 ∧
       cyclicPoly (mass (1 / 4) j * mass (1 / 4) 5) (mass (1 / 4) 5 * mass (1 / 4) i)
         (mass (1 / 4) i * mass (1 / 4) j) v₀ = 0) ∨
    IsMidpointTriple V z w i j := by
  obtain ⟨D₀, v₀, _, _, hLd, hLp, hDD₀, _, hDp, hvp, hv_def⟩ := h.residue_lifts
  have hmi : mass (1 / 4) i = 1 := ordinary (1 / 4) h.ik
  have hmj : mass (1 / 4) j = 1 := ordinary (1 / 4) h.jk
  have hm5 : mass (1 / 4) 5 = 1 / 4 := Disk.last_mass (1 / 4)
  have hDp' : dPoly (1 / 4) (1 / 4) 1 D₀ = 0 := by
    simpa only [hmi, hmj, hm5, one_mul, mul_one] using hDp
  have hvp' : cyclicPoly (1 / 4) (1 / 4) 1 v₀ = 0 := by
    simpa only [hmi, hmj, hm5, one_mul, mul_one] using hvp
  have hv_eq : v₀ = 1 / D₀ ^ 3 := by
    simpa only [hmi, hmj, div_one, Complex.ofReal_one, one_pow] using hv_def
  by_cases hD1 : D₀ = 1
  · right
    have hv1 : v₀ = 1 := by rw [hv_eq, hD1]; norm_num
    have hs := h.scales
    have hwij_ne : w i - w j ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.2.1.symm)
    have hw5i_ne : w 5 - w i ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.1.symm)
    have hzij_ne : z i - z j ≠ 0 := V.valuation.pos_iff.mp (hs.2.2.1.trans_eq hs.2.2.2.2.2.2.2.2.1.symm)
    have hz5i_ne : z 5 - z i ≠ 0 := V.valuation.pos_iff.mp (hs.2.2.1.trans_eq hs.2.2.2.2.2.2.2.1.symm)
    exact ⟨h.ij, h.ik, h.jk,
      lead_half_of_ratio_one h.hv hwij_ne hw5i_ne (hv1 ▸ hLp),
      lead_half_of_ratio_one h.hv hzij_ne hz5i_ne (hD1 ▸ hLd)⟩
  · left
    have hne1 : (mass (1 / 4) 5 : ℂ) ^ 2 * (D₀ + 1) ^ 4 ≠ (mass (1 / 4) j : ℂ) ^ 2 := by
      intro heq; rw [hm5, hmj] at heq; push_cast at heq
      exact hD1 (dPoly_quarter_fourth_or_one hDp' (.inr (.inl (by simpa only [one_pow] using heq))))
    have hne2 : (mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4 ≠ (mass (1 / 4) 5 : ℂ) ^ 2 * (D₀ + 1) ^ 4 := by
      intro heq; rw [hmi, hm5] at heq; push_cast at heq
      exact hD1 (dPoly_quarter_fourth_or_one hDp' (.inr (.inr (by simpa only [one_pow, one_mul] using heq))))
    have hne3 : (mass (1 / 4) i : ℂ) ^ 2 * D₀ ^ 4 ≠ (mass (1 / 4) j : ℂ) ^ 2 := by
      intro heq; rw [hmi, hmj] at heq; push_cast at heq
      exact hD1 (dPoly_quarter_fourth_or_one hDp' (.inl (by simpa only [one_pow, one_mul] using heq)))
    have hznc := quarter_zNet_eq_of_dPoly_ne h hDD₀ hne1 hne2 hne3
    have hvim : v₀.im ≠ 0 := by
      intro h0
      have hv1 := cyclicPoly_quarter_real_eq_one hvp' h0
      have hD3 : D₀ ^ 3 = 1 := by
        rw [hv1] at hv_eq
        obtain ⟨Dn, _⟩ := dPoly_ne_zero_neg_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) one_pos hDp'
        have h1 := (eq_div_iff (pow_ne_zero 3 Dn)).mp hv_eq
        linear_combination h1
      exact hD1 (dPoly_quarter_cube_one_eq_one hDp' hD3)
    exact ⟨hznc, v₀, hLp, hvim, hvp⟩

private lemma im_ne_zero_of_rot {V : ValuationSubring K} (hv : underC V)
    {w : Point} {i j k : I} {v₀ v₁ : ℂ}
    (_hwjk : w j - w k ≠ 0) (hwki : w k - w i ≠ 0) (hwij : w i - w j ≠ 0)
    (heq : V.valuation (w j - w k) = V.valuation (w k - w i))
    (heq2 : V.valuation (w i - w j) = V.valuation (w k - w i))
    (hL0 : Lead V ((w j - w k) / (w k - w i)) v₀)
    (hL1 : Lead V ((w k - w i) / (w i - w j)) v₁)
    (hv1_im : v₁.im ≠ 0) : v₀.im ≠ 0 := by
  intro hv0_im
  have hrel : (w j - w k) / (w k - w i) * ((w k - w i) / (w i - w j)) +
      (w k - w i) / (w i - w j) + 1 = 0 := by
    field_simp [hwki, hwij]; ring
  have hv0_le : V.valuation ((w j - w k) / (w k - w i)) ≤ 1 := by
    rw [V.valuation.map_div, heq, div_self (V.valuation.pos_iff.mpr hwki).ne']
  have hv1_le : V.valuation ((w k - w i) / (w i - w j)) ≤ 1 := by
    rw [V.valuation.map_div, heq2, div_self (V.valuation.pos_iff.mpr hwki).ne']
  have hsum : V.valuation (constC (v₀ * v₁ + v₁ + 1)) < 1 := by
    have hrew : constC (v₀ * v₁ + v₁ + 1) =
        -((w j - w k) / (w k - w i) - constC v₀) * ((w k - w i) / (w i - w j)) -
        constC v₀ * ((w k - w i) / (w i - w j) - constC v₁) -
        ((w k - w i) / (w i - w j) - constC v₁) := by
      simp only [map_add, map_mul, map_one]; linear_combination hrel
    rw [hrew]
    refine V.valuation.map_sub_lt (V.valuation.map_sub_lt ?_ ?_) hL1
    · rw [map_mul, V.valuation.map_neg]
      exact (mul_le_of_le_one_right zero_le hv1_le).trans_lt hL0
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr (hv v₀))).trans_lt hL1
  have hzero : v₀ * v₁ + v₁ + 1 = 0 := by
    by_contra hne
    exact hsum.ne (const_unit hv _ hne)
  have hreal : (v₀ + 1) * v₁ = -1 := by linear_combination hzero
  have hv0p1_ne : v₀ + 1 ≠ 0 := fun e => by rw [e, zero_mul] at hreal; norm_num at hreal
  have hv1_eq : v₁ = -(v₀ + 1)⁻¹ := by
    rw [eq_neg_iff_add_eq_zero]
    apply mul_left_cancel₀ hv0p1_ne
    rw [mul_add, mul_inv_cancel₀ hv0p1_ne, mul_zero]; linear_combination hzero
  have hv0r : v₀ = (v₀.re : ℂ) := Complex.ext rfl hv0_im
  rw [hv1_eq, hv0r] at hv1_im
  have : (-(((v₀.re : ℂ) + 1)⁻¹)).im = 0 := by
    rw [show -(((v₀.re : ℂ) + 1)⁻¹) = ((-(v₀.re + 1)⁻¹ : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_im _
  exact hv1_im this

/-- Exact dichotomy for ANY cancelling triple at `μ = 1/4`:
either it is noncancelling in `z` AND noncollinear (`v₀.im ≠ 0`), or it is an exact midpoint
triple containing body `5`. -/
theorem quarter_noncancel_or_midpoint {c : ℝ} {z w : Point} {u : Edges}
    {V : ValuationSubring K} {i j k : I}
    (h : CancellingTriple (1 / 4) c V u z w i j k) :
    (let U₀ := V.valuation (u j k)
     let d₀ := V.valuation (z j - z k)
     (V.valuation (zNet (1 / 4) u z i j k) = U₀ ^ 3 * d₀ ∧
      V.valuation (zNet (1 / 4) u z j k i) = U₀ ^ 3 * d₀ ∧
      V.valuation (zNet (1 / 4) u z k i j) = U₀ ^ 3 * d₀) ∧
     ∃ v₀ : ℂ, Lead V ((w j - w k) / (w k - w i)) v₀ ∧ v₀.im ≠ 0 ∧
       cyclicPoly (mass (1 / 4) j * mass (1 / 4) k) (mass (1 / 4) k * mass (1 / 4) i)
         (mass (1 / 4) i * mass (1 / 4) j) v₀ = 0) ∨
    ∃ x y : I, ({i, j, k} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V z w x y := by
  have hs := h.scales
  have hwjk_ne : w j - w k ≠ 0 := V.valuation.pos_iff.mp hs.2.1
  have hwki_ne : w k - w i ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.1.symm)
  have hwij_ne : w i - w j ≠ 0 := V.valuation.pos_iff.mp (hs.2.1.trans_eq hs.2.2.2.2.2.2.1.symm)
  by_cases hk5 : k = 5
  · subst hk5
    rcases quarter_dichotomy_k5 h with hok | hmid
    · exact .inl hok
    · exact .inr ⟨i, j, rfl, hmid⟩
  by_cases hj5 : j = 5
  · subst hj5
    have h2 := h.rotate.rotate
    rcases quarter_dichotomy_k5 h2 with ⟨hznc2, v₂, hLv₂, hv₂_im, _⟩ | hmid
    · left
      obtain ⟨_, v₀, _, _, _, hLp₀, _, _, _, hvp₀, _⟩ := h.residue_lifts
      obtain ⟨_, v₁, _, _, _, hLp₁, _, _, _, _, _⟩ := h.rotate.residue_lifts
      have hv₁_im : v₁.im ≠ 0 := im_ne_zero_of_rot h.hv hwki_ne hwij_ne hwjk_ne
        (by rw [hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1]) (by rw [hs.2.2.2.2.2.2.1]) hLp₁ hLv₂ hv₂_im
      have hv₀_im : v₀.im ≠ 0 := im_ne_zero_of_rot h.hv hwjk_ne hwki_ne hwij_ne
        hs.2.2.2.2.2.1.symm (hs.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.1.symm) hLp₀ hLp₁ hv₁_im
      have hsc : V.valuation (u i 5) ^ 3 * V.valuation (z i - z 5) =
          V.valuation (u 5 k) ^ 3 * V.valuation (z 5 - z k) := by
        rw [hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1]
      exact ⟨⟨hznc2.2.1.trans hsc, hznc2.2.2.trans hsc, hznc2.1.trans hsc⟩, v₀, hLp₀, hv₀_im, hvp₀⟩
    · exact .inr ⟨k, i, by ext t; simp [or_comm, or_left_comm], hmid⟩
  by_cases hi5 : i = 5
  · subst hi5
    have h1 := h.rotate
    rcases quarter_dichotomy_k5 h1 with ⟨hznc1, v₁, hLv₁, hv₁_im, _⟩ | hmid
    · left
      obtain ⟨_, v₀, _, _, _, hLp₀, _, _, _, hvp₀, _⟩ := h.residue_lifts
      have hv₀_im : v₀.im ≠ 0 := im_ne_zero_of_rot h.hv hwjk_ne hwki_ne hwij_ne
        hs.2.2.2.2.2.1.symm (hs.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.1.symm) hLp₀ hLv₁ hv₁_im
      have hsc : V.valuation (u k 5) ^ 3 * V.valuation (z k - z 5) =
          V.valuation (u j k) ^ 3 * V.valuation (z j - z k) := by
        rw [hs.2.2.2.1, hs.2.2.2.2.2.2.2.1]
      exact ⟨⟨hznc1.2.2.trans hsc, hznc1.1.trans hsc, hznc1.2.1.trans hsc⟩, v₀, hLp₀, hv₀_im, hvp₀⟩
    · exact .inr ⟨j, k, by ext t; simp [or_comm, or_assoc], hmid⟩
  · -- All three bodies are ordinary (`mass = 1`): identical to `μ > 1/4`!
    left
    obtain ⟨D₀, v₀, _, _, _, hLp, hDD₀, _, hDp, hvp, _⟩ := h.residue_lifts
    have hmi : mass (1 / 4) i = 1 := ordinary (1 / 4) hi5
    have hmj : mass (1 / 4) j = 1 := ordinary (1 / 4) hj5
    have hmk : mass (1 / 4) k = 1 := ordinary (1 / 4) hk5
    have ht : (mass (1 / 4) i = mass (1 / 4) j ∧ mass (1 / 4) i ≠ 4 * mass (1 / 4) k) ∨
        (mass (1 / 4) j = mass (1 / 4) k ∧ mass (1 / 4) j ≠ 4 * mass (1 / 4) i) ∨
        (mass (1 / 4) k = mass (1 / 4) i ∧ mass (1 / 4) k ≠ 4 * mass (1 / 4) j) := by
      left; rw [hmi, hmj, hmk]; norm_num
    obtain ⟨hn1, hn2, hn3⟩ := dPoly_no_fourth_prop_ne_quarter
      (mass_pos_of_pos h.hm i) (mass_pos_of_pos h.hm j) (mass_pos_of_pos h.hm k) ht hDp
    have hznc := quarter_zNet_eq_of_dPoly_ne h hDD₀ hn1 hn2 hn3
    have hvp1 : cyclicPoly 1 1 1 v₀ = 0 := by simpa only [hmi, hmj, hmk, one_mul] using hvp
    have hvim : v₀.im ≠ 0 := cyclicPoly_im_ne_zero_of_no_real_dPoly one_pos one_pos one_pos
      (fun D hD => dPoly_im_ne_zero_of_gt_quarter_triple one_pos one_pos one_pos
        (.inl ⟨rfl, by norm_num⟩) hD) hvp1
    exact ⟨hznc, v₀, hLp, hvim, hvp⟩

end CancellingTriple

/-! ### Part 4: Zero-coordinate large active group exclusion at `μ = 1/4` -/

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b : V.ValueGroup}

private lemma u_lt_one_of_gaps_q (E : Equations (1 / 4) c u z w) (hab : 1 < a * b)
    {p q : I} (hz : V.valuation (z p - z q) = a) (hw : V.valuation (w p - w q) = b) :
    V.valuation (u p q) < 1 := by
  have ne : p ≠ q := by
    intro h; subst h; rw [sub_self, map_zero] at hz
    exact ((zero_lt_one.trans hab).ne' (by rw [← hz, zero_mul]))
  have met := Cancellation.metric E V ne
  rw [hz, hw] at met
  by_contra! hge
  have h1 : 1 * (a * b) ≤ V.valuation (u p q) ^ 2 * a * b := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_le_pow₀ hge) (zero_lt_one.trans hab).le
  rw [one_mul, met] at h1
  exact hab.not_ge h1

private lemma force_z_lt_of_u_lt_q {p q : I} (ap : 0 < a)
    (hz : V.valuation (z p - z q) = a) (hu : V.valuation (u p q) < 1) :
    V.valuation (force u z p q) < a := by
  rw [force, map_mul, map_pow, hz]
  exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) ap).trans_eq (one_mul a)

private lemma force_w_lt_of_u_lt_q {p q : I} (bp : 0 < b)
    (hw : V.valuation (w p - w q) = b) (hu : V.valuation (u p q) < 1) :
    V.valuation (force u w p q) < b := by
  rw [force, map_mul, map_pow, hw]
  exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) bp).trans_eq (one_mul b)

private lemma force_w_mul_z_q (V : ValuationSubring K) (E : Equations (1 / 4) c u z w)
    {p q : I} (pq : p ≠ q) :
    V.valuation (force u w p q) * V.valuation (z p - z q) = V.valuation (u p q) := by
  have h : force u w p q * (z p - z q) = u p q := by
    unfold force; linear_combination u p q * E.dist p q pq
  simpa only [map_mul] using congrArg V.valuation h

private lemma pair_mass_unit_q (hv : underC V) (x y : I) :
    V.valuation (m (1 / 4) x + m (1 / 4) y) = 1 := by
  have hpos : 0 < mass (1 / 4) x + mass (1 / 4) y :=
    add_pos (mass_pos (by norm_num) x) (mass_pos (by norm_num) y)
  rw [← real_mass, ← real_mass, ← map_add]
  exact const_unit hv ((mass (1 / 4) x + mass (1 / 4) y : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- Kill Case 2 of `ZeroLargeActive` at `μ = 1/4` using `MidpointEstimate.midpoint_zNet_bound`
transposed on `(w, z)`. -/
private lemma zero_case2_kill_quarter (H : Window (1 / 4) c u z w V a b)
    {B C p₀ : I} {K₀ : V.ValueGroup} (hK : a * b ≤ K₀)
    (BC : B ≠ C) (Bp₀ : B ≠ p₀) (Cp₀ : C ≠ p₀)
    (hzB : V.valuation (z B) = a) (hzC : V.valuation (z C) = a)
    (hzp₀ : V.valuation (z p₀) < a)
    (hzBC : V.valuation (z B - z C) = a)
    (hzBp₀ : V.valuation (z B - z p₀) = a)
    (hzCp₀ : V.valuation (z C - z p₀) = a)
    (hpair_z : V.valuation (m (1 / 4) B * z B + m (1 / 4) C * z C) < a)
    (hother : ∀ t, t ≠ B → t ≠ C → t ≠ p₀ →
      V.valuation (force u z B t) < a ∧ V.valuation (force u z C t) < a)
    (huBp₀ : V.valuation (u B p₀) = K₀)
    (hp₀_big : b ≤ V.valuation (m (1 / 4) B * force u w B p₀ + m (1 / 4) C * force u w C p₀)) :
    False := by
  have hK1 : 1 < K₀ := H.large.trans_le hK
  have Kpos : 0 < K₀ := zero_lt_one.trans hK1
  have hKa : a < K₀ ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hK1 (by decide : 3 ≠ 0))
  have hB_le : V.valuation (CancellingTriple.zNet (1 / 4) u z B C p₀) ≤ a := by
    have hsplit : CancellingTriple.zNet (1 / 4) u z B C p₀ =
        z B - ∑ t ∈ Finset.univ.filter (fun t => t ≠ B ∧ t ≠ C ∧ t ≠ p₀), m (1 / 4) t * force u z B t := by
      have htot := H.E.left.2 B
      have hsum : ∑ t : I, m (1 / 4) t * force u z B t = z B := by
        rw [← htot]; exact Finset.sum_congr rfl fun t _ => by unfold force; ring
      have hpart : ∑ t : I, m (1 / 4) t * force u z B t =
          (∑ t ∈ ({B, C, p₀} : Finset I), m (1 / 4) t * force u z B t) +
          ∑ t ∈ Finset.univ.filter (fun t => t ≠ B ∧ t ≠ C ∧ t ≠ p₀), m (1 / 4) t * force u z B t := by
        rw [← Finset.sum_add_sum_compl ({B, C, p₀} : Finset I)]
        congr 1; apply Finset.sum_congr
        · ext t; simp
        · intro _ _; rfl
      have h3 : ∑ t ∈ ({B, C, p₀} : Finset I), m (1 / 4) t * force u z B t =
          CancellingTriple.zNet (1 / 4) u z B C p₀ := by
        rw [Finset.sum_insert (by simp [BC, Bp₀]), Finset.sum_pair Cp₀]
        simp [CancellingTriple.zNet, force]
      linear_combination hsum - hpart - h3
    rw [hsplit]
    exact V.valuation.map_sub_le hzB.le ((smallSum H.ap fun t ht => by
      have h := (Finset.mem_filter.mp ht).2
      rw [map_mul, mval H.hv H.hm, one_mul]; exact (hother t h.1 h.2.1 h.2.2).1).le)
  have hC_le : V.valuation (CancellingTriple.zNet (1 / 4) u z C p₀ B) ≤ a := by
    have hsplit : CancellingTriple.zNet (1 / 4) u z C p₀ B =
        z C - ∑ t ∈ Finset.univ.filter (fun t => t ≠ B ∧ t ≠ C ∧ t ≠ p₀), m (1 / 4) t * force u z C t := by
      have htot := H.E.left.2 C
      have hsum : ∑ t : I, m (1 / 4) t * force u z C t = z C := by
        rw [← htot]; exact Finset.sum_congr rfl fun t _ => by unfold force; ring
      have hpart : ∑ t : I, m (1 / 4) t * force u z C t =
          (∑ t ∈ ({C, p₀, B} : Finset I), m (1 / 4) t * force u z C t) +
          ∑ t ∈ Finset.univ.filter (fun t => t ≠ B ∧ t ≠ C ∧ t ≠ p₀), m (1 / 4) t * force u z C t := by
        rw [← Finset.sum_add_sum_compl ({C, p₀, B} : Finset I)]
        congr 1; apply Finset.sum_congr
        · ext t; simp [and_comm, and_left_comm]
        · intro _ _; rfl
      have h3 : ∑ t ∈ ({C, p₀, B} : Finset I), m (1 / 4) t * force u z C t =
          CancellingTriple.zNet (1 / 4) u z C p₀ B := by
        rw [Finset.sum_insert (by simp [Cp₀, BC.symm]), Finset.sum_pair Bp₀.symm]
        simp [CancellingTriple.zNet, force]
      linear_combination hsum - hpart - h3
    rw [hsplit]
    exact V.valuation.map_sub_le hzC.le ((smallSum H.ap fun t ht => by
      have h := (Finset.mem_filter.mp ht).2
      rw [map_mul, mval H.hv H.hm, one_mul]; exact (hother t h.1 h.2.1 h.2.2).2).le)
  have hB_cancel : V.valuation (m (1 / 4) C * force u z B C + m (1 / 4) p₀ * force u z B p₀) < K₀ ^ 3 * a :=
    hB_le.trans_lt hKa
  have hC_cancel : V.valuation (m (1 / 4) B * force u z C B + m (1 / 4) p₀ * force u z C p₀) < K₀ ^ 3 * a := by
    have : m (1 / 4) B * force u z C B + m (1 / 4) p₀ * force u z C p₀ =
        CancellingTriple.zNet (1 / 4) u z C p₀ B := by unfold CancellingTriple.zNet; ring
    rw [this]; exact hC_le.trans_lt hKa
  have hBp₀_val : V.valuation (m (1 / 4) p₀ * force u z B p₀) = K₀ ^ 3 * a := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, huBp₀, hzBp₀]
  have hBC_f : V.valuation (m (1 / 4) C * force u z B C) = K₀ ^ 3 * a := by
    have hsub : m (1 / 4) C * force u z B C =
        (m (1 / 4) C * force u z B C + m (1 / 4) p₀ * force u z B p₀) - m (1 / 4) p₀ * force u z B p₀ := by ring
    rw [hsub]
    exact (V.valuation.map_sub_eq_of_lt_right (hB_cancel.trans_eq hBp₀_val.symm)).trans hBp₀_val
  have huBC : V.valuation (u B C) = K₀ := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzBC] at hBC_f
    exact (pow_left_inj₀ zero_le Kpos.le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hBC_f)
  have hCB_val : V.valuation (m (1 / 4) B * force u z C B) = K₀ ^ 3 * a := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm C B, huBC,
      V.valuation.map_sub_swap, hzBC]
  have hCp₀_f : V.valuation (m (1 / 4) p₀ * force u z C p₀) = K₀ ^ 3 * a := by
    have hsub : m (1 / 4) p₀ * force u z C p₀ =
        (m (1 / 4) B * force u z C B + m (1 / 4) p₀ * force u z C p₀) - m (1 / 4) B * force u z C B := by ring
    rw [hsub]
    exact (V.valuation.map_sub_eq_of_lt_right (hC_cancel.trans_eq hCB_val.symm)).trans hCB_val
  have huCp₀ : V.valuation (u C p₀) = K₀ := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzCp₀] at hCp₀_f
    exact (pow_left_inj₀ zero_le Kpos.le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hCp₀_f)
  have hsc := triple_scalar_small H.hm H.hv H.ap hzBC hzp₀ hpair_z
  have hrule := triple_mass_rule H.E H.hm H.hv H.ap Kpos BC Bp₀ Cp₀ huBC huBp₀ huCp₀
    hzBC hzBp₀ hzCp₀ hsc hB_cancel hC_cancel
  have hp5 : p₀ = 5 := hrule.2.2.2.2
  subst hp5
  have hLp : Lead V ((z B - z 5) / (z B - z C)) (1 / 2) := by
    rw [hrule.1, hrule.2.1] at hsc
    change V.valuation ((z B - z 5) / (z B - z C) - constC (1 / 2 : ℂ)) < 1
    have h2_val : V.valuation (2 : K) = 1 := by
      rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
    have hrew : (realK (1 : ℝ) + realK (1 : ℝ)) * frac z B C 5 - realK (1 : ℝ) =
        2 * ((z B - z 5) / (z B - z C) - constC (1 / 2 : ℂ)) := by
      unfold frac
      have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
        rw [← map_ofNat constC 2, ← map_mul]; norm_num
      rw [map_one]; linear_combination hhalf
    rw [hrew, map_mul, h2_val, one_mul] at hsc
    exact hsc
  have hmid := Six.Midpoint.midpoint_zNet_bound H.E.swap H.hv BC Bp₀ Cp₀
    huBC huBp₀ huCp₀ hzBC hzBp₀ hzCp₀ hLp hKa hB_le hC_le
  have h5_sq : V.valuation (CancellingTriple.zNet (1 / 4) u w 5 B C) ^ 2 * (a ^ 3 * K₀) ≤ a := hmid.2.2
  have hnet_eq : CancellingTriple.zNet (1 / 4) u w 5 B C =
      -(m (1 / 4) B * force u w B 5 + m (1 / 4) C * force u w C 5) := by
    have L : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
    unfold CancellingTriple.zNet
    rw [L.flip 5 B, L.flip 5 C]; ring
  rw [hnet_eq, V.valuation.map_neg] at h5_sq
  have hbig_sq : b ^ 2 * (a ^ 3 * K₀) ≤ a :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H.bp.le hp₀_big 2)
      (mul_pos (pow_pos H.ap 3) Kpos).le).trans h5_sq
  have hgt_a : a < b ^ 2 * (a ^ 3 * K₀) := by
    have h1 : (1 : V.ValueGroup) < (a * b) ^ 2 * K₀ :=
      (one_lt_pow₀ H.large (by decide : 2 ≠ 0)).trans_le (le_mul_of_one_le_right zero_le hK1.le)
    calc a < ((a * b) ^ 2 * K₀) * a := lt_mul_of_one_lt_left H.ap h1
      _ = b ^ 2 * (a ^ 3 * K₀) := by
        rw [mul_pow, pow_succ a 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
  exact hgt_a.not_ge hbig_sq

/-- Zero-coordinate large active group exclusion at `μ = 1/4`:
no set `U` of cardinality `≥ 4` can have `∀ p ∈ U, V(z p) < a` and pairwise `w`-gap `b`. -/
theorem zero_large_active_quarter_impossible
    (H : Window (1 / 4) c u z w V a b) (G₂ : Global V w b)
    {U : Finset I} (hU4 : 4 ≤ U.card)
    (hw_sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b)
    (hU_low : ∀ p ∈ U, V.valuation (z p) < a) : False := by
  obtain ⟨B, hzB, hwB⟩ := H.attains
  have hB_not : B ∉ U := fun hB => (hU_low B hB).ne hzB
  have hB_compl : B ∈ Uᶜ := Finset.mem_compl.mpr hB_not
  have hcompl_card_le : Uᶜ.card ≤ 2 := by
    have hsum : U.card + Uᶜ.card = 6 := by rw [Finset.card_add_card_compl]; decide
    omega
  have hcompl_ne_one : Uᶜ.card ≠ 1 := by
    intro h1
    have hUc : Uᶜ = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB_compl, fun x hx => by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      rw [hy, Finset.mem_singleton] at hx hB_compl; exact hx.trans hB_compl.symm⟩
    have he := Finset.sum_add_sum_compl U (fun t => m (1 / 4) t * z t)
    rw [hUc, Finset.sum_singleton, H.E.left.1] at he
    have hBz : m (1 / 4) B * z B = -(∑ t ∈ U, m (1 / 4) t * z t) := eq_neg_of_add_eq_zero_right he
    have hval := congrArg V.valuation hBz
    rw [map_mul, mval H.hv H.hm, one_mul, hzB, V.valuation.map_neg] at hval
    have hsm : V.valuation (∑ t ∈ U, m (1 / 4) t * z t) < a :=
      smallSum H.ap fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hU_low t ht
    exact hsm.ne hval.symm
  have hcompl_pos : 1 ≤ Uᶜ.card := Finset.one_le_card.mpr ⟨B, hB_compl⟩
  have hcompl_two : Uᶜ.card = 2 := by omega
  obtain ⟨x, y, hxy, hUc_pair⟩ := Finset.card_eq_two.mp hcompl_two
  obtain ⟨C, BC, hUc⟩ : ∃ C, B ≠ C ∧ Uᶜ = {B, C} := by
    have hB_mem : B ∈ ({x, y} : Finset I) := hUc_pair ▸ hB_compl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB_mem
    rcases hB_mem with rfl | rfl
    · exact ⟨y, hxy, hUc_pair⟩
    · exact ⟨x, hxy.symm, by rw [hUc_pair, Finset.pair_comm]⟩
  have hC_not : C ∉ U := Finset.mem_compl.mp (by rw [hUc]; simp)
  have hmem_U : ∀ t, t ≠ B → t ≠ C → t ∈ U := fun t tB tC => by
    by_contra ht
    have htc : t ∈ Uᶜ := Finset.mem_compl.mpr ht
    rw [hUc, Finset.mem_insert, Finset.mem_singleton] at htc
    exact htc.elim tB tC
  have hpair_z : V.valuation (m (1 / 4) B * z B + m (1 / 4) C * z C) < a := by
    have he := Finset.sum_add_sum_compl U (fun t => m (1 / 4) t * z t)
    rw [hUc, Finset.sum_pair BC, H.E.left.1] at he
    rw [eq_neg_of_add_eq_zero_right he, V.valuation.map_neg]
    exact smallSum H.ap fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hU_low t ht
  have hzC : V.valuation (z C) = a := by
    have hsub : m (1 / 4) C * z C = (m (1 / 4) B * z B + m (1 / 4) C * z C) - m (1 / 4) B * z B := by ring
    have hB_val : V.valuation (m (1 / 4) B * z B) = a := by
      rw [map_mul, mval H.hv H.hm, one_mul, hzB]
    have hC_val : V.valuation (m (1 / 4) C * z C) = a := by
      rw [hsub]
      exact (V.valuation.map_sub_eq_of_lt_right (hpair_z.trans_eq hB_val.symm)).trans hB_val
    rwa [map_mul, mval H.hv H.hm, one_mul] at hC_val
  have hzBC : V.valuation (z B - z C) = a := by
    have hident : m (1 / 4) C * (z B - z C) =
        (m (1 / 4) B + m (1 / 4) C) * z B - (m (1 / 4) B * z B + m (1 / 4) C * z C) := by ring
    have hlead : V.valuation ((m (1 / 4) B + m (1 / 4) C) * z B) = a := by
      rw [map_mul, pair_mass_unit_q H.hv B C, one_mul, hzB]
    have hval : V.valuation (m (1 / 4) C * (z B - z C)) = a := by
      rw [hident]
      exact (V.valuation.map_sub_eq_of_lt_left (hpair_z.trans_eq hlead.symm)).trans hlead
    rwa [map_mul, mval H.hv H.hm, one_mul] at hval
  have hzBp : ∀ p ∈ U, V.valuation (z B - z p) = a := fun p hp =>
    (V.valuation.map_sub_eq_of_lt_left ((hU_low p hp).trans_eq hzB.symm)).trans hzB
  have hzCp : ∀ p ∈ U, V.valuation (z C - z p) = a := fun p hp =>
    (V.valuation.map_sub_eq_of_lt_left ((hU_low p hp).trans_eq hzC.symm)).trans hzC
  have hw_uniq (q : I) : ∀ p₁ ∈ U, ∀ p₂ ∈ U,
      V.valuation (w q - w p₁) < b → V.valuation (w q - w p₂) < b → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1 h2
    by_contra hne'
    have hsub : w p₁ - w p₂ = (w q - w p₂) - (w q - w p₁) := by ring
    exact (by rw [hsub]; exact V.valuation.map_sub_lt h2 h1 : V.valuation (w p₁ - w p₂) < b).ne
      (hw_sep p₁ hp₁ p₂ hp₂ hne')
  by_cases hwBC : V.valuation (w B - w C) < b
  · have hw_sum : V.valuation (m (1 / 4) B * w B + m (1 / 4) C * w C) = b := by
      have hident : m (1 / 4) B * w B + m (1 / 4) C * w C =
          (m (1 / 4) B + m (1 / 4) C) * w B - m (1 / 4) C * (w B - w C) := by ring
      have hlead : V.valuation ((m (1 / 4) B + m (1 / 4) C) * w B) = b := by
        rw [map_mul, pair_mass_unit_q H.hv B C, one_mul, hwB]
      have hrem : V.valuation (m (1 / 4) C * (w B - w C)) < b := by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact hwBC
      rw [hident]
      exact (V.valuation.map_sub_eq_of_lt_left (hrem.trans_eq hlead.symm)).trans hlead
    have hw_eq_sum : m (1 / 4) B * w B + m (1 / 4) C * w C =
        ∑ p ∈ U, m (1 / 4) p * (m (1 / 4) B * force u w B p + m (1 / 4) C * force u w C p) := by
      have hB := congrArg (m (1 / 4) B * ·) (H.E.right.2 B)
      have hC := congrArg (m (1 / 4) C * ·) (H.E.right.2 C)
      have hadd := congrArg₂ (· + ·) hB hC
      simp only [Finset.mul_sum] at hadd
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl U, hUc, Finset.sum_pair BC] at hadd
      have hcancel : (m (1 / 4) B * (m (1 / 4) B * u B B ^ 3 * (w B - w B)) +
            m (1 / 4) C * (m (1 / 4) B * u C B ^ 3 * (w C - w B))) +
          (m (1 / 4) B * (m (1 / 4) C * u B C ^ 3 * (w B - w C)) +
            m (1 / 4) C * (m (1 / 4) C * u C C ^ 3 * (w C - w C))) = 0 := by
        rw [H.E.symm C B]; ring
      rw [hcancel, add_zero] at hadd
      exact hadd.symm.trans (Finset.sum_congr rfl fun p _ => by unfold force; ring)
    have hex : ∃ p₀ ∈ U, V.valuation (w B - w p₀) < b := by
      by_contra! hall
      have hsm : V.valuation (∑ p ∈ U, m (1 / 4) p *
          (m (1 / 4) B * force u w B p + m (1 / 4) C * force u w C p)) < b := by
        apply smallSum H.bp; intro p hp
        rw [map_mul, mval H.hv H.hm, one_mul]
        have hwBp : V.valuation (w B - w p) = b :=
          le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ p)) (hall p hp)
        have hwCp : V.valuation (w C - w p) = b := by
          rw [show w C - w p = (w B - w p) - (w B - w C) by ring]
          exact (V.valuation.map_sub_eq_of_lt_left (hwBC.trans_eq hwBp.symm)).trans hwBp
        refine V.valuation.map_add_lt ?_ ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact force_w_lt_of_u_lt_q H.bp hwBp (u_lt_one_of_gaps_q H.E H.large (hzBp p hp) hwBp)
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact force_w_lt_of_u_lt_q H.bp hwCp (u_lt_one_of_gaps_q H.E H.large (hzCp p hp) hwCp)
      rw [← hw_eq_sum] at hsm; exact hsm.ne hw_sum
    obtain ⟨p₀, hp₀, hwBp₀⟩ := hex
    have Bp₀ : B ≠ p₀ := fun h => hB_not (h ▸ hp₀)
    have Cp₀ : C ≠ p₀ := fun h => hC_not (h ▸ hp₀)
    have hother : ∀ t, t ≠ B → t ≠ C → t ≠ p₀ →
        V.valuation (force u z B t) < a ∧ V.valuation (force u z C t) < a ∧
        V.valuation (force u w B t) < b ∧ V.valuation (force u w C t) < b := by
      intro t tB tC tp₀
      have htU : t ∈ U := hmem_U t tB tC
      have hwBt : V.valuation (w B - w t) = b :=
        le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ t))
          (not_lt.mp fun hlt => tp₀ (hw_uniq B t htU p₀ hp₀ hlt hwBp₀))
      have hwCt : V.valuation (w C - w t) = b := by
        rw [show w C - w t = (w B - w t) - (w B - w C) by ring]
        exact (V.valuation.map_sub_eq_of_lt_left (hwBC.trans_eq hwBt.symm)).trans hwBt
      have huBt := u_lt_one_of_gaps_q H.E H.large (hzBp t htU) hwBt
      have huCt := u_lt_one_of_gaps_q H.E H.large (hzCp t htU) hwCt
      exact ⟨force_z_lt_of_u_lt_q H.ap (hzBp t htU) huBt,
        force_z_lt_of_u_lt_q H.ap (hzCp t htU) huCt,
        force_w_lt_of_u_lt_q H.bp hwBt huBt,
        force_w_lt_of_u_lt_q H.bp hwCt huCt⟩
    have hp₀_big : b ≤ V.valuation (m (1 / 4) B * force u w B p₀ + m (1 / 4) C * force u w C p₀) := by
      by_contra! hlt
      have hsm : V.valuation (∑ p ∈ U, m (1 / 4) p *
          (m (1 / 4) B * force u w B p + m (1 / 4) C * force u w C p)) < b := by
        apply smallSum H.bp; intro p hp
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hpp : p = p₀
        · exact hpp ▸ hlt
        · have ho := hother p (fun h => hB_not (h ▸ hp)) (fun h => hC_not (h ▸ hp)) hpp
          refine V.valuation.map_add_lt ?_ ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact ho.2.2.1
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact ho.2.2.2
      rw [← hw_eq_sum] at hsm; exact hsm.ne hw_sum
    have hmax_f : b ≤ max (V.valuation (force u w B p₀)) (V.valuation (force u w C p₀)) := by
      refine hp₀_big.trans ((V.valuation.map_add _ _).trans ?_)
      rw [map_mul, mval H.hv H.hm, one_mul, map_mul, mval H.hv H.hm, one_mul]
    have hmulB := force_w_mul_z_q V H.E Bp₀; rw [hzBp p₀ hp₀] at hmulB
    have hmulC := force_w_mul_z_q V H.E Cp₀; rw [hzCp p₀ hp₀] at hmulC
    rcases le_total (V.valuation (u C p₀)) (V.valuation (u B p₀)) with hle | hle
    · have hK_ge : a * b ≤ V.valuation (u B p₀) := by
        have hfb : b ≤ V.valuation (force u w B p₀) := by
          rcases le_total (V.valuation (force u w B p₀)) (V.valuation (force u w C p₀)) with hfc | hfc
          · have h1 : V.valuation (force u w C p₀) * a ≤ V.valuation (force u w B p₀) * a := by
              rw [hmulC, hmulB]; exact hle
            rw [max_eq_right hfc] at hmax_f; exact hmax_f.trans (le_of_mul_le_mul_right h1 H.ap)
          · rwa [max_eq_left hfc] at hmax_f
        calc a * b = b * a := mul_comm a b
          _ ≤ V.valuation (force u w B p₀) * a := mul_le_mul_of_nonneg_right hfb H.ap.le
          _ = V.valuation (u B p₀) := hmulB
      exact zero_case2_kill_quarter H hK_ge BC Bp₀ Cp₀ hzB hzC (hU_low p₀ hp₀) hzBC
        (hzBp p₀ hp₀) (hzCp p₀ hp₀) hpair_z
        (fun t tB tC tp => ⟨(hother t tB tC tp).1, (hother t tB tC tp).2.1⟩) rfl hp₀_big
    · have hK_ge : a * b ≤ V.valuation (u C p₀) := by
        have hfc : b ≤ V.valuation (force u w C p₀) := by
          rcases le_total (V.valuation (force u w B p₀)) (V.valuation (force u w C p₀)) with hle' | hle'
          · rwa [max_eq_right hle'] at hmax_f
          · have h1 : V.valuation (force u w B p₀) * a ≤ V.valuation (force u w C p₀) * a := by
              rw [hmulB, hmulC]; exact hle
            rw [max_eq_left hle'] at hmax_f; exact hmax_f.trans (le_of_mul_le_mul_right h1 H.ap)
        calc a * b = b * a := mul_comm a b
          _ ≤ V.valuation (force u w C p₀) * a := mul_le_mul_of_nonneg_right hfc H.ap.le
          _ = V.valuation (u C p₀) := hmulC
      exact zero_case2_kill_quarter H hK_ge BC.symm Cp₀ Bp₀ hzC hzB (hU_low p₀ hp₀)
        ((V.valuation.map_sub_swap ..).trans hzBC) (hzCp p₀ hp₀) (hzBp p₀ hp₀)
        (by rwa [add_comm]) (fun t tC tB tp => ⟨(hother t tB tC tp).2.1, (hother t tB tC tp).1⟩)
        rfl (by rwa [add_comm])
  · -- Case 1: `V(w B - w C) = b` (mass-independent, identical to `ZeroLargeActive`).
    have hwBC_eq : V.valuation (w B - w C) = b :=
      le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ C)) (not_lt.mp hwBC)
    have huBC_lt : V.valuation (u B C) < 1 := u_lt_one_of_gaps_q H.E H.large hzBC hwBC_eq
    have hfzBC : V.valuation (force u z B C) < a := force_z_lt_of_u_lt_q H.ap hzBC huBC_lt
    have hfwBC : V.valuation (force u w B C) < b := force_w_lt_of_u_lt_q H.bp hwBC_eq huBC_lt
    by_cases hex : ∃ p₀ ∈ U, V.valuation (w B - w p₀) < b
    · obtain ⟨p₀, hp₀, hwBp₀⟩ := hex
      have Bp₀ : B ≠ p₀ := fun h => hB_not (h ▸ hp₀)
      have hother_B : ∀ t, t ≠ B → t ≠ p₀ →
          V.valuation (force u z B t) < a ∧ V.valuation (force u w B t) < b := by
        intro t tB tp₀
        by_cases tC : t = C
        · subst tC; exact ⟨hfzBC, hfwBC⟩
        · have htU : t ∈ U := hmem_U t tB tC
          have hwBt : V.valuation (w B - w t) = b :=
            le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ t))
              (not_lt.mp fun hlt => tp₀ (hw_uniq B t htU p₀ hp₀ hlt hwBp₀))
          have huBt := u_lt_one_of_gaps_q H.E H.large (hzBp t htU) hwBt
          exact ⟨force_z_lt_of_u_lt_q H.ap (hzBp t htU) huBt,
            force_w_lt_of_u_lt_q H.bp hwBt huBt⟩
      have hfz_rem : V.valuation (z B - m (1 / 4) p₀ * force u z B p₀) < a := by
        have hsplit : z B - m (1 / 4) p₀ * force u z B p₀ =
            ∑ t ∈ Finset.univ.erase p₀, m (1 / 4) t * force u z B t := by
          have hsum : z B = ∑ t, m (1 / 4) t * force u z B t :=
            (H.E.left.2 B).symm.trans (Finset.sum_congr rfl fun t _ => by unfold force; ring)
          rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]; ring
        rw [hsplit]
        apply smallSum H.ap; intro t ht
        have tp₀ : t ≠ p₀ := (Finset.mem_erase.mp ht).1
        by_cases tB : t = B
        · subst tB; simp [force, H.ap]
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hother_B t tB tp₀).1
      have hfz_p₀ : V.valuation (m (1 / 4) p₀ * force u z B p₀) = a := by
        rw [show m (1 / 4) p₀ * force u z B p₀ = z B - (z B - m (1 / 4) p₀ * force u z B p₀) by ring]
        exact (V.valuation.map_sub_eq_of_lt_left (hfz_rem.trans_eq hzB.symm)).trans hzB
      have huBp₀_one : V.valuation (u B p₀) = 1 := by
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzBp p₀ hp₀] at hfz_p₀
        exact (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp
          (by rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (hfz_p₀.trans (one_mul a).symm))
      have hfw_p₀ : V.valuation (force u w B p₀) < b := by
        have hmul := force_w_mul_z_q V H.E Bp₀
        rw [hzBp p₀ hp₀, huBp₀_one] at hmul
        exact lt_of_mul_lt_mul_right (hmul.trans_lt (H.large.trans_eq (mul_comm a b))) H.ap.le
      have hBw_sm : V.valuation (w B) < b := by
        have hsum : w B = ∑ t, m (1 / 4) t * force u w B t :=
          (H.E.right.2 B).symm.trans (Finset.sum_congr rfl fun t _ => by unfold force; ring)
        rw [hsum]
        apply smallSum H.bp; intro t _
        by_cases tB : t = B
        · subst tB; simp [force, H.bp]
        · rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases tp₀ : t = p₀
          · exact tp₀ ▸ hfw_p₀
          · exact (hother_B t tB tp₀).2
      exact hBw_sm.ne hwB
    · push Not at hex
      have hBz_sm : V.valuation (z B) < a := by
        have hsum : z B = ∑ t, m (1 / 4) t * force u z B t :=
          (H.E.left.2 B).symm.trans (Finset.sum_congr rfl fun t _ => by unfold force; ring)
        rw [hsum]
        apply smallSum H.ap; intro t _
        by_cases tB : t = B
        · subst tB; simp [force, H.ap]
        · rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases tC : t = C
          · exact tC ▸ hfzBC
          · have htU : t ∈ U := hmem_U t tB tC
            have hwBt : V.valuation (w B - w t) = b :=
              le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ t)) (hex t htU)
            exact force_z_lt_of_u_lt_q H.ap (hzBp t htU) (u_lt_one_of_gaps_q H.E H.large (hzBp t htU) hwBt)
      exact hBz_sm.ne hzB

end
end Six.Radial
#print axioms Six.Radial.CancellingTriple.quarter_noncancel_or_midpoint
#print axioms Six.Radial.zero_large_active_quarter_impossible

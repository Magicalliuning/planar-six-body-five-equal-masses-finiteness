import LightTriangle
/-! Quantitative midpoint cancellation estimate for `μ = 1/4` (§20, Eq. (27) of `body.tex`),
purely algebraic over an arbitrary-rank valuation ring `V` (no square roots in `V.ValueGroup`):

Given a triple `(i, j, k)` with masses `(1, 1, 1/4)`, common inverse-distance valuation `U`,
common `w`-gap valuation `e`, and collinear midpoint ratio `Lead V ((w i - w k) / (w i - w j)) (1 / 2)`,
if the two ordinary endpoints have internal `w`-net forces bounded by `G < U^3 * e`, then
all three internal `z`-net forces satisfy:
  `V(zNet)^2 * (e^3 * U) ≤ G`,
i.e., `|internal z net force| = O(√G / (e^{3/2} √U))` (Eq. (27)).
In particular, when `1 < U`, `1 < e`, and `G ≤ max e (U / e)` (e.g., `G = O(R + H/R)`),
every internal `z`-net force has valuation `< e` (in fact `< (U * e)⁻¹` or `< a`!). -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {i j k : I}

private lemma four_val' (hv : underC V) : V.valuation (4 : K) = 1 := by
  rw [← map_ofNat constC 4]; exact const_unit hv 4 (by norm_num)

private lemma half_val (hv : underC V) : V.valuation (constC (1 / 2 : ℂ)) = 1 :=
  const_unit hv (1 / 2 : ℂ) (by norm_num)

private lemma realK_quarter_mul_four : (4 : K) * realK (1 / 4) = 1 := by
  rw [← map_ofNat realK 4, ← map_mul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, map_one]

/-- Pure algebraic core of §20 Eq. (27): given `x^2 * p * q = 1`, `y^2 * (1 - p) * (1 - q) = 1`,
unit valuations on `x, y, p, 1 - p`, `Lead V p (1 / 2)`, and `V(4 + x^3 * p) ≤ ε`,
`V(4 + y^3 * (1 - p)) ≤ ε` (with `ε < 1`), we obtain:
1. `Lead V x (-2) ∧ Lead V y (-2) ∧ Lead V q (1 / 2)`,
2. `V((x + 2)^2) ≤ ε ∧ V((y + 2)^2) ≤ ε`,
3. `V(1 + realK (1 / 4) * x^3 * q)^2 ≤ ε ∧ V(1 + realK (1 / 4) * y^3 * (1 - q))^2 ≤ ε`. -/
theorem midpoint_algebra_estimate (hv : underC V)
    {x y p q : K} {ε : V.ValueGroup} (hε : ε < 1)
    (hmx : x ^ 2 * p * q = 1) (hmy : y ^ 2 * (1 - p) * (1 - q) = 1)
    (hxu : V.valuation x = 1) (hyu : V.valuation y = 1)
    (hpu : V.valuation p = 1) (hp1u : V.valuation (1 - p) = 1)
    (hLp : Lead V p (1 / 2))
    (hx_err : V.valuation (4 + x ^ 3 * p) ≤ ε)
    (hy_err : V.valuation (4 + y ^ 3 * (1 - p)) ≤ ε) :
    (Lead V x (-2) ∧ Lead V y (-2) ∧ Lead V q (1 / 2)) ∧
    (V.valuation ((x + 2) ^ 2) ≤ ε ∧ V.valuation ((y + 2) ^ 2) ≤ ε) ∧
    (V.valuation (1 + realK (1 / 4) * x ^ 3 * q) ^ 2 ≤ ε ∧
     V.valuation (1 + realK (1 / 4) * y ^ 3 * (1 - q)) ^ 2 ≤ ε) := by
  have hqu : V.valuation q = 1 := by
    have hv1 := congrArg V.valuation hmx
    rw [map_mul, map_mul, map_pow, hxu, hpu, one_pow, one_mul, one_mul, map_one] at hv1
    exact hv1
  have hq1u : V.valuation (1 - q) = 1 := by
    have hv1 := congrArg V.valuation hmy
    rw [map_mul, map_mul, map_pow, hyu, hp1u, one_pow, one_mul, one_mul, map_one] at hv1
    exact hv1
  -- Exact sum control: `x + y + 4 = q * (4 + x^3 * p) + (1 - q) * (4 + y^3 * (1 - p))`!
  have hsum_id : x + y + 4 = q * (4 + x ^ 3 * p) + (1 - q) * (4 + y ^ 3 * (1 - p)) := by
    linear_combination -x * hmx - y * hmy
  have hsum_err : V.valuation (x + y + 4) ≤ ε := by
    rw [hsum_id]
    exact V.valuation.map_add_le
      (by rw [map_mul, hqu, one_mul]; exact hx_err)
      (by rw [map_mul, hq1u, one_mul]; exact hy_err)
  -- Leading values: `x → -2`, `y → -2`, `q → 1 / 2`.
  have h4v : V.valuation (4 : K) = 1 := four_val' hv
  have hLx3 : Lead V (x ^ 3) (-8) := by
    have h1 : V.valuation ((x ^ 3 + 8) * p) < 1 := by
      have hrew : (x ^ 3 + 8) * p = (4 + x ^ 3 * p) + 8 * (p - constC (1 / 2 : ℂ)) := by
        have h8h : (8 : K) * constC (1 / 2 : ℂ) = 4 := by
          rw [show (8 : K) = constC 8 by rw [map_ofNat], ← map_mul,
            show (8 : ℂ) * (1 / 2 : ℂ) = 4 by norm_num, map_ofNat]
        linear_combination h8h
      rw [hrew]
      apply V.valuation.map_add_lt (hx_err.trans_lt hε)
      rw [map_mul]
      have h8le : V.valuation (8 : K) ≤ 1 := by
        rw [← map_ofNat constC 8]; exact (V.valuation_le_one_iff _).mpr (hv _)
      exact (mul_le_mul' h8le le_rfl).trans_lt (by simpa only [one_mul] using show V.valuation (p - constC (1 / 2 : ℂ)) < 1 from hLp)
    rw [map_mul, hpu, mul_one] at h1
    simpa only [Lead, map_neg, map_ofNat, sub_neg_eq_add] using h1
  have hLy3 : Lead V (y ^ 3) (-8) := by
    have hLp1 : Lead V (1 - p) (1 / 2) := by
      have hrew : (1 - p) - constC (1 / 2 : ℂ) = -(p - constC (1 / 2 : ℂ)) := by
        have hhalf : constC (1 / 2 : ℂ) + constC (1 / 2 : ℂ) = 1 := by
          rw [← map_add]; norm_num
        linear_combination -hhalf
      rw [Lead, hrew, V.valuation.map_neg]; exact hLp
    have h1 : V.valuation ((y ^ 3 + 8) * (1 - p)) < 1 := by
      have hrew : (y ^ 3 + 8) * (1 - p) = (4 + y ^ 3 * (1 - p)) + 8 * ((1 - p) - constC (1 / 2 : ℂ)) := by
        have h8h : (8 : K) * constC (1 / 2 : ℂ) = 4 := by
          rw [show (8 : K) = constC 8 by rw [map_ofNat], ← map_mul,
            show (8 : ℂ) * (1 / 2 : ℂ) = 4 by norm_num, map_ofNat]
        linear_combination h8h
      rw [hrew]
      apply V.valuation.map_add_lt (hy_err.trans_lt hε)
      rw [map_mul]
      have h8le : V.valuation (8 : K) ≤ 1 := by
        rw [← map_ofNat constC 8]; exact (V.valuation_le_one_iff _).mpr (hv _)
      exact (mul_le_mul' h8le le_rfl).trans_lt (by simpa only [one_mul] using show V.valuation ((1 - p) - constC (1 / 2 : ℂ)) < 1 from hLp1)
    rw [map_mul, hp1u, mul_one] at h1
    simpa only [Lead, map_neg, map_ofNat, sub_neg_eq_add] using h1
  obtain ⟨X, hX3, hLX⟩ := hLx3.root3
  obtain ⟨Y, hY3, hLY⟩ := hLy3.root3
  have hXY : X + Y + 4 = 0 := by
    have hLsum : Lead V (x + y + 4) (X + Y + 4) :=
      (hLX.add hLY).add (Lead.exact_value V 4)
    have hL0 : Lead V (x + y + 4) 0 := by
      simpa only [Lead, map_zero, sub_zero] using hsum_err.trans_lt hε
    exact hLsum.unique hL0 hv
  have hX_eq : X = -2 := by
    -- X^3 = -8, Y^3 = -8, X + Y = -4 -> X * Y = 4 -> (X + 2)^2 = 0!
    have hY_eq : Y = -(X + 4) := by linear_combination hXY
    rw [hY_eq] at hY3
    have hq_eq : 12 * (X + 2) ^ 2 = 0 := by linear_combination -hY3 - hX3
    have hsq : (X + 2) ^ 2 = 0 := (mul_eq_zero.mp hq_eq).resolve_left (by norm_num)
    have h0 : X + 2 = 0 := by simpa using hsq
    linear_combination h0
  have hY_eq : Y = -2 := by linear_combination hXY - hX_eq
  have hLx : Lead V x (-2) := hX_eq ▸ hLX
  have hLy : Lead V y (-2) := hY_eq ▸ hLY
  have hLq : Lead V q (1 / 2) := by
    have h4q : V.valuation (4 * (q - constC (1 / 2 : ℂ))) < 1 := by
      have hrew : 4 * (q - constC (1 / 2 : ℂ)) = q * (4 + x ^ 3 * p) - (x - constC (-2 : ℂ)) := by
        have h4h : (4 : K) * constC (1 / 2 : ℂ) = 2 := by
          rw [show (4 : K) = constC 4 by rw [map_ofNat], ← map_mul,
            show (4 : ℂ) * (1 / 2 : ℂ) = 2 by norm_num, map_ofNat]
        rw [map_neg, map_ofNat]
        linear_combination -h4h - x * hmx
      rw [hrew]
      exact V.valuation.map_sub_lt (by rw [map_mul, hqu, one_mul]; exact hx_err.trans_lt hε) hLx
    rwa [map_mul, h4v, one_mul] at h4q
  -- Product control: `V(x * y - 4) ≤ ε` via `MidpointOrder` identity!
  have hpoly_u : V.valuation ((x * y) ^ 2 + 4 * (x * y) + 64) = 1 := by
    have hLxy := hLx.mul hLy hv
    have hk := ((hLxy.pow hv 2).add ((Lead.exact_value V 4).mul hLxy hv)).add (Lead.exact_value V 64)
    rw [map_ofNat, map_ofNat] at hk
    exact hk.unit hv (by norm_num)
  have hmul_err : V.valuation ((x * y) ^ 3 + 4 * x ^ 3 + 4 * y ^ 3) ≤ ε := by
    have hrew : (x * y) ^ 3 + 4 * x ^ 3 + 4 * y ^ 3 =
        (4 + x ^ 3 * p) * y ^ 3 + (4 + y ^ 3 * (1 - p)) * x ^ 3 := by ring
    rw [hrew]
    exact V.valuation.map_add_le
      (by rw [map_mul, map_pow, hyu, one_pow, mul_one]; exact hx_err)
      (by rw [map_mul, map_pow, hxu, one_pow, mul_one]; exact hy_err)
  have haux_le : V.valuation ((x + y) ^ 2 - 4 * (x + y) + 16 - 3 * (x * y)) ≤ 1 := by
    have hsum1 := V.valuation.map_add_le hxu.le hyu.le
    have hnum : ∀ n : ℕ, V.valuation (n : K) ≤ 1 := fun n => by
      rw [← map_natCast constC]; exact (V.valuation_le_one_iff _).mpr (hv _)
    apply V.valuation.map_sub_le
    · apply V.valuation.map_add_le _ (hnum 16)
      apply V.valuation.map_sub_le
      · rw [map_pow]; exact pow_le_one₀ zero_le hsum1
      · rw [map_mul, h4v, one_mul]; exact hsum1
    · rw [map_mul, map_mul, hxu, hyu, mul_one, mul_one]; exact hnum 3
  have hprod_err : V.valuation (x * y - 4) ≤ ε := by
    have hid : (x * y - 4) * ((x * y) ^ 2 + 4 * (x * y) + 64) =
        ((x * y) ^ 3 + 4 * x ^ 3 + 4 * y ^ 3) -
        4 * (x + y + 4) * ((x + y) ^ 2 - 4 * (x + y) + 16 - 3 * (x * y)) := by ring
    have h1 : V.valuation ((x * y - 4) * ((x * y) ^ 2 + 4 * (x * y) + 64)) ≤ ε := by
      rw [hid]
      apply V.valuation.map_sub_le hmul_err
      rw [map_mul, map_mul, h4v, one_mul]
      exact (mul_le_mul' hsum_err haux_le).trans (by rw [mul_one])
    rwa [map_mul, hpoly_u, mul_one] at h1
  -- Square errors: `V((x + 2)^2) ≤ ε` and `V((y + 2)^2) ≤ ε`!
  have hx2_err : V.valuation ((x + 2) ^ 2) ≤ ε := by
    rw [show (x + 2) ^ 2 = (x + y + 4) * x - (x * y - 4) by ring]
    exact V.valuation.map_sub_le (by rw [map_mul, hxu, mul_one]; exact hsum_err) hprod_err
  have hy2_err : V.valuation ((y + 2) ^ 2) ≤ ε := by
    rw [show (y + 2) ^ 2 = (x + y + 4) * y - (x * y - 4) by ring]
    exact V.valuation.map_sub_le (by rw [map_mul, hyu, mul_one]; exact hsum_err) hprod_err
  -- Finally, `V(1 + (1/4) * x^3 * q)^2 ≤ ε` and `V(1 + (1/4) * y^3 * (1 - q))^2 ≤ ε`!
  have hfinal_bound : ∀ {t r s : K},
      t ^ 2 * r * s = 1 → V.valuation t = 1 → V.valuation r = 1 →
      V.valuation (4 + t ^ 3 * r) ≤ ε → V.valuation ((t + 2) ^ 2) ≤ ε →
      V.valuation (1 + realK (1 / 4) * t ^ 3 * s) ^ 2 ≤ ε := by
    intro t r s hmt htu hru hterr ht2
    have hnum : ∀ n : ℕ, V.valuation (n : K) ≤ 1 := fun n => by
      rw [← map_natCast constC]; exact (V.valuation_le_one_iff _).mpr (hv _)
    have hid1 : 4 * r * (1 + realK (1 / 4) * t ^ 3 * s) = 4 * r + t := by
      linear_combination t ^ 3 * r * s * realK_quarter_mul_four + t * hmt
    have hid2 : t ^ 3 * (4 * r + t) = 4 * (4 + t ^ 3 * r) + (t - 2) * (t ^ 2 + 4) * (t + 2) := by ring
    have hcoeff_le : V.valuation ((t - 2) * (t ^ 2 + 4)) ≤ 1 := by
      rw [map_mul]
      refine mul_le_one₀ (V.valuation.map_sub_le htu.le (hnum 2)) zero_le
        (V.valuation.map_add_le (by rw [map_pow, htu, one_pow]) h4v.le)
    have hval_eq : V.valuation (1 + realK (1 / 4) * t ^ 3 * s) = V.valuation (t ^ 3 * (4 * r + t)) := by
      calc V.valuation (1 + realK (1 / 4) * t ^ 3 * s)
          = V.valuation (4 * r * (1 + realK (1 / 4) * t ^ 3 * s)) := by
            rw [map_mul, map_mul, h4v, hru, one_mul, one_mul]
        _ = V.valuation (4 * r + t) := by rw [hid1]
        _ = V.valuation (t ^ 3 * (4 * r + t)) := by rw [map_mul, map_pow, htu, one_pow, one_mul]
    rw [hval_eq, hid2]
    have hA : V.valuation (4 * (4 + t ^ 3 * r)) ^ 2 ≤ ε := by
      rw [map_mul, h4v, one_mul]
      exact (pow_le_pow_left' hterr 2).trans (by
        rw [sq]; exact (mul_le_mul' le_rfl hε.le).trans (by rw [mul_one]))
    have hB : V.valuation ((t - 2) * (t ^ 2 + 4) * (t + 2)) ^ 2 ≤ ε := by
      rw [map_mul, mul_pow, ← map_pow V.valuation (t + 2)]
      exact (mul_le_mul' (pow_le_one' hcoeff_le 2) ht2).trans (by rw [one_mul])
    have hmax := V.valuation.map_add (4 * (4 + t ^ 3 * r)) ((t - 2) * (t ^ 2 + 4) * (t + 2))
    have hsq := pow_le_pow_left' hmax 2
    rcases le_total (V.valuation (4 * (4 + t ^ 3 * r))) (V.valuation ((t - 2) * (t ^ 2 + 4) * (t + 2))) with h | h
    · rw [max_eq_right h] at hsq; exact hsq.trans hB
    · rw [max_eq_left h] at hsq; exact hsq.trans hA
  exact ⟨⟨hLx, hLy, hLq⟩, ⟨hx2_err, hy2_err⟩,
    ⟨hfinal_bound hmx hxu hpu hx_err hx2_err, hfinal_bound hmy hyu hp1u hy_err hy2_err⟩⟩

/-- Physical triple version of §20 Eq. (27) for `μ = 1/4`:
For a triple `(i, j, 5)` (`i ≠ j, i ≠ 5, j ≠ 5`) with `V(u i j) = V(u i 5) = V(u j 5) = U`
and `V(w i - w j) = V(w i - w 5) = V(w j - w 5) = e` and `Lead V ((w i - w 5) / (w i - w j)) (1 / 2)`:
if the two ordinary endpoints satisfy
  `V(force u w i j + m (1/4) 5 * force u w i 5) ≤ G` and
  `V(force u w j i + m (1/4) 5 * force u w j 5) ≤ G`
with `G < U^3 * e`, then ALL THREE internal `z`-net forces satisfy:
  `V(zNet_x)^2 * (e^3 * U) ≤ G`. -/
theorem midpoint_zNet_bound (E : Equations (1 / 4) c u z w) (hv : underC V)
    {i j : I} (hij : i ≠ j) (hi5 : i ≠ 5) (hj5 : j ≠ 5)
    {U e G : V.ValueGroup}
    (hu_ij : V.valuation (u i j) = U) (hu_i5 : V.valuation (u i 5) = U) (hu_j5 : V.valuation (u j 5) = U)
    (hw_ij : V.valuation (w i - w j) = e) (hw_i5 : V.valuation (w i - w 5) = e) (hw_j5 : V.valuation (w j - w 5) = e)
    (hLp : Lead V ((w i - w 5) / (w i - w j)) (1 / 2))
    (hG_lt : G < U ^ 3 * e)
    (hFi : V.valuation (CancellingTriple.zNet (1 / 4) u w i j 5) ≤ G)
    (hFj : V.valuation (CancellingTriple.zNet (1 / 4) u w j 5 i) ≤ G) :
    V.valuation (CancellingTriple.zNet (1 / 4) u z i j 5) ^ 2 * (e ^ 3 * U) ≤ G ∧
    V.valuation (CancellingTriple.zNet (1 / 4) u z j 5 i) ^ 2 * (e ^ 3 * U) ≤ G ∧
    V.valuation (CancellingTriple.zNet (1 / 4) u z 5 i j) ^ 2 * (e ^ 3 * U) ≤ G := by
  have hUp : 0 < U := hu_ij ▸ Cancellation.inverse_pos E V hij
  have hep : 0 < e := hw_ij ▸ Cancellation.gap_pos E.swap V hij
  have huij_ne : u i j ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq hu_ij.symm)
  have hwij_ne : w i - w j ≠ 0 := V.valuation.pos_iff.mp (hep.trans_eq hw_ij.symm)
  have hzij_ne : z i - z j ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos E V hij)
  have hmi : m (1 / 4) i = 1 := by
    rw [← real_mass (1 / 4) i]; unfold mass
    simp [show i.val < 5 by have := i.isLt; have : i.val ≠ 5 := fun h => hi5 (Fin.ext h); omega]
  have hmj : m (1 / 4) j = 1 := by
    rw [← real_mass (1 / 4) j]; unfold mass
    simp [show j.val < 5 by have := j.isLt; have : j.val ≠ 5 := fun h => hj5 (Fin.ext h); omega]
  have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass (1 / 4) 5]; simp [mass]
  set x : K := u i 5 / u i j
  set y : K := u j 5 / u i j
  set p : K := (w i - w 5) / (w i - w j)
  set q : K := (z i - z 5) / (z i - z j)
  set ε : V.ValueGroup := G / (U ^ 3 * e)
  have hU3e_pos : 0 < U ^ 3 * e := mul_pos (pow_pos hUp 3) hep
  have hε_lt : ε < 1 := (div_lt_one₀ hU3e_pos).mpr hG_lt
  have h1p : 1 - p = (w 5 - w j) / (w i - w j) := by dsimp only [p]; field_simp [hwij_ne]; ring
  have h1q : 1 - q = (z 5 - z j) / (z i - z j) := by dsimp only [q]; field_simp [hzij_ne]; ring
  have hmx : x ^ 2 * p * q = 1 := by
    dsimp only [x, p, q]
    have h1 := E.dist i 5 hi5; have h2 := E.dist i j hij
    field_simp [huij_ne, hwij_ne, hzij_ne]
    linear_combination h1 - h2
  have hmy : y ^ 2 * (1 - p) * (1 - q) = 1 := by
    rw [h1p, h1q]; dsimp only [y]
    have h1 := E.dist j 5 hj5; have h2 := E.dist i j hij
    field_simp [huij_ne, hwij_ne, hzij_ne]
    linear_combination h1 - h2
  have hxu : V.valuation x = 1 := by dsimp only [x]; rw [V.valuation.map_div, hu_i5, hu_ij, div_self hUp.ne']
  have hyu : V.valuation y = 1 := by dsimp only [y]; rw [V.valuation.map_div, hu_j5, hu_ij, div_self hUp.ne']
  have hpu : V.valuation p = 1 := by dsimp only [p]; rw [V.valuation.map_div, hw_i5, hw_ij, div_self hep.ne']
  have hp1u : V.valuation (1 - p) = 1 := by
    rw [h1p, V.valuation.map_div, V.valuation.map_sub_swap, hw_j5, hw_ij, div_self hep.ne']
  have h4v : V.valuation (4 : K) = 1 := four_val' hv
  have hF_scale : V.valuation (u i j ^ 3 * (w i - w j)) = U ^ 3 * e := by
    rw [map_mul, map_pow, hu_ij, hw_ij]
  have hx_err : V.valuation (4 + x ^ 3 * p) ≤ ε := by
    have hrew : 4 + x ^ 3 * p = (4 : K) * CancellingTriple.zNet (1 / 4) u w i j 5 /
        (u i j ^ 3 * (w i - w j)) := by
      unfold CancellingTriple.zNet force; rw [hmj, hm5, one_mul]
      dsimp only [x, p]; field_simp [huij_ne, hwij_ne]
      linear_combination -u i 5 ^ 3 * (w i - w 5) * realK_quarter_mul_four
    rw [hrew, V.valuation.map_div, map_mul, h4v, one_mul, hF_scale]
    exact div_le_div_of_nonneg_right hFi zero_le
  have hy_err : V.valuation (4 + y ^ 3 * (1 - p)) ≤ ε := by
    have hrew : 4 + y ^ 3 * (1 - p) = -(4 : K) * CancellingTriple.zNet (1 / 4) u w j 5 i /
        (u i j ^ 3 * (w i - w j)) := by
      unfold CancellingTriple.zNet force; rw [hmi, hm5, one_mul, E.symm j i, h1p]
      dsimp only [y]; field_simp [huij_ne, hwij_ne]
      linear_combination -u j 5 ^ 3 * (w 5 - w j) * realK_quarter_mul_four
    rw [hrew, V.valuation.map_div, map_mul, V.valuation.map_neg, h4v, one_mul, hF_scale]
    exact div_le_div_of_nonneg_right hFj zero_le
  obtain ⟨_, _, ⟨hb_i, hb_j⟩⟩ :=
    midpoint_algebra_estimate hv hε_lt hmx hmy hxu hyu hpu hp1u hLp hx_err hy_err
  -- Scale back by `V(u i j ^ 3 * (z i - z j)) = U / e`!
  have hZ_scale : V.valuation (u i j ^ 3 * (z i - z j)) * e = U := by
    have hmet := Cancellation.metric E V hij
    rw [hu_ij, hw_ij] at hmet
    rw [map_mul, map_pow, hu_ij]
    calc U ^ 3 * V.valuation (z i - z j) * e
        = U * (U ^ 2 * V.valuation (z i - z j) * e) := by
          rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
      _ = U := by rw [hmet, mul_one]
  have hscale_mul : V.valuation (u i j ^ 3 * (z i - z j)) ^ 2 * (e ^ 3 * U) = U ^ 3 * e := by
    have he3 : e ^ 3 = e ^ 2 * e := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
    have hU3 : U ^ 3 = U ^ 2 * U := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
    calc V.valuation (u i j ^ 3 * (z i - z j)) ^ 2 * (e ^ 3 * U)
        = (V.valuation (u i j ^ 3 * (z i - z j)) * e) ^ 2 * (e * U) := by
          rw [mul_pow, he3]; ac_rfl
      _ = U ^ 2 * (e * U) := by rw [hZ_scale]
      _ = U ^ 3 * e := by rw [hU3]; ac_rfl
  have hzi_eq : CancellingTriple.zNet (1 / 4) u z i j 5 =
      (u i j ^ 3 * (z i - z j)) * (1 + realK (1 / 4) * x ^ 3 * q) := by
    unfold CancellingTriple.zNet force; rw [hmj, hm5, one_mul]
    dsimp only [x, q]; field_simp [huij_ne, hzij_ne]
  have hzj_eq : CancellingTriple.zNet (1 / 4) u z j 5 i =
      -(u i j ^ 3 * (z i - z j)) * (1 + realK (1 / 4) * y ^ 3 * (1 - q)) := by
    unfold CancellingTriple.zNet force; rw [hmi, hm5, one_mul, E.symm j i, h1q]
    dsimp only [y]; field_simp [huij_ne, hzij_ne]; ring
  have hbi_res : V.valuation (CancellingTriple.zNet (1 / 4) u z i j 5) ^ 2 * (e ^ 3 * U) ≤ G := by
    rw [hzi_eq, map_mul, mul_pow, mul_comm (V.valuation (u i j ^ 3 * (z i - z j)) ^ 2),
      mul_assoc, hscale_mul]
    exact (mul_le_mul' hb_i le_rfl).trans_eq (div_mul_cancel₀ G hU3e_pos.ne')
  have hbj_res : V.valuation (CancellingTriple.zNet (1 / 4) u z j 5 i) ^ 2 * (e ^ 3 * U) ≤ G := by
    rw [hzj_eq, map_mul, V.valuation.map_neg, mul_pow,
      mul_comm (V.valuation (u i j ^ 3 * (z i - z j)) ^ 2), mul_assoc, hscale_mul]
    exact (mul_le_mul' hb_j le_rfl).trans_eq (div_mul_cancel₀ G hU3e_pos.ne')
  -- Momentum conservation: `m 5 * zNet(5) = -(zNet(i) + zNet(j))`!
  have hb5_res : V.valuation (CancellingTriple.zNet (1 / 4) u z 5 i j) ^ 2 * (e ^ 3 * U) ≤ G := by
    have hmom : realK (1 / 4) * CancellingTriple.zNet (1 / 4) u z 5 i j =
        -(CancellingTriple.zNet (1 / 4) u z i j 5 + CancellingTriple.zNet (1 / 4) u z j 5 i) := by
      unfold CancellingTriple.zNet force
      rw [hmi, hmj, hm5, one_mul, one_mul, E.symm j i, E.symm 5 i, E.symm 5 j]; ring
    have hq_val : V.valuation (realK (1 / 4)) = 1 :=
      const_unit hv ((1 / 4 : ℝ) : ℂ) (by norm_num)
    have hval5 : V.valuation (CancellingTriple.zNet (1 / 4) u z 5 i j) ≤
        max (V.valuation (CancellingTriple.zNet (1 / 4) u z i j 5))
            (V.valuation (CancellingTriple.zNet (1 / 4) u z j 5 i)) := by
      have hv5 := congrArg V.valuation hmom
      rw [map_mul, hq_val, one_mul, V.valuation.map_neg] at hv5
      rw [hv5]; exact V.valuation.map_add ..
    have hsq5 := pow_le_pow_left' hval5 2
    rcases le_total (V.valuation (CancellingTriple.zNet (1 / 4) u z i j 5))
        (V.valuation (CancellingTriple.zNet (1 / 4) u z j 5 i)) with h | h
    · rw [max_eq_right h] at hsq5; exact (mul_le_mul' hsq5 le_rfl).trans hbj_res
    · rw [max_eq_left h] at hsq5; exact (mul_le_mul' hsq5 le_rfl).trans hbi_res
  exact ⟨hbi_res, hbj_res, hb5_res⟩

end
end Six.Midpoint
#print axioms Six.Midpoint.midpoint_algebra_estimate
#print axioms Six.Midpoint.midpoint_zNet_bound

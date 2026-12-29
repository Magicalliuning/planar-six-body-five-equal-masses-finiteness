import LightActiveGroups
import LimitEnergy
/-! Ruling out the case where every active group (in both `z` and `w` orientations)
has cardinality 3, for all `1/4 < μ < 1` (Jandhyala §16 & §17):
  * `parallel_three_fibres_impossible`: two `z`-triples sharing all 3 `w`-fibres fail
    by `(8)` and noncollinearity vs mass asymmetry `1 < μ`.
  * `parallel_two_fibres_impossible`: two `z`-triples sharing 2 `w`-fibres give
    `c^3 ≤ 56 μ^2 < 125 μ^2 < c^3` via `cyclicPoly_light_norm_le_six`.
  * `single_z_triple_impossible`: one `z`-triple and no `w`-triple fail via the
    `w`-fibre sums `A_d` and `z`-fibre balances contradicting `v₀.im ≠ 0`.
  * `transverse_triples_impossible`: a `z`-triple and a `w`-triple intersect in `{o}`
    with extra label `F`; `(8)` gives `δ_x δ_y = (5 + μ) / m_F`, and the §13 bounds
    from `HeavyTriangle.lean` give `c^3 ≤ 112 μ^2 < 125 μ^2 < c^3`.
  * `light_gt_quarter_no_all_size_three_active_groups`: combines all four cases for any `Major`.
  * `light_gt_quarter_disrupted_forces_large_active`: given `Disrupted`, forces an `ActiveGroup` of
    size `≥ 4` in either `(z, w)` or `(w, z)` orientation. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b d : V.ValueGroup} {i₁ j₁ : I}

/-! ### Part 1: Algebraic, valuation, residue, and `Estimate` helpers -/

private lemma vg_mul_lt_l {x y z : V.ValueGroup} (h : y < z) (hx : 0 < x) :
    x * y < x * z := mul_lt_mul_of_pos_left h hx

private lemma vg_mul_lt_r {x y z : V.ValueGroup} (h : x < y) (hz : 0 < z) :
    x * z < y * z := mul_lt_mul_of_pos_right h hz

private lemma vg_mul_le_l {x y z : V.ValueGroup} (h : y ≤ z) :
    x * y ≤ x * z := mul_le_mul' le_rfl h

private lemma vg_mul_le_r {x y z : V.ValueGroup} (h : x ≤ y) :
    x * z ≤ y * z := mul_le_mul' h le_rfl

private lemma fintype_card_I' : Fintype.card I = 6 := by decide

private lemma lower_200 (hμ : 0 < μ)
    (hlow : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    0 < c ∧ 200 < c ^ 3 := by
  have hc3 : 0 < c ^ 3 := by
    have hpos : 0 < (5 * (2 + μ)) ^ 3 := by positivity
    exact lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hpos.trans hlow) (by linarith)
  have hc : 0 < c := by
    by_contra! hle
    have : c ^ 3 ≤ 0 := by nlinarith [sq_nonneg c]
    linarith
  have h1 : (5 + μ) * 200 < (5 * (2 + μ)) ^ 3 := by
    have : (5 * (2 + μ)) ^ 3 - (5 + μ) * 200 =
        125 * μ ^ 3 + 750 * μ ^ 2 + 1300 * μ := by ring
    nlinarith [sq_nonneg μ, mul_pos hμ (sq_pos_of_pos hμ)]
  exact ⟨hc, lt_of_mul_lt_mul_left (h1.trans hlow) (by linarith)⟩

private lemma cube_sum_le_four {x r₁ r₂ B₁ B₂ : ℝ}
    (hx : 0 ≤ x) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hle : x ≤ r₁ + r₂) (h₁ : r₁ ^ 3 ≤ B₁) (h₂ : r₂ ^ 3 ≤ B₂) :
    x ^ 3 ≤ 4 * (B₁ + B₂) := by
  have h1 : x ^ 3 ≤ (r₁ + r₂) ^ 3 := pow_le_pow_left₀ hx hle 3
  have h2 : (r₁ + r₂) ^ 3 ≤ 4 * (r₁ ^ 3 + r₂ ^ 3) := by nlinarith [sq_nonneg (r₁ - r₂)]
  linarith

private lemma estimate_of_cube_close {x : K} {A : ℂ} {p : ℝ}
    (hp : 0 < p) (hA : ‖A‖ ≤ p) (he : V.valuation (x ^ 3 - constC A) < 1) :
    ∃ r : ℝ, 0 < r ∧ r ^ 3 = p ∧ Estimate V x r := by
  let r : ℝ := p ^ ((1 : ℝ) / 3)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hrc : r ^ 3 = p := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
  obtain ⟨R, hR⟩ := IsAlgClosed.exists_pow_nat_eq A (by decide : 0 < 3)
  rw [← hR, map_pow] at he
  obtain ⟨ξ, hξ, hξx⟩ := cube_specialize he
  refine ⟨r, hr, hrc, ξ, hξx, ?_⟩
  apply (pow_le_pow_iff_left₀ (norm_nonneg ξ) hr.le (by decide : 3 ≠ 0)).mp
  rw [← norm_pow, hξ, hR, hrc]; exact hA

private lemma mass_pair_estimate (hv : underC V) (hm : 0 < μ)
    {x y : I} {A : ℂ} {p : ℝ} (hp : 0 < p) (hA : ‖A‖ ≤ p)
    (he : V.valuation (m μ y * u x y ^ 3 - constC A) < 1) :
    ∃ r : ℝ, 0 < r ∧ r ^ 3 = mass μ x ^ 3 * mass μ y ^ 2 * p ∧
      Estimate V (m μ x * m μ y * u x y) r := by
  have hmx : 0 < mass μ x := mass_pos_of_pos hm x
  have hmy : 0 < mass μ y := mass_pos_of_pos hm y
  have hhe : V.valuation (u x y ^ 3 - constC (A / (mass μ y : ℂ))) < 1 := by
    have heq : m μ y * (u x y ^ 3 - constC (A / (mass μ y : ℂ))) =
        m μ y * u x y ^ 3 - constC A := by
      rw [mul_sub, ← real_mass μ y, show realK (mass μ y) = constC (mass μ y : ℂ) from rfl,
        ← map_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hmy.ne')]
    have hval := congrArg V.valuation heq
    rw [map_mul, mval hv hm, one_mul] at hval
    rwa [hval]
  have hAn : ‖A / (mass μ y : ℂ)‖ ≤ p / mass μ y := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmy]
    exact div_le_div_of_nonneg_right hA hmy.le
  obtain ⟨r₀, hr₀, hr₀c, hest⟩ := estimate_of_cube_close (div_pos hp hmy) hAn hhe
  refine ⟨mass μ x * mass μ y * r₀, by positivity, ?_, ?_⟩
  · calc (mass μ x * mass μ y * r₀) ^ 3
        = mass μ x ^ 3 * mass μ y ^ 3 * r₀ ^ 3 := by ring
      _ = mass μ x ^ 3 * mass μ y ^ 3 * (p / mass μ y) := by rw [hr₀c]
      _ = mass μ x ^ 3 * mass μ y ^ 2 * p := by field_simp
  · rw [← real_mass μ x, ← real_mass μ y]
    simpa only [mul_assoc] using (hest.scale hv hmy.le).scale hv hmx.le

private lemma small_inv_of_sep (H : Window μ c u z w V a b) {x y : I}
    (hz : V.valuation (z x - z y) = a) (hw : V.valuation (w x - w y) = b) :
    V.valuation (u x y) < 1 := by
  have met := Cancellation.metric H.E V (gap_ne H.ap hz)
  rw [hz, hw] at met
  by_contra! ge
  have h1 : 1 < V.valuation (u x y) ^ 2 * a * b := by
    calc (1 : V.ValueGroup) < a * b := H.large
      _ = 1 * a * b := by rw [one_mul]
      _ ≤ V.valuation (u x y) ^ 2 * a * b := vg_mul_le_r (vg_mul_le_r (one_le_pow₀ ge))
  exact h1.ne' met

private lemma pair_energy_sum_eq (E : Equations μ c u z w) :
    ∑ i, ∑ j, m μ i * m μ j * u i j = realK (2 * c) := by
  rw [map_mul, map_ofNat]
  exact E.energy

private lemma sum_cut_coord (E : Equations μ c u z w) (S : Finset I) :
    ∑ i ∈ S, m μ i * z i = ∑ i ∈ S, ∑ j ∈ Sᶜ, m μ i * m μ j * force u z i j := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have h1 : ∑ i ∈ S, m μ i * z i = ∑ i ∈ S, ∑ j, m μ i * m μ j * force u z i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : ∑ j, m μ j * force u z i j = z i := L.row i
    calc m μ i * z i = m μ i * ∑ j, m μ j * force u z i j := by rw [hr]
      _ = ∑ j, m μ i * m μ j * force u z i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hsplit : ∑ i ∈ S, ∑ j, m μ i * m μ j * force u z i j =
      (∑ i ∈ S, ∑ j ∈ S, m μ i * m μ j * force u z i j) +
      (∑ i ∈ S, ∑ j ∈ Sᶜ, m μ i * m μ j * force u z i j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S _).symm
  have hzero : ∑ i ∈ S, ∑ j ∈ S, m μ i * m μ j * force u z i j = 0 := by
    have hneg : ∑ i ∈ S, ∑ j ∈ S, m μ i * m μ j * force u z i j =
        -(∑ i ∈ S, ∑ j ∈ S, m μ i * m μ j * force u z i j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold force; rw [E.symm j i]; ring
    have h2 : (2 : K) * ∑ i ∈ S, ∑ j ∈ S, m μ i * m μ j * force u z i j = 0 := by
      linear_combination hneg
    have h2ne : (2 : K) ≠ 0 := fun e => (by norm_num : (2 : ℂ) ≠ 0)
      (constC.injective (by simpa only [map_ofNat, map_zero] using e))
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  rw [hsplit, hzero, zero_add]

private lemma internal_energy_lt_one (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (gw : Global V w b)
    (hdab : d = a * b) {U : Finset I} {p₀ : I}
    (hclose : ∀ p ∈ U, V.valuation (z p - z p₀) ≤ delta d b)
    (hext : ∀ p ∈ U, ∀ q ∉ U, V.valuation (z p - z q) = a) :
    V.valuation (∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * u p q) < 1 := by
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have hrew : ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * u p q =
      (2 : K) * ∑ p ∈ U, m μ p * (∑ q ∈ U, m μ q * force u w p q) * (z p - z p₀) := by
    have hwork : ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * u p q =
        ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * ((z p - z p₀) - (z q - z p₀)) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hw : force u w p q * (z p - z q) = u p q := by
        by_cases pq : p = q
        · subst q; simp [force, H.E.diag]
        · have := L.work p q pq; unfold force at this ⊢; exact this
      calc m μ p * m μ q * u p q
          = m μ p * m μ q * (force u w p q * (z p - z q)) := by rw [hw]
        _ = m μ p * m μ q * force u w p q * ((z p - z p₀) - (z q - z p₀)) := by ring
    have hsplit : ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * ((z p - z p₀) - (z q - z p₀)) =
        (∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀)) -
        (∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z q - z p₀)) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hneg : ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z q - z p₀) =
        -(∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold force; rw [H.E.symm q p]; ring
    rw [hwork, hsplit, hneg]
    calc (∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀)) -
            -(∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀))
        = (2 : K) * ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀) := by ring
      _ = (2 : K) * ∑ p ∈ U, m μ p * (∑ q ∈ U, m μ q * force u w p q) * (z p - z p₀) := by
          congr 1; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
  rw [hrew, map_mul]
  have h2le : V.valuation (2 : K) ≤ 1 := by
    have : (2 : K) = constC (2 : ℂ) := by rw [map_ofNat]
    rw [this]; exact (V.valuation_le_one_iff _).mpr (H.hv _)
  have hsum_lt : V.valuation (∑ p ∈ U, m μ p * (∑ q ∈ U, m μ q * force u w p q) * (z p - z p₀)) < 1 := by
    apply smallSum zero_lt_one
    intro p hp
    have hFw_le : V.valuation (∑ q ∈ U, m μ q * force u w p q) ≤ b := by
      have htot : ∑ q ∈ U, m μ q * force u w p q = w p - ∑ q ∈ Uᶜ, m μ q * force u w p q := by
        have hr := L.row p
        rw [← Finset.sum_add_sum_compl U (fun q => m μ q * force u w p q)] at hr
        linear_combination hr
      rw [htot]
      apply V.valuation.map_sub_le (gw p)
      have hsum_le : ∀ (T : Finset I), (∀ q ∈ T, V.valuation (m μ q * force u w p q) ≤ b) →
          V.valuation (∑ q ∈ T, m μ q * force u w p q) ≤ b := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert x s hx ih =>
          intro hT; rw [Finset.sum_insert hx]
          exact V.valuation.map_add_le (hT x (Finset.mem_insert_self _ _))
            (ih fun q hq => hT q (Finset.mem_insert_of_mem hq))
      apply hsum_le Uᶜ
      intro q hq
      rw [map_mul, mval H.hv H.hm, one_mul]
      have hzpq := hext p hp q (Finset.mem_compl.mp hq)
      have hu := M.best p (Finset.mem_univ _) q (Finset.mem_univ _) (.inl hzpq)
      have hw_eq : force u w p q * (z p - z q) = u p q := by
        have := L.work p q (gap_ne H.ap hzpq); unfold force at this ⊢; exact this
      apply le_of_mul_le_mul_right _ H.ap
      rw [← hzpq, ← map_mul, hw_eq, hzpq, mul_comm b a, ← hdab]
      exact hu
    rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
    have hd1 : 1 < d := H.large.trans_le M.large
    have hprod : b * delta d b = (d ^ 2)⁻¹ := by
      unfold delta; rw [mul_inv, mul_comm (d ^ 2)⁻¹ b⁻¹, ← mul_assoc, mul_inv_cancel₀ H.bp.ne', one_mul]
    have hlt1 : (d ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hd1 (by decide : 2 ≠ 0))
    exact ((vg_mul_le_r hFw_le).trans (vg_mul_le_l (hclose p hp))).trans_lt (hprod.symm ▸ hlt1)
  exact (vg_mul_le_r h2le).trans_lt (by simpa only [one_mul] using hsum_lt)

private lemma real_pair_eq_zero_of_im_ne_zero {r : ℂ} (hr : r.im ≠ 0) {x y : ℝ}
    (h : (x : ℂ) * r + (y : ℂ) = 0) : x = 0 ∧ y = 0 := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero, zero_mul, Complex.zero_im] at him
  have hx : x = 0 := (mul_eq_zero.mp him).resolve_right hr
  subst hx
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at h
  exact ⟨rfl, Complex.ofReal_eq_zero.mp h⟩

private lemma card_three_split {U : Finset I} (h : U.card = 3) : Uᶜ.card = 3 := by
  have hs : U.card + Uᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I']
  omega

private lemma triple_swap_12 {r₁ r₂ r₃ : I} {U : Finset I} (h : U = {r₁, r₂, r₃}) :
    U = {r₂, r₃, r₁} := by rw [h]; ext l; simp [or_comm, or_left_comm]

private lemma triple_swap_13 {r₁ r₂ r₃ : I} {U : Finset I} (h : U = {r₁, r₂, r₃}) :
    U = {r₃, r₁, r₂} := by rw [h]; ext l; simp [or_comm, or_left_comm]

private lemma triple_swap_23 {r₁ r₂ r₃ : I} {U : Finset I} (h : U = {r₁, r₂, r₃}) :
    U = {r₁, r₃, r₂} := by rw [h]; ext l; simp [or_comm]

private lemma z_fibre_card_le_five' (H : Window μ c u z w V a b) (p : I) :
    (Finset.univ.filter fun t => V.valuation (z t - z p) < a).card ≤ 5 := by
  let Z := Finset.univ.filter fun t => V.valuation (z t - z p) < a
  by_contra! hgt
  have hgt' : 5 < Z.card := hgt
  have hZ : Z = Finset.univ := Finset.eq_univ_of_card Z (by
    have h1 : Z.card ≤ 6 := (Finset.card_le_univ Z).trans_eq fintype_card_I'
    rw [fintype_card_I']; omega)
  obtain ⟨c₀, hc₀⟩ := H.attains
  have hall : ∀ t : I, V.valuation (z t - z c₀) < a := fun t => by
    have htZ : t ∈ Z := hZ.symm ▸ Finset.mem_univ t
    have hcZ : c₀ ∈ Z := hZ.symm ▸ Finset.mem_univ c₀
    have ht := (Finset.mem_filter.mp htZ).2
    have hc := (Finset.mem_filter.mp hcZ).2
    rw [V.valuation.map_sub_swap] at hc
    simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt ht hc
  have hM_pos : 0 < ∑ t : I, mass μ t :=
    Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) Finset.univ_nonempty
  have hM_val : V.valuation (∑ t : I, m μ t) = 1 := by
    rw [show ∑ t : I, m μ t = realK (∑ t : I, mass μ t) by
      rw [map_sum]; exact Finset.sum_congr rfl fun t _ => (real_mass μ t).symm]
    exact const_unit H.hv _ (Complex.ofReal_ne_zero.mpr hM_pos.ne')
  have heq : (∑ t : I, m μ t) * z c₀ = -(∑ t : I, m μ t * (z t - z c₀)) := by
    have : ∑ t : I, m μ t * (z t - z c₀) = (∑ t : I, m μ t * z t) - (∑ t : I, m μ t) * z c₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, H.E.left.1, zero_sub, neg_neg]
  have hval := congrArg V.valuation heq
  rw [map_mul, hM_val, one_mul, hc₀.1, V.valuation.map_neg] at hval
  have hsm : V.valuation (∑ t : I, m μ t * (z t - z c₀)) < a :=
    smallSum H.ap fun t _ => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hall t
  exact hsm.ne hval.symm

private lemma mass_triple_val (H : Window μ c u z w V a b) {U : Finset I} (hU : U.Nonempty) :
    0 < ∑ t ∈ U, mass μ t ∧ V.valuation (∑ t ∈ U, m μ t) = 1 := by
  have hpos : 0 < ∑ t ∈ U, mass μ t := Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) hU
  refine ⟨hpos, ?_⟩
  rw [show ∑ t ∈ U, m μ t = realK (∑ t ∈ U, mass μ t) by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ => (real_mass μ t).symm]
  exact const_unit H.hv _ (Complex.ofReal_ne_zero.mpr hpos.ne')

/-! ### Part 2: `z`-active triple properties and the `w`-fibre sum `A_d` -/

private lemma z_active_ext_z_lt (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U)
    {p l : I} (hp : p ∈ U) (hl : l ∉ U) (hw : V.valuation (w p - w l) = b) :
    V.valuation (force u z p l) < d / b := by
  have hu_le : V.valuation (u p l) ≤ d := M.best p (Finset.mem_univ _) l (Finset.mem_univ _) (.inr hw)
  have hu_lt : V.valuation (u p l) < d := hu_le.lt_of_ne fun heq =>
    (hU.out_gt hp hl).ne' ((M.u_eq_d_iff_z_eq_delta H hw).mp heq)
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have hw_eq : force u z p l * (w p - w l) = u p l := by
    have := L.work p l (gap_ne H.bp hw); unfold force at this ⊢; exact this
  rw [lt_div_iff₀ H.bp, ← hw, ← map_mul, hw_eq]
  exact hu_lt

/-- Minimal active-group and noncollinear-triple interface needed for the size-3 active-group
exclusion (`parallel_three_fibres`, `parallel_two_fibres`, `single_z_triple`,
`transverse_triples`), satisfied both for `1/4 < μ < 1` and for `μ = 1/4` once midpoint
cells and active midpoint triangles have been ruled out. -/
structure NoncollinearActiveCtx (μ c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K)
    (a b d : V.ValueGroup) : Prop where
  no_dup_z : ∀ {U : Finset I} {p q : I}, ActiveGroup V z w b (delta d b) U →
    p ∈ U → q ∈ U → p ≠ q → V.valuation (w p - w q) = b
  no_dup_w : ∀ {U : Finset I} {p q : I}, ActiveGroup V w z a (delta d a) U →
    p ∈ U → q ∈ U → p ≠ q → V.valuation (z p - z q) = a
  card_ge3_z : ∀ {U : Finset I}, ActiveGroup V z w b (delta d b) U → 3 ≤ U.card
  card_ge3_w : ∀ {U : Finset I}, ActiveGroup V w z a (delta d a) U → 3 ≤ U.card
  single_z : ∀ {U₁ U₂ : Finset I} {p₁ p₂ : I}, ActiveGroup V z w b (delta d b) U₁ →
    ActiveGroup V z w b (delta d b) U₂ →
    p₁ ∈ U₁ → p₂ ∈ U₂ → V.valuation (z p₁ - z p₂) < a → U₁ = U₂
  single_w : ∀ {U₁ U₂ : Finset I} {p₁ p₂ : I}, ActiveGroup V w z a (delta d a) U₁ →
    ActiveGroup V w z a (delta d a) U₂ →
    p₁ ∈ U₁ → p₂ ∈ U₂ → V.valuation (w p₁ - w p₂) < b → U₁ = U₂
  canc_z : ∀ {U : Finset I} {i j k : I}, ActiveGroup V z w b (delta d b) U →
    U = {i, j, k} → i ≠ j → i ≠ k → j ≠ k → CancellingTriple μ c V u z w i j k
  canc_w : ∀ {U : Finset I} {i j k : I}, ActiveGroup V w z a (delta d a) U →
    U = {i, j, k} → i ≠ j → i ≠ k → j ≠ k → CancellingTriple μ c V u w z i j k
  noncancel_z : ∀ {U : Finset I} {i j k : I}, ActiveGroup V z w b (delta d b) U →
    U = {i, j, k} → i ≠ j → i ≠ k → j ≠ k →
      let U₀ := V.valuation (u j k); let d₀ := V.valuation (z j - z k)
      V.valuation (CancellingTriple.zNet μ u z i j k) = U₀ ^ 3 * d₀ ∧
      V.valuation (CancellingTriple.zNet μ u z j k i) = U₀ ^ 3 * d₀ ∧
      V.valuation (CancellingTriple.zNet μ u z k i j) = U₀ ^ 3 * d₀
  noncancel_w : ∀ {U : Finset I} {i j k : I}, ActiveGroup V w z a (delta d a) U →
    U = {i, j, k} → i ≠ j → i ≠ k → j ≠ k →
      let U₀ := V.valuation (u j k); let e₀ := V.valuation (w j - w k)
      V.valuation (CancellingTriple.zNet μ u w i j k) = U₀ ^ 3 * e₀ ∧
      V.valuation (CancellingTriple.zNet μ u w j k i) = U₀ ^ 3 * e₀ ∧
      V.valuation (CancellingTriple.zNet μ u w k i j) = U₀ ^ 3 * e₀
  noncol_z : ∀ {U : Finset I} {i j k : I}, ActiveGroup V z w b (delta d b) U →
    U = {i, j, k} → i ≠ j → i ≠ k → j ≠ k →
      ∃ (D₀ v₀ : ℂ),
        Lead V ((z j - z k) / (z k - z i)) D₀ ∧
        Lead V ((w j - w k) / (w k - w i)) v₀ ∧
        D₀.im ≠ 0 ∧ v₀.im ≠ 0 ∧
        dPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) D₀ = 0 ∧
        cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 ∧
        (i ≠ 5 ∧ j ≠ 5 ∧ k ≠ 5 → ArgOutsideSixth v₀ ∧ 1 ≤ ‖v₀ - 2‖ ∧ ‖v₀‖ ≤ 6) ∧
        (i ≠ 5 ∧ j ≠ 5 ∧ k = 5 → (1 : ℝ) / 20 ≤ ‖v₀ - 2‖)
  noncol_w : ∀ {U : Finset I} {i j k : I}, ActiveGroup V w z a (delta d a) U →
    U = {i, j, k} → i ≠ j → i ≠ k → j ≠ k →
      ∃ (D₀ v₀ : ℂ),
        Lead V ((w j - w k) / (w k - w i)) D₀ ∧
        Lead V ((z j - z k) / (z k - z i)) v₀ ∧
        D₀.im ≠ 0 ∧ v₀.im ≠ 0 ∧
        dPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) D₀ = 0 ∧
        cyclicPoly (mass μ j * mass μ k) (mass μ k * mass μ i) (mass μ i * mass μ j) v₀ = 0 ∧
        (i ≠ 5 ∧ j ≠ 5 ∧ k ≠ 5 → ArgOutsideSixth v₀ ∧ 1 ≤ ‖v₀ - 2‖ ∧ ‖v₀‖ ≤ 6) ∧
        (i ≠ 5 ∧ j ≠ 5 ∧ k = 5 → (1 : ℝ) / 20 ≤ ‖v₀ - 2‖)
  prop_z : ∀ {U : Finset I} {i j k : I} (hU : ActiveGroup V z w b (delta d b) U)
    (hUeq : U = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      let cF := u k i ^ 3 * (z k - z i)
      let cw := w k - w i
      ∃ (gi gj gk pi pj pk : V) (lam : ResidueField V) (r₁₂ r₂₃ r₃₁ : ℂ),
        (gi : K) = CancellingTriple.zNet μ u z i j k / cF ∧
        (gj : K) = CancellingTriple.zNet μ u z j k i / cF ∧
        (gk : K) = CancellingTriple.zNet μ u z k i j / cF ∧
        (pi : K) = (w j - w k) / cw ∧
        (pj : K) = (w k - w i) / cw ∧
        (pk : K) = (w i - w j) / cw ∧
        residue V gi ≠ 0 ∧ residue V gj ≠ 0 ∧ residue V gk ≠ 0 ∧
        residue V pi ≠ 0 ∧ residue V pj ≠ 0 ∧ residue V pk ≠ 0 ∧
        lam ≠ 0 ∧
        baseMap (canc_z hU hUeq hij hik hjk).hv (mass μ i : ℂ) * residue V gi = lam * residue V pi ∧
        baseMap (canc_z hU hUeq hij hik hjk).hv (mass μ j : ℂ) * residue V gj = lam * residue V pj ∧
        baseMap (canc_z hU hUeq hij hik hjk).hv (mass μ k : ℂ) * residue V gk = lam * residue V pk ∧
        r₁₂.im ≠ 0 ∧ r₂₃.im ≠ 0 ∧ r₃₁.im ≠ 0 ∧
        Lead V ((m μ i * CancellingTriple.zNet μ u z i j k) / (m μ j * CancellingTriple.zNet μ u z j k i)) r₁₂ ∧
        Lead V ((m μ j * CancellingTriple.zNet μ u z j k i) / (m μ k * CancellingTriple.zNet μ u z k i j)) r₂₃ ∧
        Lead V ((m μ k * CancellingTriple.zNet μ u z k i j) / (m μ i * CancellingTriple.zNet μ u z i j k)) r₃₁
  prop_w : ∀ {U : Finset I} {i j k : I} (hU : ActiveGroup V w z a (delta d a) U)
    (hUeq : U = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      let cF := u k i ^ 3 * (w k - w i)
      let cw := z k - z i
      ∃ (gi gj gk pi pj pk : V) (lam : ResidueField V) (r₁₂ r₂₃ r₃₁ : ℂ),
        (gi : K) = CancellingTriple.zNet μ u w i j k / cF ∧
        (gj : K) = CancellingTriple.zNet μ u w j k i / cF ∧
        (gk : K) = CancellingTriple.zNet μ u w k i j / cF ∧
        (pi : K) = (z j - z k) / cw ∧
        (pj : K) = (z k - z i) / cw ∧
        (pk : K) = (z i - z j) / cw ∧
        residue V gi ≠ 0 ∧ residue V gj ≠ 0 ∧ residue V gk ≠ 0 ∧
        residue V pi ≠ 0 ∧ residue V pj ≠ 0 ∧ residue V pk ≠ 0 ∧
        lam ≠ 0 ∧
        baseMap (canc_w hU hUeq hij hik hjk).hv (mass μ i : ℂ) * residue V gi = lam * residue V pi ∧
        baseMap (canc_w hU hUeq hij hik hjk).hv (mass μ j : ℂ) * residue V gj = lam * residue V pj ∧
        baseMap (canc_w hU hUeq hij hik hjk).hv (mass μ k : ℂ) * residue V gk = lam * residue V pk ∧
        r₁₂.im ≠ 0 ∧ r₂₃.im ≠ 0 ∧ r₃₁.im ≠ 0 ∧
        Lead V ((m μ i * CancellingTriple.zNet μ u w i j k) / (m μ j * CancellingTriple.zNet μ u w j k i)) r₁₂ ∧
        Lead V ((m μ j * CancellingTriple.zNet μ u w j k i) / (m μ k * CancellingTriple.zNet μ u w k i j)) r₂₃ ∧
        Lead V ((m μ k * CancellingTriple.zNet μ u w k i j) / (m μ i * CancellingTriple.zNet μ u w i j k)) r₃₁

lemma NoncollinearActiveCtx.swap (ctx : NoncollinearActiveCtx μ c u z w V a b d) :
    NoncollinearActiveCtx μ c u w z V b a d :=
  ⟨ctx.no_dup_w, ctx.no_dup_z, ctx.card_ge3_w, ctx.card_ge3_z, ctx.single_w, ctx.single_z,
   ctx.canc_w, ctx.canc_z, ctx.noncancel_w, ctx.noncancel_z, ctx.noncol_w, ctx.noncol_z,
   ctx.prop_w, ctx.prop_z⟩

lemma mkNoncollinearActiveCtx_gt_quarter (H : Window μ c u z w V a b) (hquarter : 1 / 4 < μ)
    (gz : Global V z a) (gw : Global V w b) (M : Major V u z w a b d Finset.univ i₁ j₁) :
    NoncollinearActiveCtx μ c u z w V a b d := by
  have hM'_of : ∀ {U : Finset I}, ActiveGroup V w z a (delta d a) U →
      ∃ p q, Major V u w z b a d Finset.univ p q := fun hU => by
    obtain ⟨p, hp, q, hq, hz⟩ := hU.2
    exact ⟨p, q, M.swap_of_cross H hz (hU.close hp hq)⟩
  refine ⟨fun hU hp hq pq => light_no_duplicate_in_active M H hquarter.ne' gz gw hU hp hq pq,
    fun hU hp hq pq => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact light_no_duplicate_in_active M' H.swap hquarter.ne' gw gz hU hp hq pq,
    fun hU => light_active_card_ge_three M H hquarter.ne' gz gw hU,
    fun hU => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact light_active_card_ge_three M' H.swap hquarter.ne' gw gz hU,
    fun hU₁ hU₂ hp₁ hp₂ hlt => light_single_active_per_z_fibre M H hquarter.ne' gz gw hU₁ hU₂ hp₁ hp₂ hlt,
    fun hU₁ hU₂ hp₁ hp₂ hlt => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU₁
      exact light_single_active_per_z_fibre M' H.swap hquarter.ne' gw gz hU₁ hU₂ hp₁ hp₂ hlt,
    fun hU hcard hij hik hjk => light_active_cancelling_triple M H hquarter.ne' gz gw hU hcard hij hik hjk,
    fun hU hcard hij hik hjk => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact light_active_cancelling_triple M' H.swap hquarter.ne' gw gz hU hcard hij hik hjk,
    fun hU hcard hij hik hjk =>
      (light_active_cancelling_triple M H hquarter.ne' gz gw hU hcard hij hik hjk).triple_z_noncancel_ne_quarter hquarter.ne',
    fun hU hcard hij hik hjk => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact (light_active_cancelling_triple M' H.swap hquarter.ne' gw gz hU hcard hij hik hjk).triple_z_noncancel_ne_quarter hquarter.ne',
    fun hU hcard hij hik hjk =>
      (light_active_cancelling_triple M H hquarter.ne' gz gw hU hcard hij hik hjk).noncollinear_triple_gt_quarter hquarter,
    fun hU hcard hij hik hjk => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact (light_active_cancelling_triple M' H.swap hquarter.ne' gw gz hU hcard hij hik hjk).noncollinear_triple_gt_quarter hquarter,
    fun hU hcard hij hik hjk =>
      (light_active_cancelling_triple M H hquarter.ne' gz gw hU hcard hij hik hjk).triple_z_forces_prop_gt_quarter hquarter,
    fun hU hcard hij hik hjk => by
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact (light_active_cancelling_triple M' H.swap hquarter.ne' gw gz hU hcard hij hik hjk).triple_z_forces_prop_gt_quarter hquarter⟩

private lemma z_active_zNet_val (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d)
    (_gz : Global V z a) (_gw : Global V w b)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U)
    {r₁ r₂ r₃ : I} (hcard : U = {r₁, r₂, r₃})
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    V.valuation (CancellingTriple.zNet μ u z r₁ r₂ r₃) = d / b ∧
    V.valuation (CancellingTriple.zNet μ u z r₂ r₃ r₁) = d / b ∧
    V.valuation (CancellingTriple.zNet μ u z r₃ r₁ r₂) = d / b ∧
    a ≤ d / b := by
  have h2U : r₂ ∈ U := by rw [hcard]; simp
  have h3U : r₃ ∈ U := by rw [hcard]; simp
  have hw23 : V.valuation (w r₂ - w r₃) = b := ctx.no_dup_z hU h2U h3U h23
  have hu23 : V.valuation (u r₂ r₃) = d := (M.w_force_eq_peak_of_z_le_delta H hw23 (hU.close h2U h3U)).1
  have hmet : d ^ 2 * V.valuation (z r₂ - z r₃) * b = 1 := by
    have := Cancellation.metric H.E V h23
    rwa [hu23, hw23] at this
  have hZ_eq : V.valuation (u r₂ r₃) ^ 3 * V.valuation (z r₂ - z r₃) = d / b := by
    rw [hu23, eq_div_iff H.bp.ne']
    calc d ^ 3 * V.valuation (z r₂ - z r₃) * b
        = d * (d ^ 2 * V.valuation (z r₂ - z r₃) * b) := by
          rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
      _ = d := by rw [hmet, mul_one]
  have hznc := ctx.noncancel_z hU hcard h12 h13 h23
  exact ⟨hznc.1.trans hZ_eq, hznc.2.1.trans hZ_eq, hznc.2.2.trans hZ_eq,
    (le_div_iff₀ H.bp).mpr M.large⟩

private lemma z_active_unmatched_eq (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d)
    (gz : Global V z a) (gw : Global V w b)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U)
    {r₁ r₂ r₃ : I} (hcard : U = {r₁, r₂, r₃})
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hunm : ∀ l ∉ U, V.valuation (w r₁ - w l) = b) :
    V.valuation (z r₁ - CancellingTriple.zNet μ u z r₁ r₂ r₃) < d / b ∧
    d = a * b ∧ V.valuation (z r₁) = a := by
  have hznc := z_active_zNet_val H M ctx gz gw hU hcard h12 h13 h23
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have hdiff : z r₁ - CancellingTriple.zNet μ u z r₁ r₂ r₃ =
      ∑ l ∈ Uᶜ, m μ l * force u z r₁ l := by
    have htot := L.row r₁
    rw [← Finset.sum_add_sum_compl U (fun l => m μ l * force u z r₁ l)] at htot
    have hUsum : ∑ l ∈ U, m μ l * force u z r₁ l = CancellingTriple.zNet μ u z r₁ r₂ r₃ := by
      rw [hcard, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      unfold CancellingTriple.zNet; simp [force]
    rw [hUsum] at htot; exact sub_eq_of_eq_add' htot.symm
  have hsm : V.valuation (z r₁ - CancellingTriple.zNet μ u z r₁ r₂ r₃) < d / b := by
    rw [hdiff]
    apply smallSum (H.ap.trans_le hznc.2.2.2)
    intro l hl
    rw [map_mul, mval H.hv H.hm, one_mul]
    exact z_active_ext_z_lt H M hU (by rw [hcard]; simp) (Finset.mem_compl.mp hl)
      (hunm l (Finset.mem_compl.mp hl))
  have hz1_eq : V.valuation (z r₁) = d / b := by
    have heq := V.valuation.map_add_eq_of_lt_right (x := z r₁ - CancellingTriple.zNet μ u z r₁ r₂ r₃)
      (y := CancellingTriple.zNet μ u z r₁ r₂ r₃)
      (by rw [hznc.1]; exact hsm)
    rw [sub_add_cancel, hznc.1] at heq
    exact heq
  have ha_eq : d / b = a := le_antisymm (hz1_eq ▸ gz r₁) hznc.2.2.2
  exact ⟨hsm, (div_eq_iff H.bp.ne').mp ha_eq, hz1_eq.trans ha_eq⟩

private lemma z_active_at_most_one_unmatched (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d)
    (gz : Global V z a) (gw : Global V w b)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U)
    {r₁ r₂ r₃ : I} (hcard : U = {r₁, r₂, r₃})
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hunm1 : ∀ l ∉ U, V.valuation (w r₁ - w l) = b)
    (hunm2 : ∀ l ∉ U, V.valuation (w r₂ - w l) = b) : False := by
  have ⟨hd1, hdab, hz1a⟩ := z_active_unmatched_eq H M ctx gz gw hU hcard h12 h13 h23 hunm1
  have ⟨hd2, _, hz2a⟩ := z_active_unmatched_eq H M ctx gz gw hU
    (triple_swap_12 hcard) h23 h12.symm h13.symm hunm2
  obtain ⟨_, _, _, _, _, _, _, r₁₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hr₁₂_im, _, _, hlead, _, _⟩ := ctx.prop_z hU hcard h12 h13 h23
  have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
  rw [ha_eq] at hd1 hd2
  have hval_n1 : V.valuation (CancellingTriple.zNet μ u z r₁ r₂ r₃) = a := by
    have := (z_active_zNet_val H M ctx gz gw hU hcard h12 h13 h23).1; rwa [ha_eq] at this
  have hval_n2 : V.valuation (CancellingTriple.zNet μ u z r₂ r₃ r₁) = a := by
    have := (z_active_zNet_val H M ctx gz gw hU hcard h12 h13 h23).2.1; rwa [ha_eq] at this
  have hmr_val : V.valuation (m μ r₁ / m μ r₂) = 1 := by
    rw [V.valuation.map_div, mval H.hv H.hm, mval H.hv H.hm, div_one]
  have hdiff_lt : V.valuation ((m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ r₃) /
      (m μ r₂ * CancellingTriple.zNet μ u z r₂ r₃ r₁) -
      constC ((mass μ r₁ / mass μ r₂ : ℝ) : ℂ)) < 1 := by
    have hmr_eq : constC ((mass μ r₁ / mass μ r₂ : ℝ) : ℂ) = m μ r₁ / m μ r₂ := by
      rw [← real_mass μ r₁, ← real_mass μ r₂]; exact map_div₀ realK _ _
    rw [hmr_eq]
    have hrew : (m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ r₃) /
        (m μ r₂ * CancellingTriple.zNet μ u z r₂ r₃ r₁) - m μ r₁ / m μ r₂ =
        (m μ r₁ / m μ r₂) *
        (((CancellingTriple.zNet μ u z r₁ r₂ r₃ - z r₁) + (z r₁ - z r₂) +
          (z r₂ - CancellingTriple.zNet μ u z r₂ r₃ r₁)) /
          CancellingTriple.zNet μ u z r₂ r₃ r₁) := by
      have hm2ne : m μ r₂ ≠ 0 := V.valuation.pos_iff.mp (by rw [mval H.hv H.hm]; exact zero_lt_one)
      have hn2ne : CancellingTriple.zNet μ u z r₂ r₃ r₁ ≠ 0 :=
        V.valuation.pos_iff.mp (H.ap.trans_eq hval_n2.symm)
      field_simp; ring
    rw [hrew, map_mul, hmr_val, one_mul, V.valuation.map_div, hval_n2, div_lt_one₀ H.ap]
    apply V.valuation.map_add_lt
    · apply V.valuation.map_add_lt
      · rw [V.valuation.map_sub_swap]; exact hd1
      · exact (hU.close (by rw [hcard]; simp) (by rw [hcard]; simp)).trans_lt (delta_lt_a H M.large)
    · exact hd2
  have heq : r₁₂ = ((mass μ r₁ / mass μ r₂ : ℝ) : ℂ) :=
    hlead.unique hdiff_lt H.hv
  rw [heq, Complex.ofReal_im] at hr₁₂_im
  exact hr₁₂_im rfl

private lemma w_fibre_z_sum_eq (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d)
    (_gz : Global V z a) (gw : Global V w b) (hdab : d = a * b)
    {U₁ : Finset I} (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hno_out : ∀ x ∉ U₁, ∀ y ∉ U₁, V.valuation (w x - w y) = b →
      delta d b < V.valuation (z x - z y)) :
    (∀ {r₁ r₂ r₃ : I}, U₁ = {r₁, r₂, r₃} → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      V.valuation ((∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w r₁) < b), m μ l * z l) -
        m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ r₃) < a) ∧
    (∀ p : I, (∀ r ∈ U₁, V.valuation (w p - w r) = b) →
      V.valuation (∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w p) < b), m μ l * z l) < a) := by
  have hdb_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
  have hpair_lt : ∀ x y : I, V.valuation (w x - w y) = b →
      (x ∉ U₁ ∨ y ∉ U₁) → V.valuation (force u z x y) < a := by
    intro x y hxy hor
    rw [← hdb_eq]
    by_cases hx : x ∈ U₁
    · exact z_active_ext_z_lt H M hU₁ hx (hor.resolve_left (not_not.mpr hx)) hxy
    · by_cases hy : y ∈ U₁
      · rw [force_flip H.E V y x]
        exact z_active_ext_z_lt H M hU₁ hy hx (by rwa [V.valuation.map_sub_swap])
      · have hgt := hno_out x hx y hy hxy
        have hu_le := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inr hxy)
        have hu_lt := hu_le.lt_of_ne fun heq => hgt.ne' ((M.u_eq_d_iff_z_eq_delta H hxy).mp heq)
        have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have hw_eq : force u z x y * (w x - w y) = u x y := by
          have := L.work x y (gap_ne H.bp hxy); unfold force at this ⊢; exact this
        rw [lt_div_iff₀ H.bp, ← hxy, ← map_mul, hw_eq]
        exact hu_lt
  have hfib_gap : ∀ p x y : I,
      x ∈ Finset.univ.filter (fun l => V.valuation (w l - w p) < b) →
      y ∈ (Finset.univ.filter (fun l => V.valuation (w l - w p) < b))ᶜ →
      V.valuation (w x - w y) = b := fun p x y hx hy => by
    have hxw := (Finset.mem_filter.mp hx).2
    have hyw : V.valuation (w y - w p) = b := (V.valuation.map_sub_le (gw y) (gw p)).antisymm
      (le_of_not_gt fun hlt => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    rw [show w x - w y = (w x - w p) - (w y - w p) by ring,
      V.valuation.map_sub_eq_of_lt_right (hxw.trans_eq hyw.symm), hyw]
  constructor
  · intro r₁ r₂ r₃ hcard h12 h13 h23
    let W := Finset.univ.filter fun l => V.valuation (w l - w r₁) < b
    have hr₁U : r₁ ∈ U₁ := by rw [hcard]; simp
    have hr₂U : r₂ ∈ U₁ := by rw [hcard]; simp
    have hr₃U : r₃ ∈ U₁ := by rw [hcard]; simp
    have hr₁W : r₁ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩
    have hr₂Wc : r₂ ∈ Wᶜ := Finset.mem_compl.mpr fun h =>
      (Finset.mem_filter.mp h).2.ne (ctx.no_dup_z hU₁ hr₂U hr₁U h12.symm)
    have hr₃Wc : r₃ ∈ Wᶜ := Finset.mem_compl.mpr fun h =>
      (Finset.mem_filter.mp h).2.ne (ctx.no_dup_z hU₁ hr₃U hr₁U h13.symm)
    have hW_U : ∀ x ∈ W, x ∈ U₁ → x = r₁ := fun x hx hxU => by
      by_contra hne
      exact (Finset.mem_filter.mp hx).2.ne (ctx.no_dup_z hU₁ hxU hr₁U hne)
    rw [sum_cut_coord H.E W, ← Finset.sum_erase_add W _ hr₁W]
    have hnet_split : ∑ y ∈ Wᶜ, m μ r₁ * m μ y * force u z r₁ y =
        m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ r₃ +
        ∑ y ∈ (Wᶜ.erase r₂).erase r₃, m μ r₁ * m μ y * force u z r₁ y := by
      have hr₃' : r₃ ∈ Wᶜ.erase r₂ := Finset.mem_erase.mpr ⟨h23.symm, hr₃Wc⟩
      rw [← Finset.sum_erase_add Wᶜ _ hr₂Wc, ← Finset.sum_erase_add (Wᶜ.erase r₂) _ hr₃']
      unfold CancellingTriple.zNet; ring
    rw [hnet_split, show (∑ x ∈ W.erase r₁, ∑ y ∈ Wᶜ, m μ x * m μ y * force u z x y) +
        (m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ r₃ +
          ∑ y ∈ (Wᶜ.erase r₂).erase r₃, m μ r₁ * m μ y * force u z r₁ y) -
        m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ r₃ =
        (∑ x ∈ W.erase r₁, ∑ y ∈ Wᶜ, m μ x * m μ y * force u z x y) +
        ∑ y ∈ (Wᶜ.erase r₂).erase r₃, m μ r₁ * m μ y * force u z r₁ y by ring]
    apply V.valuation.map_add_lt
    · apply smallSum H.ap; intro x hx
      apply smallSum H.ap; intro y hy
      rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      have hxU : x ∉ U₁ := fun hxU => (Finset.mem_erase.mp hx).1 (hW_U x (Finset.mem_of_mem_erase hx) hxU)
      exact hpair_lt x y (hfib_gap r₁ x y (Finset.mem_of_mem_erase hx) hy) (.inl hxU)
    · apply smallSum H.ap; intro y hy
      rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      have hyU : y ∉ U₁ := fun hyU => by
        rw [hcard] at hyU; simp only [Finset.mem_insert, Finset.mem_singleton] at hyU
        rcases hyU with rfl | rfl | rfl
        · exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) hr₁W
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1 rfl
        · exact (Finset.mem_erase.mp hy).1 rfl
      exact hpair_lt r₁ y (hfib_gap r₁ r₁ y hr₁W (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) (.inr hyU)
  · intro p hp
    let W := Finset.univ.filter fun l => V.valuation (w l - w p) < b
    rw [sum_cut_coord H.E W]
    apply smallSum H.ap; intro x hx
    apply smallSum H.ap; intro y hy
    rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
    have hxU : x ∉ U₁ := fun hxU => by
      have h1 := (Finset.mem_filter.mp hx).2
      rw [V.valuation.map_sub_swap] at h1
      exact h1.ne (hp x hxU)
    exact hpair_lt x y (hfib_gap p x y hx hy) (.inl hxU)

/-! ### Part 3: Parallel triples (3 shared `w`-fibres and 2 shared `w`-fibres) -/

private lemma two_z_triples_of_d_gt (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d)
    (gz : Global V z a) (gw : Global V w b) (hgt : a * b < d)
    {U₁ : Finset I} (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hsz : ∀ U, ActiveGroup V z w b (delta d b) U → U.card = 3) :
    ∃ U₂ : Finset I, ActiveGroup V z w b (delta d b) U₂ ∧ Disjoint U₁ U₂ ∧
      U₁ ∪ U₂ = Finset.univ ∧
      ∀ r ∈ U₁, ∃ s ∈ U₂, V.valuation (w r - w s) < b := by
  have hc1 : U₁.card = 3 := hsz U₁ hU₁
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hcard1⟩ := Finset.card_eq_three.mp hc1
  have ha_lt : a < d / b := (lt_div_iff₀ H.bp).mpr hgt
  have hmatch : ∀ r ∈ U₁, ∃ s ∈ U₁ᶜ, V.valuation (w r - w s) < b := by
    intro r hr
    by_contra! hall
    have hsep : ∀ l ∉ U₁, V.valuation (w r - w l) = b := fun l hl =>
      (V.valuation.map_sub_le (gw r) (gw l)).antisymm (hall l (Finset.mem_compl.mpr hl))
    have hbad : d = a * b := by
      rw [hcard1] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact (z_active_unmatched_eq H M ctx gz gw hU₁ hcard1 h12 h13 h23 hsep).2.1
      · exact (z_active_unmatched_eq H M ctx gz gw hU₁ (triple_swap_12 hcard1) h23 h12.symm h13.symm hsep).2.1
      · exact (z_active_unmatched_eq H M ctx gz gw hU₁ (triple_swap_13 hcard1) h13.symm h23.symm h12 hsep).2.1
    exact hgt.ne hbad.symm
  obtain ⟨s₁, hs₁, hw1⟩ := hmatch r₁ (by rw [hcard1]; simp)
  obtain ⟨s₂, hs₂, hw2⟩ := hmatch r₂ (by rw [hcard1]; simp)
  obtain ⟨s₃, hs₃, hw3⟩ := hmatch r₃ (by rw [hcard1]; simp)
  have hsep_s : ∀ {x y sx sy : I}, x ∈ U₁ → y ∈ U₁ → x ≠ y →
      V.valuation (w x - w sx) < b → V.valuation (w y - w sy) < b → sx ≠ sy := by
    intro x y sx sy hx hy xy h1 h2 heq; subst sy
    rw [V.valuation.map_sub_swap (w y) (w sx)] at h2
    have := V.valuation.map_add_lt h1 h2
    rw [sub_add_sub_cancel] at this
    exact this.ne (ctx.no_dup_z hU₁ hx hy xy)
  have hs12 : s₁ ≠ s₂ := hsep_s (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12 hw1 hw2
  have hs13 : s₁ ≠ s₃ := hsep_s (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13 hw1 hw3
  have hs23 : s₂ ≠ s₃ := hsep_s (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23 hw2 hw3
  have hUc_eq : U₁ᶜ = {s₁, s₂, s₃} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hs12, hs13]),
          Finset.card_pair hs23, card_three_split hc1])).symm
  have hs_wgap : ∀ {x y sx sy : I}, x ∈ U₁ → y ∈ U₁ → x ≠ y →
      V.valuation (w x - w sx) < b → V.valuation (w y - w sy) < b →
      V.valuation (w sx - w sy) = b := fun {x y sx sy} hx hy xy h1 h2 => by
    have hxy := ctx.no_dup_z hU₁ hx hy xy
    have hrew : w sx - w sy = (w sx - w x) + (w x - w y) + (w y - w sy) := by ring
    have h1' : V.valuation (w sx - w x) < b := by rwa [V.valuation.map_sub_swap]
    rw [hrew, V.valuation.map_add_eq_of_lt_left
      (by rw [V.valuation.map_add_eq_of_lt_right (h1'.trans_eq hxy.symm), hxy]; exact h2),
      V.valuation.map_add_eq_of_lt_right (h1'.trans_eq hxy.symm), hxy]
  have hws12 : V.valuation (w s₁ - w s₂) = b := hs_wgap (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12 hw1 hw2
  have hws13 : V.valuation (w s₁ - w s₃) = b := hs_wgap (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13 hw1 hw3
  have hws23 : V.valuation (w s₂ - w s₃) = b := hs_wgap (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23 hw2 hw3
  -- Each r_k's z-row forces V(F_z r_k s_k) = d / b, and each s_k's z-row forces a z-δ partner in U₁ᶜ!
  have hFz_match : ∀ (r s y t : I), U₁ = {r, y, t} → r ≠ y → r ≠ t → y ≠ t →
      s ∈ U₁ᶜ → V.valuation (w r - w s) < b →
      (∀ l ∈ U₁ᶜ, l ≠ s → V.valuation (w r - w l) = b) →
      V.valuation (force u z r s) = d / b := by
    intro r s y t hcard hry hrt hyt hsU hws hoth
    have hznc := (z_active_zNet_val H M ctx gz gw hU₁ hcard hry hrt hyt).1
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have hdiff : m μ s * force u z r s =
        z r - CancellingTriple.zNet μ u z r y t -
        ∑ l ∈ U₁ᶜ.erase s, m μ l * force u z r l := by
      have htot := L.row r
      rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z r l),
        ← Finset.sum_erase_add U₁ᶜ _ hsU] at htot
      have hUsum : ∑ l ∈ U₁, m μ l * force u z r l = CancellingTriple.zNet μ u z r y t := by
        rw [hcard, Finset.sum_insert (by simp [hry, hrt]), Finset.sum_pair hyt]
        unfold CancellingTriple.zNet; simp [force]
      linear_combination htot - hUsum
    have hval := congrArg V.valuation hdiff
    rw [map_mul, mval H.hv H.hm, one_mul] at hval
    rw [hval]
    have hsum_lt : V.valuation (∑ l ∈ U₁ᶜ.erase s, m μ l * force u z r l) < d / b := by
      apply smallSum (H.ap.trans ha_lt); intro l hl
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact z_active_ext_z_lt H M hU₁ (by rw [hcard]; simp)
        (Finset.mem_compl.mp (Finset.mem_of_mem_erase hl))
        (hoth l (Finset.mem_of_mem_erase hl) (Finset.mem_erase.mp hl).1)
    have hsub1 : V.valuation (z r - CancellingTriple.zNet μ u z r y t) = d / b := by
      rw [V.valuation.map_sub_eq_of_lt_right (((gz r).trans_lt ha_lt).trans_eq hznc.symm), hznc]
    rw [V.valuation.map_sub_eq_of_lt_left (hsum_lt.trans_eq hsub1.symm), hsub1]
  have hF1 : V.valuation (force u z r₁ s₁) = d / b := hFz_match r₁ s₁ r₂ r₃ hcard1 h12 h13 h23 hs₁ hw1
    (fun l hl hne => by
      rw [hUc_eq] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with h | h | h
      · exact (hne h).elim
      · rw [h, show w r₁ - w s₂ = (w r₁ - w s₁) + (w s₁ - w s₂) by ring,
          V.valuation.map_add_eq_of_lt_right (hw1.trans_eq hws12.symm), hws12]
      · rw [h, show w r₁ - w s₃ = (w r₁ - w s₁) + (w s₁ - w s₃) by ring,
          V.valuation.map_add_eq_of_lt_right (hw1.trans_eq hws13.symm), hws13])
  have hF2 : V.valuation (force u z r₂ s₂) = d / b := hFz_match r₂ s₂ r₃ r₁ (triple_swap_12 hcard1) h23 h12.symm h13.symm hs₂ hw2
    (fun l hl hne => by
      rw [hUc_eq] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with h | h | h
      · have h21 : V.valuation (w s₂ - w s₁) = b := by rw [V.valuation.map_sub_swap]; exact hws12
        rw [h, show w r₂ - w s₁ = (w r₂ - w s₂) + (w s₂ - w s₁) by ring,
          V.valuation.map_add_eq_of_lt_right (hw2.trans_eq h21.symm), h21]
      · exact (hne h).elim
      · rw [h, show w r₂ - w s₃ = (w r₂ - w s₂) + (w s₂ - w s₃) by ring,
          V.valuation.map_add_eq_of_lt_right (hw2.trans_eq hws23.symm), hws23])
  have hF3 : V.valuation (force u z r₃ s₃) = d / b := hFz_match r₃ s₃ r₁ r₂ (triple_swap_13 hcard1) h13.symm h23.symm h12 hs₃ hw3
    (fun l hl hne => by
      rw [hUc_eq] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with h | h | h
      · have h31 : V.valuation (w s₃ - w s₁) = b := by rw [V.valuation.map_sub_swap]; exact hws13
        rw [h, show w r₃ - w s₁ = (w r₃ - w s₃) + (w s₃ - w s₁) by ring,
          V.valuation.map_add_eq_of_lt_right (hw3.trans_eq h31.symm), h31]
      · have h32 : V.valuation (w s₃ - w s₂) = b := by rw [V.valuation.map_sub_swap]; exact hws23
        rw [h, show w r₃ - w s₂ = (w r₃ - w s₃) + (w s₃ - w s₂) by ring,
          V.valuation.map_add_eq_of_lt_right (hw3.trans_eq h32.symm), h32]
      · exact (hne h).elim)
  have hpartner : ∀ (s r s' s'' : I), s ∈ U₁ᶜ → r ∈ U₁ → V.valuation (force u z r s) = d / b →
      U₁ᶜ = {s, s', s''} → s ≠ s' → s ≠ s'' → s' ≠ s'' →
      V.valuation (w s - w s') = b → V.valuation (w s - w s'') = b →
      (∀ y ∈ U₁, y ≠ r → V.valuation (w y - w s) = b) →
      V.valuation (z s - z s') ≤ delta d b ∨ V.valuation (z s - z s'') ≤ delta d b := by
    intro s r s' s'' hsU hrU hFr hUceq hss' hss'' hs's'' hws' hws'' hothU
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have hdiff : m μ s' * force u z s s' + m μ s'' * force u z s s'' =
        z s - m μ r * force u z s r - ∑ y ∈ U₁.erase r, m μ y * force u z s y := by
      have htot := L.row s
      rw [← Finset.sum_add_sum_compl U₁ (fun y => m μ y * force u z s y),
        ← Finset.sum_erase_add U₁ _ hrU, hUceq,
        Finset.sum_insert (by simp [hss', hss'']), Finset.sum_pair hs's''] at htot
      simp only [force, sub_self, mul_zero, zero_add] at htot ⊢
      linear_combination htot
    have hval_r : V.valuation (m μ r * force u z s r) = d / b := by
      rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V r s, hFr]
    have hsum_U : V.valuation (∑ y ∈ U₁.erase r, m μ y * force u z s y) < d / b := by
      apply smallSum (H.ap.trans ha_lt); intro y hy
      rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V y s]
      exact z_active_ext_z_lt H M hU₁ (Finset.mem_of_mem_erase hy) (Finset.mem_compl.mp hsU)
        (hothU y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1)
    have hsum_eq : V.valuation (m μ s' * force u z s s' + m μ s'' * force u z s s'') = d / b := by
      rw [hdiff, V.valuation.map_sub_eq_of_lt_left
        (hsum_U.trans_eq (by rw [V.valuation.map_sub_eq_of_lt_right (((gz s).trans_lt ha_lt).trans_eq hval_r.symm), hval_r])),
        V.valuation.map_sub_eq_of_lt_right (((gz s).trans_lt ha_lt).trans_eq hval_r.symm), hval_r]
    have hbig : d / b ≤ V.valuation (force u z s s') ∨ d / b ≤ V.valuation (force u z s s'') := by
      by_contra! hlt
      have h1 : V.valuation (m μ s' * force u z s s' + m μ s'' * force u z s s'') < d / b :=
        V.valuation.map_add_lt
          (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hlt.1)
          (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hlt.2)
      exact h1.ne hsum_eq
    rcases hbig with hb1 | hb2
    · left
      have heq := le_antisymm (M.w_sep_z_force_le H hws') hb1
      have hw_eq : force u z s s' * (w s - w s') = u s s' := by
        have := L.work s s' hss'; unfold force at this ⊢; exact this
      have hu_eq : V.valuation (u s s') = d := by
        have := congrArg (· * b) heq
        rw [← hws', ← map_mul, hw_eq, hws', div_mul_cancel₀ _ H.bp.ne'] at this
        exact this
      exact ((M.u_eq_d_iff_z_eq_delta H hws').mp hu_eq).le
    · right
      have heq := le_antisymm (M.w_sep_z_force_le H hws'') hb2
      have hw_eq : force u z s s'' * (w s - w s'') = u s s'' := by
        have := L.work s s'' hss''; unfold force at this ⊢; exact this
      have hu_eq : V.valuation (u s s'') = d := by
        have := congrArg (· * b) heq
        rw [← hws'', ← map_mul, hw_eq, hws'', div_mul_cancel₀ _ H.bp.ne'] at this
        exact this
      exact ((M.u_eq_d_iff_z_eq_delta H hws'').mp hu_eq).le
  have hgap_cross : ∀ {x y sy : I}, x ∈ U₁ → y ∈ U₁ → x ≠ y →
      V.valuation (w y - w sy) < b → V.valuation (w x - w sy) = b := fun {x y sy} hx hy xy h => by
    have hxy := ctx.no_dup_z hU₁ hx hy xy
    rw [show w x - w sy = (w x - w y) + (w y - w sy) by ring,
      V.valuation.map_add_eq_of_lt_left (h.trans_eq hxy.symm), hxy]
  have hp1 := hpartner s₁ r₁ s₂ s₃ hs₁ (by rw [hcard1]; simp) hF1 hUc_eq hs12 hs13 hs23 hws12 hws13
    (fun y hy hne => by
      rw [hcard1] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hgap_cross (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12.symm hw1
      · exact hgap_cross (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13.symm hw1)
  have hp2 := hpartner s₂ r₂ s₃ s₁ hs₂ (by rw [hcard1]; simp) hF2 (triple_swap_12 hUc_eq) hs23 hs12.symm hs13.symm
    hws23 (by rwa [V.valuation.map_sub_swap])
    (fun y hy hne => by
      rw [hcard1] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hgap_cross (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12 hw2
      · exact (hne rfl).elim
      · exact hgap_cross (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23.symm hw2)
  have hp3 := hpartner s₃ r₃ s₁ s₂ hs₃ (by rw [hcard1]; simp) hF3 (triple_swap_13 hUc_eq) hs13.symm hs23.symm hs12
    (by rwa [V.valuation.map_sub_swap]) (by rwa [V.valuation.map_sub_swap])
    (fun y hy hne => by
      rw [hcard1] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hgap_cross (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13 hw3
      · exact hgap_cross (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23 hw3
      · exact (hne rfl).elim)
  -- Connectivity on 3 vertices with min-degree ≥ 1 puts all of {s₁, s₂, s₃} in zGroup s₁!
  let U₂ := zGroup V z (delta d b) s₁
  have h12_z : V.valuation (z s₁ - z s₂) ≤ delta d b ∧ V.valuation (z s₁ - z s₃) ≤ delta d b := by
    have trans_z : ∀ {x y t : I}, V.valuation (z x - z y) ≤ delta d b →
        V.valuation (z y - z t) ≤ delta d b → V.valuation (z x - z t) ≤ delta d b := fun h1 h2 => by
      simpa only [sub_add_sub_cancel] using V.valuation.map_add_le h1 h2
    rcases hp1 with h12' | h13'
    · rcases hp3 with h31' | h32'
      · exact ⟨h12', by rwa [V.valuation.map_sub_swap]⟩
      · exact ⟨h12', trans_z h12' (by rwa [V.valuation.map_sub_swap])⟩
    · rcases hp2 with h23' | h21'
      · exact ⟨trans_z h13' (by rwa [V.valuation.map_sub_swap]), h13'⟩
      · exact ⟨by rwa [V.valuation.map_sub_swap], h13'⟩
  have hs2_U2 : s₂ ∈ U₂ := mem_zGroup.mpr (by rw [V.valuation.map_sub_swap]; exact h12_z.1)
  have hs3_U2 : s₃ ∈ U₂ := mem_zGroup.mpr (by rw [V.valuation.map_sub_swap]; exact h12_z.2)
  have hU2_act : ActiveGroup V z w b (delta d b) U₂ := ⟨⟨s₁, rfl⟩, s₁, self_mem_zGroup s₁, s₂, hs2_U2, hws12⟩
  have hU2_eq : U₂ = U₁ᶜ := by
    have hc2 : U₂.card = 3 := hsz U₂ hU2_act
    rw [hUc_eq]
    exact (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with h | h | h
          · rw [h]; exact self_mem_zGroup s₁
          · rw [h]; exact hs2_U2
          · rw [h]; exact hs3_U2)
      (by rw [Finset.card_insert_of_notMem (by simp [hs12, hs13]),
            Finset.card_pair hs23, hc2])).symm
  refine ⟨U₂, hU2_act, by rw [hU2_eq]; exact disjoint_compl_right,
    by rw [hU2_eq]; exact Finset.union_compl U₁, ?_⟩
  intro r hr
  rw [hcard1] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨s₁, hU2_eq ▸ hs₁, hw1⟩
  · exact ⟨s₂, hU2_eq ▸ hs₂, hw2⟩
  · exact ⟨s₃, hU2_eq ▸ hs₃, hw3⟩

private lemma parallel_three_fibres_impossible (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d) (hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b)
    {U₁ U₂ : Finset I}
    (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hU₂ : ActiveGroup V z w b (delta d b) U₂)
    (hdisj : Disjoint U₁ U₂) (huniv : U₁ ∪ U₂ = Finset.univ)
    (hc1 : U₁.card = 3) (hc2 : U₂.card = 3)
    (hmatch : ∀ r ∈ U₁, ∃ s ∈ U₂, V.valuation (w r - w s) < b) : False := by
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hcard1⟩ := Finset.card_eq_three.mp hc1
  obtain ⟨s₁, hs₁, hw1⟩ := hmatch r₁ (by rw [hcard1]; simp)
  obtain ⟨s₂, hs₂, hw2⟩ := hmatch r₂ (by rw [hcard1]; simp)
  obtain ⟨s₃, hs₃, hw3⟩ := hmatch r₃ (by rw [hcard1]; simp)
  have hsep_s : ∀ {x y sx sy : I}, x ∈ U₁ → y ∈ U₁ → x ≠ y →
      V.valuation (w x - w sx) < b → V.valuation (w y - w sy) < b → sx ≠ sy := by
    intro x y sx sy hx hy xy h1 h2 heq; subst sy
    rw [V.valuation.map_sub_swap (w y) (w sx)] at h2
    exact (V.valuation.map_add_lt h1 h2).ne (by rw [sub_add_sub_cancel]; exact ctx.no_dup_z hU₁ hx hy xy)
  have hs12 : s₁ ≠ s₂ := hsep_s (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12 hw1 hw2
  have hs13 : s₁ ≠ s₃ := hsep_s (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13 hw1 hw3
  have hs23 : s₂ ≠ s₃ := hsep_s (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23 hw2 hw3
  have hcard2 : U₂ = {s₁, s₂, s₃} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hs12, hs13]),
          Finset.card_pair hs23, hc2])).symm
  -- Distinct z-fibres give Z₁, Z₂ nonzero with M₁ Z₁ + M₂ Z₂ = 0 and Z₁ ≠ Z₂.
  have hz_sep : V.valuation (z r₁ - z s₁) = a := by
    by_contra hne
    have hlt := (V.valuation.map_sub_le (gz r₁) (gz s₁)).lt_of_ne hne
    have heq := ctx.single_z hU₁ hU₂ (by rw [hcard1]; simp) hs₁ hlt
    have hr1_U1 : r₁ ∈ U₁ := by rw [hcard1]; simp
    exact Finset.disjoint_left.mp hdisj hr1_U1 (heq ▸ hr1_U1)
  have ⟨hM₁_pos, hM₁_val⟩ := mass_triple_val H (U := U₁) ⟨r₁, by rw [hcard1]; simp⟩
  have ⟨hM₂_pos, hM₂_val⟩ := mass_triple_val H (U := U₂) ⟨s₁, hs₁⟩
  have hδa : delta d b < a := delta_lt_a H M.large
  have hsum_z : (∑ r ∈ U₁, m μ r * z r) + (∑ s ∈ U₂, m μ s * z s) = 0 := by
    rw [← Finset.sum_union hdisj, huniv, H.E.left.1]
  have hrel_z : V.valuation ((∑ r ∈ U₁, m μ r) * z r₁ + (∑ s ∈ U₂, m μ s) * z s₁) < a := by
    have hrew : (∑ r ∈ U₁, m μ r) * z r₁ + (∑ s ∈ U₂, m μ s) * z s₁ =
        -(∑ r ∈ U₁, m μ r * (z r - z r₁)) - (∑ s ∈ U₂, m μ s * (z s - z s₁)) := by
      have d1 : ∑ r ∈ U₁, m μ r * (z r - z r₁) = (∑ r ∈ U₁, m μ r * z r) - (∑ r ∈ U₁, m μ r) * z r₁ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have d2 : ∑ s ∈ U₂, m μ s * (z s - z s₁) = (∑ s ∈ U₂, m μ s * z s) - (∑ s ∈ U₂, m μ s) * z s₁ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [d1, d2]; linear_combination hsum_z
    rw [hrew]
    apply V.valuation.map_sub_lt
    · rw [V.valuation.map_neg]
      exact smallSum H.ap fun r hr => by
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact (hU₁.close hr (by rw [hcard1]; simp)).trans_lt hδa
    · exact smallSum H.ap fun s hs => by
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact (hU₂.close hs hs₁).trans_lt hδa
  have hz1_eq : V.valuation (z r₁) = a := by
    obtain ⟨c₀, hc₀⟩ := H.attains
    have hc_mem : c₀ ∈ U₁ ∪ U₂ := huniv ▸ Finset.mem_univ c₀
    rcases Finset.mem_union.mp hc_mem with hcU₁ | hcU₂
    · have := V.valuation.map_add_eq_of_lt_right (x := z r₁ - z c₀) (y := z c₀)
        (by rw [hc₀.1]; exact (hU₁.close (by rw [hcard1]; simp) hcU₁).trans_lt hδa)
      rwa [sub_add_cancel, hc₀.1] at this
    · have hzs1 : V.valuation (z s₁) = a := by
        have := V.valuation.map_add_eq_of_lt_right (x := z s₁ - z c₀) (y := z c₀)
          (by rw [hc₀.1]; exact (hU₂.close hs₁ hcU₂).trans_lt hδa)
        rwa [sub_add_cancel, hc₀.1] at this
      have hM2z : V.valuation ((∑ s ∈ U₂, m μ s) * z s₁) = a := by rw [map_mul, hM₂_val, one_mul, hzs1]
      have := V.valuation.map_sub_eq_of_lt_right (x := (∑ r ∈ U₁, m μ r) * z r₁ + (∑ s ∈ U₂, m μ s) * z s₁)
        (y := (∑ s ∈ U₂, m μ s) * z s₁) (by rw [hM2z]; exact hrel_z)
      rw [add_sub_cancel_right, map_mul, hM₁_val, one_mul, hM2z] at this
      exact this
  -- By (8) and ∑ m_i w_i = 0, both S₁ = ∑_{U₁} m_r w_r and S₂ = ∑_{U₂} m_s w_s are < b!
  let S₁ := ∑ r ∈ U₁, m μ r * w r
  let S₂ := ∑ s ∈ U₂, m μ s * w s
  have hS_sum : S₁ + S₂ = 0 := by
    change (∑ r ∈ U₁, m μ r * w r) + (∑ s ∈ U₂, m μ s * w s) = 0
    rw [← Finset.sum_union hdisj, huniv, H.E.right.1]
  have hS_tr : V.valuation (z r₁ * S₁ + z s₁ * S₂) < a * b := by
    have htr := moment_trace_lt_ab H
    have hrew : z r₁ * S₁ + z s₁ * S₂ =
        (∑ i, m μ i * z i * w i) -
        (∑ r ∈ U₁, m μ r * (z r - z r₁) * w r) -
        (∑ s ∈ U₂, m μ s * (z s - z s₁) * w s) := by
      have hun : ∑ i, m μ i * z i * w i = (∑ r ∈ U₁, m μ r * z r * w r) + (∑ s ∈ U₂, m μ s * z s * w s) := by
        rw [← Finset.sum_union hdisj, huniv]
      have d1 : ∑ r ∈ U₁, m μ r * (z r - z r₁) * w r = (∑ r ∈ U₁, m μ r * z r * w r) - z r₁ * S₁ := by
        change _ = _ - z r₁ * ∑ r ∈ U₁, m μ r * w r
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have d2 : ∑ s ∈ U₂, m μ s * (z s - z s₁) * w s = (∑ s ∈ U₂, m μ s * z s * w s) - z s₁ * S₂ := by
        change _ = _ - z s₁ * ∑ s ∈ U₂, m μ s * w s
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linear_combination -hun + d1 + d2
    rw [hrew]
    apply V.valuation.map_sub_lt
    · apply V.valuation.map_sub_lt htr
      exact smallSum (mul_pos H.ap H.bp) fun r hr => by
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (vg_mul_le_l (gw r)).trans_lt (vg_mul_lt_r ((hU₁.close hr (by rw [hcard1]; simp)).trans_lt hδa) H.bp)
    · exact smallSum (mul_pos H.ap H.bp) fun s hs => by
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (vg_mul_le_l (gw s)).trans_lt (vg_mul_lt_r ((hU₂.close hs hs₁).trans_lt hδa) H.bp)
  have hS1_lt : V.valuation S₁ < b := by
    have heq : (z r₁ - z s₁) * S₁ = z r₁ * S₁ + z s₁ * S₂ := by linear_combination -z s₁ * hS_sum
    have hval := congrArg V.valuation heq
    rw [map_mul, hz_sep] at hval
    exact lt_of_mul_lt_mul_left (hval.trans_lt hS_tr) H.ap.le
  have hS2_lt : V.valuation S₂ < b := by
    have : S₂ = -S₁ := by linear_combination hS_sum
    rwa [this, V.valuation.map_neg]
  -- Rewrite S₁, S₂ using w s_k ≈ w r_k and eliminate w r₃!
  have hS2_r : V.valuation (m μ s₁ * w r₁ + m μ s₂ * w r₂ + m μ s₃ * w r₃) < b := by
    have hrew : m μ s₁ * w r₁ + m μ s₂ * w r₂ + m μ s₃ * w r₃ =
        S₂ + (m μ s₁ * (w r₁ - w s₁) + m μ s₂ * (w r₂ - w s₂) + m μ s₃ * (w r₃ - w s₃)) := by
      change _ = (∑ s ∈ U₂, m μ s * w s) + _
      rw [hcard2, Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_pair hs23]; ring
    rw [hrew]
    apply V.valuation.map_add_lt hS2_lt
    apply V.valuation.map_add_lt
    · apply V.valuation.map_add_lt
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hw1
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hw2
    · rw [map_mul, mval H.hv H.hm, one_mul]; exact hw3
  have hS1_r : V.valuation (m μ r₁ * w r₁ + m μ r₂ * w r₂ + m μ r₃ * w r₃) < b := by
    have : m μ r₁ * w r₁ + m μ r₂ * w r₂ + m μ r₃ * w r₃ = S₁ := by
      change _ = ∑ r ∈ U₁, m μ r * w r
      rw [hcard1, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
    rwa [this]
  set M₁ := ∑ r ∈ U₁, mass μ r
  set M₂ := ∑ s ∈ U₂, mass μ s
  let c₁ : ℝ := M₂ * mass μ r₁ - M₁ * mass μ s₁
  let c₂ : ℝ := M₂ * mass μ r₂ - M₁ * mass μ s₂
  have hlin : V.valuation (realK c₁ * (w r₁ - w r₃) + realK c₂ * (w r₂ - w r₃)) < b := by
    have hM1k : realK M₁ = m μ r₁ + m μ r₂ + m μ r₃ := by
      dsimp only [M₁]; rw [hcard1, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      simp only [map_add, real_mass]; ring
    have hM2k : realK M₂ = m μ s₁ + m μ s₂ + m μ s₃ := by
      dsimp only [M₂]; rw [hcard2, Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_pair hs23]
      simp only [map_add, real_mass]; ring
    have hrew : realK c₁ * (w r₁ - w r₃) + realK c₂ * (w r₂ - w r₃) =
        realK M₂ * (m μ r₁ * w r₁ + m μ r₂ * w r₂ + m μ r₃ * w r₃) -
        realK M₁ * (m μ s₁ * w r₁ + m μ s₂ * w r₂ + m μ s₃ * w r₃) := by
      dsimp only [c₁, c₂]
      simp only [map_sub, map_mul, real_mass, hM1k, hM2k]; ring
    rw [hrew]
    exact V.valuation.map_sub_lt
      (by rw [map_mul, show V.valuation (realK M₂) = 1 from const_unit H.hv (M₂ : ℂ) (Complex.ofReal_ne_zero.mpr hM₂_pos.ne'), one_mul]; exact hS1_r)
      (by rw [map_mul, show V.valuation (realK M₁) = 1 from const_unit H.hv (M₁ : ℂ) (Complex.ofReal_ne_zero.mpr hM₁_pos.ne'), one_mul]; exact hS2_r)
  -- Divide by w r₃ - w r₁ (valuation b) and compare with v₀ from noncollinear_triple!
  obtain ⟨_, v₀, _, hLv, _, hvim, _, _, _, _⟩ := ctx.noncol_z hU₁ hcard1 h12 h13 h23
  have hw31 : V.valuation (w r₃ - w r₁) = b := ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13.symm
  have hw31_ne : w r₃ - w r₁ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw31.symm)
  have hdiv_lt : V.valuation (realK c₂ * ((w r₂ - w r₃) / (w r₃ - w r₁)) - realK c₁) < 1 := by
    have hrew : realK c₂ * ((w r₂ - w r₃) / (w r₃ - w r₁)) - realK c₁ =
        (realK c₁ * (w r₁ - w r₃) + realK c₂ * (w r₂ - w r₃)) / (w r₃ - w r₁) := by
      field_simp; ring
    rw [hrew, V.valuation.map_div, hw31, div_lt_one₀ H.bp]; exact hlin
  have hconst_lt : V.valuation (constC ((c₂ : ℂ) * v₀ - (c₁ : ℂ))) < 1 := by
    have hrew : constC ((c₂ : ℂ) * v₀ - (c₁ : ℂ)) =
        (realK c₂ * ((w r₂ - w r₃) / (w r₃ - w r₁)) - realK c₁) -
        realK c₂ * ((w r₂ - w r₃) / (w r₃ - w r₁) - constC v₀) := by
      simp only [map_sub, map_mul, show ∀ x : ℝ, realK x = constC (x : ℂ) from fun _ => rfl]; ring
    rw [hrew]
    apply V.valuation.map_sub_lt hdiv_lt
    rw [map_mul]
    exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt (by simpa only [one_mul] using (show V.valuation _ < 1 from hLv))
  have hc_zero : (c₂ : ℂ) * v₀ + ((-c₁ : ℝ) : ℂ) = 0 := by
    have h0 : (c₂ : ℂ) * v₀ - (c₁ : ℂ) = 0 := by
      by_contra hne; exact hconst_lt.ne (const_unit H.hv _ hne)
    push_cast; linear_combination h0
  obtain ⟨hc2_zero, hc1_zero⟩ := real_pair_eq_zero_of_im_ne_zero hvim hc_zero
  have hc1_0 : M₂ * mass μ r₁ = M₁ * mass μ s₁ := by dsimp only [c₁] at hc1_zero; linarith
  have hc2_0 : M₂ * mass μ r₂ = M₁ * mass μ s₂ := by dsimp only [c₂] at hc2_zero; linarith
  have hc3_0 : M₂ * mass μ r₃ = M₁ * mass μ s₃ := by
    have h1 : M₁ = mass μ r₁ + mass μ r₂ + mass μ r₃ := by
      dsimp only [M₁]; rw [hcard1, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
    have h2 : M₂ = mass μ s₁ + mass μ s₂ + mass μ s₃ := by
      dsimp only [M₂]; rw [hcard2, Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_pair hs23]; ring
    linear_combination -M₂ * h1 + M₁ * h2 - hc1_0 - hc2_0
  -- Exactly one of the 6 distinct labels equals 5, so mass triples are (1,1,1) and (1,1,μ).
  have hdisj_ne : ∀ r ∈ U₁, ∀ s ∈ U₂, r ≠ s := fun r hr s hs e => Finset.disjoint_left.mp hdisj hr (e ▸ hs)
  have hcontra_mass : ∀ {r s : I}, r ≠ 5 → s ≠ 5 → M₂ * mass μ r = M₁ * mass μ s →
      (5 ∈ U₁ ∨ 5 ∈ U₂) → False := by
    intro r s hr5 hs5 heq h5
    have hmr : mass μ r = 1 := by unfold mass; simp [show r.val < 5 by have := r.isLt; have : r.val ≠ 5 := fun e => hr5 (Fin.ext e); omega]
    have hms : mass μ s = 1 := by unfold mass; simp [show s.val < 5 by have := s.isLt; have : s.val ≠ 5 := fun e => hs5 (Fin.ext e); omega]
    rw [hmr, hms, mul_one, mul_one] at heq
    have hM_1 : ∀ U : Finset I, U.card = 3 → 5 ∉ U → ∑ t ∈ U, mass μ t = 3 := fun U hUc h5U => by
      have : ∀ t ∈ U, mass μ t = 1 := fun t ht => by
        have ht5 : t ≠ 5 := fun e => h5U (e ▸ ht)
        unfold mass; simp [show t.val < 5 by have := t.isLt; have : t.val ≠ 5 := fun e => ht5 (Fin.ext e); omega]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hUc]; norm_num
    have hM_mu : ∀ U : Finset I, U.card = 3 → 5 ∈ U → ∑ t ∈ U, mass μ t = 2 + μ := fun U hUc h5U => by
      rw [← Finset.sum_erase_add U (mass μ) h5U]
      have hrest : ∀ t ∈ U.erase 5, mass μ t = 1 := fun t ht => by
        have ht5 : t ≠ 5 := (Finset.mem_erase.mp ht).1
        unfold mass; simp [show t.val < 5 by have := t.isLt; have : t.val ≠ 5 := fun e => ht5 (Fin.ext e); omega]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem h5U, hUc]
      simp only [mass]; norm_num
    rcases h5 with h51 | h52
    · have h5n2 : 5 ∉ U₂ := fun h => Finset.disjoint_left.mp hdisj h51 h
      rw [show M₁ = 2 + μ from hM_mu U₁ hc1 h51, show M₂ = 3 from hM_1 U₂ hc2 h5n2] at heq
      linarith
    · have h5n1 : 5 ∉ U₁ := fun h => Finset.disjoint_left.mp hdisj h h52
      rw [show M₁ = 3 from hM_1 U₁ hc1 h5n1, show M₂ = 2 + μ from hM_mu U₂ hc2 h52] at heq
      linarith
  have h5in : (5 : I) ∈ U₁ ∨ (5 : I) ∈ U₂ := Finset.mem_union.mp (huniv ▸ Finset.mem_univ 5)
  by_cases h1 : r₁ ≠ 5 ∧ s₁ ≠ 5
  · exact hcontra_mass h1.1 h1.2 hc1_0 h5in
  · by_cases h2 : r₂ ≠ 5 ∧ s₂ ≠ 5
    · exact hcontra_mass h2.1 h2.2 hc2_0 h5in
    · apply hcontra_mass _ _ hc3_0 h5in
      · intro e
        rcases not_and_or.mp h1 with h1' | h1'
        · exact h13 ((not_not.mp h1').trans e.symm)
        · rcases not_and_or.mp h2 with h2' | h2'
          · exact h23 ((not_not.mp h2').trans e.symm)
          · exact hdisj_ne r₃ (by rw [hcard1]; simp) s₂ hs₂ (e.trans (not_not.mp h2').symm)
      · intro e
        rcases not_and_or.mp h1 with h1' | h1'
        · rcases not_and_or.mp h2 with h2' | h2'
          · exact h12 ((not_not.mp h1').trans (not_not.mp h2').symm)
          · exact hs23 (e.trans (not_not.mp h2').symm).symm
        · exact hs13 ((not_not.mp h1').trans e.symm)

private lemma parallel_two_fibres_impossible (H : Window μ c u z w V a b)
    (hlow : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d) (hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b) (hdab : d = a * b)
    {U₁ U₂ : Finset I}
    (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hU₂ : ActiveGroup V z w b (delta d b) U₂)
    (hdisj : Disjoint U₁ U₂) (huniv : U₁ ∪ U₂ = Finset.univ)
    (hc1 : U₁.card = 3) (hc2 : U₂.card = 3)
    (hnot3 : ¬ ∀ r ∈ U₁, ∃ s ∈ U₂, V.valuation (w r - w s) < b) : False := by
  have ⟨hc_pos, h200⟩ := lower_200 H.hm hlow
  -- WLOG swap U₁, U₂ so U₁ is all-light (5 ∉ U₁)!
  have hlight : ∃ (A B : Finset I),
      ActiveGroup V z w b (delta d b) A ∧ ActiveGroup V z w b (delta d b) B ∧
      Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = 3 ∧ B.card = 3 ∧
      (5 : I) ∉ A ∧ ¬ ∀ r ∈ A, ∃ s ∈ B, V.valuation (w r - w s) < b := by
    by_cases h5 : (5 : I) ∉ U₁
    · exact ⟨U₁, U₂, hU₁, hU₂, hdisj, huniv, hc1, hc2, h5, hnot3⟩
    · have h51 : (5 : I) ∈ U₁ := not_not.mp h5
      have h5n2 : (5 : I) ∉ U₂ := fun h => Finset.disjoint_left.mp hdisj h51 h
      refine ⟨U₂, U₁, hU₂, hU₁, hdisj.symm, by rw [Finset.union_comm]; exact huniv, hc2, hc1, h5n2, ?_⟩
      intro hall
      apply hnot3
      intro r hr
      by_contra! hno
      obtain ⟨r₁, r₂, r₃, h12, h13, h23, hA⟩ := Finset.card_eq_three.mp hc2
      obtain ⟨t₁, ht₁, hwt1⟩ := hall r₁ (by rw [hA]; simp)
      obtain ⟨t₂, ht₂, hwt2⟩ := hall r₂ (by rw [hA]; simp)
      obtain ⟨t₃, ht₃, hwt3⟩ := hall r₃ (by rw [hA]; simp)
      have hsep : ∀ {x y sx sy : I}, x ∈ U₂ → y ∈ U₂ → x ≠ y →
          V.valuation (w x - w sx) < b → V.valuation (w y - w sy) < b → sx ≠ sy := by
        intro x y sx sy hx hy xy h1 h2 e; subst sy
        rw [V.valuation.map_sub_swap (w y) (w sx)] at h2
        exact (V.valuation.map_add_lt h1 h2).ne (by rw [sub_add_sub_cancel]; exact ctx.no_dup_z hU₂ hx hy xy)
      have hU1_eq : U₁ = {t₁, t₂, t₃} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hsep (by rw [hA]; simp) (by rw [hA]; simp) h12 hwt1 hwt2, hsep (by rw [hA]; simp) (by rw [hA]; simp) h13 hwt1 hwt3]),
              Finset.card_pair (hsep (by rw [hA]; simp) (by rw [hA]; simp) h23 hwt2 hwt3), hc1])).symm
      rw [hU1_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hno r₁ (by rw [hA]; simp)).not_gt (by rwa [V.valuation.map_sub_swap])
      · exact (hno r₂ (by rw [hA]; simp)).not_gt (by rwa [V.valuation.map_sub_swap])
      · exact (hno r₃ (by rw [hA]; simp)).not_gt (by rwa [V.valuation.map_sub_swap])
  obtain ⟨A, B, hA, hB, hdisj, huniv, hcA, hcB, h5nA, hnot3⟩ := hlight
  push Not at hnot3
  obtain ⟨r₁, hr₁A, hunm_r1⟩ := hnot3
  have hr1_sep : ∀ l ∉ A, V.valuation (w r₁ - w l) = b := fun l hl =>
    (V.valuation.map_sub_le (gw r₁) (gw l)).antisymm (hunm_r1 l (by
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ l) with h | h
      · exact (hl h).elim
      · exact h))
  -- Extract r₂, r₃ ∈ A, both must match distinct s₂, s₃ ∈ B!
  have hex_r23 : ∃ r₂ r₃ : I, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ A = {r₁, r₂, r₃} := by
    obtain ⟨x, y, z₀, hxy, hxz, hyz, hAe⟩ := Finset.card_eq_three.mp hcA
    have hr : r₁ = x ∨ r₁ = y ∨ r₁ = z₀ := by
      have : r₁ ∈ ({x, y, z₀} : Finset I) := hAe ▸ hr₁A; simpa using this
    rcases hr with rfl | rfl | rfl
    · exact ⟨y, z₀, hxy, hxz, hyz, hAe⟩
    · exact ⟨z₀, x, hyz, hxy.symm, hxz.symm, triple_swap_12 hAe⟩
    · exact ⟨x, y, hxz.symm, hyz.symm, hxy, triple_swap_13 hAe⟩
  obtain ⟨r₂, r₃, h12, h13, h23, hcardA⟩ := hex_r23
  have hmatch_rk : ∀ r ∈ A, r ≠ r₁ → ∃ s ∈ B, V.valuation (w r - w s) < b := by
    intro r hr hne; by_contra! hall
    have hsep : ∀ l ∉ A, V.valuation (w r - w l) = b := fun l hl =>
      (V.valuation.map_sub_le (gw r) (gw l)).antisymm (hall l (by
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ l) with h | h
        · exact (hl h).elim
        · exact h))
    rw [hcardA] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hne rfl
    · exact z_active_at_most_one_unmatched H M ctx gz gw hA hcardA h12 h13 h23 hr1_sep hsep
    · exact z_active_at_most_one_unmatched H M ctx gz gw hA (triple_swap_23 hcardA) h13 h12 h23.symm hr1_sep hsep
  obtain ⟨s₂, hs₂B, hw2⟩ := hmatch_rk r₂ (by rw [hcardA]; simp) h12.symm
  obtain ⟨s₃, hs₃B, hw3⟩ := hmatch_rk r₃ (by rw [hcardA]; simp) h13.symm
  have hs23 : s₂ ≠ s₃ := fun e => by
    subst s₃; rw [V.valuation.map_sub_swap (w r₃) (w s₂)] at hw3
    exact (V.valuation.map_add_lt hw2 hw3).ne (by rw [sub_add_sub_cancel]; exact ctx.no_dup_z hA (by rw [hcardA]; simp) (by rw [hcardA]; simp) h23)
  have hex_s1 : ∃ s₁ ∈ B, s₁ ≠ s₂ ∧ s₁ ≠ s₃ := by
    by_contra! hall
    have hsub : B ⊆ {s₂, s₃} := fun l hl => by
      by_cases e : l = s₂
      · simp [e]
      · simp [hall l hl e]
    have : B.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hs23)
    omega
  obtain ⟨s₁, hs₁B, hs12, hs13⟩ := hex_s1
  have hcardB : B = {s₁, s₂, s₃} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hs12, hs13]),
          Finset.card_pair hs23, hcB])).symm
  -- Masses: A is all-light (1, 1, 1), M_A = 3, M_B = 2 + μ.
  have hmr1 : mass μ r₁ = 1 := by
    have hne : r₁ ≠ 5 := fun e => h5nA (e ▸ hr₁A)
    unfold mass; simp [show r₁.val < 5 by have := r₁.isLt; have : r₁.val ≠ 5 := fun e => hne (Fin.ext e); omega]
  have hmr2 : mass μ r₂ = 1 := by
    have hne : r₂ ≠ 5 := fun e => h5nA (e ▸ by rw [hcardA]; simp)
    unfold mass; simp [show r₂.val < 5 by have := r₂.isLt; have : r₂.val ≠ 5 := fun e => hne (Fin.ext e); omega]
  have hmr3 : mass μ r₃ = 1 := by
    have hne : r₃ ≠ 5 := fun e => h5nA (e ▸ by rw [hcardA]; simp)
    unfold mass; simp [show r₃.val < 5 by have := r₃.isLt; have : r₃.val ≠ 5 := fun e => hne (Fin.ext e); omega]
  have hMA : ∑ r ∈ A, mass μ r = 3 := by
    rw [hcardA, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hmr1, hmr2, hmr3]; norm_num
  have h5B : (5 : I) ∈ B := by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ 5) with h | h
    · exact (h5nA h).elim
    · exact h
  have hMB : ∑ s ∈ B, mass μ s = 2 + μ := by
    rw [← Finset.sum_erase_add B (mass μ) h5B]
    have hrest : ∀ s ∈ B.erase 5, mass μ s = 1 := fun s hs => by
      have hs5 : s ≠ 5 := (Finset.mem_erase.mp hs).1
      unfold mass; simp [show s.val < 5 by have := s.isLt; have : s.val ≠ 5 := fun e => hs5 (Fin.ext e); omega]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem h5B, hcB]
    norm_num [mass]
  -- Distinct z-fibres and V(z r₁) = a, z s_k / z r₁ ≈ -3 / (2 + μ).
  have hAB_zsep : ∀ r ∈ A, ∀ s ∈ B, V.valuation (z r - z s) = a := fun r hr s hs => by
    by_contra hne
    have hlt := (V.valuation.map_sub_le (gz r) (gz s)).lt_of_ne hne
    have heq := ctx.single_z hA hB hr hs hlt
    exact Finset.disjoint_left.mp hdisj hr (heq ▸ hr)
  have ⟨hdu1, _, hzr1_a⟩ := z_active_unmatched_eq H M ctx gz gw hA hcardA h12 h13 h23 hr1_sep
  have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
  rw [ha_eq] at hdu1
  have hδa : delta d b < a := delta_lt_a H M.large
  have hzr_rel : V.valuation (z s₁ - realK (-(3 / (2 + μ))) * z r₁) < a := by
    have hsum_z : (∑ r ∈ A, m μ r * z r) + (∑ s ∈ B, m μ s * z s) = 0 := by
      rw [← Finset.sum_union hdisj, huniv, H.E.left.1]
    have hMAk : ∑ r ∈ A, m μ r = realK 3 := by
      rw [← hMA, map_sum]; exact Finset.sum_congr rfl fun t _ => (real_mass μ t).symm
    have hMBk : ∑ s ∈ B, m μ s = realK (2 + μ) := by
      rw [← hMB, map_sum]; exact Finset.sum_congr rfl fun t _ => (real_mass μ t).symm
    have h2μ_pos : 0 < 2 + μ := by linarith [H.hm]
    have hrew : realK (2 + μ) * (z s₁ - realK (-(3 / (2 + μ))) * z r₁) =
        -(∑ r ∈ A, m μ r * (z r - z r₁)) - (∑ s ∈ B, m μ s * (z s - z s₁)) := by
      have hk : realK (2 + μ) * realK (-(3 / (2 + μ))) = -realK 3 := by
        rw [← map_mul, ← map_neg]; congr 1; field_simp [h2μ_pos.ne']
      have d1 : ∑ r ∈ A, m μ r * (z r - z r₁) = (∑ r ∈ A, m μ r * z r) - realK 3 * z r₁ := by
        rw [← hMAk, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have d2 : ∑ s ∈ B, m μ s * (z s - z s₁) = (∑ s ∈ B, m μ s * z s) - realK (2 + μ) * z s₁ := by
        rw [← hMBk, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [d1, d2] at *
      linear_combination hsum_z - z r₁ * hk
    have hval := congrArg V.valuation hrew
    have h2μ_val : V.valuation (realK (2 + μ)) = 1 :=
      const_unit H.hv ((2 + μ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr h2μ_pos.ne')
    rw [map_mul, h2μ_val, one_mul] at hval
    rw [hval]
    apply V.valuation.map_sub_lt
    · rw [V.valuation.map_neg]
      exact smallSum H.ap fun r hr => by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (hA.close hr hr₁A).trans_lt hδa
    · exact smallSum H.ap fun s hs => by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (hB.close hs hs₁B).trans_lt hδa
  -- Light cyclic norm bounds for zNet r₂ / zNet r₁ and zNet r₃ / zNet r₁!
  have hlight_ratio : ∀ (rk ro : I), A = {rk, r₁, ro} → rk ≠ r₁ → rk ≠ ro → r₁ ≠ ro →
      rk ≠ 5 → r₁ ≠ 5 → ro ≠ 5 →
      ∃ vk : ℂ, ‖vk‖ ≤ 6 ∧
        V.valuation (CancellingTriple.zNet μ u z rk r₁ ro - constC vk * z r₁) < a := by
    intro rk ro hArot hkr1 hkro hr1o hk5 h15 ho5
    have hT := ctx.canc_z hA hArot hkr1 hkro hr1o
    obtain ⟨gi, gj, _, pi, pj, _, lam, vk, _, _, hgi, hgj, _, hpi, hpj, _,
      _, _, _, _, _, _, hlamn, hprop_i, hprop_j, _, _, _, _, hlead, _, _⟩ := ctx.prop_z hA hArot hkr1 hkro hr1o
    obtain ⟨_, v₀, _, hLv₀, _, _, _, _, hlight_b, _⟩ := ctx.noncol_z hA hArot hkr1 hkro hr1o
    have hvk_eq : vk = v₀ := by
      obtain ⟨_, v₁, _, _, _, hLv₁, _, _, _, _⟩ := hT.residue_lifts
      have hv10 : v₁ = v₀ := hLv₁.unique hLv₀ H.hv
      have hpeq : pi = ⟨(w r₁ - w ro) / (w ro - w rk), by
        have hs := hT.scales; exact (V.valuation_le_one_iff _).mp (by
          rw [V.valuation.map_div, hs.2.2.2.2.2.1, div_self hs.2.1.ne'])⟩ := Subtype.ext hpi
      have hp1 : pj = 1 := Subtype.ext (by
        rw [hpj]; exact div_self (V.valuation.pos_iff.mp (hT.scales.2.1.trans_eq hT.scales.2.2.2.2.2.1.symm)))
      have hden_v : V.valuation ((⟨m μ r₁, H.hv _⟩ * gj : V) : K) = 1 := by
        rw [show ((⟨m μ r₁, H.hv _⟩ * gj : V) : K) = m μ r₁ * (gj : K) from rfl,
          map_mul, mval H.hv H.hm, one_mul, hgj, V.valuation.map_div,
          (ctx.noncancel_z hA hArot hkr1 hkro hr1o).2.1, map_mul, map_pow,
          hT.scales.2.2.2.1, hT.scales.2.2.2.2.2.2.2.1,
          div_self (mul_pos (pow_pos hT.scales.1 3) hT.scales.2.2.1).ne']
      have hmem : (m μ rk * CancellingTriple.zNet μ u z rk r₁ ro) /
          (m μ r₁ * CancellingTriple.zNet μ u z r₁ ro rk) ∈ V :=
        (V.valuation_le_one_iff _).mp (by
          have := V.valuation.map_add_le hlead.le ((V.valuation_le_one_iff _).mpr (H.hv vk))
          simpa only [sub_add_cancel] using this)
      have hres_l : residue V ⟨_, hmem⟩ = baseMap H.hv vk := sub_eq_zero.mp (by
        rw [show baseMap H.hv vk = residue V ⟨constC vk, H.hv vk⟩ from rfl, ← map_sub]
        exact (res_zero _).mpr hlead)
      have hcfn : u ro rk ^ 3 * (z ro - z rk) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 (V.valuation.pos_iff.mp (hT.scales.1.trans_eq hT.scales.2.2.2.1.symm)))
          (V.valuation.pos_iff.mp (hT.scales.2.2.1.trans_eq hT.scales.2.2.2.2.2.2.2.1.symm))
      have hmul : (⟨_, hmem⟩ : V) * (⟨m μ r₁, H.hv _⟩ * gj) = ⟨m μ rk, H.hv _⟩ * gi :=
        Subtype.ext (by
          change ((m μ rk * CancellingTriple.zNet μ u z rk r₁ ro) /
            (m μ r₁ * CancellingTriple.zNet μ u z r₁ ro rk)) * (m μ r₁ * (gj : K)) = m μ rk * (gi : K)
          rw [hgi, hgj]
          have hdn : m μ r₁ * CancellingTriple.zNet μ u z r₁ ro rk ≠ 0 := by
            intro e
            have h0 : ((⟨m μ r₁, H.hv _⟩ * gj : V) : K) = 0 := by
              change m μ r₁ * (gj : K) = 0
              rw [hgj, show m μ r₁ * (CancellingTriple.zNet μ u z r₁ ro rk / (u ro rk ^ 3 * (z ro - z rk))) =
                (m μ r₁ * CancellingTriple.zNet μ u z r₁ ro rk) / (u ro rk ^ 3 * (z ro - z rk)) by ring, e, zero_div]
            exact (V.valuation.pos_iff.mp (zero_lt_one.trans_eq hden_v.symm)) h0
          rw [show m μ rk * (CancellingTriple.zNet μ u z rk r₁ ro / (u ro rk ^ 3 * (z ro - z rk))) =
              (m μ rk * CancellingTriple.zNet μ u z rk r₁ ro) / (u ro rk ^ 3 * (z ro - z rk)) by ring,
            show m μ r₁ * (CancellingTriple.zNet μ u z r₁ ro rk / (u ro rk ^ 3 * (z ro - z rk))) =
              (m μ r₁ * CancellingTriple.zNet μ u z r₁ ro rk) / (u ro rk ^ 3 * (z ro - z rk)) by ring,
            mul_div_assoc', div_mul_cancel₀ _ hdn])
      have hr := congrArg (residue V) hmul
      rw [map_mul, hres_l, map_mul, map_mul] at hr
      have hratio : baseMap H.hv vk * (baseMap H.hv (mass μ r₁ : ℂ) * residue V gj) =
          baseMap H.hv (mass μ rk : ℂ) * residue V gi := hr
      rw [hprop_i, hprop_j, hp1, map_one, mul_one] at hratio
      have hpi_r : residue V pi = baseMap H.hv v₀ := by
        obtain ⟨_, v₁', _, _, _, hLv₁', _, hres₁', _, _, _⟩ := hT.residue_lifts
        have hv10' : v₁' = v₀ := hLv₁'.unique hLv₀ H.hv
        rw [hpeq, ← hv10']; exact hres₁'
      rw [hpi_r] at hratio
      exact (baseMap H.hv).injective (mul_right_cancel₀ hlamn (by linear_combination hratio))
    have hvk_norm : ‖vk‖ ≤ 6 := hvk_eq ▸ (hlight_b ⟨hk5, h15, ho5⟩).2.2
    have hm_rk : m μ rk = 1 := by
      rw [← real_mass]; unfold mass
      simp [show rk.val < 5 by have := rk.isLt; have : rk.val ≠ 5 := fun e => hk5 (Fin.ext e); omega]
    have hm_r1 : m μ r₁ = 1 := by
      rw [← real_mass]; unfold mass
      simp [show r₁.val < 5 by have := r₁.isLt; have : r₁.val ≠ 5 := fun e => h15 (Fin.ext e); omega]
    have hval_n1 : V.valuation (CancellingTriple.zNet μ u z r₁ ro rk) = a := by
      have := (z_active_zNet_val H M ctx gz gw hA (triple_swap_12 hArot) hr1o hkr1.symm hkro.symm).1
      rwa [ha_eq] at this
    have hn1_ne : CancellingTriple.zNet μ u z r₁ ro rk ≠ 0 :=
      V.valuation.pos_iff.mp (H.ap.trans_eq hval_n1.symm)
    have hsub1 : V.valuation (CancellingTriple.zNet μ u z rk r₁ ro / CancellingTriple.zNet μ u z r₁ ro rk - constC vk) < 1 := by
      change V.valuation (_ - constC vk) < 1 at hlead
      rwa [hm_rk, hm_r1, one_mul, one_mul] at hlead
    have hsub_n1 : V.valuation (CancellingTriple.zNet μ u z rk r₁ ro - constC vk * CancellingTriple.zNet μ u z r₁ ro rk) < a := by
      have hrew : CancellingTriple.zNet μ u z rk r₁ ro - constC vk * CancellingTriple.zNet μ u z r₁ ro rk =
          (CancellingTriple.zNet μ u z rk r₁ ro / CancellingTriple.zNet μ u z r₁ ro rk - constC vk) *
          CancellingTriple.zNet μ u z r₁ ro rk := by field_simp
      rw [hrew, map_mul, hval_n1]
      simpa only [one_mul] using vg_mul_lt_r hsub1 H.ap
    have hnet1_eq : CancellingTriple.zNet μ u z r₁ ro rk = CancellingTriple.zNet μ u z r₁ r₂ r₃ := by
      have hset : ({ro, rk} : Finset I) = {r₂, r₃} := by
        have := hArot.symm.trans hcardA
        ext l; have hl := Finset.ext_iff.mp this l
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl ⊢
        constructor
        · intro h
          rcases h with rfl | rfl
          · rcases hl.mp (Or.inr (Or.inr rfl)) with e | e | e
            · exact (hr1o e.symm).elim
            · exact .inl e
            · exact .inr e
          · rcases hl.mp (Or.inl rfl) with e | e | e
            · exact (hkr1 e).elim
            · exact .inl e
            · exact .inr e
        · intro h
          rcases h with rfl | rfl
          · rcases hl.mpr (Or.inr (Or.inl rfl)) with e | e | e
            · exact .inr e
            · exact (h12 e.symm).elim
            · exact .inl e
          · rcases hl.mpr (Or.inr (Or.inr rfl)) with e | e | e
            · exact .inr e
            · exact (h13 e.symm).elim
            · exact .inl e
      have hsum : ∑ l ∈ ({ro, rk} : Finset I), m μ l * force u z r₁ l =
          ∑ l ∈ ({r₂, r₃} : Finset I), m μ l * force u z r₁ l := by rw [hset]
      rw [Finset.sum_pair hkro.symm, Finset.sum_pair h23] at hsum
      exact hsum
    rw [hnet1_eq] at hsub_n1
    refine ⟨vk, hvk_norm, ?_⟩
    have hrew : CancellingTriple.zNet μ u z rk r₁ ro - constC vk * z r₁ =
        (CancellingTriple.zNet μ u z rk r₁ ro - constC vk * CancellingTriple.zNet μ u z r₁ r₂ r₃) -
        constC vk * (z r₁ - CancellingTriple.zNet μ u z r₁ r₂ r₃) := by ring
    rw [hrew]
    apply V.valuation.map_sub_lt hsub_n1
    rw [map_mul]
    exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv vk))).trans_lt (by simpa only [one_mul] using hdu1)
  obtain ⟨v₂, hv₂_norm, hv₂_cl⟩ := hlight_ratio r₂ r₃
    (by rw [hcardA]; ext l; simp [or_left_comm]) h12.symm h23 h13
    (fun e => h5nA (e ▸ by rw [hcardA]; simp)) (fun e => h5nA (e ▸ hr₁A)) (fun e => h5nA (e ▸ by rw [hcardA]; simp))
  obtain ⟨v₃, hv₃_norm, hv₃_cl⟩ := hlight_ratio r₃ r₂
    (by rw [hcardA]; ext l; simp [or_comm, or_left_comm]) h13.symm h23.symm h12
    (fun e => h5nA (e ▸ by rw [hcardA]; simp)) (fun e => h5nA (e ▸ hr₁A)) (fun e => h5nA (e ▸ by rw [hcardA]; simp))
  -- From r_k's z-row, m_{s_k} * u_{r_k s_k}^3 ≈ (1 - v_k) / (1 + 3/(2+μ)), norm ≤ 7!
  have hlink_est : ∀ (rk ro sk : I) (vk : ℂ),
      A = {rk, r₁, ro} → rk ≠ r₁ → rk ≠ ro → r₁ ≠ ro →
      sk ∈ B → V.valuation (w rk - w sk) < b →
      ‖vk‖ ≤ 6 →
      V.valuation (CancellingTriple.zNet μ u z rk r₁ ro - constC vk * z r₁) < a →
      ∃ r : ℝ, 0 < r ∧ r ^ 3 = mass μ rk ^ 3 * mass μ sk ^ 2 * 7 ∧
        Estimate V (m μ rk * m μ sk * u rk sk) r := by
    intro rk ro sk vk hArot hkr1 hkro hr1o hskB hwsk hvn hvcl
    let D : ℝ := 1 + 3 / (2 + μ)
    have hD_ge : 1 ≤ D := by dsimp only [D]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by linarith [H.hm] : 0 < 2 + μ)]
    have hD_pos : 0 < D := by linarith
    have hA_norm : ‖(1 - vk) / (D : ℂ)‖ ≤ 7 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos]
      exact (div_le_self (norm_nonneg _) hD_ge).trans ((norm_sub_le 1 vk).trans (by rw [norm_one]; linarith))
    have hgap_cl : V.valuation ((z rk - z sk) - constC (D : ℂ) * z r₁) < a := by
      have hrew : (z rk - z sk) - constC (D : ℂ) * z r₁ =
          (z rk - z r₁) - (z sk - z s₁) - (z s₁ - realK (-(3 / (2 + μ))) * z r₁) := by
        dsimp only [D]; change _ - realK (1 + 3 / (2 + μ)) * z r₁ = _
        rw [map_add, map_one, map_neg]; ring
      rw [hrew]
      apply V.valuation.map_sub_lt
      · apply V.valuation.map_sub_lt
        · exact (hA.close (by rw [hArot]; simp) hr₁A).trans_lt hδa
        · exact (hB.close hskB hs₁B).trans_lt hδa
      · exact hzr_rel
    have hrow_sm : V.valuation (m μ sk * force u z rk sk - constC (1 - vk) * z r₁) < a := by
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have hrew : m μ sk * force u z rk sk - constC (1 - vk) * z r₁ =
          (z rk - z r₁) - (CancellingTriple.zNet μ u z rk r₁ ro - constC vk * z r₁) -
          ∑ l ∈ B.erase sk, m μ l * force u z rk l := by
        -- Split univ into A ∪ B:
        have hsplit : (∑ l ∈ A, m μ l * force u z rk l) + (∑ l ∈ B, m μ l * force u z rk l) = z rk := by
          rw [← Finset.sum_union hdisj, huniv]; exact L.row rk
        have hAsum : ∑ l ∈ A, m μ l * force u z rk l = CancellingTriple.zNet μ u z rk r₁ ro := by
          rw [hArot, Finset.sum_insert (by simp [hkr1, hkro]), Finset.sum_pair hr1o]
          unfold CancellingTriple.zNet; simp [force]
        rw [← Finset.sum_erase_add B _ hskB] at hsplit
        rw [map_sub, map_one]; linear_combination hsplit - hAsum
      rw [hrew]
      apply V.valuation.map_sub_lt
      · exact V.valuation.map_sub_lt ((hA.close (by rw [hArot]; simp) hr₁A).trans_lt hδa) hvcl
      · apply smallSum H.ap; intro l hl
        rw [map_mul, mval H.hv H.hm, one_mul]
        have hlB := Finset.mem_of_mem_erase hl
        have hwl : V.valuation (w rk - w l) = b := by
          by_contra hne
          have hlt := (V.valuation.map_sub_le (gw rk) (gw l)).lt_of_ne hne
          rw [V.valuation.map_sub_swap (w rk) (w sk)] at hwsk
          have hskl := V.valuation.map_add_lt hwsk hlt
          rw [sub_add_sub_cancel] at hskl
          exact hskl.ne (ctx.no_dup_z hB hskB hlB (Finset.mem_erase.mp hl).1.symm)
        have hl_nA : l ∉ A := fun h => Finset.disjoint_left.mp hdisj h hlB
        rw [← ha_eq]; exact z_active_ext_z_lt H M hA (by rw [hArot]; simp) hl_nA hwl
    have hcube : V.valuation (m μ sk * u rk sk ^ 3 - constC ((1 - vk) / (D : ℂ))) < 1 := by
      have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
      have hzk_gap : V.valuation (z rk - z sk) = a := hAB_zsep rk (by rw [hArot]; simp) sk hskB
      have hrew : (z rk - z sk) * (m μ sk * u rk sk ^ 3 - constC ((1 - vk) / (D : ℂ))) =
          (m μ sk * force u z rk sk - constC (1 - vk) * z r₁) -
          constC ((1 - vk) / (D : ℂ)) * ((z rk - z sk) - constC (D : ℂ) * z r₁) := by
        unfold force
        have hmul : constC ((1 - vk) / (D : ℂ)) * constC (D : ℂ) = constC (1 - vk) := by
          rw [← map_mul, div_mul_cancel₀ _ hD_ne]
        linear_combination -z r₁ * hmul
      have hval := congrArg V.valuation hrew
      rw [map_mul, hzk_gap] at hval
      apply lt_of_mul_lt_mul_left _ H.ap.le
      rw [mul_one, hval]
      apply V.valuation.map_sub_lt hrow_sm
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt (by simpa only [one_mul] using hgap_cl)
    exact mass_pair_estimate H.hv H.hm (by norm_num : (0 : ℝ) < 7) hA_norm hcube
  obtain ⟨e₂, he₂_pos, he₂_c, hest₂⟩ := hlink_est r₂ r₃ s₂ v₂ (by rw [hcardA]; ext l; simp [or_left_comm]) h12.symm h23 h13 hs₂B hw2 hv₂_norm hv₂_cl
  obtain ⟨e₃, he₃_pos, he₃_c, hest₃⟩ := hlink_est r₃ r₂ s₃ v₃ (by rw [hcardA]; ext l; simp [or_comm, or_left_comm]) h13.symm h23.symm h12 hs₃B hw3 hv₃_norm hv₃_cl
  -- Energy sum: 2 * realK c = E(A,A) + E(B,B) + 2 m_{r₂} m_{s₂} u_{r₂ s₂} + 2 m_{r₃} m_{s₃} u_{r₃ s₃} + o(1).
  have hEA := internal_energy_lt_one H M gw hdab (U := A) (p₀ := r₁)
    (fun p hp => hA.close hp hr₁A) (fun p hp q hq => hAB_zsep p hp q (by
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ q) with h | h
      · exact (hq h).elim
      · exact h))
  have hEB := internal_energy_lt_one H M gw hdab (U := B) (p₀ := s₁)
    (fun p hp => hB.close hp hs₁B) (fun p hp q hq => by
      rw [V.valuation.map_sub_swap]
      exact hAB_zsep q (by
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ q) with h | h
        · exact h
        · exact (hq h).elim) p hp)
  have hnonmatch : ∀ r ∈ A, ∀ s ∈ B, ¬(r = r₂ ∧ s = s₂) → ¬(r = r₃ ∧ s = s₃) →
      V.valuation (m μ r * m μ s * u r s) < 1 := by
    intro r hr s hs hn2 hn3
    rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
    have hzr := hAB_zsep r hr s hs
    have hwr : V.valuation (w r - w s) = b := by
      rw [hcardA] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h
      · rw [h]; exact hr1_sep s (fun hm => Finset.disjoint_left.mp hdisj hm hs)
      · have hsne : s ≠ s₂ := fun e => hn2 ⟨h, e⟩
        have hss : V.valuation (w s₂ - w s) = b := ctx.no_dup_z hB hs₂B hs hsne.symm
        rw [h, show w r₂ - w s = (w r₂ - w s₂) + (w s₂ - w s) by ring,
          V.valuation.map_add_eq_of_lt_right (hw2.trans_eq hss.symm), hss]
      · have hsne : s ≠ s₃ := fun e => hn3 ⟨h, e⟩
        have hss : V.valuation (w s₃ - w s) = b := ctx.no_dup_z hB hs₃B hs hsne.symm
        rw [h, show w r₃ - w s = (w r₃ - w s₃) + (w s₃ - w s) by ring,
          V.valuation.map_add_eq_of_lt_right (hw3.trans_eq hss.symm), hss]
    exact small_inv_of_sep H hzr hwr
  have hcross_est : Estimate V (∑ r ∈ A, ∑ s ∈ B, m μ r * m μ s * u r s) (e₂ + e₃) := by
    have hrew : ∑ r ∈ A, ∑ s ∈ B, m μ r * m μ s * u r s =
        m μ r₂ * m μ s₂ * u r₂ s₂ + m μ r₃ * m μ s₃ * u r₃ s₃ +
        (∑ s ∈ B, m μ r₁ * m μ s * u r₁ s +
         ∑ s ∈ B.erase s₂, m μ r₂ * m μ s * u r₂ s +
         ∑ s ∈ B.erase s₃, m μ r₃ * m μ s * u r₃ s) := by
      rw [hcardA, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
        ← Finset.sum_erase_add B (fun s => m μ r₂ * m μ s * u r₂ s) hs₂B,
        ← Finset.sum_erase_add B (fun s => m μ r₃ * m μ s * u r₃ s) hs₃B]; ring
    rw [hrew]
    have hrest : V.valuation (∑ s ∈ B, m μ r₁ * m μ s * u r₁ s +
        ∑ s ∈ B.erase s₂, m μ r₂ * m μ s * u r₂ s +
        ∑ s ∈ B.erase s₃, m μ r₃ * m μ s * u r₃ s) < 1 := by
      apply V.valuation.map_add_lt
      · apply V.valuation.map_add_lt
        · exact smallSum zero_lt_one fun s hs => hnonmatch r₁ hr₁A s hs (by simp [h12]) (by simp [h13])
        · exact smallSum zero_lt_one fun s hs => hnonmatch r₂ (by rw [hcardA]; simp) s (Finset.mem_of_mem_erase hs)
            (fun h => (Finset.mem_erase.mp hs).1 h.2) (fun h => h23 h.1)
      · exact smallSum zero_lt_one fun s hs => hnonmatch r₃ (by rw [hcardA]; simp) s (Finset.mem_of_mem_erase hs)
          (fun h => h23 h.1.symm) (fun h => (Finset.mem_erase.mp hs).1 h.2)
    simpa only [add_zero] using (hest₂.add hest₃).add (.small hrest)
  have htot_eq : realK (2 * c) =
      (∑ p ∈ A, ∑ q ∈ A, m μ p * m μ q * u p q) +
      (∑ p ∈ B, ∑ q ∈ B, m μ p * m μ q * u p q) +
      realK 2 * (∑ r ∈ A, ∑ s ∈ B, m μ r * m μ s * u r s) := by
    rw [← pair_energy_sum_eq H.E, ← huniv]
    have hsym : ∑ s ∈ B, ∑ r ∈ A, m μ s * m μ r * u s r =
        ∑ r ∈ A, ∑ s ∈ B, m μ r * m μ s * u r s := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [H.E.symm s r]; ring
    rw [Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    rw [hsym, show realK 2 = (2 : K) from map_ofNat _ 2]; ring
  have h2c_le : 2 * c ≤ 2 * (e₂ + e₃) := by
    have hest : Estimate V (realK (2 * c)) (2 * (e₂ + e₃)) := by
      rw [htot_eq]
      simpa only [zero_add] using ((Estimate.small hEA).add (.small hEB)).add (hcross_est.scale H.hv (by norm_num))
    exact hest.bound H.hv
  have hc_le : c ≤ e₂ + e₃ := by linarith
  have hm23_le : mass μ s₂ ^ 2 + mass μ s₃ ^ 2 ≤ 2 := by
    have h2le : mass μ s₂ ≤ 1 := by unfold mass; split_ifs <;> linarith
    have h3le : mass μ s₃ ≤ 1 := by unfold mass; split_ifs <;> linarith
    have h2p : 0 < mass μ s₂ := mass_pos_of_pos H.hm s₂
    have h3p : 0 < mass μ s₃ := mass_pos_of_pos H.hm s₃
    nlinarith
  have hc3_le : c ^ 3 ≤ 56 := by
    rw [hmr2] at he₂_c; rw [hmr3] at he₃_c
    have := cube_sum_le_four hc_pos.le he₂_pos.le he₃_pos.le hc_le he₂_c.le he₃_c.le
    nlinarith
  linarith

/-! ### Part 4: Single `z`-triple, no `w`-triple -/

private lemma single_z_triple_impossible (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d) (_hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b) (hdab : d = a * b)
    {U₁ : Finset I} (hU₁ : ActiveGroup V z w b (delta d b) U₁) (hc1 : U₁.card = 3)
    (hno_z2 : ∀ U, ActiveGroup V z w b (delta d b) U → U = U₁)
    (hno_w : ∀ U, ¬ ActiveGroup V w z a (delta d a) U) : False := by
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hcard1⟩ := Finset.card_eq_three.mp hc1
  have hno_out : ∀ x ∉ U₁, ∀ y ∉ U₁, V.valuation (w x - w y) = b →
      delta d b < V.valuation (z x - z y) := by
    intro x hx y _ hxy; by_contra! le
    let Ux := zGroup V z (delta d b) x
    have hact : ActiveGroup V z w b (delta d b) Ux :=
      ⟨⟨x, rfl⟩, x, self_mem_zGroup x, y, mem_zGroup.mpr (by rwa [V.valuation.map_sub_swap]), hxy⟩
    exact hx (hno_z2 Ux hact ▸ self_mem_zGroup x)
  have ⟨hA_match, hA_out⟩ := w_fibre_z_sum_eq H M ctx gz gw hdab hU₁ hno_out
  have hda_eq : d / a = b := by rw [hdab, mul_div_cancel_left₀ _ H.ap.ne']
  have hno_w_pair : ∀ x y : I, V.valuation (z x - z y) = a → V.valuation (force u w x y) < b := by
    intro x y hxy
    have hgt : delta d a < V.valuation (w x - w y) := by
      by_contra! le
      exact hno_w (zGroup V w (delta d a) x)
        ⟨⟨x, rfl⟩, x, self_mem_zGroup x, y, mem_zGroup.mpr (by rwa [V.valuation.map_sub_swap]), hxy⟩
    have hu_le : V.valuation (u x y) ≤ d := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inl hxy)
    have M' := M
    have hu_lt : V.valuation (u x y) < d := hu_le.lt_of_ne fun heq => by
      have met := Cancellation.metric H.E V (gap_ne H.ap hxy)
      rw [heq, hxy] at met
      have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
      have hweq : V.valuation (w x - w y) = delta d a := by
        unfold delta; apply mul_left_cancel₀ (mul_pos (pow_pos hd 2) H.ap).ne'
        rw [mul_inv_cancel₀ (mul_pos (pow_pos hd 2) H.ap).ne']; exact met
      exact hgt.ne' hweq
    have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
    have hw_eq : force u w x y * (z x - z y) = u x y := by
      have := L.work x y (gap_ne H.ap hxy); unfold force at this ⊢; exact this
    rw [← hda_eq, lt_div_iff₀ H.ap, ← hxy, ← map_mul, hw_eq]
    exact hu_lt
  -- Every z-fibre satisfies V(∑_{l ∈ zFib p} m_l w_l) < b!
  have hzFib_sum_w : ∀ p : I,
      V.valuation (∑ l ∈ Finset.univ.filter (fun l => V.valuation (z l - z p) < a), m μ l * w l) < b := by
    intro p
    let Zp := Finset.univ.filter fun l => V.valuation (z l - z p) < a
    rw [sum_cut_coord H.E.swap Zp]
    apply smallSum H.bp; intro x hx
    apply smallSum H.bp; intro y hy
    rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
    have hxz := (Finset.mem_filter.mp hx).2
    have hyz : V.valuation (z y - z p) = a := (V.valuation.map_sub_le (gz y) (gz p)).antisymm
      (le_of_not_gt fun hlt => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hxy : V.valuation (z x - z y) = a := by
      rw [show z x - z y = (z x - z p) - (z y - z p) by ring,
        V.valuation.map_sub_eq_of_lt_right (hxz.trans_eq hyz.symm), hyz]
    exact hno_w_pair x y hxy
  let Z₀ := Finset.univ.filter fun l => V.valuation (z l - z r₁) < a
  have hδa : delta d b < a := delta_lt_a H M.large
  have hU1_Z0 : U₁ ⊆ Z₀ := fun l hl => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hU₁.close hl (by rw [hcard1]; simp)).trans_lt hδa⟩
  have hZ0_le5 : Z₀.card ≤ 5 := z_fibre_card_le_five' H r₁
  have hZ0c_le3 : Z₀ᶜ.card ≤ 3 :=
    (Finset.card_le_card (Finset.compl_subset_compl.mpr hU1_Z0)).trans_eq (card_three_split hc1)
  have hT := ctx.canc_z hU₁ hcard1 h12 h13 h23
  have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
  have hA1 := hA_match hcard1 h12 h13 h23
  have hA2 := hA_match (triple_swap_12 hcard1) h23 h12.symm h13.symm
  have hA3 := hA_match (triple_swap_13 hcard1) h13.symm h23.symm h12
  have hnet_vals := z_active_zNet_val H M ctx gz gw hU₁ hcard1 h12 h13 h23
  rw [ha_eq] at hnet_vals
  -- Helper: no two distinct w-fibres of U₁ can both have real ratio A_{W_α} / z_t!
  have hno_two_real : ∀ (x y o : I) (hxU : U₁ = {x, y, o}) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o)
      (t : I) (ht : V.valuation (z t) = a) (cx cy : ℝ),
      V.valuation ((∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w x) < b), m μ l * z l) -
        realK cx * z t) < a →
      V.valuation ((∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w y) < b), m μ l * z l) -
        realK cy * z t) < a → False := by
    intro x y o hxU hxy hxo hyo t ht cx cy hcx hcy
    obtain ⟨_, _, _, _, _, _, _, rxy, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrim, _, _, hlead, _, _⟩ := ctx.prop_z hU₁ hxU hxy hxo hyo
    have hAx := hA_match hxU hxy hxo hyo
    have hAy := hA_match (triple_swap_12 hxU) hyo hxy.symm hxo.symm
    have hnx := (z_active_zNet_val H M ctx gz gw hU₁ hxU hxy hxo hyo).1
    have hny := (z_active_zNet_val H M ctx gz gw hU₁ hxU hxy hxo hyo).2.1
    rw [ha_eq] at hnx hny
    have hnx_cl : V.valuation (m μ x * CancellingTriple.zNet μ u z x y o - realK cx * z t) < a := by
      have : m μ x * CancellingTriple.zNet μ u z x y o - realK cx * z t =
          -(∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w x) < b), m μ l * z l -
            m μ x * CancellingTriple.zNet μ u z x y o) +
          (∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w x) < b), m μ l * z l - realK cx * z t) := by ring
      rw [this]; exact V.valuation.map_add_lt (by rwa [V.valuation.map_neg]) hcx
    have hny_cl : V.valuation (m μ y * CancellingTriple.zNet μ u z y o x - realK cy * z t) < a := by
      have : m μ y * CancellingTriple.zNet μ u z y o x - realK cy * z t =
          -(∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w y) < b), m μ l * z l -
            m μ y * CancellingTriple.zNet μ u z y o x) +
          (∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w y) < b), m μ l * z l - realK cy * z t) := by ring
      rw [this]; exact V.valuation.map_add_lt (by rwa [V.valuation.map_neg]) hcy
    have hcy_ne : cy ≠ 0 := fun e => by
      subst cy; simp only [map_zero, zero_mul, sub_zero] at hny_cl
      rw [map_mul, mval H.hv H.hm, one_mul, hny] at hny_cl
      exact lt_irrefl a hny_cl
    have hdiff : V.valuation ((m μ x * CancellingTriple.zNet μ u z x y o) /
        (m μ y * CancellingTriple.zNet μ u z y o x) - constC ((cx / cy : ℝ) : ℂ)) < 1 := by
      have hmy_eq : V.valuation (m μ y * CancellingTriple.zNet μ u z y o x) = a := by
        rw [map_mul, mval H.hv H.hm, one_mul, hny]
      have hrew : (m μ x * CancellingTriple.zNet μ u z x y o) /
          (m μ y * CancellingTriple.zNet μ u z y o x) - constC ((cx / cy : ℝ) : ℂ) =
          ((m μ x * CancellingTriple.zNet μ u z x y o - realK cx * z t) -
           constC ((cx / cy : ℝ) : ℂ) * (m μ y * CancellingTriple.zNet μ u z y o x - realK cy * z t)) /
          (m μ y * CancellingTriple.zNet μ u z y o x) := by
        have hden : m μ y * CancellingTriple.zNet μ u z y o x ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hmy_eq.symm)
        have hmul : constC ((cx / cy : ℝ) : ℂ) * realK cy = realK cx := by
          change realK (cx / cy) * realK cy = realK cx
          rw [← map_mul, div_mul_cancel₀ _ hcy_ne]
        conv_lhs => rw [← mul_div_cancel_right₀ (constC ((cx / cy : ℝ) : ℂ)) hden, ← sub_div]
        congr 1; linear_combination -z t * hmul
      rw [hrew, V.valuation.map_div, hmy_eq, div_lt_one₀ H.ap]
      exact V.valuation.map_sub_lt hnx_cl
        (by rw [map_mul]; exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt (by simpa only [one_mul] using hny_cl))
    have hmem : (m μ x * CancellingTriple.zNet μ u z x y o) /
        (m μ y * CancellingTriple.zNet μ u z y o x) ∈ V :=
      (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm,
          one_mul, one_mul, hnx, hny, div_self H.ap.ne'])
    have hres : residue V ⟨_, hmem⟩ = baseMap H.hv ((cx / cy : ℝ) : ℂ) := by
      apply sub_eq_zero.mp
      rw [show baseMap H.hv ((cx / cy : ℝ) : ℂ) = residue V ⟨constC _, H.hv _⟩ from rfl, ← map_sub]
      exact (res_zero _).mpr hdiff
    have heq := hlead.unique (lead_of_residue_eq_baseMap H.hv hres) H.hv
    rw [heq, Complex.ofReal_im] at hrim; exact hrim rfl
  -- Case split on Z₀ᶜ containing at most 1 nonzero z-fibre vs ≥ 2 distinct nonzero z-fibres!
  by_cases htwo : ∃ s ∈ Z₀ᶜ, ∃ t ∈ Z₀ᶜ, V.valuation (z s) = a ∧ V.valuation (z t) = a ∧
      V.valuation (z s - z t) = a
  · obtain ⟨s, hs, t, ht, hzs, hzt, hzst⟩ := htwo
    have hst : s ≠ t := gap_ne H.ap hzst
    let Zs := Finset.univ.filter fun l => V.valuation (z l - z s) < a
    let Zt := Finset.univ.filter fun l => V.valuation (z l - z t) < a
    have hZs_sub : Zs ⊆ Z₀ᶜ := fun l hl => Finset.mem_compl.mpr fun hl0 => by
      have h1 := (Finset.mem_filter.mp hl).2
      have h2 := (Finset.mem_filter.mp hl0).2
      have hsr : V.valuation (z s - z r₁) = a := (V.valuation.map_sub_le (gz s) (gz r₁)).antisymm
        (le_of_not_gt fun h => (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [V.valuation.map_sub_swap (z l) (z s)] at h1
      exact (V.valuation.map_add_lt h1 h2).ne (by rwa [sub_add_sub_cancel])
    have hZt_sub : Zt ⊆ Z₀ᶜ := fun l hl => Finset.mem_compl.mpr fun hl0 => by
      have h1 := (Finset.mem_filter.mp hl).2
      have h2 := (Finset.mem_filter.mp hl0).2
      have htr : V.valuation (z t - z r₁) = a := (V.valuation.map_sub_le (gz t) (gz r₁)).antisymm
        (le_of_not_gt fun h => (Finset.mem_compl.mp ht) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [V.valuation.map_sub_swap (z l) (z t)] at h1
      exact (V.valuation.map_add_lt h1 h2).ne (by rwa [sub_add_sub_cancel])
    have hdisj_st : Disjoint Zs Zt := Finset.disjoint_left.mpr fun l hl1 hl2 => by
      have e1 := (Finset.mem_filter.mp hl1).2
      have e2 := (Finset.mem_filter.mp hl2).2
      rw [V.valuation.map_sub_swap (z l) (z s)] at e1
      exact (V.valuation.map_add_lt e1 e2).ne (by rwa [sub_add_sub_cancel])
    have hsum_st : Zs.card + Zt.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_st]
      exact (Finset.card_le_card (Finset.union_subset hZs_sub hZt_sub)).trans hZ0c_le3
    have hZs_pos : 1 ≤ Zs.card := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩⟩
    have hZt_pos : 1 ≤ Zt.card := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩⟩
    -- WLOG Zs.card = 1!
    have hswap : ∃ (s' t' : I), s' ∈ Z₀ᶜ ∧ t' ∈ Z₀ᶜ ∧ V.valuation (z s') = a ∧ V.valuation (z t') = a ∧
        V.valuation (z s' - z t') = a ∧
        (Finset.univ.filter fun l => V.valuation (z l - z s') < a) = {s'} ∧
        ((Finset.univ.filter fun l => V.valuation (z l - z t') < a).card = 1 ∨
         (Finset.univ.filter fun l => V.valuation (z l - z t') < a).card = 2) := by
      by_cases h1 : Zs.card = 1
      · refine ⟨s, t, hs, ht, hzs, hzt, hzst, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩, fun y hy =>
            Finset.card_le_one.mp h1.le y hy s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩)⟩,
          by change Zt.card = 1 ∨ Zt.card = 2; omega⟩
      · have h1' : Zt.card = 1 := by omega
        refine ⟨t, s, ht, hs, hzt, hzs, by rwa [V.valuation.map_sub_swap], Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩, fun y hy =>
            Finset.card_le_one.mp h1'.le y hy t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩)⟩,
          by change Zs.card = 1 ∨ Zs.card = 2; omega⟩
    obtain ⟨s', t', hs', ht', hzs', hzt', hzst', hZs'_eq, hZt'_card⟩ := hswap
    have hws'_lt : V.valuation (w s') < b := by
      have hw := hzFib_sum_w s'
      change V.valuation (∑ l ∈ Finset.univ.filter (fun l => V.valuation (z l - z s') < a), m μ l * w l) < b at hw
      rw [hZs'_eq, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw
      exact hw
    -- Helper: any w-fibre W_x containing only labels from Z₀ gives real multiple of z r₁!
    have hW_in_Z0 : ∀ (x : I),
        (∀ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w x) < b), l ∈ Z₀) →
        ∃ c₀ : ℝ, V.valuation ((∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w x) < b), m μ l * z l) -
          realK c₀ * z r₁) < a := by
      intro x hsub
      let Wx := Finset.univ.filter fun l => V.valuation (w l - w x) < b
      refine ⟨∑ l ∈ Wx, mass μ l, ?_⟩
      have hrew : (∑ l ∈ Wx, m μ l * z l) - realK (∑ l ∈ Wx, mass μ l) * z r₁ =
          ∑ l ∈ Wx, m μ l * (z l - z r₁) := by
        rw [show realK (∑ l ∈ Wx, mass μ l) = ∑ l ∈ Wx, m μ l by
          rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (real_mass μ l).symm,
          Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      exact smallSum H.ap fun l hl => by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hsub l hl)).2
    rcases hZt'_card with hZt1 | hZt2
    · -- Zt' = {t'} as well, so V(w s') < b and V(w t') < b! Any 3rd label q ∈ Z₀ᶜ either ∈ Z₀ (impossible) or has V(w q) < b!
      have hZt'_eq : (Finset.univ.filter fun l => V.valuation (z l - z t') < a) = {t'} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩, fun y hy =>
            Finset.card_le_one.mp hZt1.le y hy t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩)⟩
      have hwt'_lt : V.valuation (w t') < b := by
        have hw := hzFib_sum_w t'
        rw [hZt'_eq, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw
        exact hw
      have hall_Z0c_w : ∀ l ∈ Z₀ᶜ, V.valuation (w l) < b := by
        intro l hl
        by_cases hls : l = s'
        · rwa [hls]
        by_cases hlt : l = t'
        · rwa [hlt]
        have hdisj_l : ∀ y ∈ Z₀ᶜ, y ≠ l → V.valuation (z y - z l) = a := fun y hy hyl => by
          by_contra hne
          have hlt' := (V.valuation.map_sub_le (gz y) (gz l)).lt_of_ne hne
          have hsub3 : ({s', t', l} : Finset I) ⊆ Z₀ᶜ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : Z₀ᶜ = {s', t', l} := (Finset.eq_of_subset_of_card_le hsub3
            (by rw [Finset.card_insert_of_notMem (by simp [gap_ne H.ap hzst', Ne.symm hls]),
                  Finset.card_pair (Ne.symm hlt)]; exact hZ0c_le3)).symm
          by_cases hys : y = s'
          · subst y
            have : l ∈ ({s'} : Finset I) := hZs'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [V.valuation.map_sub_swap]⟩
            exact hls (Finset.mem_singleton.mp this)
          · by_cases hyt : y = t'
            · subst y
              have : l ∈ ({t'} : Finset I) := hZt'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [V.valuation.map_sub_swap]⟩
              exact hlt (Finset.mem_singleton.mp this)
            · have hy_in : y ∈ ({s', t', l} : Finset I) := hcard3 ▸ hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with rfl | rfl | rfl
              · exact hys rfl
              · exact hyt rfl
              · exact hyl rfl
        have hZl_eq : (Finset.univ.filter fun y => V.valuation (z y - z l) < a) = {l} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩, fun y hy => by
              by_contra hyl
              by_cases hy0 : y ∈ Z₀
              · have h1 := (Finset.mem_filter.mp hy).2
                have h2 := (Finset.mem_filter.mp hy0).2
                have hlr : V.valuation (z l - z r₁) = a := (V.valuation.map_sub_le (gz l) (gz r₁)).antisymm
                  (le_of_not_gt fun h => (Finset.mem_compl.mp hl) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                rw [V.valuation.map_sub_swap (z y) (z l)] at h1
                exact (V.valuation.map_add_lt h1 h2).ne (by rwa [sub_add_sub_cancel])
              · exact (Finset.mem_filter.mp hy).2.ne (hdisj_l y (Finset.mem_compl.mpr hy0) hyl)⟩
        have hw := hzFib_sum_w l
        rw [hZl_eq, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw
        exact hw
      -- At least two of r₁, r₂, r₃ have V(w) = b, so their w-fibres lie inside Z₀!
      have hsub_Z0 : ∀ r : I, V.valuation (w r) = b →
          ∀ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w r) < b), l ∈ Z₀ := by
        intro r hwr l hl; by_contra hnl
        have hwl := hall_Z0c_w l (Finset.mem_compl.mpr hnl)
        have hlr := (Finset.mem_filter.mp hl).2
        have := V.valuation.map_sub_eq_of_lt_right (x := w l) (y := w r) (by rwa [hwr])
        rw [hwr] at this; exact hlr.ne this
      have hzr1_eq : ∀ r ∈ U₁, V.valuation (w r) = b → V.valuation (z r₁) = a := by
        intro r hrU hwr
        by_contra hne
        have hzlt : V.valuation (z r₁) < a := (gz r₁).lt_of_ne hne
        have hcl : V.valuation (∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w r) < b), m μ l * z l) < a := by
          apply smallSum H.ap; intro l hl
          rw [map_mul, mval H.hv H.hm, one_mul]
          have h1 := (Finset.mem_filter.mp (hsub_Z0 r hwr l hl)).2
          simpa only [sub_add_cancel] using V.valuation.map_add_lt h1 hzlt
        rw [hcard1] at hrU; simp only [Finset.mem_insert, Finset.mem_singleton] at hrU
        rcases hrU with rfl | rfl | rfl
        · have := V.valuation.map_sub_lt hcl hA1; simp only [sub_sub_cancel] at this
          rw [map_mul, mval H.hv H.hm, one_mul, hnet_vals.1] at this; exact lt_irrefl a this
        · have := V.valuation.map_sub_lt hcl hA2; simp only [sub_sub_cancel] at this
          rw [map_mul, mval H.hv H.hm, one_mul, hnet_vals.2.1] at this; exact lt_irrefl a this
        · have := V.valuation.map_sub_lt hcl hA3; simp only [sub_sub_cancel] at this
          rw [map_mul, mval H.hv H.hm, one_mul, hnet_vals.2.2.1] at this; exact lt_irrefl a this
      have hpair_b : ∃ (x y o : I), U₁ = {x, y, o} ∧ x ≠ y ∧ x ≠ o ∧ y ≠ o ∧
          V.valuation (w x) = b ∧ V.valuation (w y) = b := by
        by_cases h1 : V.valuation (w r₁) = b
        · by_cases h2 : V.valuation (w r₂) = b
          · exact ⟨r₁, r₂, r₃, hcard1, h12, h13, h23, h1, h2⟩
          · have h3 : V.valuation (w r₃) = b := (gw r₃).antisymm (le_of_not_gt fun hlt =>
              (V.valuation.map_sub_lt ((gw r₂).lt_of_ne h2) hlt).ne
                (ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23))
            exact ⟨r₁, r₃, r₂, triple_swap_23 hcard1, h13, h12, h23.symm, h1, h3⟩
        · have h1lt := (gw r₁).lt_of_ne h1
          have h2 : V.valuation (w r₂) = b := (gw r₂).antisymm (le_of_not_gt fun hlt =>
            (V.valuation.map_sub_lt h1lt hlt).ne (ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12))
          have h3 : V.valuation (w r₃) = b := (gw r₃).antisymm (le_of_not_gt fun hlt =>
            (V.valuation.map_sub_lt h1lt hlt).ne (ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13))
          exact ⟨r₂, r₃, r₁, triple_swap_12 hcard1, h23, h12.symm, h13.symm, h2, h3⟩
      obtain ⟨x, y, o, hxU, hxy, hxo, hyo, hwx, hwy⟩ := hpair_b
      have hzr1a := hzr1_eq x (by rw [hxU]; simp) hwx
      obtain ⟨cx, hcx⟩ := hW_in_Z0 x (hsub_Z0 x hwx)
      obtain ⟨cy, hcy⟩ := hW_in_Z0 y (hsub_Z0 y hwy)
      exact hno_two_real x y o hxU hxy hxo hyo r₁ hzr1a cx cy hcx hcy
    · -- (zFib t').card = 2: Zt' = {t', q}, Z₀ = U₁, U₁ᶜ = {s', t', q}, V(w s') < b, giving real cyclic ratio!
      let Zt' := Finset.univ.filter fun l => V.valuation (z l - z t') < a
      have hex_q : ∃ q ∈ Zt', q ≠ t' := by
        by_contra! hall
        have hle1 : Zt'.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => (hall x hx).trans (hall y hy).symm
        have h2 : Zt'.card = 2 := hZt2
        omega
      obtain ⟨q, hqZt, hqt⟩ := hex_q
      have hZt'_eq : Zt' = {t', q} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩,
          Finset.singleton_subset_iff.mpr hqZt⟩)
        (by rw [Finset.card_pair hqt.symm, hZt2])).symm
      have hsq : s' ≠ q := fun e => by
        subst q
        have h1 := (Finset.mem_filter.mp hqZt).2
        exact h1.ne hzst'
      have hZs'_sub : (Finset.univ.filter fun l => V.valuation (z l - z s') < a) ⊆ Z₀ᶜ := by
        rw [hZs'_eq]; exact Finset.singleton_subset_iff.mpr hs'
      have hZt'_sub : Zt' ⊆ Z₀ᶜ := fun l hl => Finset.mem_compl.mpr fun hl0 => by
        have h1 := (Finset.mem_filter.mp hl).2
        have h2 := (Finset.mem_filter.mp hl0).2
        have htr : V.valuation (z t' - z r₁) = a := (V.valuation.map_sub_le (gz t') (gz r₁)).antisymm
          (le_of_not_gt fun h => (Finset.mem_compl.mp ht') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rw [V.valuation.map_sub_swap (z l) (z t')] at h1
        exact (V.valuation.map_add_lt h1 h2).ne (by rwa [sub_add_sub_cancel])
      have hU1c_eq : U₁ᶜ = {s', t', q} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            have hsub0 : Z₀ᶜ ⊆ U₁ᶜ := Finset.compl_subset_compl.mpr hU1_Z0
            rcases hl with rfl | rfl | rfl
            · exact hsub0 hs'
            · exact hsub0 ht'
            · exact hsub0 (hZt'_sub hqZt))
        (by rw [Finset.card_insert_of_notMem (by simp [gap_ne H.ap hzst', hsq]),
              Finset.card_pair hqt.symm, card_three_split hc1])).symm
      have hw_tq : V.valuation (m μ t' * w t' + m μ q * w q) < b := by
        have hw := hzFib_sum_w t'
        change V.valuation (∑ l ∈ Zt', m μ l * w l) < b at hw
        rwa [hZt'_eq, Finset.sum_pair hqt.symm] at hw
      have hwt'_eq : V.valuation (w t') = b := by
        by_contra hne
        have hwt'_lt := (gw t').lt_of_ne hne
        have hwq_lt : V.valuation (w q) < b := by
          have h1 : V.valuation (m μ t' * w t') < b := by rw [map_mul, mval H.hv H.hm, one_mul]; exact hwt'_lt
          have := V.valuation.map_sub_lt hw_tq h1
          rwa [add_sub_cancel_left, map_mul, mval H.hv H.hm, one_mul] at this
        -- Then ALL 3 labels of U₁ᶜ = {s', t', q} have V(w) < b, so at least 2 of U₁ are unmatched!
        have hpair_unm : ∀ x y : I, x ∈ U₁ → y ∈ U₁ → V.valuation (w x) = b → V.valuation (w y) = b →
            (∀ l ∉ U₁, V.valuation (w x - w l) = b) ∧ (∀ l ∉ U₁, V.valuation (w y - w l) = b) := by
          intro x y _ _ hwx hwy
          have hsep_all : ∀ z₀ : I, V.valuation (w z₀) = b → ∀ l ∉ U₁, V.valuation (w z₀ - w l) = b := by
            intro z₀ hwz₀ l hl
            have hll : V.valuation (w l) < b := by
              have : l ∈ ({s', t', q} : Finset I) := hU1c_eq ▸ Finset.mem_compl.mpr hl
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> assumption
            rw [V.valuation.map_sub_eq_of_lt_left (by rwa [hwz₀]), hwz₀]
          exact ⟨hsep_all x hwx, hsep_all y hwy⟩
        by_cases h1 : V.valuation (w r₁) = b
        · by_cases h2 : V.valuation (w r₂) = b
          · have ⟨u1, u2⟩ := hpair_unm r₁ r₂ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h1 h2
            exact z_active_at_most_one_unmatched H M ctx gz gw hU₁ hcard1 h12 h13 h23 u1 u2
          · have h3 : V.valuation (w r₃) = b := (gw r₃).antisymm (le_of_not_gt fun hlt =>
              (V.valuation.map_sub_lt ((gw r₂).lt_of_ne h2) hlt).ne
                (ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h23))
            have ⟨u1, u3⟩ := hpair_unm r₁ r₃ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h1 h3
            exact z_active_at_most_one_unmatched H M ctx gz gw hU₁ (triple_swap_23 hcard1) h13 h12 h23.symm u1 u3
        · have h2 : V.valuation (w r₂) = b := (gw r₂).antisymm (le_of_not_gt fun hlt =>
            (V.valuation.map_sub_lt ((gw r₁).lt_of_ne h1) hlt).ne
              (ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h12))
          have h3 : V.valuation (w r₃) = b := (gw r₃).antisymm (le_of_not_gt fun hlt =>
            (V.valuation.map_sub_lt ((gw r₁).lt_of_ne h1) hlt).ne
              (ctx.no_dup_z hU₁ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h13))
          have ⟨u2, u3⟩ := hpair_unm r₂ r₃ (by rw [hcard1]; simp) (by rw [hcard1]; simp) h2 h3
          exact z_active_at_most_one_unmatched H M ctx gz gw hU₁ (triple_swap_12 hcard1) h23 h12.symm h13.symm u2 u3
      have hwq_eq : V.valuation (w q) = b := by
        have hmt_w : V.valuation (m μ t' * w t') = b := by rw [map_mul, mval H.hv H.hm, one_mul, hwt'_eq]
        have := V.valuation.map_sub_eq_of_lt_right (x := m μ t' * w t' + m μ q * w q) (y := m μ t' * w t')
          (by rw [hmt_w]; exact hw_tq)
        rw [add_sub_cancel_left, map_mul, mval H.hv H.hm, one_mul, hmt_w] at this
        exact this
      have hwtq_sep : V.valuation (w t' - w q) = b := by
        by_contra hne
        have hlt := (V.valuation.map_sub_le (gw t') (gw q)).lt_of_ne hne
        have hM_tq : V.valuation (m μ t' + m μ q) = 1 := by
          have h := (mass_triple_val H (U := {t', q}) ⟨t', by simp⟩).2
          rwa [Finset.sum_pair hqt.symm] at h
        have hrew : m μ t' * w t' + m μ q * w q = (m μ t' + m μ q) * w t' - m μ q * (w t' - w q) := by ring
        have hbig : V.valuation ((m μ t' + m μ q) * w t') = b := by rw [map_mul, hM_tq, one_mul, hwt'_eq]
        have hsm' : V.valuation (m μ q * (w t' - w q)) < b := by rw [map_mul, mval H.hv H.hm, one_mul]; exact hlt
        have := V.valuation.map_sub_eq_of_lt_left (x := (m μ t' + m μ q) * w t') (y := m μ q * (w t' - w q))
          (by rw [hbig]; exact hsm')
        rw [← hrew, hbig] at this
        exact hw_tq.ne this
      -- Each of s', t', q must share a w-fibre with a DISTINCT vertex of U₁ (else A_out contradicts V(z) = a)!
      have hmem_U1_w : ∀ l ∈ U₁ᶜ, V.valuation (z l) = a →
          (∀ y ∈ U₁ᶜ, y ≠ l → V.valuation (w l - w y) = b) →
          ∃ r ∈ U₁, V.valuation (w l - w r) < b := by
        intro l hlU hzl hsep_l
        by_contra! hall
        have hsepU : ∀ r ∈ U₁, V.valuation (w l - w r) = b := fun r hr =>
          (V.valuation.map_sub_le (gw l) (gw r)).antisymm (hall r hr)
        have hfilt : (Finset.univ.filter fun y => V.valuation (w y - w l) < b) = {l} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩, fun y hy => by
              by_contra hyl
              by_cases hyU : y ∈ U₁
              · have := hsepU y hyU; rw [V.valuation.map_sub_swap] at this
                exact (Finset.mem_filter.mp hy).2.ne this
              · have := hsep_l y (Finset.mem_compl.mpr hyU) hyl; rw [V.valuation.map_sub_swap] at this
                exact (Finset.mem_filter.mp hy).2.ne this⟩
        have h0 := hA_out l hsepU
        rw [hfilt, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul, hzl] at h0
        exact lt_irrefl a h0
      have hzq_eq : V.valuation (z q) = a := by
        have := V.valuation.map_add_eq_of_lt_right (x := z q - z t') (y := z t')
          (by rw [hzt']; exact (Finset.mem_filter.mp hqZt).2)
        rwa [sub_add_cancel, hzt'] at this
      have hws_t : V.valuation (w s' - w t') = b := by
        rw [V.valuation.map_sub_eq_of_lt_right (by rwa [hwt'_eq]), hwt'_eq]
      have hws_q : V.valuation (w s' - w q) = b := by
        rw [V.valuation.map_sub_eq_of_lt_right (by rwa [hwq_eq]), hwq_eq]
      have hst_match := hmem_U1_w s' (by rw [hU1c_eq]; simp) hzs' (fun y hy hys => by
        rw [hU1c_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact (hys rfl).elim
        · exact hws_t
        · exact hws_q)
      have htt_match := hmem_U1_w t' (by rw [hU1c_eq]; simp) hzt' (fun y hy hyt => by
        rw [hU1c_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · rwa [V.valuation.map_sub_swap]
        · exact (hyt rfl).elim
        · exact hwtq_sep)
      have hqt_match := hmem_U1_w q (by rw [hU1c_eq]; simp) hzq_eq (fun y hy hyq => by
        rw [hU1c_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · rwa [V.valuation.map_sub_swap]
        · rwa [V.valuation.map_sub_swap]
        · exact (hyq rfl).elim)
      obtain ⟨rs, hrsU, hwrs⟩ := hst_match
      obtain ⟨rt, hrtU, hwrt⟩ := htt_match
      obtain ⟨rq, hrqU, hwrq⟩ := hqt_match
      have hdistinct : ∀ {x y rx ry : I}, rx ∈ U₁ → ry ∈ U₁ → V.valuation (w x - w y) = b →
          V.valuation (w x - w rx) < b → V.valuation (w y - w ry) < b → rx ≠ ry := by
        intro x y rx ry _ _ hxy h1 h2 e; subst ry
        rw [V.valuation.map_sub_swap (w y) (w rx)] at h2
        exact (V.valuation.map_add_lt h1 h2).ne (by rwa [sub_add_sub_cancel])
      have hst_ne : rs ≠ rt := hdistinct hrsU hrtU hws_t hwrs hwrt
      have hsq_ne : rs ≠ rq := hdistinct hrsU hrqU hws_q hwrs hwrq
      have htq_ne : rt ≠ rq := hdistinct hrtU hrqU hwtq_sep hwrt hwrq
      have hU1_perm : U₁ = {rs, rt, rq} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hst_ne, hsq_ne]),
              Finset.card_pair htq_ne, hc1])).symm
      -- Cyclic ratio of CancellingTriple rs rt rq equals real -(m_q / m_t + 1), contradicting im ≠ 0!
      obtain ⟨_, v₀, _, hLv, _, hvim, _, _, _, _⟩ := ctx.noncol_z hU₁ hU1_perm hst_ne hsq_ne htq_ne
      have hwrs_lt : V.valuation (w rs) < b := by
        rw [V.valuation.map_sub_swap] at hwrs
        simpa only [sub_add_cancel] using V.valuation.map_add_lt hwrs hws'_lt
      have hwrq_b : V.valuation (w rq) = b := by
        have := V.valuation.map_add_eq_of_lt_right (x := w rq - w q) (y := w q)
          (by rw [hwq_eq, V.valuation.map_sub_swap]; exact hwrq)
        rwa [sub_add_cancel, hwq_eq] at this
      have hden_cl : V.valuation ((w rq - w rs) - w q) < b := by
        rw [show (w rq - w rs) - w q = (w rq - w q) - w rs by ring]
        exact V.valuation.map_sub_lt (by rwa [V.valuation.map_sub_swap]) hwrs_lt
      have hnum_cl : V.valuation ((w rt - w rq) - realK (-(mass μ q / mass μ t' + 1)) * w q) < b := by
        have hmt_pos : 0 < mass μ t' := mass_pos_of_pos H.hm t'
        have hmt_q : m μ t' * realK (-(mass μ q / mass μ t')) = -m μ q := by
          rw [← real_mass μ t', ← real_mass μ q, ← map_mul, ← map_neg]; congr 1; field_simp
        have hwt_rel : V.valuation (w t' - realK (-(mass μ q / mass μ t')) * w q) < b := by
          have hrew : m μ t' * (w t' - realK (-(mass μ q / mass μ t')) * w q) =
              m μ t' * w t' + m μ q * w q := by linear_combination -w q * hmt_q
          have hv := congrArg V.valuation hrew
          rw [map_mul, mval H.hv H.hm, one_mul] at hv
          rwa [hv]
        have hrew : (w rt - w rq) - realK (-(mass μ q / mass μ t' + 1)) * w q =
            (w rt - w t') - (w rq - w q) + (w t' - realK (-(mass μ q / mass μ t')) * w q) := by
          simp only [map_neg, map_add, map_one]; ring
        rw [hrew]
        exact V.valuation.map_add_lt
          (V.valuation.map_sub_lt (by rwa [V.valuation.map_sub_swap]) (by rwa [V.valuation.map_sub_swap]))
          hwt_rel
      let rc : ℝ := -(mass μ q / mass μ t' + 1)
      have hdiv_cl : V.valuation ((w rt - w rq) / (w rq - w rs) - constC (rc : ℂ)) < 1 := by
        have hwrqrs : V.valuation (w rq - w rs) = b := ctx.no_dup_z hU₁ hrqU hrsU hsq_ne.symm
        have hrew : (w rt - w rq) / (w rq - w rs) - constC (rc : ℂ) =
            ((w rt - w rq) - realK rc * w q - realK rc * ((w rq - w rs) - w q)) / (w rq - w rs) := by
          have hne : w rq - w rs ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hwrqrs.symm)
          change _ - realK rc = _; field_simp; ring
        rw [hrew, V.valuation.map_div, hwrqrs, div_lt_one₀ H.bp]
        exact V.valuation.map_sub_lt hnum_cl
          (by rw [map_mul]; exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt (by simpa only [one_mul] using hden_cl))
      have heq : v₀ = (rc : ℂ) := hLv.unique hdiv_cl H.hv
      rw [heq, Complex.ofReal_im] at hvim; exact hvim rfl
  · -- At most 1 nonzero z-fibre outside Z₀: all A_{W_t} are real multiples of z r₁!
    push Not at htwo
    have hex_z1 : ∃ (s₁ : I) (Z₁ : Finset I),
        (∀ l ∈ Z₀ᶜ, l ∉ Z₁ → V.valuation (z l) < a) ∧
        (∀ l ∈ Z₁, V.valuation (z l - z s₁) < a) ∧
        Disjoint Z₀ Z₁ := by
      by_cases hsome : ∃ s ∈ Z₀ᶜ, V.valuation (z s) = a
      · obtain ⟨s, hs, hzs⟩ := hsome
        let Zs := Finset.univ.filter fun l => V.valuation (z l - z s) < a
        refine ⟨s, Zs, ?_, fun l hl => (Finset.mem_filter.mp hl).2, ?_⟩
        · intro l hl hnl; by_contra hne
          have hzl : V.valuation (z l) = a := (gz l).antisymm (le_of_not_gt fun hlt => hne hlt)
          have hzsl : V.valuation (z s - z l) = a := (V.valuation.map_sub_le (gz s) (gz l)).antisymm
            (le_of_not_gt fun hlt => hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [V.valuation.map_sub_swap]⟩))
          exact htwo s hs l hl hzs hzl hzsl
        · refine Finset.disjoint_left.mpr fun l hl0 hls => ?_
          have h1 := (Finset.mem_filter.mp hl0).2
          have h2 := (Finset.mem_filter.mp hls).2
          have hsr : V.valuation (z s - z r₁) = a := (V.valuation.map_sub_le (gz s) (gz r₁)).antisymm
            (le_of_not_gt fun h => (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          rw [V.valuation.map_sub_swap (z l) (z s)] at h2
          exact (V.valuation.map_add_lt h2 h1).ne (by rwa [sub_add_sub_cancel])
      · push Not at hsome
        exact ⟨r₁, ∅, fun l hl _ => (gz l).lt_of_ne (hsome l hl), by simp, Finset.disjoint_empty_right _⟩
    obtain ⟨s₁, Z₁, hlow_rest, hZ1_cl, hdisj_01⟩ := hex_z1
    have ⟨hM0_pos, hM0_val⟩ := mass_triple_val H (U := Z₀) ⟨r₁, hU1_Z0 (by rw [hcard1]; simp)⟩
    have hZ01_rel : ∃ (k₁ : ℝ), V.valuation (z s₁ - realK k₁ * z r₁) < a ∧
        (Z₁.Nonempty → V.valuation (z r₁) = a) := by
      by_cases hne : Z₁.Nonempty
      · have ⟨hM1_pos, hM1_val⟩ := mass_triple_val H hne
        let k₁ : ℝ := -(∑ l ∈ Z₀, mass μ l) / (∑ l ∈ Z₁, mass μ l)
        have htot : (∑ l ∈ Z₀, m μ l * z l) + (∑ l ∈ Z₁, m μ l * z l) +
            ∑ l ∈ (Z₀ ∪ Z₁)ᶜ, m μ l * z l = 0 := by
          rw [← Finset.sum_union hdisj_01, Finset.sum_add_sum_compl, H.E.left.1]
        have hrest_lt : V.valuation (∑ l ∈ (Z₀ ∪ Z₁)ᶜ, m μ l * z l) < a :=
          smallSum H.ap fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]
            have hn := Finset.mem_compl.mp hl
            rw [Finset.mem_union, not_or] at hn
            exact hlow_rest l (Finset.mem_compl.mpr hn.1) hn.2
        have hrel : V.valuation ((∑ l ∈ Z₀, m μ l) * z r₁ + (∑ l ∈ Z₁, m μ l) * z s₁) < a := by
          have hrew : (∑ l ∈ Z₀, m μ l) * z r₁ + (∑ l ∈ Z₁, m μ l) * z s₁ =
              -(∑ l ∈ Z₀, m μ l * (z l - z r₁)) - (∑ l ∈ Z₁, m μ l * (z l - z s₁)) -
              ∑ l ∈ (Z₀ ∪ Z₁)ᶜ, m μ l * z l := by
            have d0 : ∑ l ∈ Z₀, m μ l * (z l - z r₁) = (∑ l ∈ Z₀, m μ l * z l) - (∑ l ∈ Z₀, m μ l) * z r₁ := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            have d1 : ∑ l ∈ Z₁, m μ l * (z l - z s₁) = (∑ l ∈ Z₁, m μ l * z l) - (∑ l ∈ Z₁, m μ l) * z s₁ := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [d0, d1]; linear_combination htot
          rw [hrew]
          apply V.valuation.map_sub_lt
          · apply V.valuation.map_sub_lt
            · rw [V.valuation.map_neg]
              exact smallSum H.ap fun l hl => by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
            · exact smallSum H.ap fun l hl => by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact hZ1_cl l hl
          · exact hrest_lt
        have hk1_rel : V.valuation (z s₁ - realK k₁ * z r₁) < a := by
          have hM1k : ∑ l ∈ Z₁, m μ l = realK (∑ l ∈ Z₁, mass μ l) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (real_mass μ l).symm
          have hM0k : ∑ l ∈ Z₀, m μ l = realK (∑ l ∈ Z₀, mass μ l) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (real_mass μ l).symm
          have hrew : (∑ l ∈ Z₁, m μ l) * (z s₁ - realK k₁ * z r₁) =
              (∑ l ∈ Z₀, m μ l) * z r₁ + (∑ l ∈ Z₁, m μ l) * z s₁ := by
            have hk : (∑ l ∈ Z₁, m μ l) * realK k₁ = -(∑ l ∈ Z₀, m μ l) := by
              rw [hM1k, hM0k, ← map_mul, ← map_neg]; congr 1
              dsimp only [k₁]; field_simp
            linear_combination -z r₁ * hk
          have hv := congrArg V.valuation hrew
          rw [map_mul, hM1_val, one_mul] at hv
          rwa [hv]
        refine ⟨k₁, hk1_rel, fun _ => ?_⟩
        obtain ⟨c₀, hc₀⟩ := H.attains
        by_cases h0 : c₀ ∈ Z₀
        · have := V.valuation.map_add_eq_of_lt_right (x := z r₁ - z c₀) (y := z c₀)
            (by rw [hc₀.1, V.valuation.map_sub_swap]; exact (Finset.mem_filter.mp h0).2)
          rwa [sub_add_cancel, hc₀.1] at this
        · by_cases h1 : c₀ ∈ Z₁
          · have hzs1 : V.valuation (z s₁) = a := by
              have := V.valuation.map_add_eq_of_lt_right (x := z s₁ - z c₀) (y := z c₀)
                (by rw [hc₀.1, V.valuation.map_sub_swap]; exact hZ1_cl c₀ h1)
              rwa [sub_add_cancel, hc₀.1] at this
            have hM1z : V.valuation ((∑ l ∈ Z₁, m μ l) * z s₁) = a := by rw [map_mul, hM1_val, one_mul, hzs1]
            have := V.valuation.map_sub_eq_of_lt_right (x := (∑ l ∈ Z₀, m μ l) * z r₁ + (∑ l ∈ Z₁, m μ l) * z s₁)
              (y := (∑ l ∈ Z₁, m μ l) * z s₁) (by rw [hM1z]; exact hrel)
            rw [add_sub_cancel_right, map_mul, hM0_val, one_mul, hM1z] at this
            exact this
          · exact ((hlow_rest c₀ (Finset.mem_compl.mpr h0) h1).ne hc₀.1).elim
      · exact ⟨0, by
          obtain ⟨c₀, hc₀⟩ := H.attains
          have hc0_in : c₀ ∈ Z₀ := by
            by_contra h0
            exact ((hlow_rest c₀ (Finset.mem_compl.mpr h0) (by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp)).ne hc₀.1).elim
          have hrest_lt : V.valuation (∑ l ∈ Z₀ᶜ, m μ l * z l) < a :=
            smallSum H.ap fun l hl => by
              rw [map_mul, mval H.hv H.hm, one_mul]
              exact hlow_rest l hl (by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp)
          have hsum0 : (∑ l ∈ Z₀, m μ l) * z r₁ =
              -(∑ l ∈ Z₀, m μ l * (z l - z r₁)) - ∑ l ∈ Z₀ᶜ, m μ l * z l := by
            have htot := Finset.sum_add_sum_compl Z₀ (fun l => m μ l * z l)
            rw [H.E.left.1] at htot
            have d0 : ∑ l ∈ Z₀, m μ l * (z l - z r₁) = (∑ l ∈ Z₀, m μ l * z l) - (∑ l ∈ Z₀, m μ l) * z r₁ := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [d0]; linear_combination htot
          have hv := congrArg V.valuation hsum0
          rw [map_mul, hM0_val, one_mul] at hv
          have hsm0 : V.valuation (∑ l ∈ Z₀, m μ l * (z l - z r₁)) < a :=
            smallSum H.ap fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
          have hlt0 : V.valuation (z r₁) < a := by
            rw [hv]; exact V.valuation.map_sub_lt (by rwa [V.valuation.map_neg]) hrest_lt
          have hzc0 : V.valuation (z c₀) < a := by
            have := V.valuation.map_add_lt (Finset.mem_filter.mp hc0_in).2 hlt0
            rwa [sub_add_cancel] at this
          exact (hzc0.ne hc₀.1).elim, fun h => (hne h).elim⟩
    obtain ⟨k₁, hk1_rel, hzr1_of_ne⟩ := hZ01_rel
    have hZ1_ne : Z₁.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨c₀, hc₀⟩ := H.attains
      have hc0_in : c₀ ∈ Z₀ := by
        by_contra h0
        exact ((hlow_rest c₀ (Finset.mem_compl.mpr h0) (by rw [hne]; simp)).ne hc₀.1).elim
      have hsum0 : (∑ l ∈ Z₀, m μ l) * z r₁ =
          -(∑ l ∈ Z₀, m μ l * (z l - z r₁)) - ∑ l ∈ Z₀ᶜ, m μ l * z l := by
        have htot := Finset.sum_add_sum_compl Z₀ (fun l => m μ l * z l)
        rw [H.E.left.1] at htot
        have d0 : ∑ l ∈ Z₀, m μ l * (z l - z r₁) = (∑ l ∈ Z₀, m μ l * z l) - (∑ l ∈ Z₀, m μ l) * z r₁ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [d0]; linear_combination htot
      have hv := congrArg V.valuation hsum0
      rw [map_mul, hM0_val, one_mul] at hv
      have hsm0 : V.valuation (∑ l ∈ Z₀, m μ l * (z l - z r₁)) < a :=
        smallSum H.ap fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
      have hsm1 : V.valuation (∑ l ∈ Z₀ᶜ, m μ l * z l) < a :=
        smallSum H.ap fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hlow_rest l hl (by rw [hne]; simp)
      have hlt0 : V.valuation (z r₁) < a := by
        rw [hv]; exact V.valuation.map_sub_lt (by rwa [V.valuation.map_neg]) hsm1
      have := V.valuation.map_add_lt (Finset.mem_filter.mp hc0_in).2 hlt0
      rw [sub_add_cancel] at this; exact this.ne hc₀.1
    have hzr1_a := hzr1_of_ne hZ1_ne
    have hW_real : ∀ r : I, ∃ cr : ℝ,
        V.valuation ((∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w r) < b), m μ l * z l) -
          realK cr * z r₁) < a := by
      intro r
      let Wr := Finset.univ.filter fun l => V.valuation (w l - w r) < b
      let cr : ℝ := (∑ l ∈ Wr ∩ Z₀, mass μ l) + k₁ * (∑ l ∈ Wr ∩ Z₁, mass μ l)
      refine ⟨cr, ?_⟩
      have hsplit : ∑ l ∈ Wr, m μ l * z l =
          (∑ l ∈ Wr ∩ Z₀, m μ l * z l) + (∑ l ∈ Wr ∩ Z₁, m μ l * z l) +
          ∑ l ∈ Wr \ (Z₀ ∪ Z₁), m μ l * z l := by
        have h1 : Wr = (Wr ∩ (Z₀ ∪ Z₁)) ∪ (Wr \ (Z₀ ∪ Z₁)) := by
          ext l; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have h2 : Wr ∩ (Z₀ ∪ Z₁) = (Wr ∩ Z₀) ∪ (Wr ∩ Z₁) := Finset.inter_union_distrib_left _ _ _
        have hd1 : Disjoint (Wr ∩ (Z₀ ∪ Z₁)) (Wr \ (Z₀ ∪ Z₁)) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hd2 : Disjoint (Wr ∩ Z₀) (Wr ∩ Z₁) := hdisj_01.mono Finset.inter_subset_right Finset.inter_subset_right
        conv_lhs => rw [h1]
        rw [Finset.sum_union hd1, h2, Finset.sum_union hd2]
      have hcr_k : realK cr = (∑ l ∈ Wr ∩ Z₀, m μ l) + realK k₁ * (∑ l ∈ Wr ∩ Z₁, m μ l) := by
        dsimp only [cr]; simp only [map_add, map_mul, map_sum, real_mass]
      rw [hsplit, hcr_k, show (∑ l ∈ Wr ∩ Z₀, m μ l * z l) + (∑ l ∈ Wr ∩ Z₁, m μ l * z l) +
          (∑ l ∈ Wr \ (Z₀ ∪ Z₁), m μ l * z l) - ((∑ l ∈ Wr ∩ Z₀, m μ l) + realK k₁ * (∑ l ∈ Wr ∩ Z₁, m μ l)) * z r₁ =
          (∑ l ∈ Wr ∩ Z₀, m μ l * (z l - z r₁)) +
          ((∑ l ∈ Wr ∩ Z₁, m μ l * (z l - z s₁)) + (∑ l ∈ Wr ∩ Z₁, m μ l) * (z s₁ - realK k₁ * z r₁)) +
          ∑ l ∈ Wr \ (Z₀ ∪ Z₁), m μ l * z l by
        have d0 : ∑ l ∈ Wr ∩ Z₀, m μ l * (z l - z r₁) = (∑ l ∈ Wr ∩ Z₀, m μ l * z l) - (∑ l ∈ Wr ∩ Z₀, m μ l) * z r₁ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have d1 : ∑ l ∈ Wr ∩ Z₁, m μ l * (z l - z s₁) = (∑ l ∈ Wr ∩ Z₁, m μ l * z l) - (∑ l ∈ Wr ∩ Z₁, m μ l) * z s₁ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        linear_combination -d0 - d1]
      apply V.valuation.map_add_lt
      · apply V.valuation.map_add_lt
        · exact smallSum H.ap fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2
        · apply V.valuation.map_add_lt
          · exact smallSum H.ap fun l hl => by
              rw [map_mul, mval H.hv H.hm, one_mul]; exact hZ1_cl l (Finset.mem_inter.mp hl).2
          · rw [map_mul]
            by_cases hne : (Wr ∩ Z₁).Nonempty
            · rw [(mass_triple_val H hne).2, one_mul]; exact hk1_rel
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, map_zero, zero_mul]; exact H.ap
      · exact smallSum H.ap fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          have hn := (Finset.mem_sdiff.mp hl).2
          rw [Finset.mem_union, not_or] at hn
          exact hlow_rest l (Finset.mem_compl.mpr hn.1) hn.2
    obtain ⟨c1, hc1r⟩ := hW_real r₁
    obtain ⟨c2, hc2r⟩ := hW_real r₂
    exact hno_two_real r₁ r₂ r₃ hcard1 h12 h13 h23 r₁ hzr1_a c1 c2 hc1r hc2r

/-! ### Part 5: Transverse triples (`U₁ ∩ U₂ = {o}`, extra label `F`) -/

private lemma zNet_ratio_lead {μ' c' : ℝ} {z' w' : Point} {c₁ c₂ c₃ : I}
    (hT : CancellingTriple μ' c' V u z' w' c₁ c₂ c₃) {v : ℂ}
    (hLv : Lead V ((w' c₂ - w' c₃) / (w' c₃ - w' c₁)) v)
    (hnc : let U₀ := V.valuation (u c₂ c₃); let d₀ := V.valuation (z' c₂ - z' c₃)
      V.valuation (CancellingTriple.zNet μ' u z' c₁ c₂ c₃) = U₀ ^ 3 * d₀ ∧
      V.valuation (CancellingTriple.zNet μ' u z' c₂ c₃ c₁) = U₀ ^ 3 * d₀ ∧
      V.valuation (CancellingTriple.zNet μ' u z' c₃ c₁ c₂) = U₀ ^ 3 * d₀)
    (hprop : let cF := u c₃ c₁ ^ 3 * (z' c₃ - z' c₁); let cw := w' c₃ - w' c₁
      ∃ (gi gj gk pi pj pk : V) (lam : ResidueField V) (r₁₂ r₂₃ r₃₁ : ℂ),
        (gi : K) = CancellingTriple.zNet μ' u z' c₁ c₂ c₃ / cF ∧
        (gj : K) = CancellingTriple.zNet μ' u z' c₂ c₃ c₁ / cF ∧
        (gk : K) = CancellingTriple.zNet μ' u z' c₃ c₁ c₂ / cF ∧
        (pi : K) = (w' c₂ - w' c₃) / cw ∧
        (pj : K) = (w' c₃ - w' c₁) / cw ∧
        (pk : K) = (w' c₁ - w' c₂) / cw ∧
        residue V gi ≠ 0 ∧ residue V gj ≠ 0 ∧ residue V gk ≠ 0 ∧
        residue V pi ≠ 0 ∧ residue V pj ≠ 0 ∧ residue V pk ≠ 0 ∧
        lam ≠ 0 ∧
        baseMap hT.hv (mass μ' c₁ : ℂ) * residue V gi = lam * residue V pi ∧
        baseMap hT.hv (mass μ' c₂ : ℂ) * residue V gj = lam * residue V pj ∧
        baseMap hT.hv (mass μ' c₃ : ℂ) * residue V gk = lam * residue V pk ∧
        r₁₂.im ≠ 0 ∧ r₂₃.im ≠ 0 ∧ r₃₁.im ≠ 0 ∧
        Lead V ((m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃) / (m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁)) r₁₂ ∧
        Lead V ((m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁) / (m μ' c₃ * CancellingTriple.zNet μ' u z' c₃ c₁ c₂)) r₂₃ ∧
        Lead V ((m μ' c₃ * CancellingTriple.zNet μ' u z' c₃ c₁ c₂) / (m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃)) r₃₁) :
    Lead V ((m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃) /
            (m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁)) v := by
  obtain ⟨gi, gj, _, pi, pj, _, lam, _, _, _, hgi, hgj, _, hpi, hpj, _,
    _, _, _, _, _, _, hlamn, hprop_i, hprop_j, _, _, _, _, _, _, _⟩ := hprop
  obtain ⟨_, v₀, _, _, _, hLv₀, _, hres_v₀, _, _, _⟩ := hT.residue_lifts
  have hpi_res : residue V pi = baseMap hT.hv v₀ := by
    have hpeq : pi = ⟨(w' c₂ - w' c₃) / (w' c₃ - w' c₁), by
      have hs := hT.scales; exact (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, hs.2.2.2.2.2.1, div_self hs.2.1.ne'])⟩ := Subtype.ext hpi
    rw [hpeq]; exact hres_v₀
  have hpj_res : residue V pj = 1 := by
    have h1 : pj = 1 := Subtype.ext (by
      rw [hpj]; exact div_self (V.valuation.pos_iff.mp (hT.scales.2.1.trans_eq hT.scales.2.2.2.2.2.1.symm)))
    rw [h1, map_one]
  have hv_eq : v₀ = v := hLv₀.unique hLv hT.hv
  have hq_eq : ((m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃) /
      (m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁)) =
      (⟨m μ' c₁, hT.hv _⟩ * gi : V).val / (⟨m μ' c₂, hT.hv _⟩ * gj : V).val := by
    change _ = (m μ' c₁ * (gi : K)) / (m μ' c₂ * (gj : K))
    rw [hgi, hgj]
    have hs := hT.scales
    have hcfn : u c₃ c₁ ^ 3 * (z' c₃ - z' c₁) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (V.valuation.pos_iff.mp (hs.1.trans_eq hs.2.2.2.1.symm)))
        (V.valuation.pos_iff.mp (hs.2.2.1.trans_eq hs.2.2.2.2.2.2.2.1.symm))
    rw [show m μ' c₁ * (CancellingTriple.zNet μ' u z' c₁ c₂ c₃ / (u c₃ c₁ ^ 3 * (z' c₃ - z' c₁))) =
        (m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃) / (u c₃ c₁ ^ 3 * (z' c₃ - z' c₁)) by ring,
      show m μ' c₂ * (CancellingTriple.zNet μ' u z' c₂ c₃ c₁ / (u c₃ c₁ ^ 3 * (z' c₃ - z' c₁))) =
        (m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁) / (u c₃ c₁ ^ 3 * (z' c₃ - z' c₁)) by ring,
      div_div_div_cancel_right₀ hcfn]
  have hden_v : V.valuation ((⟨m μ' c₂, hT.hv _⟩ * gj : V) : K) = 1 := by
    rw [show ((⟨m μ' c₂, hT.hv _⟩ * gj : V) : K) = m μ' c₂ * (gj : K) from rfl,
      map_mul, mval hT.hv hT.hm, one_mul, hgj, V.valuation.map_div,
      hnc.2.1, map_mul, map_pow,
      hT.scales.2.2.2.1, hT.scales.2.2.2.2.2.2.2.1,
      div_self (mul_pos (pow_pos hT.scales.1 3) hT.scales.2.2.1).ne']
  have hnum_v : V.valuation ((⟨m μ' c₁, hT.hv _⟩ * gi : V) : K) = 1 := by
    rw [show ((⟨m μ' c₁, hT.hv _⟩ * gi : V) : K) = m μ' c₁ * (gi : K) from rfl,
      map_mul, mval hT.hv hT.hm, one_mul, hgi, V.valuation.map_div,
      hnc.1, map_mul, map_pow,
      hT.scales.2.2.2.1, hT.scales.2.2.2.2.2.2.2.1,
      div_self (mul_pos (pow_pos hT.scales.1 3) hT.scales.2.2.1).ne']
  have hmem : (m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃) /
      (m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁) ∈ V :=
    (V.valuation_le_one_iff _).mp (by rw [hq_eq, V.valuation.map_div, hnum_v, hden_v, div_one])
  have hmul : (⟨_, hmem⟩ : V) * (⟨m μ' c₂, hT.hv _⟩ * gj) = ⟨m μ' c₁, hT.hv _⟩ * gi :=
    Subtype.ext (by
      change ((m μ' c₁ * CancellingTriple.zNet μ' u z' c₁ c₂ c₃) /
        (m μ' c₂ * CancellingTriple.zNet μ' u z' c₂ c₃ c₁)) * _ = _
      rw [hq_eq]
      exact div_mul_cancel₀ _ (V.valuation.pos_iff.mp (zero_lt_one.trans_eq hden_v.symm)))
  have hr := congrArg (residue V) hmul
  rw [map_mul, map_mul, map_mul] at hr
  change residue V ⟨_, hmem⟩ * (baseMap hT.hv (mass μ' c₂ : ℂ) * residue V gj) =
    baseMap hT.hv (mass μ' c₁ : ℂ) * residue V gi at hr
  rw [hprop_i, hprop_j, hpi_res, hpj_res, mul_one, hv_eq] at hr
  have hres : residue V ⟨_, hmem⟩ = baseMap hT.hv v :=
    mul_right_cancel₀ hlamn (by linear_combination hr)
  exact lead_of_residue_eq_baseMap hT.hv hres

private lemma transverse_triples_impossible (H : Window μ c u z w V a b)
    (hlow : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (ctx : NoncollinearActiveCtx μ c u z w V a b d) (hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b) (hdab : d = a * b)
    {U₁ U₂ : Finset I}
    (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hU₂ : ActiveGroup V w z a (delta d a) U₂)
    (hc1 : U₁.card = 3) (hc2 : U₂.card = 3) : False := by
  have ⟨hc_pos, h200⟩ := lower_200 H.hm hlow
  have hδzb : delta d b < a := delta_lt_a H M.large
  have hδwa : delta d a < b := delta_lt_a H.swap ((mul_comm b a).trans_le M.large)
  have hM'_of : ∀ p ∈ U₂, ∀ q ∈ U₂, V.valuation (z p - z q) = a →
      Major V u w z b a d Finset.univ p q := fun p hp q hq hz => M.swap_of_cross H hz (hU₂.close hp hq)
  have hU2_zsep : ∀ p ∈ U₂, ∀ q ∈ U₂, p ≠ q → V.valuation (z p - z q) = a :=
    fun _ hp _ hq pq => ctx.no_dup_w hU₂ hp hq pq
  -- (U₁ ∩ U₂).card ≤ 1!
  have hinter_le1 : (U₁ ∩ U₂).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    by_contra pq
    have hw_eq : V.valuation (w p - w q) = b :=
      ctx.no_dup_z hU₁ (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 pq
    have hw_lt : V.valuation (w p - w q) < b :=
      (hU₂.close (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2).trans_lt hδwa
    exact hw_lt.ne hw_eq
  -- (U₁ ∩ U₂).card ≠ 0 (else U₁ᶜ = U₂ lies in 1 w-fibre, giving ≥ 2 unmatched vertices of U₁)!
  have hinter_pos : 1 ≤ (U₁ ∩ U₂).card := by
    by_contra h0
    have hdisj : Disjoint U₁ U₂ := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (by omega))
    have hU1c_eq : U₁ᶜ = U₂ := (Finset.eq_of_subset_of_card_le
      (fun l hl => Finset.mem_compl.mpr fun h1 => Finset.disjoint_left.mp hdisj h1 hl)
      (by rw [card_three_split hc1, hc2])).symm
    obtain ⟨r₁, r₂, r₃, h12, h13, h23, hcard1⟩ := Finset.card_eq_three.mp hc1
    obtain ⟨s₀, hs₀, _, _, _⟩ := hU₂.2
    have hU2_w : ∀ s ∈ U₂, V.valuation (w s - w s₀) < b := fun s hs => (hU₂.close hs hs₀).trans_lt hδwa
    have hmatch_at_most_one : ∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y →
        V.valuation (w x - w s₀) < b → V.valuation (w y - w s₀) < b → False := by
      intro x hx y hy xy h1 h2
      rw [V.valuation.map_sub_swap] at h2
      have hlt := V.valuation.map_add_lt h1 h2
      rw [sub_add_sub_cancel] at hlt
      have h1' := ctx.no_dup_z hU₁ hx hy xy; exact hlt.ne h1'
    have hunm_of : ∀ r ∈ U₁, V.valuation (w r - w s₀) = b → ∀ l ∉ U₁, V.valuation (w r - w l) = b := by
      intro r _ hwr l hl
      have hl2 : l ∈ U₂ := hU1c_eq ▸ Finset.mem_compl.mpr hl
      have hls := hU2_w l hl2
      rw [show w r - w l = (w r - w s₀) - (w l - w s₀) by ring,
        V.valuation.map_sub_eq_of_lt_left (by rwa [hwr]), hwr]
    by_cases h1 : V.valuation (w r₁ - w s₀) < b
    · have h2 : V.valuation (w r₂ - w s₀) = b := (V.valuation.map_sub_le (gw r₂) (gw s₀)).antisymm
        (le_of_not_gt fun hlt => hmatch_at_most_one r₁ (by rw [hcard1]; simp) r₂ (by rw [hcard1]; simp) h12 h1 hlt)
      have h3 : V.valuation (w r₃ - w s₀) = b := (V.valuation.map_sub_le (gw r₃) (gw s₀)).antisymm
        (le_of_not_gt fun hlt => hmatch_at_most_one r₁ (by rw [hcard1]; simp) r₃ (by rw [hcard1]; simp) h13 h1 hlt)
      exact z_active_at_most_one_unmatched H M ctx gz gw hU₁ (triple_swap_12 hcard1) h23 h12.symm h13.symm
        (hunm_of r₂ (by rw [hcard1]; simp) h2) (hunm_of r₃ (by rw [hcard1]; simp) h3)
    · have h1b := (V.valuation.map_sub_le (gw r₁) (gw s₀)).antisymm (le_of_not_gt h1)
      by_cases h2 : V.valuation (w r₂ - w s₀) < b
      · have h3 : V.valuation (w r₃ - w s₀) = b := (V.valuation.map_sub_le (gw r₃) (gw s₀)).antisymm
          (le_of_not_gt fun hlt => hmatch_at_most_one r₂ (by rw [hcard1]; simp) r₃ (by rw [hcard1]; simp) h23 h2 hlt)
        exact z_active_at_most_one_unmatched H M ctx gz gw hU₁ (triple_swap_23 hcard1) h13 h12 h23.symm
          (hunm_of r₁ (by rw [hcard1]; simp) h1b) (hunm_of r₃ (by rw [hcard1]; simp) h3)
      · have h2b := (V.valuation.map_sub_le (gw r₂) (gw s₀)).antisymm (le_of_not_gt h2)
        exact z_active_at_most_one_unmatched H M ctx gz gw hU₁ hcard1 h12 h13 h23
          (hunm_of r₁ (by rw [hcard1]; simp) h1b) (hunm_of r₂ (by rw [hcard1]; simp) h2b)
  -- Hence U₁ ∩ U₂ = {o}, U₁ = {o, x₁, x₂}, U₂ = {o, y₁, y₂}, and unique F ∉ U₁ ∪ U₂!
  have hinter1 : (U₁ ∩ U₂).card = 1 := le_antisymm hinter_le1 hinter_pos
  obtain ⟨o, ho_eq⟩ := Finset.card_eq_one.mp hinter1
  have ho1 : o ∈ U₁ := (Finset.mem_inter.mp (ho_eq ▸ Finset.mem_singleton_self o)).1
  have ho2 : o ∈ U₂ := (Finset.mem_inter.mp (ho_eq ▸ Finset.mem_singleton_self o)).2
  have hex_pair : ∀ (U : Finset I), U.card = 3 → o ∈ U →
      ∃ p q : I, o ≠ p ∧ o ≠ q ∧ p ≠ q ∧ U = {o, p, q} := fun U hUc hoU => by
    obtain ⟨x, y, z₀, hxy, hxz, hyz, hUe⟩ := Finset.card_eq_three.mp hUc
    have ho : o = x ∨ o = y ∨ o = z₀ := by have : o ∈ ({x, y, z₀} : Finset I) := hUe ▸ hoU; simpa using this
    rcases ho with rfl | rfl | rfl
    · exact ⟨y, z₀, hxy, hxz, hyz, hUe⟩
    · exact ⟨z₀, x, hyz, hxy.symm, hxz.symm, triple_swap_12 hUe⟩
    · exact ⟨x, y, hxz.symm, hyz.symm, hxy, triple_swap_13 hUe⟩
  obtain ⟨x₁, x₂, hox1, hox2, hx12, hU1_eq⟩ := hex_pair U₁ hc1 ho1
  obtain ⟨y₁, y₂, hoy1, hoy2, hy12, hU2_eq⟩ := hex_pair U₂ hc2 ho2
  have hdisj_xy : ∀ x ∈ ({x₁, x₂} : Finset I), ∀ y ∈ ({y₁, y₂} : Finset I), x ≠ y := by
    intro x hx y hy e; subst y
    have h1 : x ∈ U₁ := by rw [hU1_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact Or.inr hx
    have h2 : x ∈ U₂ := by rw [hU2_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; exact Or.inr hy
    have hxo : x = o := Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hox1 hxo.symm
    · exact hox2 hxo.symm
  have hunion5 : (U₁ ∪ U₂).card = 5 := by
    have := Finset.card_union_add_card_inter U₁ U₂; omega
  have hcompl1 : (U₁ ∪ U₂)ᶜ.card = 1 := by
    have hsum : (U₁ ∪ U₂).card + (U₁ ∪ U₂)ᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I']
    omega
  obtain ⟨f₀, hf_eq⟩ := Finset.card_eq_one.mp hcompl1
  have hf_out : f₀ ∉ U₁ ∧ f₀ ∉ U₂ := by
    have := Finset.mem_compl.mp (hf_eq ▸ Finset.mem_singleton_self f₀)
    rwa [Finset.mem_union, not_or] at this
  have hy1f : y₁ ≠ f₀ := fun e => hf_out.2 (e ▸ by rw [hU2_eq]; simp)
  have hy2f : y₂ ≠ f₀ := fun e => hf_out.2 (e ▸ by rw [hU2_eq]; simp)
  have hx1f : x₁ ≠ f₀ := fun e => hf_out.1 (e ▸ by rw [hU1_eq]; simp)
  have hx2f : x₂ ≠ f₀ := fun e => hf_out.1 (e ▸ by rw [hU1_eq]; simp)
  have hU1c_eq : U₁ᶜ = {y₁, y₂, f₀} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        refine Finset.mem_compl.mpr ?_
        rcases hl with h | h | h
        · rw [h]; intro hm1; exact hoy1 (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨hm1, by rw [hU2_eq]; simp⟩)).symm
        · rw [h]; intro hm1; exact hoy2 (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨hm1, by rw [hU2_eq]; simp⟩)).symm
        · rw [h]; exact hf_out.1)
    (by rw [Finset.card_insert_of_notMem (by simp [hy12, hy1f]),
          Finset.card_pair hy2f, card_three_split hc1])).symm
  have hU2c_eq : U₂ᶜ = {x₁, x₂, f₀} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        refine Finset.mem_compl.mpr ?_
        rcases hl with h | h | h
        · rw [h]; intro hm2; exact hox1 (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_eq]; simp, hm2⟩)).symm
        · rw [h]; intro hm2; exact hox2 (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_eq]; simp, hm2⟩)).symm
        · rw [h]; exact hf_out.2)
    (by rw [Finset.card_insert_of_notMem (by simp [hx12, hx1f]),
          Finset.card_pair hx2f, card_three_split hc2])).symm
  -- Label U₁ = {o, i, j} with f₀ matching j in w (i unmatched), and U₂ = {o, i', j'} with f₀ matching j' in z (i' unmatched)!
  have hmatch_f_x : ∃ i j : I, o ≠ i ∧ o ≠ j ∧ i ≠ j ∧ U₁ = {o, i, j} ∧
      V.valuation (w f₀ - w j) < b ∧ (∀ l ∉ U₁, V.valuation (w i - w l) = b) := by
    have hunm_y : ∀ x ∈ ({x₁, x₂} : Finset I), ∀ y ∈ ({y₁, y₂} : Finset I), V.valuation (w x - w y) = b := by
      intro x hx y hy
      have hxU : x ∈ U₁ := by rw [hU1_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact Or.inr hx
      have hyU : y ∈ U₂ := by rw [hU2_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; exact Or.inr hy
      have hxo : x ≠ o := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hox1.symm; exact hox2.symm
      have hxo_w := ctx.no_dup_z hU₁ hxU ho1 hxo
      have hyo_w : V.valuation (w y - w o) < b := (hU₂.close hyU ho2).trans_lt hδwa
      rw [show w x - w y = (w x - w o) - (w y - w o) by ring,
        V.valuation.map_sub_eq_of_lt_left (hyo_w.trans_eq hxo_w.symm), hxo_w]
    by_cases h1 : V.valuation (w f₀ - w x₁) < b
    · have h2 : V.valuation (w x₂ - w f₀) = b := by
        by_contra hne; have hlt := (V.valuation.map_sub_le (gw x₂) (gw f₀)).lt_of_ne hne
        have hlt' := V.valuation.map_add_lt hlt h1; rw [sub_add_sub_cancel] at hlt'
        have h1' := ctx.no_dup_z hU₁ (by rw [hU1_eq]; simp) (by rw [hU1_eq]; simp) hx12.symm; exact hlt'.ne h1'
      refine ⟨x₂, x₁, hox2, hox1, hx12.symm, triple_swap_23 hU1_eq, h1, fun l hl => ?_⟩
      have : l ∈ ({y₁, y₂, f₀} : Finset I) := hU1c_eq ▸ Finset.mem_compl.mpr hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · rw [h]; exact hunm_y x₂ (by simp) y₁ (by simp)
      · rw [h]; exact hunm_y x₂ (by simp) y₂ (by simp)
      · rw [h]; exact h2
    · have h1b : V.valuation (w x₁ - w f₀) = b := (V.valuation.map_sub_le (gw x₁) (gw f₀)).antisymm
        (le_of_not_gt fun h => h1 (by rwa [V.valuation.map_sub_swap]))
      by_cases h2 : V.valuation (w f₀ - w x₂) < b
      · refine ⟨x₁, x₂, hox1, hox2, hx12, hU1_eq, h2, fun l hl => ?_⟩
        have : l ∈ ({y₁, y₂, f₀} : Finset I) := hU1c_eq ▸ Finset.mem_compl.mpr hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · rw [h]; exact hunm_y x₁ (by simp) y₁ (by simp)
        · rw [h]; exact hunm_y x₁ (by simp) y₂ (by simp)
        · rw [h]; exact h1b
      · have h2b : V.valuation (w x₂ - w f₀) = b := (V.valuation.map_sub_le (gw x₂) (gw f₀)).antisymm
          (le_of_not_gt fun h => h2 (by rwa [V.valuation.map_sub_swap]))
        exact (z_active_at_most_one_unmatched H M ctx gz gw hU₁ (triple_swap_12 hU1_eq) hx12 hox1.symm hox2.symm
          (fun l hl => by
            have : l ∈ ({y₁, y₂, f₀} : Finset I) := hU1c_eq ▸ Finset.mem_compl.mpr hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h
            · rw [h]; exact hunm_y x₁ (by simp) y₁ (by simp)
            · rw [h]; exact hunm_y x₁ (by simp) y₂ (by simp)
            · rw [h]; exact h1b)
          (fun l hl => by
            have : l ∈ ({y₁, y₂, f₀} : Finset I) := hU1c_eq ▸ Finset.mem_compl.mpr hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h
            · rw [h]; exact hunm_y x₂ (by simp) y₁ (by simp)
            · rw [h]; exact hunm_y x₂ (by simp) y₂ (by simp)
            · rw [h]; exact h2b)).elim
  have hmatch_f_y : ∃ i' j' : I, o ≠ i' ∧ o ≠ j' ∧ i' ≠ j' ∧ U₂ = {o, i', j'} ∧
      V.valuation (z f₀ - z j') < a ∧ (∀ l ∉ U₂, V.valuation (z i' - z l) = a) := by
    have M' : Major V u w z b a d Finset.univ o y₁ := hM'_of o ho2 y₁ (by rw [hU2_eq]; simp) (hU2_zsep o ho2 y₁ (by rw [hU2_eq]; simp) hoy1)
    have hunm_x : ∀ y ∈ ({y₁, y₂} : Finset I), ∀ x ∈ ({x₁, x₂} : Finset I), V.valuation (z y - z x) = a := by
      intro y hy x hx
      have hyU : y ∈ U₂ := by rw [hU2_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; exact Or.inr hy
      have hxU : x ∈ U₁ := by rw [hU1_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact Or.inr hx
      have hyo : y ≠ o := by simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl; exact hoy1.symm; exact hoy2.symm
      have hyo_z := hU2_zsep y hyU o ho2 hyo
      have hxo_z : V.valuation (z x - z o) < a := (hU₁.close hxU ho1).trans_lt hδzb
      rw [show z y - z x = (z y - z o) - (z x - z o) by ring,
        V.valuation.map_sub_eq_of_lt_left (hxo_z.trans_eq hyo_z.symm), hyo_z]
    by_cases h1 : V.valuation (z f₀ - z y₁) < a
    · have h2 : V.valuation (z y₂ - z f₀) = a := by
        by_contra hne; have hlt := (V.valuation.map_sub_le (gz y₂) (gz f₀)).lt_of_ne hne
        have hlt' := V.valuation.map_add_lt hlt h1; rw [sub_add_sub_cancel] at hlt'
        have h1' := hU2_zsep y₂ (by rw [hU2_eq]; simp) y₁ (by rw [hU2_eq]; simp) hy12.symm; exact hlt'.ne h1'
      refine ⟨y₂, y₁, hoy2, hoy1, hy12.symm, triple_swap_23 hU2_eq, h1, fun l hl => ?_⟩
      have : l ∈ ({x₁, x₂, f₀} : Finset I) := hU2c_eq ▸ Finset.mem_compl.mpr hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · rw [h]; exact hunm_x y₂ (by simp) x₁ (by simp)
      · rw [h]; exact hunm_x y₂ (by simp) x₂ (by simp)
      · rw [h]; exact h2
    · have h1a : V.valuation (z y₁ - z f₀) = a := (V.valuation.map_sub_le (gz y₁) (gz f₀)).antisymm
        (le_of_not_gt fun h => h1 (by rwa [V.valuation.map_sub_swap]))
      by_cases h2 : V.valuation (z f₀ - z y₂) < a
      · refine ⟨y₁, y₂, hoy1, hoy2, hy12, hU2_eq, h2, fun l hl => ?_⟩
        have : l ∈ ({x₁, x₂, f₀} : Finset I) := hU2c_eq ▸ Finset.mem_compl.mpr hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · rw [h]; exact hunm_x y₁ (by simp) x₁ (by simp)
        · rw [h]; exact hunm_x y₁ (by simp) x₂ (by simp)
        · rw [h]; exact h1a
      · have h2a : V.valuation (z y₂ - z f₀) = a := (V.valuation.map_sub_le (gz y₂) (gz f₀)).antisymm
          (le_of_not_gt fun h => h2 (by rwa [V.valuation.map_sub_swap]))
        exact (z_active_at_most_one_unmatched H.swap M' ctx.swap gw gz hU₂ (triple_swap_12 hU2_eq) hy12 hoy1.symm hoy2.symm
          (fun l hl => by
            have : l ∈ ({x₁, x₂, f₀} : Finset I) := hU2c_eq ▸ Finset.mem_compl.mpr hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h
            · rw [h]; exact hunm_x y₁ (by simp) x₁ (by simp)
            · rw [h]; exact hunm_x y₁ (by simp) x₂ (by simp)
            · rw [h]; exact h1a)
          (fun l hl => by
            have : l ∈ ({x₁, x₂, f₀} : Finset I) := hU2c_eq ▸ Finset.mem_compl.mpr hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h
            · rw [h]; exact hunm_x y₂ (by simp) x₁ (by simp)
            · rw [h]; exact hunm_x y₂ (by simp) x₂ (by simp)
            · rw [h]; exact h2a)).elim
  obtain ⟨i, j, hoi, hoj, hij, hU1_oij, hwfj, hi_unm⟩ := hmatch_f_x
  obtain ⟨i', j', hoi', hoj', hij', hU2_oij, hzfjp, hip_unm⟩ := hmatch_f_y
  have hU1c_oij : U₁ᶜ = {i', j', f₀} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        refine Finset.mem_compl.mpr ?_
        rcases hl with rfl | rfl | rfl
        · exact fun h => hoi' (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨h, by rw [hU2_oij]; simp⟩)).symm
        · exact fun h => hoj' (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨h, by rw [hU2_oij]; simp⟩)).symm
        · exact hf_out.1)
    (by have hif' : i' ≠ f₀ := fun e => hf_out.2 (e ▸ by rw [hU2_oij]; simp)
        have hjf' : j' ≠ f₀ := fun e => hf_out.2 (e ▸ by rw [hU2_oij]; simp)
        rw [Finset.card_insert_of_notMem (by simp [hij', hif']), Finset.card_pair hjf', card_three_split hc1])).symm
  have hU2c_oij : U₂ᶜ = {i, j, f₀} := (Finset.eq_of_subset_of_card_le
    (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        refine Finset.mem_compl.mpr ?_
        rcases hl with h | h | h
        · rw [h]; exact fun hm2 => hoi (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_oij]; simp, hm2⟩)).symm
        · rw [h]; exact fun hm2 => hoj (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_oij]; simp, hm2⟩)).symm
        · rw [h]; exact hf_out.2)
    (by have hif : i ≠ f₀ := fun e => hf_out.1 (e ▸ by rw [hU1_oij]; simp)
        have hjf : j ≠ f₀ := fun e => hf_out.1 (e ▸ by rw [hU1_oij]; simp)
        rw [Finset.card_insert_of_notMem (by simp [hij, hif]), Finset.card_pair hjf, card_three_split hc2])).symm
  -- Distinct pairs among all 6 labels:
  have hne_f_i : f₀ ≠ i := fun e => hf_out.1 (e ▸ by rw [hU1_oij]; simp)
  have hne_f_j : f₀ ≠ j := fun e => hf_out.1 (e ▸ by rw [hU1_oij]; simp)
  have hne_f_o : f₀ ≠ o := fun e => hf_out.1 (e ▸ ho1)
  have hne_f_ip : f₀ ≠ i' := fun e => hf_out.2 (e ▸ by rw [hU2_oij]; simp)
  have hne_f_jp : f₀ ≠ j' := fun e => hf_out.2 (e ▸ by rw [hU2_oij]; simp)
  have hne_i_ip : i ≠ i' := fun e => hoi (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_oij]; simp, e ▸ by rw [hU2_oij]; simp⟩)).symm
  have hne_i_jp : i ≠ j' := fun e => hoi (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_oij]; simp, e ▸ by rw [hU2_oij]; simp⟩)).symm
  have hne_j_ip : j ≠ i' := fun e => hoj (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_oij]; simp, e ▸ by rw [hU2_oij]; simp⟩)).symm
  have hne_j_jp : j ≠ j' := fun e => hoj (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨by rw [hU1_oij]; simp, e ▸ by rw [hU2_oij]; simp⟩)).symm
  have hM' : Major V u w z b a d Finset.univ o i' :=
    hM'_of o ho2 i' (by rw [hU2_oij]; simp) (hU2_zsep o ho2 i' (by rw [hU2_oij]; simp) hoi')
  -- C = z o has V = a, E = w o has V = b (from unmatched i ∈ U₁ and i' ∈ U₂)!
  have hzi_a : V.valuation (z i) = a :=
    (z_active_unmatched_eq H M ctx gz gw hU₁ (triple_swap_12 hU1_oij) hij hoi.symm hoj.symm hi_unm).2.2
  have hzo_a : V.valuation (z o) = a := by
    have := V.valuation.map_add_eq_of_lt_right (x := z o - z i) (y := z i)
      (by rw [hzi_a]; exact (hU₁.close ho1 (by rw [hU1_oij]; simp)).trans_lt hδzb)
    rwa [sub_add_cancel, hzi_a] at this
  have hwip_b : V.valuation (w i') = b :=
    (z_active_unmatched_eq H.swap hM' ctx.swap gw gz hU₂ (triple_swap_12 hU2_oij) hij' hoi'.symm hoj'.symm hip_unm).2.2
  have hwo_b : V.valuation (w o) = b := by
    have := V.valuation.map_add_eq_of_lt_right (x := w o - w i') (y := w i')
      (by rw [hwip_b]; exact (hU₂.close ho2 (by rw [hU2_oij]; simp)).trans_lt hδwa)
    rwa [sub_add_cancel, hwip_b] at this
  -- Exact z- and w-gaps for the 7 non-matching pairs + F-links!
  have hz_U1_U2 : ∀ r ∈ U₁, ∀ s ∈ U₂, s ≠ o → V.valuation (z r - z s) = a := fun r hr s hs hso => by
    have hso_z := hU2_zsep o ho2 s hs hso.symm
    have hro_z : V.valuation (z r - z o) < a := (hU₁.close hr ho1).trans_lt hδzb
    rw [show z r - z s = (z r - z o) + (z o - z s) by ring,
      V.valuation.map_add_eq_of_lt_right (hro_z.trans_eq hso_z.symm), hso_z]
  have hw_U1_U2 : ∀ r ∈ U₁, r ≠ o → ∀ s ∈ U₂, V.valuation (w r - w s) = b := fun r hr hro s hs => by
    have hro_w := ctx.no_dup_z hU₁ hr ho1 hro
    have hso_w : V.valuation (w s - w o) < b := (hU₂.close hs ho2).trans_lt hδwa
    rw [show w r - w s = (w r - w o) - (w s - w o) by ring,
      V.valuation.map_sub_eq_of_lt_left (hso_w.trans_eq hro_w.symm), hro_w]
  have hz_f_U1 : ∀ r ∈ U₁, V.valuation (z f₀ - z r) = a := fun r hr => by
    have hjpo := hU2_zsep j' (by rw [hU2_oij]; simp) o ho2 hoj'.symm
    have hro : V.valuation (z r - z o) < a := (hU₁.close hr ho1).trans_lt hδzb
    have h1 : V.valuation (z f₀ - z o) = a := by
      rw [show z f₀ - z o = (z f₀ - z j') + (z j' - z o) by ring,
        V.valuation.map_add_eq_of_lt_right (hzfjp.trans_eq hjpo.symm), hjpo]
    rw [show z f₀ - z r = (z f₀ - z o) - (z r - z o) by ring,
      V.valuation.map_sub_eq_of_lt_left (hro.trans_eq h1.symm), h1]
  have hw_f_U2 : ∀ s ∈ U₂, V.valuation (w f₀ - w s) = b := fun s hs => by
    have hjo := ctx.no_dup_z hU₁ (by rw [hU1_oij]; simp) ho1 hoj.symm
    have hso : V.valuation (w s - w o) < b := (hU₂.close hs ho2).trans_lt hδwa
    have h1 : V.valuation (w f₀ - w o) = b := by
      rw [show w f₀ - w o = (w f₀ - w j) + (w j - w o) by ring,
        V.valuation.map_add_eq_of_lt_right (hwfj.trans_eq hjo.symm), hjo]
    rw [show w f₀ - w s = (w f₀ - w o) - (w s - w o) by ring,
      V.valuation.map_sub_eq_of_lt_left (hso.trans_eq h1.symm), h1]
  have hz_f_ip : V.valuation (z f₀ - z i') = a := by
    have h := hU2_zsep j' (by rw [hU2_oij]; simp) i' (by rw [hU2_oij]; simp) hij'.symm
    rw [show z f₀ - z i' = (z f₀ - z j') + (z j' - z i') by ring,
      V.valuation.map_add_eq_of_lt_right (hzfjp.trans_eq h.symm), h]
  have hw_f_i : V.valuation (w f₀ - w i) = b := by
    have h := ctx.no_dup_z hU₁ (by rw [hU1_oij]; simp) (by rw [hU1_oij]; simp) hij.symm
    rw [show w f₀ - w i = (w f₀ - w j) + (w j - w i) by ring,
      V.valuation.map_add_eq_of_lt_right (hwfj.trans_eq h.symm), h]
  -- No pair in U₁ᶜ = {i', j', f₀} lies in a z-ActiveGroup (and symmetrically for U₂ᶜ)!
  have hno_out_x : ∀ x ∉ U₁, ∀ y ∉ U₁, V.valuation (w x - w y) = b →
      delta d b < V.valuation (z x - z y) := by
    have hkill_fjp : ∀ {a₀ b₀ : I}, (a₀ = j' ∧ b₀ = f₀ ∨ a₀ = f₀ ∧ b₀ = j') →
        V.valuation (w a₀ - w b₀) = b → delta d b < V.valuation (z a₀ - z b₀) := by
      intro a₀ b₀ hab hwab
      by_contra! le
      let Uf := zGroup V z (delta d b) j'
      have hle_jpf : V.valuation (z f₀ - z j') ≤ delta d b := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [V.valuation.map_sub_swap]
        · exact le
      have hact : ActiveGroup V z w b (delta d b) Uf :=
        ⟨⟨j', rfl⟩, j', self_mem_zGroup j', f₀, mem_zGroup.mpr hle_jpf, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hwab
          · rwa [V.valuation.map_sub_swap]⟩
      have hsub : Uf ⊆ {j', f₀} := fun l hl => by
        have hlz : V.valuation (z l - z j') < a := (mem_zGroup.mp hl).trans_lt hδzb
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases h1 : l ∈ U₁
        · exact hlz.ne (hz_U1_U2 l h1 j' (by rw [hU2_oij]; simp) hoj'.symm)
        · have h2 : l ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h | h | h
          · rw [h] at hlz; exact hlz.ne (hU2_zsep i' (by rw [hU2_oij]; simp) j' (by rw [hU2_oij]; simp) hij')
          · exact hnot.1 h
          · exact hnot.2 h
      have hle2 : Uf.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hne_f_jp.symm)
      have hge3 := ctx.card_ge3_z hact
      omega
    intro x hx y hy hxy
    have hx' : x ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr hx
    have hy' : y ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with h1 | h1 | h1 <;> rcases hy' with h2 | h2 | h2 <;> rw [h1, h2] at hxy ⊢
    · simp at hxy; exact (H.bp.ne hxy).elim
    · rw [hU2_zsep i' (by rw [hU2_oij]; simp) j' (by rw [hU2_oij]; simp) hij']; exact hδzb
    · rw [V.valuation.map_sub_swap, hz_f_ip]; exact hδzb
    · rw [hU2_zsep j' (by rw [hU2_oij]; simp) i' (by rw [hU2_oij]; simp) hij'.symm]; exact hδzb
    · simp at hxy; exact (H.bp.ne hxy).elim
    · exact hkill_fjp (.inl ⟨rfl, rfl⟩) hxy
    · rw [hz_f_ip]; exact hδzb
    · exact hkill_fjp (.inr ⟨rfl, rfl⟩) hxy
    · simp at hxy; exact (H.bp.ne hxy).elim
  have hno_out_y : ∀ x ∉ U₂, ∀ y ∉ U₂, V.valuation (z x - z y) = a →
      delta d a < V.valuation (w x - w y) := by
    have hkill_fj : ∀ {a₀ b₀ : I}, (a₀ = j ∧ b₀ = f₀ ∨ a₀ = f₀ ∧ b₀ = j) →
        V.valuation (z a₀ - z b₀) = a → delta d a < V.valuation (w a₀ - w b₀) := by
      intro a₀ b₀ hab hzab
      by_contra! le
      let Uf := zGroup V w (delta d a) j
      have hle_jf : V.valuation (w f₀ - w j) ≤ delta d a := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [V.valuation.map_sub_swap]
        · exact le
      have hact : ActiveGroup V w z a (delta d a) Uf :=
        ⟨⟨j, rfl⟩, j, self_mem_zGroup j, f₀, mem_zGroup.mpr hle_jf, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzab
          · rwa [V.valuation.map_sub_swap]⟩
      have hsub : Uf ⊆ {j, f₀} := fun l hl => by
        have hlw : V.valuation (w l - w j) < b := (mem_zGroup.mp hl).trans_lt hδwa
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases h2 : l ∈ U₂
        · have h := hw_U1_U2 j (by rw [hU1_oij]; simp) hoj.symm l h2
          rw [V.valuation.map_sub_swap] at h; exact hlw.ne h
        · have h1 : l ∈ ({i, j, f₀} : Finset I) := hU2c_oij ▸ Finset.mem_compl.mpr h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h
          · rw [h] at hlw; exact hlw.ne (ctx.no_dup_z hU₁ (by rw [hU1_oij]; simp) (by rw [hU1_oij]; simp) hij)
          · exact hnot.1 h
          · exact hnot.2 h
      have hle2 : Uf.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hne_f_j.symm)
      have hge3 := ctx.card_ge3_w hact
      omega
    intro x hx y hy hxy
    have hx' : x ∈ ({i, j, f₀} : Finset I) := hU2c_oij ▸ Finset.mem_compl.mpr hx
    have hy' : y ∈ ({i, j, f₀} : Finset I) := hU2c_oij ▸ Finset.mem_compl.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with h1 | h1 | h1 <;> rcases hy' with h2 | h2 | h2 <;> rw [h1, h2] at hxy ⊢
    · simp at hxy; exact (H.ap.ne hxy).elim
    · rw [ctx.no_dup_z hU₁ (by rw [hU1_oij]; simp) (by rw [hU1_oij]; simp) hij]; exact hδwa
    · rw [V.valuation.map_sub_swap, hw_f_i]; exact hδwa
    · rw [ctx.no_dup_z hU₁ (by rw [hU1_oij]; simp) (by rw [hU1_oij]; simp) hij.symm]; exact hδwa
    · simp at hxy; exact (H.ap.ne hxy).elim
    · exact hkill_fj (.inl ⟨rfl, rfl⟩) hxy
    · rw [hw_f_i]; exact hδwa
    · exact hkill_fj (.inr ⟨rfl, rfl⟩) hxy
    · simp at hxy; exact (H.ap.ne hxy).elim
  -- Extract δ_x = X/C - 1 and δ_y = Y/E - 1 in ℂ via v_x, v_y from noncollinear_triple!
  have hU1_rot : U₁ = {j, i, o} := by rw [hU1_oij]; ext l; simp [or_comm, or_left_comm]
  have hU2_rot : U₂ = {j', i', o} := by rw [hU2_oij]; ext l; simp [or_comm, or_left_comm]
  have hTx := ctx.canc_z hU₁ hU1_rot hij.symm hoj.symm hoi.symm
  have hTy := ctx.canc_w hU₂ hU2_rot hij'.symm hoj'.symm hoi'.symm
  obtain ⟨_, vx, _, hLx, _, _, _, _, hlight_x, hspec_x⟩ := ctx.noncol_z hU₁ hU1_rot hij.symm hoj.symm hoi.symm
  obtain ⟨_, vy, _, hLy, _, _, _, _, hlight_y, hspec_y⟩ := ctx.noncol_w hU₂ hU2_rot hij'.symm hoj'.symm hoi'.symm
  have hlead_x : Lead V ((m μ j * CancellingTriple.zNet μ u z j i o) /
      (m μ i * CancellingTriple.zNet μ u z i o j)) vx :=
    zNet_ratio_lead hTx hLx (ctx.noncancel_z hU₁ hU1_rot hij.symm hoj.symm hoi.symm)
      (ctx.prop_z hU₁ hU1_rot hij.symm hoj.symm hoi.symm)
  have hlead_y : Lead V ((m μ j' * CancellingTriple.zNet μ u w j' i' o) /
      (m μ i' * CancellingTriple.zNet μ u w i' o j')) vy :=
    zNet_ratio_lead hTy hLy (ctx.noncancel_w hU₂ hU2_rot hij'.symm hoj'.symm hoi'.symm)
      (ctx.prop_w hU₂ hU2_rot hij'.symm hoj'.symm hoi'.symm)
  let δx : ℂ := ((mass μ i : ℂ) * vx - (mass μ j : ℂ)) / (mass μ f₀ : ℂ) - 1
  let δy : ℂ := ((mass μ i' : ℂ) * vy - (mass μ j' : ℂ)) / (mass μ f₀ : ℂ) - 1
  have hmf_pos : 0 < mass μ f₀ := mass_pos_of_pos H.hm f₀
  have hmi_pos : 0 < mass μ i := mass_pos_of_pos H.hm i
  have hmip_pos : 0 < mass μ i' := mass_pos_of_pos H.hm i'
  have hmf_ne : (mass μ f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmf_pos.ne'
  have hmi_ne : (mass μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmi_pos.ne'
  have hmip_ne : (mass μ i' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmip_pos.ne'
  have hvx_def : vx = ((mass μ j : ℂ) + (mass μ f₀ : ℂ) * (1 + δx)) / (mass μ i : ℂ) := by
    dsimp only [δx]; field_simp; ring
  have hvy_def : vy = ((mass μ j' : ℂ) + (mass μ f₀ : ℂ) * (1 + δy)) / (mass μ i' : ℂ) := by
    dsimp only [δy]; field_simp; ring
  -- Show z f₀ / z o ≈ 1 + δx and w f₀ / w o ≈ 1 + δy!
  have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
  have hb_eq : d / a = b := by rw [hdab, mul_div_cancel_left₀ _ H.ap.ne']
  have ⟨hAx_match, _⟩ := w_fibre_z_sum_eq H M ctx gz gw hdab hU₁ hno_out_x
  have ⟨hAy_match, _⟩ := w_fibre_z_sum_eq H.swap hM' ctx.swap gw gz (hdab.trans (mul_comm a b)) hU₂ hno_out_y
  have hfx_cl : V.valuation (z f₀ - constC (1 + δx) * z o) < a := by
    have hWj_eq : (Finset.univ.filter fun l => V.valuation (w l - w j) < b) = {j, f₀} :=
      Finset.Subset.antisymm (by
        intro l hl; have hlw := (Finset.mem_filter.mp hl).2
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases h1 : l ∈ U₁
        · exact hlw.ne (ctx.no_dup_z hU₁ h1 (by rw [hU1_oij]; simp) (fun e => hnot.1 e))
        · have h2 : l ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h | h | h
          · rw [h] at hlw; have := hw_U1_U2 j (by rw [hU1_oij]; simp) hoj.symm i' (by rw [hU2_oij]; simp)
            rw [V.valuation.map_sub_swap] at this; exact hlw.ne this
          · rw [h] at hlw; have := hw_U1_U2 j (by rw [hU1_oij]; simp) hoj.symm j' (by rw [hU2_oij]; simp)
            rw [V.valuation.map_sub_swap] at this; exact hlw.ne this
          · exact hnot.2 h) (by
        intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwfj⟩)
    have hWi_eq : (Finset.univ.filter fun l => V.valuation (w l - w i) < b) = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩,
        fun l hl => by
          by_contra hne
          by_cases h1 : l ∈ U₁
          · exact (Finset.mem_filter.mp hl).2.ne (ctx.no_dup_z hU₁ h1 (by rw [hU1_oij]; simp) hne)
          · have := hi_unm l h1; rw [V.valuation.map_sub_swap] at this
            exact (Finset.mem_filter.mp hl).2.ne this⟩
    have hAj := hAx_match (by rw [hU1_oij]; ext l; simp [or_comm, or_left_comm]) hij.symm hoj.symm hoi.symm
    have hAi := hAx_match (triple_swap_12 hU1_oij) hij hoi.symm hoj.symm
    rw [hWj_eq, Finset.sum_pair hne_f_j.symm] at hAj
    rw [hWi_eq, Finset.sum_singleton] at hAi
    have hcl_j : V.valuation (m μ j * z j + m μ f₀ * z f₀ - constC vx * (m μ i * z i)) < a := by
      -- Compare m_j z_j + m_f z_f with m_j zNet j, and m_j zNet j with vx * m_i zNet i, and m_i zNet i with m_i z_i!
      have hnet_cl : V.valuation (m μ j * CancellingTriple.zNet μ u z j i o -
          constC vx * (m μ i * CancellingTriple.zNet μ u z i o j)) < a := by
        have hden_val : V.valuation (m μ i * CancellingTriple.zNet μ u z i o j) = a := by
          have := (z_active_zNet_val H M ctx gz gw hU₁ (triple_swap_12 hU1_oij) hij hoi.symm hoj.symm).1
          rw [ha_eq] at this
          rw [map_mul, mval H.hv H.hm, one_mul, show CancellingTriple.zNet μ u z i o j = CancellingTriple.zNet μ u z i j o by unfold CancellingTriple.zNet; ring, this]
        have hden_ne : m μ i * CancellingTriple.zNet μ u z i o j ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hden_val.symm)
        have hrew : m μ j * CancellingTriple.zNet μ u z j i o - constC vx * (m μ i * CancellingTriple.zNet μ u z i o j) =
            ((m μ j * CancellingTriple.zNet μ u z j i o) / (m μ i * CancellingTriple.zNet μ u z i o j) - constC vx) *
            (m μ i * CancellingTriple.zNet μ u z i o j) := by rw [sub_mul, div_mul_cancel₀ _ hden_ne]
        rw [hrew, map_mul, hden_val]
        simpa only [one_mul] using vg_mul_lt_r hlead_x H.ap
      have hAi' : V.valuation (m μ i * z i - m μ i * CancellingTriple.zNet μ u z i o j) < a := by
        simpa only [show CancellingTriple.zNet μ u z i o j = CancellingTriple.zNet μ u z i j o by unfold CancellingTriple.zNet; ring] using hAi
      have hrew : m μ j * z j + m μ f₀ * z f₀ - constC vx * (m μ i * z i) =
          (m μ j * z j + m μ f₀ * z f₀ - m μ j * CancellingTriple.zNet μ u z j i o) +
          (m μ j * CancellingTriple.zNet μ u z j i o - constC vx * (m μ i * CancellingTriple.zNet μ u z i o j)) -
          constC vx * (m μ i * z i - m μ i * CancellingTriple.zNet μ u z i o j) := by ring
      rw [hrew]
      exact V.valuation.map_sub_lt (V.valuation.map_add_lt hAj hnet_cl)
        (by rw [map_mul]; exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt (by simpa only [one_mul] using hAi'))
    have hrew : m μ f₀ * (z f₀ - constC (1 + δx) * z o) =
        (m μ j * z j + m μ f₀ * z f₀ - constC vx * (m μ i * z i)) -
        m μ j * (z j - z o) + constC vx * (m μ i * (z i - z o)) := by
      have hvx_c : constC vx * m μ i = m μ j + m μ f₀ * constC (1 + δx) := by
        rw [← real_mass μ i, ← real_mass μ j, ← real_mass μ f₀,
          show realK (mass μ i) = constC (mass μ i : ℂ) from rfl,
          show realK (mass μ j) = constC (mass μ j : ℂ) from rfl,
          show realK (mass μ f₀) = constC (mass μ f₀ : ℂ) from rfl,
          ← map_mul, ← map_mul, ← map_add]
        congr 1; rw [hvx_def]; field_simp
      linear_combination z o * hvx_c
    have hval := congrArg V.valuation hrew
    rw [map_mul, mval H.hv H.hm, one_mul] at hval
    rw [hval]
    apply V.valuation.map_add_lt
    · apply V.valuation.map_sub_lt hcl_j
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact (hU₁.close (by rw [hU1_oij]; simp) ho1).trans_lt hδzb
    · rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using (hU₁.close (by rw [hU1_oij]; simp) ho1).trans_lt hδzb)
  have hfy_cl : V.valuation (w f₀ - constC (1 + δy) * w o) < b := by
    have hZjp_eq : (Finset.univ.filter fun l => V.valuation (z l - z j') < a) = {j', f₀} :=
      Finset.Subset.antisymm (by
        intro l hl; have hlz := (Finset.mem_filter.mp hl).2
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases h2 : l ∈ U₂
        · exact hlz.ne (hU2_zsep l h2 j' (by rw [hU2_oij]; simp) (fun e => hnot.1 e))
        · have h1 : l ∈ ({i, j, f₀} : Finset I) := hU2c_oij ▸ Finset.mem_compl.mpr h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h
          · rw [h] at hlz; have := hz_U1_U2 i (by rw [hU1_oij]; simp) j' (by rw [hU2_oij]; simp) hoj'.symm; exact hlz.ne this
          · rw [h] at hlz; have := hz_U1_U2 j (by rw [hU1_oij]; simp) j' (by rw [hU2_oij]; simp) hoj'.symm; exact hlz.ne this
          · exact hnot.2 h) (by
        intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzfjp⟩)
    have hZip_eq : (Finset.univ.filter fun l => V.valuation (z l - z i') < a) = {i'} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩,
        fun l hl => by
          by_contra hne
          by_cases h2 : l ∈ U₂
          · exact (Finset.mem_filter.mp hl).2.ne (hU2_zsep l h2 i' (by rw [hU2_oij]; simp) hne)
          · have := hip_unm l h2; rw [V.valuation.map_sub_swap] at this
            exact (Finset.mem_filter.mp hl).2.ne this⟩
    have hAj := hAy_match (by rw [hU2_oij]; ext l; simp [or_comm, or_left_comm]) hij'.symm hoj'.symm hoi'.symm
    have hAi := hAy_match (triple_swap_12 hU2_oij) hij' hoi'.symm hoj'.symm
    rw [hZjp_eq, Finset.sum_pair hne_f_jp.symm] at hAj
    rw [hZip_eq, Finset.sum_singleton] at hAi
    have hcl_j : V.valuation (m μ j' * w j' + m μ f₀ * w f₀ - constC vy * (m μ i' * w i')) < b := by
      have hnet_cl : V.valuation (m μ j' * CancellingTriple.zNet μ u w j' i' o -
          constC vy * (m μ i' * CancellingTriple.zNet μ u w i' o j')) < b := by
        have hden_val : V.valuation (m μ i' * CancellingTriple.zNet μ u w i' o j') = b := by
          have := (z_active_zNet_val H.swap hM' ctx.swap gw gz hU₂ (triple_swap_12 hU2_oij) hij' hoi'.symm hoj'.symm).1
          rw [hb_eq] at this
          rw [map_mul, mval H.hv H.hm, one_mul,
            show CancellingTriple.zNet μ u w i' o j' = CancellingTriple.zNet μ u w i' j' o by unfold CancellingTriple.zNet; ring, this]
        have hden_ne : m μ i' * CancellingTriple.zNet μ u w i' o j' ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hden_val.symm)
        have hrew : m μ j' * CancellingTriple.zNet μ u w j' i' o - constC vy * (m μ i' * CancellingTriple.zNet μ u w i' o j') =
            ((m μ j' * CancellingTriple.zNet μ u w j' i' o) / (m μ i' * CancellingTriple.zNet μ u w i' o j') - constC vy) *
            (m μ i' * CancellingTriple.zNet μ u w i' o j') := by rw [sub_mul, div_mul_cancel₀ _ hden_ne]
        rw [hrew, map_mul, hden_val]
        simpa only [one_mul] using vg_mul_lt_r hlead_y H.bp
      have hAi' : V.valuation (m μ i' * w i' - m μ i' * CancellingTriple.zNet μ u w i' o j') < b := by
        simpa only [show CancellingTriple.zNet μ u w i' o j' = CancellingTriple.zNet μ u w i' j' o by unfold CancellingTriple.zNet; ring] using hAi
      have hrew : m μ j' * w j' + m μ f₀ * w f₀ - constC vy * (m μ i' * w i') =
          (m μ j' * w j' + m μ f₀ * w f₀ - m μ j' * CancellingTriple.zNet μ u w j' i' o) +
          (m μ j' * CancellingTriple.zNet μ u w j' i' o - constC vy * (m μ i' * CancellingTriple.zNet μ u w i' o j')) -
          constC vy * (m μ i' * w i' - m μ i' * CancellingTriple.zNet μ u w i' o j') := by ring
      rw [hrew]
      exact V.valuation.map_sub_lt (V.valuation.map_add_lt hAj hnet_cl)
        (by rw [map_mul]; exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt (by simpa only [one_mul] using hAi'))
    have hrew : m μ f₀ * (w f₀ - constC (1 + δy) * w o) =
        (m μ j' * w j' + m μ f₀ * w f₀ - constC vy * (m μ i' * w i')) -
        m μ j' * (w j' - w o) + constC vy * (m μ i' * (w i' - w o)) := by
      have hvy_c : constC vy * m μ i' = m μ j' + m μ f₀ * constC (1 + δy) := by
        rw [← real_mass μ i', ← real_mass μ j', ← real_mass μ f₀,
          show realK (mass μ i') = constC (mass μ i' : ℂ) from rfl,
          show realK (mass μ j') = constC (mass μ j' : ℂ) from rfl,
          show realK (mass μ f₀) = constC (mass μ f₀ : ℂ) from rfl,
          ← map_mul, ← map_mul, ← map_add]
        congr 1; rw [hvy_def]; field_simp
      linear_combination w o * hvy_c
    have hval := congrArg V.valuation hrew
    rw [map_mul, mval H.hv H.hm, one_mul] at hval
    rw [hval]
    apply V.valuation.map_add_lt
    · apply V.valuation.map_sub_lt hcl_j
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact (hU₂.close (by rw [hU2_oij]; simp) ho2).trans_lt hδwa
    · rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using (hU₂.close (by rw [hU2_oij]; simp) ho2).trans_lt hδwa)
  -- Exact (8) identity: m_F * (z f₀ - z o) * (w f₀ - w o) ≡ (5 + μ) * z o * w o (mod < a * b), hence δx * δy = (5 + μ) / m_F!
  have hδ_prod : δx * δy = ((5 + μ : ℝ) : ℂ) / (mass μ f₀ : ℂ) := by
    have hM_sum : ∑ l : I, mass μ l = 5 + μ := by
      simp [Fin.sum_univ_six, mass]; ring
    have hM_k : ∑ l : I, m μ l = realK (5 + μ) := by
      rw [← hM_sum, map_sum]; exact Finset.sum_congr rfl fun l _ => (real_mass μ l).symm
    have htr_id : ∑ l : I, m μ l * (z l - z o) * (w l - w o) =
        (∑ l : I, m μ l * z l * w l) + realK (5 + μ) * z o * w o := by
      have : ∑ l : I, m μ l * (z l - z o) * (w l - w o) =
          (∑ l : I, m μ l * z l * w l) - w o * (∑ l : I, m μ l * z l) -
          z o * (∑ l : I, m μ l * w l) + (∑ l : I, m μ l) * z o * w o := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, H.E.left.1, H.E.right.1, hM_k]; ring
    have hf_sub_lt : V.valuation (m μ f₀ * (z f₀ - z o) * (w f₀ - w o) - realK (5 + μ) * z o * w o) < a * b := by
      have htot : m μ f₀ * (z f₀ - z o) * (w f₀ - w o) =
          (∑ l : I, m μ l * (z l - z o) * (w l - w o)) -
          ∑ l ∈ U₁ ∪ U₂, m μ l * (z l - z o) * (w l - w o) := by
        have hsp := Finset.sum_add_sum_compl (U₁ ∪ U₂) (fun l => m μ l * (z l - z o) * (w l - w o))
        rw [hf_eq, Finset.sum_singleton] at hsp; linear_combination hsp
      have hU12_lt : V.valuation (∑ l ∈ U₁ ∪ U₂, m μ l * (z l - z o) * (w l - w o)) < a * b := by
        apply smallSum (mul_pos H.ap H.bp); intro l hl
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        rcases Finset.mem_union.mp hl with h1 | h2
        · exact (vg_mul_le_l (V.valuation.map_sub_le (gw l) (gw o))).trans_lt
            (vg_mul_lt_r ((hU₁.close h1 ho1).trans_lt hδzb) H.bp)
        · exact (vg_mul_le_r (V.valuation.map_sub_le (gz l) (gz o))).trans_lt
            (vg_mul_lt_l ((hU₂.close h2 ho2).trans_lt hδwa) H.ap)
      rw [htot, htr_id, show (∑ l : I, m μ l * z l * w l) + realK (5 + μ) * z o * w o -
          (∑ l ∈ U₁ ∪ U₂, m μ l * (z l - z o) * (w l - w o)) - realK (5 + μ) * z o * w o =
          (∑ l : I, m μ l * z l * w l) - ∑ l ∈ U₁ ∪ U₂, m μ l * (z l - z o) * (w l - w o) by ring]
      exact V.valuation.map_sub_lt (moment_trace_lt_ab H) hU12_lt
    have hdx_cl : V.valuation ((z f₀ - z o) - constC δx * z o) < a := by
      simpa only [map_add, map_one, add_mul, one_mul, sub_add_eq_sub_sub] using hfx_cl
    have hdy_cl : V.valuation ((w f₀ - w o) - constC δy * w o) < b := by
      simpa only [map_add, map_one, add_mul, one_mul, sub_add_eq_sub_sub] using hfy_cl
    have hc_lt : V.valuation (constC ((mass μ f₀ : ℂ) * δx * δy - ((5 + μ : ℝ) : ℂ)) * (z o * w o)) < a * b := by
      have hrew : constC ((mass μ f₀ : ℂ) * δx * δy - ((5 + μ : ℝ) : ℂ)) * (z o * w o) =
          (m μ f₀ * (z f₀ - z o) * (w f₀ - w o) - realK (5 + μ) * z o * w o) -
          m μ f₀ * ((z f₀ - z o) - constC δx * z o) * (w f₀ - w o) -
          m μ f₀ * constC δx * z o * ((w f₀ - w o) - constC δy * w o) := by
        simp only [map_sub, map_mul, ← real_mass μ f₀,
          show ∀ x : ℝ, realK x = constC (x : ℂ) from fun _ => rfl]
        ring
      rw [hrew]
      apply V.valuation.map_sub_lt
      · apply V.valuation.map_sub_lt hf_sub_lt
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (vg_mul_le_l (V.valuation.map_sub_le (gw f₀) (gw o))).trans_lt (vg_mul_lt_r hdx_cl H.bp)
      · rw [map_mul, map_mul, map_mul, mval H.hv H.hm, one_mul, hzo_a]
        exact (vg_mul_le_r ((vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_eq (by rw [one_mul]))).trans_lt
          (vg_mul_lt_l hdy_cl H.ap)
    have hconst_lt : V.valuation (constC ((mass μ f₀ : ℂ) * δx * δy - ((5 + μ : ℝ) : ℂ))) < 1 := by
      rw [map_mul, map_mul, hzo_a, hwo_b] at hc_lt
      exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (mul_pos H.ap H.bp).le
    have h0 : (mass μ f₀ : ℂ) * δx * δy - ((5 + μ : ℝ) : ℂ) = 0 := by
      by_contra hne
      exact hconst_lt.ne (const_unit H.hv _ hne)
    field_simp; linear_combination h0
  -- Note δx ≠ 0 and δy ≠ 0 from hδ_prod!
  have hδx_ne : δx ≠ 0 := fun e => by
    rw [e, zero_mul] at hδ_prod
    have h5p : (5 + μ : ℝ) ≠ 0 := by linarith [H.hm]
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr h5p) hmf_ne) hδ_prod.symm
  have hδy_ne : δy ≠ 0 := fun e => by
    rw [e, mul_zero] at hδ_prod
    have h5p : (5 + μ : ℝ) ≠ 0 := by linarith [H.hm]
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr h5p) hmf_ne) hδ_prod.symm
  -- From F's z-row and w-row: m_j u_{F j}^3 ≈ 1 + δx⁻¹ and m_{j'} u_{F j'}^3 ≈ 1 + δy⁻¹!
  have hcube_x : V.valuation (m μ j * u f₀ j ^ 3 - constC (1 + δx⁻¹)) < 1 := by
    have hzf_j : V.valuation (z f₀ - z j) = a := hz_f_U1 j (by rw [hU1_oij]; simp)
    have hrow_f : V.valuation (m μ j * force u z f₀ j - z f₀) < a := by
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have hrew : m μ j * force u z f₀ j - z f₀ =
          -(∑ l ∈ Finset.univ.erase j, m μ l * force u z f₀ l) := by
        have ht := L.row f₀
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at ht
        linear_combination ht
      rw [hrew, V.valuation.map_neg]
      apply smallSum H.ap; intro l hl
      rw [map_mul, mval H.hv H.hm, one_mul]
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      by_cases hlf : l = f₀
      · subst l; simp [force, H.ap]
      by_cases h1 : l ∈ U₁
      · have hzl := hz_f_U1 l h1
        have hwl : V.valuation (w f₀ - w l) = b := by
          rw [hU1_oij] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h
          · rw [h]; exact hw_f_U2 o ho2
          · rw [h]; exact hw_f_i
          · exact (hlj h).elim
        have hu := small_inv_of_sep H hzl hwl
        rw [force, map_mul, map_pow, hzl]
        simpa only [one_mul] using vg_mul_lt_r (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.ap
      · have h2 : l ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h | h | h
        · rw [h]
          have hu := small_inv_of_sep H hz_f_ip (hw_f_U2 i' (by rw [hU2_oij]; simp))
          rw [force, map_mul, map_pow, hz_f_ip]
          simpa only [one_mul] using vg_mul_lt_r (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.ap
        · rw [h]
          have hw := hw_f_U2 j' (by rw [hU2_oij]; simp)
          have hgt := hno_out_x f₀ hf_out.1 j' (Finset.mem_compl.mp (by rw [hU1c_oij]; simp)) hw
          have hu_le := M.best f₀ (Finset.mem_univ _) j' (Finset.mem_univ _) (.inr hw)
          have hu_lt := hu_le.lt_of_ne fun heq => hgt.ne' ((M.u_eq_d_iff_z_eq_delta H hw).mp heq)
          have hweq : force u z f₀ j' * (w f₀ - w j') = u f₀ j' := by
            have := L.work f₀ j' hne_f_jp; unfold force at this ⊢; exact this
          rw [← ha_eq, lt_div_iff₀ H.bp, ← hw, ← map_mul, hweq]; exact hu_lt
        · exact (hlf h).elim
    have hrew : (z f₀ - z j) * (m μ j * u f₀ j ^ 3 - constC (1 + δx⁻¹)) =
        (m μ j * force u z f₀ j - z f₀) + (z f₀ - constC (1 + δx) * z o) -
        constC (1 + δx⁻¹) * ((z f₀ - constC (1 + δx) * z o) - (z j - z o)) := by
      unfold force
      have hmul : constC (1 + δx⁻¹) * (constC (1 + δx) - 1) = constC (1 + δx) := by
        rw [show constC (1 + δx) - 1 = constC δx by rw [map_add, map_one, add_sub_cancel_left],
          ← map_mul, show (1 + δx⁻¹) * δx = 1 + δx by field_simp; ring]
      linear_combination -z o * hmul
    have hval := congrArg V.valuation hrew
    rw [map_mul, hzf_j] at hval
    apply lt_of_mul_lt_mul_left _ H.ap.le
    rw [mul_one, hval]
    have hjo_lt : V.valuation (z j - z o) < a := (hU₁.close (by rw [hU1_oij]; simp) ho1).trans_lt hδzb
    have hmul_lt : V.valuation (constC (1 + δx⁻¹) * ((z f₀ - constC (1 + δx) * z o) - (z j - z o))) < a := by
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using V.valuation.map_sub_lt hfx_cl hjo_lt)
    exact V.valuation.map_sub_lt (V.valuation.map_add_lt hrow_f hfx_cl) hmul_lt
  have hcube_y : V.valuation (m μ j' * u f₀ j' ^ 3 - constC (1 + δy⁻¹)) < 1 := by
    have hwf_jp : V.valuation (w f₀ - w j') = b := hw_f_U2 j' (by rw [hU2_oij]; simp)
    have hrow_f : V.valuation (m μ j' * force u w f₀ j' - w f₀) < b := by
      have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
      have hrew : m μ j' * force u w f₀ j' - w f₀ =
          -(∑ l ∈ Finset.univ.erase j', m μ l * force u w f₀ l) := by
        have ht := L.row f₀
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j')] at ht
        linear_combination ht
      rw [hrew, V.valuation.map_neg]
      apply smallSum H.bp; intro l hl
      rw [map_mul, mval H.hv H.hm, one_mul]
      have hljp : l ≠ j' := (Finset.mem_erase.mp hl).1
      by_cases hlf : l = f₀
      · subst l; simp [force, H.bp]
      by_cases h2 : l ∈ U₂
      · have hwl := hw_f_U2 l h2
        have hzl : V.valuation (z f₀ - z l) = a := by
          rw [hU2_oij] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h | h | h
          · rw [h]; exact hz_f_U1 o ho1
          · rw [h]; exact hz_f_ip
          · exact (hljp h).elim
        have hu := small_inv_of_sep H hzl hwl
        rw [force, map_mul, map_pow, hwl]
        simpa only [one_mul] using vg_mul_lt_r (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp
      · have h1 : l ∈ ({i, j, f₀} : Finset I) := hU2c_oij ▸ Finset.mem_compl.mpr h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · rw [h]
          have hu := small_inv_of_sep H (hz_f_U1 i (by rw [hU1_oij]; simp)) hw_f_i
          rw [force, map_mul, map_pow, hw_f_i]
          simpa only [one_mul] using vg_mul_lt_r (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp
        · rw [h]
          have hz := hz_f_U1 j (by rw [hU1_oij]; simp)
          have hgt := hno_out_y f₀ hf_out.2 j (Finset.mem_compl.mp (by rw [hU2c_oij]; simp)) hz
          have hu_le := hM'.best f₀ (Finset.mem_univ _) j (Finset.mem_univ _) (.inr hz)
          have hu_lt := hu_le.lt_of_ne fun heq => hgt.ne' ((hM'.u_eq_d_iff_z_eq_delta H.swap hz).mp heq)
          have hweq : force u w f₀ j * (z f₀ - z j) = u f₀ j := by
            have := L.work f₀ j hne_f_j; unfold force at this ⊢; exact this
          rw [← hb_eq, lt_div_iff₀ H.ap, ← hz, ← map_mul, hweq]; exact hu_lt
        · exact (hlf h).elim
    have hrew : (w f₀ - w j') * (m μ j' * u f₀ j' ^ 3 - constC (1 + δy⁻¹)) =
        (m μ j' * force u w f₀ j' - w f₀) + (w f₀ - constC (1 + δy) * w o) -
        constC (1 + δy⁻¹) * ((w f₀ - constC (1 + δy) * w o) - (w j' - w o)) := by
      unfold force
      have hmul : constC (1 + δy⁻¹) * (constC (1 + δy) - 1) = constC (1 + δy) := by
        rw [show constC (1 + δy) - 1 = constC δy by rw [map_add, map_one, add_sub_cancel_left],
          ← map_mul, show (1 + δy⁻¹) * δy = 1 + δy by field_simp; ring]
      linear_combination -w o * hmul
    have hval := congrArg V.valuation hrew
    rw [map_mul, hwf_jp] at hval
    apply lt_of_mul_lt_mul_left _ H.bp.le
    rw [mul_one, hval]
    have hjpo_lt : V.valuation (w j' - w o) < b := (hU₂.close (by rw [hU2_oij]; simp) ho2).trans_lt hδwa
    have hmul_lt : V.valuation (constC (1 + δy⁻¹) * ((w f₀ - constC (1 + δy) * w o) - (w j' - w o))) < b := by
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using V.valuation.map_sub_lt hfy_cl hjpo_lt)
    exact V.valuation.map_sub_lt (V.valuation.map_add_lt hrow_f hfy_cl) hmul_lt
  -- Internal energies of U₁ and U₂ are < 1, all 7 other pairs have V(u) < 1!
  have hEU1 := internal_energy_lt_one H M gw hdab (U := U₁) (p₀ := o)
    (fun p hp => hU₁.close hp ho1) (fun p hp q hq => by
      have hq' : q ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      rcases hq' with h | h | h
      · rw [h]; exact hz_U1_U2 p hp i' (by rw [hU2_oij]; simp) hoi'.symm
      · rw [h]; exact hz_U1_U2 p hp j' (by rw [hU2_oij]; simp) hoj'.symm
      · rw [h, V.valuation.map_sub_swap]; exact hz_f_U1 p hp)
  have hEU2 := internal_energy_lt_one H.swap hM' gz (hdab.trans (mul_comm a b)) (U := U₂) (p₀ := o)
    (fun p hp => hU₂.close hp ho2) (fun p hp q hq => by
      have hq' : q ∈ ({i, j, f₀} : Finset I) := hU2c_oij ▸ Finset.mem_compl.mpr hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      rcases hq' with h | h | h
      · rw [h, V.valuation.map_sub_swap]; exact hw_U1_U2 i (by rw [hU1_oij]; simp) hoi.symm p hp
      · rw [h, V.valuation.map_sub_swap]; exact hw_U1_U2 j (by rw [hU1_oij]; simp) hoj.symm p hp
      · rw [h, V.valuation.map_sub_swap]; exact hw_f_U2 p hp)
  -- Helper proving c^3 ≤ 4 * (m_F^3 m_j^2 p₁ + m_F^3 m_{j'}^2 p₂) from upper bounds p₁, p₂!
  have hbound_c3 : ∀ (p₁ p₂ : ℝ), 0 < p₁ → 0 < p₂ →
      ‖1 + δx⁻¹‖ ≤ p₁ → ‖1 + δy⁻¹‖ ≤ p₂ →
      c ^ 3 ≤ 4 * (mass μ f₀ ^ 3 * mass μ j ^ 2 * p₁ + mass μ f₀ ^ 3 * mass μ j' ^ 2 * p₂) := by
    intro p₁ p₂ hp₁ hp₂ hx_le hy_le
    obtain ⟨rx, hrx_pos, hrx_c, hest_x⟩ := mass_pair_estimate H.hv H.hm hp₁ hx_le hcube_x
    obtain ⟨ry, hry_pos, hry_c, hest_y⟩ := mass_pair_estimate H.hv H.hm hp₂ hy_le hcube_y
    -- Total energy decomposition across the 15 pairs!
    let S7 := m μ i * m μ i' * u i i' + m μ i * m μ j' * u i j' +
              m μ j * m μ i' * u j i' + m μ j * m μ j' * u j j' +
              m μ f₀ * m μ o * u f₀ o + m μ f₀ * m μ i * u f₀ i + m μ f₀ * m μ i' * u f₀ i'
    have hS7_lt : V.valuation S7 < 1 := by
      have hterm : ∀ x y : I, V.valuation (z x - z y) = a → V.valuation (w x - w y) = b →
          V.valuation (m μ x * m μ y * u x y) < 1 := fun x y hz hw => by
        rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
        exact small_inv_of_sep H hz hw
      dsimp only [S7]
      repeat' apply V.valuation.map_add_lt
      · exact hterm i i' (hz_U1_U2 i (by rw [hU1_oij]; simp) i' (by rw [hU2_oij]; simp) hoi'.symm)
          (hw_U1_U2 i (by rw [hU1_oij]; simp) hoi.symm i' (by rw [hU2_oij]; simp))
      · exact hterm i j' (hz_U1_U2 i (by rw [hU1_oij]; simp) j' (by rw [hU2_oij]; simp) hoj'.symm)
          (hw_U1_U2 i (by rw [hU1_oij]; simp) hoi.symm j' (by rw [hU2_oij]; simp))
      · exact hterm j i' (hz_U1_U2 j (by rw [hU1_oij]; simp) i' (by rw [hU2_oij]; simp) hoi'.symm)
          (hw_U1_U2 j (by rw [hU1_oij]; simp) hoj.symm i' (by rw [hU2_oij]; simp))
      · exact hterm j j' (hz_U1_U2 j (by rw [hU1_oij]; simp) j' (by rw [hU2_oij]; simp) hoj'.symm)
          (hw_U1_U2 j (by rw [hU1_oij]; simp) hoj.symm j' (by rw [hU2_oij]; simp))
      · exact hterm f₀ o (hz_f_U1 o ho1) (hw_f_U2 o ho2)
      · exact hterm f₀ i (hz_f_U1 i (by rw [hU1_oij]; simp)) hw_f_i
      · exact hterm f₀ i' hz_f_ip (hw_f_U2 i' (by rw [hU2_oij]; simp))
    have hsum_eq : realK (2 * c) =
        (∑ p ∈ U₁, ∑ q ∈ U₁, m μ p * m μ q * u p q) +
        (∑ p ∈ U₂, ∑ q ∈ U₂, m μ p * m μ q * u p q) +
        realK 2 * (m μ f₀ * m μ j * u f₀ j + m μ f₀ * m μ j' * u f₀ j' + S7) := by
      have hU : (Finset.univ : Finset I) = {o, i, j, i', j', f₀} := by
        ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h1 : l ∈ U₁
        · rw [hU1_oij] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> simp
        · have h2 : l ∈ ({i', j', f₀} : Finset I) := hU1c_oij ▸ Finset.mem_compl.mpr h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> simp
      rw [← pair_energy_sum_eq H.E, hU, hU1_oij, hU2_oij]
      have hd1 : o ∉ ({i, j, i', j', f₀} : Finset I) := by simp [hoi, hoj, hoi', hoj', hne_f_o.symm]
      have hd2 : i ∉ ({j, i', j', f₀} : Finset I) := by simp [hij, hne_i_ip, hne_i_jp, hne_f_i.symm]
      have hd3 : j ∉ ({i', j', f₀} : Finset I) := by simp [hne_j_ip, hne_j_jp, hne_f_j.symm]
      have hd4 : i' ∉ ({j', f₀} : Finset I) := by simp [hij', hne_f_ip.symm]
      have hd5 : j' ∉ ({f₀} : Finset I) := by simp [hne_f_jp.symm]
      simp only [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
        Finset.sum_insert hd4, Finset.sum_insert hd5, Finset.sum_singleton,
        Finset.sum_insert (show o ∉ ({i, j} : Finset I) by simp [hoi, hoj]),
        Finset.sum_insert (show i ∉ ({j} : Finset I) by simp [hij]),
        Finset.sum_insert (show o ∉ ({i', j'} : Finset I) by simp [hoi', hoj']),
        Finset.sum_insert (show i' ∉ ({j'} : Finset I) by simp [hij']),
        H.E.diag, mul_zero, zero_add, add_zero, show realK 2 = (2 : K) from map_ofNat _ 2]
      dsimp only [S7]
      have sy := H.E.symm
      rw [sy i o, sy j o, sy j i, sy i' o, sy j' o, sy j' i', sy i' i, sy j' i, sy i' j, sy j' j,
        sy o f₀, sy i f₀, sy j f₀, sy i' f₀, sy j' f₀]
      ring
    have hest : Estimate V (realK (2 * c)) (2 * (rx + ry)) := by
      rw [hsum_eq]
      have hmid : Estimate V (m μ f₀ * m μ j * u f₀ j + m μ f₀ * m μ j' * u f₀ j' + S7) (rx + ry) := by
        simpa only [add_zero] using (hest_x.add hest_y).add (.small hS7_lt)
      simpa only [zero_add] using ((Estimate.small hEU1).add (.small hEU2)).add (hmid.scale H.hv (by norm_num))
    have hc_le : c ≤ rx + ry := by have := hest.bound H.hv; linarith
    exact cube_sum_le_four hc_pos.le hrx_pos.le hry_pos.le hc_le hrx_c.le hry_c.le
  -- Now dispatch the 3 §17 mass cases for `1/4 < μ < 1` (all contradict `200 < c^3`)!
  have hm_one : ∀ x : I, x ≠ 5 → mass μ x = 1 := fun x hx => by
    unfold mass; simp [show x.val < 5 by have := x.isLt; have : x.val ≠ 5 := fun e => hx (Fin.ext e); omega]
  by_cases ho5 : o = 5
  · -- Case 1: o = 5 (intersection special): `‖δx‖, ‖δy‖ ≥ 1/20`, so `c^3 ≤ 168 < 200`!
    have hmf1 := hm_one f₀ (ho5 ▸ hne_f_o)
    have hmj1 := hm_one j (ho5 ▸ hoj.symm)
    have hmi1 := hm_one i (ho5 ▸ hoi.symm)
    have hmjp1 := hm_one j' (ho5 ▸ hoj'.symm)
    have hmip1 := hm_one i' (ho5 ▸ hoi'.symm)
    have hvx2 : vx - 2 = δx := by rw [hvx_def, hmj1, hmf1, hmi1]; push_cast; ring
    have hvy2 : vy - 2 = δy := by rw [hvy_def, hmjp1, hmf1, hmip1]; push_cast; ring
    have hdx_ge : (1 : ℝ) / 20 ≤ ‖δx‖ := by
      rw [← hvx2]; exact hspec_x ⟨ho5 ▸ hoj.symm, ho5 ▸ hoi.symm, ho5⟩
    have hdy_ge : (1 : ℝ) / 20 ≤ ‖δy‖ := by
      rw [← hvy2]; exact hspec_y ⟨ho5 ▸ hoj'.symm, ho5 ▸ hoi'.symm, ho5⟩
    have hdx_inv : ‖δx⁻¹‖ ≤ 20 := by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hδx_ne) (by norm_num)]; linarith
    have hdy_inv : ‖δy⁻¹‖ ≤ 20 := by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hδy_ne) (by norm_num)]; linarith
    have h1x : ‖1 + δx⁻¹‖ ≤ 21 := (norm_add_le 1 δx⁻¹).trans (by rw [norm_one]; linarith)
    have h1y : ‖1 + δy⁻¹‖ ≤ 21 := (norm_add_le 1 δy⁻¹).trans (by rw [norm_one]; linarith)
    have hc3 := hbound_c3 21 21 (by norm_num) (by norm_num) h1x h1y
    rw [hmf1, hmj1, hmjp1] at hc3; linarith
  · by_cases hf5 : f₀ = 5
    · -- Case 2: f₀ = 5 (F special): `c^3 ≤ 112 < 200`!
      have hmj1 := hm_one j (hf5 ▸ hne_f_j.symm)
      have hmi1 := hm_one i (hf5 ▸ hne_f_i.symm)
      have hmjp1 := hm_one j' (hf5 ▸ hne_f_jp.symm)
      have hmip1 := hm_one i' (hf5 ▸ hne_f_ip.symm)
      have hmfμ : mass μ f₀ = μ := by rw [hf5]; simp [mass]
      have hlx := hlight_x ⟨hf5 ▸ hne_f_j.symm, hf5 ▸ hne_f_i.symm, hf5 ▸ hne_f_o.symm⟩
      have hly := hlight_y ⟨hf5 ▸ hne_f_jp.symm, hf5 ▸ hne_f_ip.symm, hf5 ▸ hne_f_o.symm⟩
      have h1x := transverse_heavy_F_ratio H.hm (δ := δx)
        (by rw [hvx_def, hmj1, hmfμ, hmi1]; push_cast; ring) hlx.2.2 hlx.1
      have h1y := transverse_heavy_F_ratio H.hm (δ := δy)
        (by rw [hvy_def, hmjp1, hmfμ, hmip1]; push_cast; ring) hly.2.2 hly.1
      have hp : 0 < 14 / (1 + μ) := div_pos (by norm_num) (by linarith)
      have hc3 := hbound_c3 (14 / (1 + μ)) (14 / (1 + μ)) hp hp h1x h1y
      rw [hmfμ, hmj1, hmjp1] at hc3
      have hmu_le : μ ^ 3 * (14 / (1 + μ)) ≤ 14 := by
        rw [show μ ^ 3 * (14 / (1 + μ)) = 14 * μ ^ 3 / (1 + μ) by ring, div_le_iff₀ (by linarith)]
        have hμ3 : μ ^ 3 ≤ 1 := pow_le_one₀ H.hm.le hlt.le
        nlinarith only [hμ3, H.hm]
      nlinarith only [h200, hc3, hmu_le]
    · -- Case 3: 5 ∈ {i, j, i', j'}, so `m_F = 1`, `mass μ j, mass μ j' ≤ 1`, and one triple is all-ordinary!
      have hmf1 := hm_one f₀ hf5
      have hprod_norm : ‖δx‖ * ‖δy‖ = 5 + μ := by
        have := congrArg norm hδ_prod
        rw [norm_mul, hmf1, Complex.ofReal_one, div_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [H.hm] : 0 < 5 + μ)] at this
        exact this
      have hmj_le : mass μ j ≤ 1 := by unfold mass; split_ifs <;> linarith
      have hmjp_le : mass μ j' ≤ 1 := by unfold mass; split_ifs <;> linarith
      have hmj_sq : mass μ j ^ 2 ≤ 1 := by nlinarith [mass_pos_of_pos H.hm j]
      have hmjp_sq : mass μ j' ^ 2 ≤ 1 := by nlinarith [mass_pos_of_pos H.hm j']
      by_cases hU1_light : j ≠ 5 ∧ i ≠ 5
      · have hmj1 := hm_one j hU1_light.1
        have hmi1 := hm_one i hU1_light.2
        have hlx := hlight_x ⟨hU1_light.1, hU1_light.2, ho5⟩
        have ⟨hdx_ge, hdx_le⟩ := transverse_light_bound (δ := δx)
          (by rw [hvx_def, hmj1, hmf1, hmi1]; push_cast; ring) hlx.2.2 hlx.1
        have h1x : ‖1 + δx⁻¹‖ ≤ 13 / 5 :=
          (norm_add_le 1 δx⁻¹).trans (by rw [norm_one, norm_inv]; linarith [inv_le_one_of_one_le₀ hdx_ge])
        have hdy_inv : ‖δy⁻¹‖ ≤ 8 / 5 := by
          rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr hδy_ne)]
          nlinarith only [hprod_norm, hdx_le, H.hm, norm_pos_iff.mpr hδy_ne]
        have h1y : ‖1 + δy⁻¹‖ ≤ 13 / 5 := (norm_add_le 1 δy⁻¹).trans (by rw [norm_one]; linarith)
        have hc3 := hbound_c3 (13 / 5) (13 / 5) (by norm_num) (by norm_num) h1x h1y
        rw [hmf1] at hc3; linarith
      · have hU2_light : j' ≠ 5 ∧ i' ≠ 5 := by
          rcases not_and_or.mp hU1_light with h | h
          · have hj5 := not_not.mp h; exact ⟨fun e => hne_j_jp (hj5.trans e.symm), fun e => hne_j_ip (hj5.trans e.symm)⟩
          · have hi5 := not_not.mp h; exact ⟨fun e => hne_i_jp (hi5.trans e.symm), fun e => hne_i_ip (hi5.trans e.symm)⟩
        have hmjp1 := hm_one j' hU2_light.1
        have hmip1 := hm_one i' hU2_light.2
        have hly := hlight_y ⟨hU2_light.1, hU2_light.2, ho5⟩
        have ⟨hdy_ge, hdy_le⟩ := transverse_light_bound (δ := δy)
          (by rw [hvy_def, hmjp1, hmf1, hmip1]; push_cast; ring) hly.2.2 hly.1
        have h1y : ‖1 + δy⁻¹‖ ≤ 13 / 5 :=
          (norm_add_le 1 δy⁻¹).trans (by rw [norm_one, norm_inv]; linarith [inv_le_one_of_one_le₀ hdy_ge])
        have hdx_inv : ‖δx⁻¹‖ ≤ 8 / 5 := by
          rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr hδx_ne)]
          nlinarith only [hprod_norm, hdy_le, H.hm, norm_pos_iff.mpr hδx_ne]
        have h1x : ‖1 + δx⁻¹‖ ≤ 13 / 5 := (norm_add_le 1 δx⁻¹).trans (by rw [norm_one]; linarith)
        have hc3 := hbound_c3 (13 / 5) (13 / 5) (by norm_num) (by norm_num) h1x h1y
        rw [hmf1] at hc3; linarith

/-! ### Part 6: Top-level assembly theorems -/

/-- General size-3 active-group exclusion given `NoncollinearActiveCtx` (valid for both
`1/4 < μ < 1` and for `μ = 1/4` once midpoint cells and active midpoint triangles are excluded). -/
theorem noncollinear_no_all_size_three_active_groups (H : Window μ c u z w V a b)
    (hlow : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) (hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (ctx : NoncollinearActiveCtx μ c u z w V a b d)
    (hsz : ∀ U, ActiveGroup V z w b (delta d b) U → U.card = 3)
    (hsw : ∀ U, ActiveGroup V w z a (delta d a) U → U.card = 3) : False := by
  let U₁ := zGroup V z (delta d b) i₁
  have hU₁ : ActiveGroup V z w b (delta d b) U₁ := M.active_group_exists H
  have hc1 : U₁.card = 3 := hsz U₁ hU₁
  -- First force d = a * b (else a second z-triple shares all 3 w-fibres!).
  have hdab : d = a * b := by
    rcases M.large.eq_or_lt with heq | hgt
    · exact heq.symm
    · obtain ⟨U₂, hU₂, hdisj, huniv, hmatch⟩ := two_z_triples_of_d_gt H M ctx gz gw hgt hU₁ hsz
      exact (parallel_three_fibres_impossible H M ctx hlt gz gw hU₁ hU₂ hdisj huniv hc1 (hsz U₂ hU₂) hmatch).elim
  by_cases hz2 : ∃ U₂, ActiveGroup V z w b (delta d b) U₂ ∧ U₂ ≠ U₁
  · obtain ⟨U₂, hU₂, hne⟩ := hz2
    have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun t ht1 ht2 =>
      hne ((hU₂.mem_eq ht2).trans (hU₁.mem_eq ht1).symm)
    have hc2 : U₂.card = 3 := hsz U₂ hU₂
    have huniv : U₁ ∪ U₂ = Finset.univ := Finset.eq_univ_of_card (U₁ ∪ U₂) (by
      rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, fintype_card_I'])
    by_cases h3 : ∀ r ∈ U₁, ∃ s ∈ U₂, V.valuation (w r - w s) < b
    · exact parallel_three_fibres_impossible H M ctx hlt gz gw hU₁ hU₂ hdisj huniv hc1 hc2 h3
    · exact parallel_two_fibres_impossible H hlow M ctx hlt gz gw hdab hU₁ hU₂ hdisj huniv hc1 hc2 h3
  · push Not at hz2
    by_cases hw : ∃ U₂, ActiveGroup V w z a (delta d a) U₂
    · obtain ⟨U₂, hU₂⟩ := hw
      exact transverse_triples_impossible H hlow M ctx hlt gz gw hdab hU₁ hU₂ hc1 (hsw U₂ hU₂)
    · push Not at hw
      exact single_z_triple_impossible H M ctx hlt gz gw hdab hU₁ hc1 hz2 hw

/-- No configuration with `1/4 < μ < 1` and `(5*(2+μ))^3 < (5+μ)*c^3` can have all active
groups (in both `z` and `w` orientations) of size 3. -/
theorem light_gt_quarter_no_all_size_three_active_groups (H : Window μ c u z w V a b)
    (hlow : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) (hquarter : 1 / 4 < μ) (hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (hsz : ∀ U, ActiveGroup V z w b (delta d b) U → U.card = 3)
    (hsw : ∀ U, ActiveGroup V w z a (delta d a) U → U.card = 3) : False :=
  noncollinear_no_all_size_three_active_groups H hlow hlt gz gw M
    (mkNoncollinearActiveCtx_gt_quarter H hquarter gz gw M) hsz hsw

/-- Given a global window with a disruptive crossing and `1 < μ`, there exists an
active group of cardinality `≥ 4` (either in `(z, w)` or `(w, z)` orientation). -/
theorem light_gt_quarter_disrupted_forces_large_active (H : Window μ c u z w V a b)
    (hlow : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) (hquarter : 1 / 4 < μ) (hlt : μ < 1)
    (gz : Global V z a) (gw : Global V w b)
    (D : Disrupted V u z w a b ∨ Disrupted V u w z b a) :
    ∃ d : V.ValueGroup,
      (∃ i₁ j₁, Major V u z w a b d Finset.univ i₁ j₁ ∨
                Major V u w z b a d Finset.univ i₁ j₁) ∧
      ((∃ U, ActiveGroup V z w b (delta d b) U ∧ 4 ≤ U.card) ∨
       (∃ U, ActiveGroup V w z a (delta d a) U ∧ 4 ≤ U.card)) := by
  obtain ⟨i₁, j₁, d, hM⟩ := global_major_exists H gz gw D
  refine ⟨d, ⟨i₁, j₁, hM⟩, ?_⟩
  rcases hM with M | M
  · rcases light_active_size_split M H hquarter.ne' gz gw with h1 | h2 | ⟨hsz, hsw⟩
    · exact .inl h1
    · exact .inr h2
    · exact (light_gt_quarter_no_all_size_three_active_groups H hlow hquarter hlt gz gw M hsz hsw).elim
  · rcases light_active_size_split M H.swap hquarter.ne' gw gz with h1 | h2 | ⟨hsw, hsz⟩
    · exact .inr h1
    · exact .inl h2
    · exact (light_gt_quarter_no_all_size_three_active_groups H.swap hlow hquarter hlt gw gz M hsw hsz).elim

end
end Six.Radial
#print axioms Six.Radial.light_gt_quarter_no_all_size_three_active_groups
#print axioms Six.Radial.light_gt_quarter_disrupted_forces_large_active

import LightActiveGroups
import LightLtQuarterTriangle
/-! Ruling out a single collinear active triple for `0 < μ < 1/4` (§18 of `body.tex`),
entirely within the arbitrary-rank valuation ring `V` (no Laurent uniformizer or derivative;
Case `5a` uses `Six.Cancellation.triangle_obstruction` directly).

Main theorem:
`Six.Radial.single_collinear_z_triple_impossible`:
Given a global window `H`, `0 < μ < 1/4`, `d = a * b`, a unique `z`-active group `U₁` of size 3
containing `5` (`U₁ = {r₁, r₂, 5}`) with real cyclic root `v₀` (`v₀.im = 0`), and no `w`-active
group, derive `False`. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b d : V.ValueGroup} {i₁ j₁ : I}

/-! ### Part 1: Basic valuation, cut, energy, and domination helpers -/

private lemma vg_mul_lt_l {x y t : V.ValueGroup} (h : y < t) (hx : 0 < x) :
    x * y < x * t := mul_lt_mul_of_pos_left h hx

private lemma vg_mul_lt_r {x y t : V.ValueGroup} (h : x < y) (ht : 0 < t) :
    x * t < y * t := mul_lt_mul_of_pos_right h ht

private lemma vg_mul_le_l {x y t : V.ValueGroup} (h : y ≤ t) :
    x * y ≤ x * t := mul_le_mul' le_rfl h

private lemma vg_mul_le_r {x y t : V.ValueGroup} (h : x ≤ y) :
    x * t ≤ y * t := mul_le_mul' h le_rfl

private lemma fintype_card_I_s : Fintype.card I = 6 := by decide

private lemma hm_one_of_ne5 {x : I} (hx : x ≠ 5) : mass μ x = 1 := by
  unfold mass
  simp [show x.val < 5 by have := x.isLt; have : x.val ≠ 5 := fun e => hx (Fin.ext e); omega]

private lemma hm_five : mass μ 5 = μ := by simp [mass]

private lemma realK_val (H : Window μ c u z w V a b) {r : ℝ} (hr : r ≠ 0) :
    V.valuation (realK r) = 1 :=
  const_unit H.hv (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)

private lemma mass_eq_one_m {x : I} (hx : x ≠ 5) : m μ x = 1 := by
  rw [← real_mass μ x, hm_one_of_ne5 hx, map_one]

private lemma small_inv_of_sep_s (H : Window μ c u z w V a b) {x y : I}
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

private lemma sum_cut_coord_s (E : Equations μ c u z w) (S : Finset I) :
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

private lemma sum_val_le {α : Type*} {S : Finset α} {f : α → K} {t : V.ValueGroup}
    (hf : ∀ x ∈ S, V.valuation (f x) ≤ t) : V.valuation (∑ x ∈ S, f x) ≤ t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact V.valuation.map_add_le (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- Exact translated-work identity on a subset `U`:
`sectionEnergy μ u U U = 2 * ∑_{p ∈ U} m p * (∑_{q ∈ U} m q * force u w p q) * (z p - z p₀)`. -/
private lemma sectionEnergy_translated_w (E : Equations μ c u z w) (U : Finset I) (p₀ : I) :
    sectionEnergy μ u U U =
      (2 : K) * ∑ p ∈ U, m μ p * (∑ q ∈ U, m μ q * force u w p q) * (z p - z p₀) := by
  have L : Laws (m μ) w z u := cut_laws E.swap (Equiv.refl _)
  have hwork : sectionEnergy μ u U U =
      ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * ((z p - z p₀) - (z q - z p₀)) := by
    unfold sectionEnergy Cut.pair
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hw : force u w p q * (z p - z q) = u p q := by
      by_cases pq : p = q
      · subst q; simp [force, E.diag]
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
    unfold force; rw [E.symm q p]; ring
  rw [hwork, hsplit, hneg]
  calc (∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀)) -
          -(∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀))
      = (2 : K) * ∑ p ∈ U, ∑ q ∈ U, m μ p * m μ q * force u w p q * (z p - z p₀) := by ring
    _ = (2 : K) * ∑ p ∈ U, m μ p * (∑ q ∈ U, m μ q * force u w p q) * (z p - z p₀) := by
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring

/-- Universal translated-`w` potential bound for `U₁`: for any `T ≥ 1` and basepoint `p₀ ∈ U₁`,
if every external edge `(p, q)` with `p ∈ U₁ \ {p₀}` and `q ∉ U₁` has `V(u p q) ≤ T`, then
`V(sectionEnergy μ u U₁ U₁) < T`. -/
private lemma u1_energy_lt (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁) (gw : Global V w b)
    {U₁ : Finset I} (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    {p₀ : I} (hp₀ : p₀ ∈ U₁) {T : V.ValueGroup} (hT1 : 1 ≤ T)
    (hbound : ∀ p ∈ U₁, p ≠ p₀ → ∀ q ∉ U₁, V.valuation (u p q) ≤ T) :
    V.valuation (sectionEnergy μ u U₁ U₁) < T := by
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have hTpos : 0 < T := zero_lt_one.trans_le hT1
  rw [sectionEnergy_translated_w H.E U₁ p₀, map_mul]
  have h2le : V.valuation (2 : K) ≤ 1 := by
    have : (2 : K) = constC (2 : ℂ) := by rw [map_ofNat]
    rw [this]; exact (V.valuation_le_one_iff _).mpr (H.hv _)
  have hsum : V.valuation (∑ p ∈ U₁, m μ p * (∑ q ∈ U₁, m μ q * force u w p q) * (z p - z p₀)) < T := by
    apply smallSum hTpos
    intro p hp
    by_cases hpp : p = p₀
    · subst hpp; simp [hTpos]
    · have hrow : ∑ q ∈ U₁, m μ q * force u w p q = w p - ∑ q ∈ U₁ᶜ, m μ q * force u w p q := by
        have hr := L.row p
        rw [← Finset.sum_add_sum_compl U₁ (fun q => m μ q * force u w p q)] at hr
        linear_combination hr
      rw [hrow, show m μ p * (w p - ∑ q ∈ U₁ᶜ, m μ q * force u w p q) * (z p - z p₀) =
          m μ p * w p * (z p - z p₀) - m μ p * (∑ q ∈ U₁ᶜ, m μ q * force u w p q) * (z p - z p₀) by ring]
      apply V.valuation.map_sub_lt
      · rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        have hd1 : 1 < d := H.large.trans_le M.large
        have hprod : b * delta d b = (d ^ 2)⁻¹ := by
          unfold delta; rw [mul_inv, mul_comm (d ^ 2)⁻¹ b⁻¹, ← mul_assoc, mul_inv_cancel₀ H.bp.ne', one_mul]
        have hlt1 : (d ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hd1 (by decide : 2 ≠ 0))
        exact ((vg_mul_le_r (gw p)).trans (vg_mul_le_l (hU₁.close hp hp₀))).trans_lt
          ((hprod.symm ▸ hlt1).trans_le hT1)
      · rw [Finset.mul_sum, Finset.sum_mul]
        apply smallSum hTpos
        intro q hq
        have hq' : q ∉ U₁ := Finset.mem_compl.mp hq
        have hpq : p ≠ q := fun e => hq' (e ▸ hp)
        have hz_gt : V.valuation (z p - z p₀) < V.valuation (z p - z q) :=
          (hU₁.close hp hp₀).trans_lt (hU₁.out_gt hp hq')
        have hz_pos : 0 < V.valuation (z p - z q) := Cancellation.gap_pos H.E V hpq
        have hw_eq : force u w p q * (z p - z q) = u p q := by
          have := L.work p q hpq; unfold force at this ⊢; exact this
        have hterm : m μ p * (m μ q * force u w p q) * (z p - z p₀) =
            m μ p * m μ q * (force u w p q * (z p - z p₀)) := by ring
        rw [hterm, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
        have hmul : V.valuation (force u w p q * (z p - z p₀)) * V.valuation (z p - z q) <
            T * V.valuation (z p - z q) := by
          calc V.valuation (force u w p q * (z p - z p₀)) * V.valuation (z p - z q)
              = V.valuation (force u w p q * (z p - z q)) * V.valuation (z p - z p₀) := by
                simp only [map_mul]; ac_rfl
            _ = V.valuation (u p q) * V.valuation (z p - z p₀) := by rw [hw_eq]
            _ ≤ T * V.valuation (z p - z p₀) := vg_mul_le_r (hbound p hp hpp q hq')
            _ < T * V.valuation (z p - z q) := vg_mul_lt_l hz_gt hTpos
        exact lt_of_mul_lt_mul_right hmul hz_pos.le
  exact (vg_mul_le_r h2le).trans_lt (by simpa only [one_mul] using hsum)

/-- Exact duplicate domination in `z` (§7 / §18): if `{x, y}` share a `z`-fibre at gap `a` from `p`,
and both `p`'s `z`-row (mod `{x, y}`) and `x`'s `z`-row (mod `{y, p}`) have valuation `≤ a`,
then `V(u x p) ≤ 1`, `V(u y p) ≤ 1`, and NOT BOTH equal `1`. -/
private lemma dup_domination_z (H : Window μ c u z w V a b)
    {x y p : I} (hxy : x ≠ y) (hxp : x ≠ p) (hyp : y ≠ p)
    (hzxy : V.valuation (z x - z y) < a)
    (hzxp : V.valuation (z x - z p) = a) (hzyp : V.valuation (z y - z p) = a)
    (hrow_p : V.valuation (m μ x * force u z p x + m μ y * force u z p y) ≤ a)
    (hrow_x : V.valuation (m μ y * force u z x y + m μ p * force u z x p) ≤ a) :
    V.valuation (u x p) ≤ 1 ∧ V.valuation (u y p) ≤ 1 ∧
      ¬(V.valuation (u x p) = 1 ∧ V.valuation (u y p) = 1) := by
  have hno_tie : ∀ K : V.ValueGroup, 1 ≤ K →
      V.valuation (u x p) = K → V.valuation (u y p) = K → False := by
    intro K hK1 hux huy
    have hKp : 0 < K := zero_lt_one.trans_le hK1
    have hK3a : a ≤ K ^ 3 * a := by
      calc a = 1 * a := (one_mul a).symm
        _ ≤ K ^ 3 * a := vg_mul_le_r (one_le_pow₀ hK1)
    have hmxp := Cancellation.metric H.E V hxp
    rw [hux, hzxp] at hmxp
    have hmyp := Cancellation.metric H.E V hyp
    rw [huy, hzyp] at hmyp
    have hwxp_eq : V.valuation (w x - w p) = (K ^ 2 * a)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmxp
    have hwyp_eq : V.valuation (w y - w p) = (K ^ 2 * a)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmyp
    have hwxy_le : V.valuation (w x - w y) ≤ (K ^ 2 * a)⁻¹ := by
      rw [show w x - w y = (w x - w p) - (w y - w p) by ring]
      exact V.valuation.map_sub_le hwxp_eq.le hwyp_eq.le
    have hpow_id : (force u z x y) ^ 2 * (z x - z y) * (w x - w y) ^ 3 = 1 := by
      have hd := H.E.dist x y hxy
      unfold force
      calc (u x y ^ 3 * (z x - z y)) ^ 2 * (z x - z y) * (w x - w y) ^ 3
          = (u x y ^ 2 * ((z x - z y) * (w x - w y))) ^ 3 := by ring
        _ = 1 ^ 3 := by rw [hd]
        _ = 1 := one_pow 3
    have hval_id := congrArg V.valuation hpow_id
    simp only [map_mul, map_pow, map_one] at hval_id
    have hdenom_lt : V.valuation (z x - z y) * V.valuation (w x - w y) ^ 3 < ((K ^ 3 * a) ^ 2)⁻¹ := by
      have h1 : V.valuation (z x - z y) * V.valuation (w x - w y) ^ 3 ≤
          V.valuation (z x - z y) * ((K ^ 2 * a)⁻¹) ^ 3 :=
        vg_mul_le_l (pow_le_pow_left' hwxy_le 3)
      have h2 : V.valuation (z x - z y) * ((K ^ 2 * a)⁻¹) ^ 3 < a * ((K ^ 2 * a)⁻¹) ^ 3 :=
        vg_mul_lt_r hzxy (pow_pos (inv_pos.mpr (mul_pos (pow_pos hKp 2) H.ap)) 3)
      have h3 : a * ((K ^ 2 * a)⁻¹) ^ 3 = ((K ^ 3 * a) ^ 2)⁻¹ := by
        apply mul_left_cancel₀ (pow_pos (mul_pos (pow_pos hKp 3) H.ap) 2).ne'
        rw [mul_inv_cancel₀ (pow_pos (mul_pos (pow_pos hKp 3) H.ap) 2).ne']
        have hK2a_ne : (K ^ 2 * a) ^ 3 ≠ 0 := (pow_pos (mul_pos (pow_pos hKp 2) H.ap) 3).ne'
        rw [inv_pow]
        have hrew : (K ^ 3 * a) ^ 2 * a = (K ^ 2 * a) ^ 3 := by
          simp only [mul_pow, ← pow_mul, show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
        rw [← mul_assoc, hrew, mul_inv_cancel₀ hK2a_ne]
      exact (h1.trans_lt h2).trans_eq h3
    have hFxy_sq_gt : (K ^ 3 * a) ^ 2 < V.valuation (force u z x y) ^ 2 := by
      apply lt_of_mul_lt_mul_right _ (inv_pos.mpr (pow_pos (mul_pos (pow_pos hKp 3) H.ap) 2)).le
      rw [mul_inv_cancel₀ (pow_pos (mul_pos (pow_pos hKp 3) H.ap) 2).ne', ← hval_id, mul_assoc]
      have hFpos : 0 < V.valuation (force u z x y) ^ 2 := by
        rw [force, map_mul, map_pow]
        exact pow_pos (mul_pos (pow_pos (Cancellation.inverse_pos H.E V hxy) 3)
          (Cancellation.gap_pos H.E V hxy)) 2
      exact vg_mul_lt_l hdenom_lt hFpos
    have hFxy_gt : K ^ 3 * a < V.valuation (force u z x y) := by
      by_contra! hle
      exact hFxy_sq_gt.not_ge (pow_le_pow_left' hle 2)
    have hFxp_eq : V.valuation (m μ p * force u z x p) = K ^ 3 * a := by
      rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hux, hzxp]
    have hFy_eq : V.valuation (m μ y * force u z x y) = V.valuation (force u z x y) := by
      rw [map_mul, mval H.hv H.hm, one_mul]
    have hadd := V.valuation.map_add_eq_of_lt_left (x := m μ y * force u z x y)
      (y := m μ p * force u z x p) (by rw [hFxp_eq, hFy_eq]; exact hFxy_gt)
    rw [hadd, hFy_eq] at hrow_x
    exact (hK3a.trans_lt hFxy_gt).not_ge hrow_x
  set K := max (V.valuation (u x p)) (V.valuation (u y p))
  have hK_le1 : K ≤ 1 := by
    by_contra! hKgt
    have hFx_val : V.valuation (m μ x * force u z p x) = V.valuation (u x p) ^ 3 * a := by
      rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm p x,
        V.valuation.map_sub_swap, hzxp]
    have hFy_val : V.valuation (m μ y * force u z p y) = V.valuation (u y p) ^ 3 * a := by
      rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm p y,
        V.valuation.map_sub_swap, hzyp]
    have hK3_gt : a < K ^ 3 * a := by
      calc a = 1 * a := (one_mul a).symm
        _ < K ^ 3 * a := vg_mul_lt_r (one_lt_pow₀ hKgt (by decide : 3 ≠ 0)) H.ap
    have hux_eq : V.valuation (u x p) = K := by
      apply (le_max_left ..).eq_of_not_lt; intro hlt
      have huy : V.valuation (u y p) = K := by
        rcases max_choice (V.valuation (u x p)) (V.valuation (u y p)) with h1 | h2
        · exact (hlt.ne h1.symm).elim
        · exact h2.symm
      have h1 : V.valuation (m μ x * force u z p x) < V.valuation (m μ y * force u z p y) := by
        rw [hFx_val, hFy_val, huy]
        exact vg_mul_lt_r (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
      rw [V.valuation.map_add_eq_of_lt_right h1, hFy_val, huy] at hrow_p
      exact hK3_gt.not_ge hrow_p
    have huy_eq : V.valuation (u y p) = K := by
      apply (le_max_right ..).eq_of_not_lt; intro hlt
      have h1 : V.valuation (m μ y * force u z p y) < V.valuation (m μ x * force u z p x) := by
        rw [hFx_val, hFy_val, hux_eq]
        exact vg_mul_lt_r (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
      rw [V.valuation.map_add_eq_of_lt_left h1, hFx_val, hux_eq] at hrow_p
      exact hK3_gt.not_ge hrow_p
    exact hno_tie K hKgt.le hux_eq huy_eq
  exact ⟨(le_max_left ..).trans hK_le1, (le_max_right ..).trans hK_le1,
    fun ⟨h1, h2⟩ => hno_tie 1 le_rfl h1 h2⟩

/-- Comparing two edges from `q` with equal `z`-gap and strictly smaller `w`-gap to `E` than `r`:
both the inverse distance and the `w`-force to `r` are strictly smaller than to `E`. -/
private lemma w_force_dom (H : Window μ c u z w V a b) {q r E : I}
    (hqr : q ≠ r) (hqE : q ≠ E)
    (hz_eq : V.valuation (z q - z r) = V.valuation (z q - z E))
    (hw_lt : V.valuation (w q - w E) < V.valuation (w q - w r)) :
    V.valuation (u q r) < V.valuation (u q E) ∧
      V.valuation (force u w q r) < V.valuation (force u w q E) := by
  have hz_pos : 0 < V.valuation (z q - z E) := Cancellation.gap_pos H.E V hqE
  have mqr := Cancellation.metric H.E V hqr
  have mqE := Cancellation.metric H.E V hqE
  rw [hz_eq] at mqr
  have hu_lt : V.valuation (u q r) < V.valuation (u q E) := by
    by_contra! hge
    have h1 : V.valuation (u q E) ^ 2 * V.valuation (z q - z E) * V.valuation (w q - w E) <
        V.valuation (u q r) ^ 2 * V.valuation (z q - z E) * V.valuation (w q - w r) := by
      have hp : 0 < V.valuation (u q E) ^ 2 * V.valuation (z q - z E) :=
        mul_pos (pow_pos (Cancellation.inverse_pos H.E V hqE) 2) hz_pos
      have hsq : V.valuation (u q E) ^ 2 * V.valuation (z q - z E) ≤
          V.valuation (u q r) ^ 2 * V.valuation (z q - z E) :=
        vg_mul_le_r (pow_le_pow_left' hge 2)
      exact (vg_mul_lt_l hw_lt hp).trans_le (vg_mul_le_r hsq)
    rw [mqE, mqr] at h1
    exact lt_irrefl 1 h1
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have wqr : force u w q r * (z q - z r) = u q r := by
    have := L.work q r hqr; unfold force at this ⊢; exact this
  have wqE : force u w q E * (z q - z E) = u q E := by
    have := L.work q E hqE; unfold force at this ⊢; exact this
  have hfw_lt : V.valuation (force u w q r) < V.valuation (force u w q E) := by
    apply lt_of_mul_lt_mul_right _ hz_pos.le
    calc V.valuation (force u w q r) * V.valuation (z q - z E)
        = V.valuation (force u w q r) * V.valuation (z q - z r) := by rw [hz_eq]
      _ = V.valuation (u q r) := by rw [← map_mul, wqr]
      _ < V.valuation (u q E) := hu_lt
      _ = V.valuation (force u w q E) * V.valuation (z q - z E) := by rw [← wqE, map_mul]
  exact ⟨hu_lt, hfw_lt⟩

/-- Pairwise distinctness of a `Finset I` of size `3` inside `Finset.univ` (`Fintype.card I = 6`). -/
private lemma card_compl_of_card {S : Finset I} {n : ℕ} (h : S.card = n) :
    Sᶜ.card = 6 - n := by
  have hs : S.card + Sᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I_s]
  omega

/-- Valuation of `∑ l ∈ S, m μ l` is `1` when `S.Nonempty`. -/
private lemma mass_sum_val (H : Window μ c u z w V a b) {S : Finset I} (hS : S.Nonempty) :
    0 < ∑ l ∈ S, mass μ l ∧ V.valuation (∑ l ∈ S, m μ l) = 1 := by
  have hpos : 0 < ∑ l ∈ S, mass μ l := Finset.sum_pos (fun l _ => mass_pos_of_pos H.hm l) hS
  refine ⟨hpos, ?_⟩
  rw [show ∑ l ∈ S, m μ l = realK (∑ l ∈ S, mass μ l) by
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (real_mass μ l).symm]
  exact realK_val H hpos.ne'

private lemma z_fibre_card_le_five_s (H : Window μ c u z w V a b) (p : I) :
    (Finset.univ.filter fun t => V.valuation (z t - z p) < a).card ≤ 5 := by
  let Z := Finset.univ.filter fun t => V.valuation (z t - z p) < a
  by_contra! hgt
  change 5 < Z.card at hgt
  have hZ : Z = Finset.univ := Finset.eq_univ_of_card Z (by
    have h1 : Z.card ≤ 6 := (Finset.card_le_univ Z).trans_eq fintype_card_I_s
    rw [fintype_card_I_s]; omega)
  obtain ⟨c₀, hc₀⟩ := H.attains
  have hall : ∀ t : I, V.valuation (z t - z c₀) < a := fun t => by
    have ht := (Finset.mem_filter.mp (hZ.symm ▸ Finset.mem_univ t)).2
    have hc := (Finset.mem_filter.mp (hZ.symm ▸ Finset.mem_univ c₀)).2
    rw [V.valuation.map_sub_swap] at hc
    simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt ht hc
  have hM_val := (mass_sum_val H Finset.univ_nonempty).2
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

/-! ### Part 2: Main theorem — §18 single collinear active triple -/

private lemma triple_rot1 {α : Type*} [DecidableEq α] {x y t : α} :
    ({x, y, t} : Finset α) = {y, t, x} := by
  ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma triple_rot2 {α : Type*} [DecidableEq α] {x y t : α} :
    ({x, y, t} : Finset α) = {t, x, y} := by
  ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma triple_swap12 {α : Type*} [DecidableEq α] {x y t : α} :
    ({x, y, t} : Finset α) = {y, x, t} := by
  ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma triple_swap23 {α : Type*} [DecidableEq α] {x y t : α} :
    ({x, y, t} : Finset α) = {x, t, y} := by
  ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma triple_of_pair {α : Type*} [DecidableEq α] {x y a b c : α}
    (h : ({x, y} : Finset α) = {a, b}) : ({x, y, c} : Finset α) = {a, b, c} := by
  rw [triple_rot2 (x := x), triple_rot2 (x := a), h]

private lemma mem_if_singleton {α : Type*} [DecidableEq α] {p : Prop} [Decidable p] {l x : α} :
    l ∈ (if p then ({x} : Finset α) else ∅) ↔ l = x ∧ p := by
  by_cases hp : p <;> simp [hp]

private lemma mem_if_pair {α : Type*} [DecidableEq α] {p : Prop} [Decidable p] {l x y : α} :
    l ∈ (if p then ({x, y} : Finset α) else ∅) ↔ (l = x ∨ l = y) ∧ p := by
  by_cases hp : p <;> simp [hp]

private abbrev wFibreZSum (μ : ℝ) (z w : Point) (V : ValuationSubring K) (b : V.ValueGroup)
    (p : I) : K :=
  ∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w p) < b), m μ l * z l

private abbrev mainZClass (z : Point) (V : ValuationSubring K) (a : V.ValueGroup) : Finset I :=
  Finset.univ.filter fun l => V.valuation (z l - z 5) < a

private structure CollinearCtx (μ c : ℝ) (z w : Point) (u : Edges) (V : ValuationSubring K)
    (a b d : V.ValueGroup) (i₁ j₁ : I)
    (H : Window μ c u z w V a b) (M : Major V u z w a b d Finset.univ i₁ j₁)
    (U₁ : Finset I) (r₁ r₂ : I) (α : ℝ) : Prop where
  hμ : 0 < μ
  hltq : μ < 1 / 4
  hne : μ ≠ 1 / 4
  gz : Global V z a
  gw : Global V w b
  hdab : d = a * b
  hU₁ : ActiveGroup V z w b (delta d b) U₁
  hno_z2 : ∀ U, ActiveGroup V z w b (delta d b) U → U = U₁
  hno_w : ∀ U, ¬ ActiveGroup V w z a (delta d a) U
  hU1_eq : U₁ = {r₁, r₂, 5}
  hc1 : U₁.card = 3
  h12 : r₁ ≠ r₂
  h15 : r₁ ≠ 5
  h25 : r₂ ≠ 5
  hα_pos : 0 < α
  hα_ne1 : α ≠ 1
  hr1U : r₁ ∈ U₁
  hr2U : r₂ ∈ U₁
  h5U : (5 : I) ∈ U₁
  hw12 : V.valuation (w r₁ - w r₂) = b
  hw15 : V.valuation (w r₁ - w 5) = b
  hw25 : V.valuation (w r₂ - w 5) = b
  hδa : delta d b < a
  hda_eq : d / a = b
  hdb_eq : d / b = a
  hno_out_z : ∀ x y : I, V.valuation (w x - w y) = b → (x ∉ U₁ ∨ y ∉ U₁) →
      V.valuation (force u z x y) < a
  hno_w_pair : ∀ x y : I, V.valuation (z x - z y) = a → V.valuation (force u w x y) < b
  hzFib_sum_w : ∀ p : I,
      V.valuation (∑ l ∈ Finset.univ.filter (fun l => V.valuation (z l - z p) < a), m μ l * w l) < b
  hA_match : ∀ {x y t : I}, U₁ = {x, y, t} → x ≠ y → x ≠ t → y ≠ t →
      V.valuation (wFibreZSum μ z w V b x - m μ x * CancellingTriple.zNet μ u z x y t) < a
  hA_out : ∀ p : I, (∀ r ∈ U₁, V.valuation (w p - w r) = b) →
      V.valuation (wFibreZSum μ z w V b p) < a
  hA1_val : V.valuation (wFibreZSum μ z w V b r₁) = a
  hA2_val : V.valuation (wFibreZSum μ z w V b r₂) = a
  hA5_val : V.valuation (wFibreZSum μ z w V b 5) = a
  hzNet5_val : V.valuation (CancellingTriple.zNet μ u z 5 r₁ r₂) = a
  hreal_prop : V.valuation (z 5) = a → ∀ (c₁ c₂ c₅ : ℝ),
      V.valuation (wFibreZSum μ z w V b r₁ - realK c₁ * z 5) < a →
      V.valuation (wFibreZSum μ z w V b r₂ - realK c₂ * z 5) < a →
      V.valuation (wFibreZSum μ z w V b 5 - realK c₅ * z 5) < a →
      c₁ = α * c₂ ∧ c₅ = -(α + 1) * c₂ ∧ c₂ ≠ 0
  hw_ratio : V.valuation ((w r₂ - w 5) - realK α * (w 5 - w r₁)) < b
  hU1_Z0 : U₁ ⊆ mainZClass z V a
  hZ0_ge3 : 3 ≤ (mainZClass z V a).card
  hZ0_le5 : (mainZClass z V a).card ≤ 5
  hk3_w_props : mainZClass z V a = U₁ →
      (∀ r ∈ U₁, V.valuation (w r) = b) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → V.valuation (w x + w y) = b)
  hz5a : V.valuation (z 5) = a
  hZ0_za : ∀ l ∈ mainZClass z V a, V.valuation (z l) = a
  hZ0_gap : ∀ x ∈ mainZClass z V a, ∀ y ∈ (mainZClass z V a)ᶜ, V.valuation (z x - z y) = a
  hat_most_one_unm : ∀ (x y t : I), U₁ = {x, y, t} → x ≠ y → x ≠ t → y ≠ t →
      (∀ l ∉ U₁, V.valuation (w x - w l) = b) →
      (∀ l ∉ U₁, V.valuation (w y - w l) = b) → False

private lemma mkCollinearCtx
    (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (hμ : 0 < μ) (hltq : μ < 1 / 4)
    (gz : Global V z a) (gw : Global V w b) (hdab : d = a * b)
    {U₁ : Finset I} (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hno_z2 : ∀ U, ActiveGroup V z w b (delta d b) U → U = U₁)
    (hno_w : ∀ U, ¬ ActiveGroup V w z a (delta d a) U)
    {r₁ r₂ : I} (hU1_eq : U₁ = {r₁, r₂, 5}) (h12 : r₁ ≠ r₂) (h15 : r₁ ≠ 5) (h25 : r₂ ≠ 5)
    {v₀ : ℂ} (hL : Lead V ((w r₂ - w 5) / (w 5 - w r₁)) v₀)
    (hvp : cyclicPoly μ μ 1 v₀ = 0) (hvim : v₀.im = 0) :
    ∃ α : ℝ, CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α := by
  have hne : μ ≠ 1 / 4 := hltq.ne
  have hc1 : U₁.card = 3 := by
    rw [hU1_eq, Finset.card_insert_of_notMem (by simp [h12, h15]), Finset.card_pair h25]
  -- Extract real root `α = s^3 > 0, α ≠ 1` with `v₀ = α`.
  obtain ⟨s₀, hs₀_pos, hv₀_eq, hq_poly⟩ := cyclicPoly_special_real_root_char hμ hvp hvim
  set α : ℝ := s₀ ^ 3 with hα_def
  have hα_pos : 0 < α := pow_pos hs₀_pos 3
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hs1 : s₀ = 1 := by
      have hfac : (s₀ - 1) * (s₀ ^ 2 + s₀ + 1) = 0 := by linarith
      have hpos : 0 < s₀ ^ 2 + s₀ + 1 := by positivity
      linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
    rw [hs1, inv_one] at hq_poly
    norm_num at hq_poly
    have h16 : 16 * μ ^ 2 = 1 := by field_simp [hμ.ne'] at hq_poly; linarith
    nlinarith
  -- Basic membership and separation inside U₁.
  have hr1U : r₁ ∈ U₁ := by rw [hU1_eq]; simp
  have hr2U : r₂ ∈ U₁ := by rw [hU1_eq]; simp
  have h5U : (5 : I) ∈ U₁ := by rw [hU1_eq]; simp
  have hw12 : V.valuation (w r₁ - w r₂) = b := light_no_duplicate_in_active M H hne gz gw hU₁ hr1U hr2U h12
  have hw15 : V.valuation (w r₁ - w 5) = b := light_no_duplicate_in_active M H hne gz gw hU₁ hr1U h5U h15
  have hw25 : V.valuation (w r₂ - w 5) = b := light_no_duplicate_in_active M H hne gz gw hU₁ hr2U h5U h25
  have hδa : delta d b < a := delta_lt_a H M.large
  have hda_eq : d / a = b := by rw [hdab, mul_div_cancel_left₀ _ H.ap.ne']
  have hdb_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
  -- External z-force bound: any pair with Δw = b and at least one label outside U₁ has V(force u z) < a.
  have hno_out_z : ∀ x y : I, V.valuation (w x - w y) = b → (x ∉ U₁ ∨ y ∉ U₁) →
      V.valuation (force u z x y) < a := by
    intro x y hxy hor
    have hgt : delta d b < V.valuation (z x - z y) := by
      by_cases hx : x ∈ U₁
      · exact hU₁.out_gt hx (hor.resolve_left (not_not.mpr hx))
      · by_cases hy : y ∈ U₁
        · rw [V.valuation.map_sub_swap]; exact hU₁.out_gt hy hx
        · by_contra! le
          let Ux := zGroup V z (delta d b) x
          have hact : ActiveGroup V z w b (delta d b) Ux :=
            ⟨⟨x, rfl⟩, x, self_mem_zGroup x, y, mem_zGroup.mpr (by rwa [V.valuation.map_sub_swap]), hxy⟩
          exact hx (hno_z2 Ux hact ▸ self_mem_zGroup x)
    have hu_le := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inr hxy)
    have hu_lt := hu_le.lt_of_ne fun heq => hgt.ne' ((M.u_eq_d_iff_z_eq_delta H hxy).mp heq)
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have hw_eq : force u z x y * (w x - w y) = u x y := by
      have := L.work x y (gap_ne H.bp hxy); unfold force at this ⊢; exact this
    rw [← hdb_eq, lt_div_iff₀ H.bp, ← hxy, ← map_mul, hw_eq]
    exact hu_lt
  -- External w-force bound: any pair with Δz = a has V(force u w) < b (no w-active group!).
  have hno_w_pair : ∀ x y : I, V.valuation (z x - z y) = a → V.valuation (force u w x y) < b := by
    intro x y hxy
    have hgt : delta d a < V.valuation (w x - w y) := by
      by_contra! le
      exact hno_w (zGroup V w (delta d a) x)
        ⟨⟨x, rfl⟩, x, self_mem_zGroup x, y, mem_zGroup.mpr (by rwa [V.valuation.map_sub_swap]), hxy⟩
    have hu_le := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inl hxy)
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
  -- Every z-fibre has V(∑ m_l w_l) < b.
  have hzFib_sum_w : ∀ p : I,
      V.valuation (∑ l ∈ Finset.univ.filter (fun l => V.valuation (z l - z p) < a), m μ l * w l) < b := by
    intro p
    let Zp := Finset.univ.filter fun l => V.valuation (z l - z p) < a
    rw [sum_cut_coord_s H.E.swap Zp]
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
  -- w-fibre z-sum A_d matches m_r * zNet(r) on U₁ and vanishes outside U₁'s w-fibres.
  let A_sum : I → K := fun p =>
    ∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w p) < b), m μ l * z l
  have hfib_gap : ∀ p x y : I,
      x ∈ Finset.univ.filter (fun l => V.valuation (w l - w p) < b) →
      y ∈ (Finset.univ.filter (fun l => V.valuation (w l - w p) < b))ᶜ →
      V.valuation (w x - w y) = b := fun p x y hx hy => by
    have hxw := (Finset.mem_filter.mp hx).2
    have hyw : V.valuation (w y - w p) = b := (V.valuation.map_sub_le (gw y) (gw p)).antisymm
      (le_of_not_gt fun hlt => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    rw [show w x - w y = (w x - w p) - (w y - w p) by ring,
      V.valuation.map_sub_eq_of_lt_right (hxw.trans_eq hyw.symm), hyw]
  have hA_match : ∀ {x y t : I}, U₁ = {x, y, t} → x ≠ y → x ≠ t → y ≠ t →
      V.valuation (A_sum x - m μ x * CancellingTriple.zNet μ u z x y t) < a := by
    intro x y t hcard hxy hxt hyt
    let W := Finset.univ.filter fun l => V.valuation (w l - w x) < b
    have hxU : x ∈ U₁ := by rw [hcard]; simp
    have hyU : y ∈ U₁ := by rw [hcard]; simp
    have htU : t ∈ U₁ := by rw [hcard]; simp
    have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩
    have hyWc : y ∈ Wᶜ := Finset.mem_compl.mpr fun h =>
      (Finset.mem_filter.mp h).2.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hyU hxU hxy.symm)
    have htWc : t ∈ Wᶜ := Finset.mem_compl.mpr fun h =>
      (Finset.mem_filter.mp h).2.ne (light_no_duplicate_in_active M H hne gz gw hU₁ htU hxU hxt.symm)
    have hW_U : ∀ l ∈ W, l ∈ U₁ → l = x := fun l hl hlU => by
      by_contra hne'
      exact (Finset.mem_filter.mp hl).2.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hlU hxU hne')
    change V.valuation ((∑ l ∈ W, m μ l * z l) - m μ x * CancellingTriple.zNet μ u z x y t) < a
    rw [sum_cut_coord_s H.E W, ← Finset.sum_erase_add W _ hxW]
    have hnet_split : ∑ q ∈ Wᶜ, m μ x * m μ q * force u z x q =
        m μ x * CancellingTriple.zNet μ u z x y t +
        ∑ q ∈ (Wᶜ.erase y).erase t, m μ x * m μ q * force u z x q := by
      have ht' : t ∈ Wᶜ.erase y := Finset.mem_erase.mpr ⟨hyt.symm, htWc⟩
      rw [← Finset.sum_erase_add Wᶜ _ hyWc, ← Finset.sum_erase_add (Wᶜ.erase y) _ ht']
      unfold CancellingTriple.zNet; ring
    rw [hnet_split, show (∑ l ∈ W.erase x, ∑ q ∈ Wᶜ, m μ l * m μ q * force u z l q) +
        (m μ x * CancellingTriple.zNet μ u z x y t +
          ∑ q ∈ (Wᶜ.erase y).erase t, m μ x * m μ q * force u z x q) -
        m μ x * CancellingTriple.zNet μ u z x y t =
        (∑ l ∈ W.erase x, ∑ q ∈ Wᶜ, m μ l * m μ q * force u z l q) +
        ∑ q ∈ (Wᶜ.erase y).erase t, m μ x * m μ q * force u z x q by ring]
    apply V.valuation.map_add_lt
    · apply smallSum H.ap; intro l hl
      apply smallSum H.ap; intro q hq
      rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      have hlU : l ∉ U₁ := fun hlU => (Finset.mem_erase.mp hl).1 (hW_U l (Finset.mem_of_mem_erase hl) hlU)
      exact hno_out_z l q (hfib_gap x l q (Finset.mem_of_mem_erase hl) hq) (.inl hlU)
    · apply smallSum H.ap; intro q hq
      rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      have hqU : q ∉ U₁ := fun hqU => by
        rw [hcard] at hqU; simp only [Finset.mem_insert, Finset.mem_singleton] at hqU
        rcases hqU with rfl | rfl | rfl
        · exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))) hxW
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1 rfl
        · exact (Finset.mem_erase.mp hq).1 rfl
      exact hno_out_z x q (hfib_gap x x q hxW (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))) (.inr hqU)
  have hA_out : ∀ p : I, (∀ r ∈ U₁, V.valuation (w p - w r) = b) → V.valuation (A_sum p) < a := by
    intro p hp
    let W := Finset.univ.filter fun l => V.valuation (w l - w p) < b
    change V.valuation (∑ l ∈ W, m μ l * z l) < a
    rw [sum_cut_coord_s H.E W]
    apply smallSum H.ap; intro x hx
    apply smallSum H.ap; intro y hy
    rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
    have hxU : x ∉ U₁ := fun hxU => by
      have h1 := (Finset.mem_filter.mp hx).2
      rw [V.valuation.map_sub_swap] at h1
      exact h1.ne (hp x hxU)
    exact hno_out_z x y (hfib_gap p x y hx hy) (.inl hxU)
  -- Proportionality of (A_sum r₁, A_sum r₂, A_sum 5) to (α, 1, -(α + 1)).
  have hT := light_active_cancelling_triple M H hne gz gw hU₁ hU1_eq h12 h15 h25
  obtain ⟨gi, gj, gk, pi, pj, pk, lam, v₁, hgi_eq, hgj_eq, hgk_eq, _, _, _,
    _, hgj_ne, _, _, _, _, hlam_ne, hprop_i, hprop_j, hprop_k,
    hpi_res, hpj_res, hpk_res, hLp, _, hdist_v1⟩ := hT.triple_z_forces_prop_ne_quarter hne
  have hv1_eq : v₁ = v₀ := hLp.unique hL H.hv
  have hzNet_vals : V.valuation (CancellingTriple.zNet μ u z r₁ r₂ 5) = a ∧
      V.valuation (CancellingTriple.zNet μ u z r₂ 5 r₁) = a ∧
      V.valuation (CancellingTriple.zNet μ u z 5 r₁ r₂) = a := by
    have hu25 : V.valuation (u r₂ 5) = d := (M.w_force_eq_peak_of_z_le_delta H hw25 (hU₁.close hr2U h5U)).1
    have hmet := Cancellation.metric H.E V h25
    rw [hu25, hw25] at hmet
    have hZ_eq : V.valuation (u r₂ 5) ^ 3 * V.valuation (z r₂ - z 5) = a := by
      rw [hu25, ← hdb_eq, eq_div_iff H.bp.ne']
      calc d ^ 3 * V.valuation (z r₂ - z 5) * b
          = d * (d ^ 2 * V.valuation (z r₂ - z 5) * b) := by
            rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
        _ = d := by rw [hmet, mul_one]
    have hznc := hT.triple_z_noncancel_ne_quarter hne
    exact ⟨hznc.1.trans hZ_eq, hznc.2.1.trans hZ_eq, hznc.2.2.trans hZ_eq⟩
  have hA1_m := hA_match hU1_eq h12 h15 h25
  have hA2_m := hA_match (hU1_eq.trans triple_rot1) h25 h12.symm h15.symm
  have hA5_m := hA_match (hU1_eq.trans triple_rot2) h15.symm h25.symm h12
  have hA1_val : V.valuation (A_sum r₁) = a := by
    have h1 : V.valuation (m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) = a := by
      rw [map_mul, mval H.hv H.hm, one_mul, hzNet_vals.1]
    have := V.valuation.map_add_eq_of_lt_right (x := A_sum r₁ - m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5)
      (y := m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) (hA1_m.trans_eq h1.symm)
    rwa [sub_add_cancel, h1] at this
  have hA2_val : V.valuation (A_sum r₂) = a := by
    have h1 : V.valuation (m μ r₂ * CancellingTriple.zNet μ u z r₂ 5 r₁) = a := by
      rw [map_mul, mval H.hv H.hm, one_mul, hzNet_vals.2.1]
    have := V.valuation.map_add_eq_of_lt_right (x := A_sum r₂ - m μ r₂ * CancellingTriple.zNet μ u z r₂ 5 r₁)
      (y := m μ r₂ * CancellingTriple.zNet μ u z r₂ 5 r₁) (hA2_m.trans_eq h1.symm)
    rwa [sub_add_cancel, h1] at this
  have hA5_val : V.valuation (A_sum 5) = a := by
    have h1 : V.valuation (m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) = a := by
      rw [map_mul, mval H.hv H.hm, one_mul, hzNet_vals.2.2]
    have := V.valuation.map_add_eq_of_lt_right (x := A_sum 5 - m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂)
      (y := m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) (hA5_m.trans_eq h1.symm)
    rwa [sub_add_cancel, h1] at this
  -- Exact proportionality of `A_sum r₁, A_sum r₂, A_sum 5` to `(α, 1, -(α + 1))`.
  have hA_prop : V.valuation (A_sum r₁ - realK α * A_sum r₂) < a ∧
      V.valuation (A_sum 5 - realK (-(α + 1)) * A_sum r₂) < a := by
    let Λ : K := m μ r₂ * CancellingTriple.zNet μ u z r₂ 5 r₁
    have hΛ_val : V.valuation Λ = a := by
      dsimp only [Λ]; rw [map_mul, mval H.hv H.hm, one_mul, hzNet_vals.2.1]
    have hΛ_ne : Λ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hΛ_val.symm)
    let cF : K := u 5 r₁ ^ 3 * (z 5 - z r₁)
    have hcF_val : V.valuation cF = a := by
      have hu51 : V.valuation (u 5 r₁) = d :=
        (M.w_force_eq_peak_of_z_le_delta H (by rwa [V.valuation.map_sub_swap]) (hU₁.close h5U hr1U)).1
      have hmet := Cancellation.metric H.E V h15.symm
      rw [hu51, V.valuation.map_sub_swap (w 5), hw15] at hmet
      dsimp only [cF]; rw [map_mul, map_pow, hu51, ← hdb_eq, eq_div_iff H.bp.ne']
      calc d ^ 3 * V.valuation (z 5 - z r₁) * b
          = d * (d ^ 2 * V.valuation (z 5 - z r₁) * b) := by
            rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
        _ = d := by rw [hmet, mul_one]
    have hcF_ne : cF ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hcF_val.symm)
    have hgj_val : V.valuation (gj : K) = 1 := by
      rw [hgj_eq, V.valuation.map_div, hzNet_vals.2.1, hcF_val, div_self H.ap.ne']
    have hdiv_α : V.valuation ((m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) / Λ - realK α) < 1 := by
      have hmem : (m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) / Λ ∈ V :=
        (V.valuation_le_one_iff _).mp (by
          rw [V.valuation.map_div, map_mul, mval H.hv H.hm, one_mul, hzNet_vals.1, hΛ_val, div_self H.ap.ne'])
      have hres_eq : residue V ⟨(m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) / Λ, hmem⟩ =
          baseMap H.hv (α : ℂ) := by
        have hmul_V : (⟨m μ r₂, H.hv _⟩ : V) * gj *
            ⟨(m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) / Λ, hmem⟩ =
            ⟨m μ r₁, H.hv _⟩ * gi := Subtype.ext (by
          change m μ r₂ * (gj : K) * ((m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) / Λ) =
            m μ r₁ * (gi : K)
          rw [hgi_eq, hgj_eq, show u 5 r₁ ^ 3 * (z 5 - z r₁) = cF from rfl]
          field_simp [hcF_ne, hΛ_ne]; dsimp only [Λ]; ring)
        have hrm := congrArg (residue V) hmul_V
        simp only [map_mul] at hrm
        have hrm' : baseMap H.hv (mass μ r₂ : ℂ) * residue V gj *
            residue V ⟨(m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) / Λ, hmem⟩ =
            baseMap H.hv (mass μ r₁ : ℂ) * residue V gi := hrm
        rw [hprop_i, hprop_j, hpi_res, hpj_res, hv1_eq, hv₀_eq, mul_one] at hrm'
        exact mul_left_cancel₀ hlam_ne (by linear_combination hrm')
      have h0 : residue V (⟨_, hmem⟩ - ⟨realK α, H.hv _⟩) = 0 := by
        rw [map_sub, hres_eq]; exact sub_self _
      exact (res_zero _).mp h0
    have hdiv_5 : V.valuation ((m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) / Λ - realK (-(α + 1))) < 1 := by
      have hmem : (m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) / Λ ∈ V :=
        (V.valuation_le_one_iff _).mp (by
          rw [V.valuation.map_div, map_mul, mval H.hv H.hm, one_mul, hzNet_vals.2.2, hΛ_val, div_self H.ap.ne'])
      have hres_eq : residue V ⟨(m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) / Λ, hmem⟩ =
          baseMap H.hv ((-(α + 1) : ℝ) : ℂ) := by
        have hmul_V : (⟨m μ r₂, H.hv _⟩ : V) * gj *
            ⟨(m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) / Λ, hmem⟩ =
            ⟨m μ 5, H.hv _⟩ * gk := Subtype.ext (by
          change m μ r₂ * (gj : K) * ((m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) / Λ) =
            m μ 5 * (gk : K)
          rw [hgk_eq, hgj_eq, show u 5 r₁ ^ 3 * (z 5 - z r₁) = cF from rfl]
          field_simp [hcF_ne, hΛ_ne]; dsimp only [Λ]; ring)
        have hrm := congrArg (residue V) hmul_V
        simp only [map_mul] at hrm
        have hrm' : baseMap H.hv (mass μ r₂ : ℂ) * residue V gj *
            residue V ⟨(m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) / Λ, hmem⟩ =
            baseMap H.hv (mass μ 5 : ℂ) * residue V gk := hrm
        rw [hprop_k, hprop_j, hpk_res, hpj_res, hv1_eq, hv₀_eq, mul_one] at hrm'
        have hcast : ((-(α + 1) : ℝ) : ℂ) = -(((α : ℝ) : ℂ) + 1) := by push_cast; ring
        rw [hcast]
        exact mul_left_cancel₀ hlam_ne (by linear_combination hrm')
      have h0 : residue V (⟨_, hmem⟩ - ⟨realK (-(α + 1)), H.hv _⟩) = 0 := by
        rw [map_sub, hres_eq]; exact sub_self _
      exact (res_zero _).mp h0
    have hmul_lt : ∀ (X : K) (r : ℝ), V.valuation (X / Λ - realK r) < 1 →
        V.valuation (X - realK r * Λ) < a := fun X r hr => by
      have : X - realK r * Λ = (X / Λ - realK r) * Λ := by field_simp [hΛ_ne]
      rw [this, map_mul, hΛ_val]
      simpa only [one_mul] using vg_mul_lt_r hr H.ap
    constructor
    · have h1 := hmul_lt _ α hdiv_α
      have hrew : A_sum r₁ - realK α * A_sum r₂ =
          (A_sum r₁ - m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5) +
          (m μ r₁ * CancellingTriple.zNet μ u z r₁ r₂ 5 - realK α * Λ) -
          realK α * (A_sum r₂ - Λ) := by ring
      rw [hrew]
      apply V.valuation.map_sub_lt (V.valuation.map_add_lt hA1_m h1)
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using hA2_m)
    · have h1 := hmul_lt _ (-(α + 1)) hdiv_5
      have hrew : A_sum 5 - realK (-(α + 1)) * A_sum r₂ =
          (A_sum 5 - m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂) +
          (m μ 5 * CancellingTriple.zNet μ u z 5 r₁ r₂ - realK (-(α + 1)) * Λ) -
          realK (-(α + 1)) * (A_sum r₂ - Λ) := by ring
      rw [hrew]
      apply V.valuation.map_sub_lt (V.valuation.map_add_lt hA5_m h1)
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using hA2_m)
  -- Helper: if `A_sum r₁ ≈ c₁ z₅`, `A_sum r₂ ≈ c₂ z₅`, `A_sum 5 ≈ c₅ z₅` with `V(z₅) = a`,
  -- then `c₁ = α * c₂`, `c₅ = -(α + 1) * c₂`, and `c₂ ≠ 0`!
  have hreal_prop : V.valuation (z 5) = a → ∀ (c₁ c₂ c₅ : ℝ),
      V.valuation (A_sum r₁ - realK c₁ * z 5) < a →
      V.valuation (A_sum r₂ - realK c₂ * z 5) < a →
      V.valuation (A_sum 5 - realK c₅ * z 5) < a →
      c₁ = α * c₂ ∧ c₅ = -(α + 1) * c₂ ∧ c₂ ≠ 0 := by
    intro hz5a c₁ c₂ c₅ h1 h2 h5
    have hcoeff_zero : ∀ r : ℝ, V.valuation (realK r * z 5) < a → r = 0 := fun r hr => by
      by_contra hne'
      rw [map_mul, realK_val H hne', one_mul, hz5a] at hr
      exact lt_irrefl a hr
    have hc2_ne : c₂ ≠ 0 := fun e => by
      subst e; simp only [map_zero, zero_mul, sub_zero] at h2
      exact h2.ne hA2_val
    have heq1 : c₁ - α * c₂ = 0 := hcoeff_zero _ (by
      have hrew : realK (c₁ - α * c₂) * z 5 =
          (A_sum r₁ - realK α * A_sum r₂) - (A_sum r₁ - realK c₁ * z 5) +
          realK α * (A_sum r₂ - realK c₂ * z 5) := by rw [map_sub, map_mul]; ring
      rw [hrew]
      apply V.valuation.map_add_lt (V.valuation.map_sub_lt hA_prop.1 h1)
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using h2))
    have heq5 : c₅ - -(α + 1) * c₂ = 0 := hcoeff_zero _ (by
      have hrew : realK (c₅ - -(α + 1) * c₂) * z 5 =
          (A_sum 5 - realK (-(α + 1)) * A_sum r₂) - (A_sum 5 - realK c₅ * z 5) +
          realK (-(α + 1)) * (A_sum r₂ - realK c₂ * z 5) := by rw [map_sub, map_mul]; ring
      rw [hrew]
      apply V.valuation.map_add_lt (V.valuation.map_sub_lt hA_prop.2 h5)
      rw [map_mul]
      exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
        (by simpa only [one_mul] using h2))
    exact ⟨by linarith, by linarith, hc2_ne⟩
  -- Helper: `(w r₂ - w 5) ≈ α * (w 5 - w r₁)` at scale `b`!
  have hw_ratio_lt : V.valuation ((w r₂ - w 5) - realK α * (w 5 - w r₁)) < b := by
    have hw51 : V.valuation (w 5 - w r₁) = b := by rwa [V.valuation.map_sub_swap]
    have hne51 : w 5 - w r₁ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw51.symm)
    have hrew : (w r₂ - w 5) - realK α * (w 5 - w r₁) =
        ((w r₂ - w 5) / (w 5 - w r₁) - constC v₀) * (w 5 - w r₁) := by
      rw [hv₀_eq]; change _ = ((w r₂ - w 5) / (w 5 - w r₁) - realK α) * (w 5 - w r₁)
      field_simp [hne51]
    rw [hrew, map_mul, hw51]
    simpa only [one_mul] using vg_mul_lt_r hL H.bp
  -- Main z-class Z₀ containing U₁.
  let Z₀ := Finset.univ.filter fun l => V.valuation (z l - z 5) < a
  have hU1_Z0 : U₁ ⊆ Z₀ := fun l hl =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU₁.close hl h5U).trans_lt hδa⟩
  have hZ0_ge3 : 3 ≤ Z₀.card := hc1 ▸ Finset.card_le_card hU1_Z0
  have hZ0_le5 : Z₀.card ≤ 5 := z_fibre_card_le_five_s H 5
  -- Helper: for `k = 3` (i.e. `Z₀ = U₁`), no `w` in `U₁` is `< b`, and no two `w`'s in `U₁` are opposite!
  have hk3_w_props : Z₀ = U₁ →
      (∀ r ∈ U₁, V.valuation (w r) = b) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → V.valuation (w x + w y) = b) := by
    intro hZ0U
    have hwU_sum : V.valuation (w r₁ + w r₂ + m μ 5 * w 5) < b := by
      have h := hzFib_sum_w 5
      change V.valuation (∑ l ∈ Z₀, m μ l * w l) < b at h
      rw [hZ0U, hU1_eq, Finset.sum_insert (by simp [h12, h15]), Finset.sum_pair h25,
        mass_eq_one_m h15, mass_eq_one_m h25, one_mul, one_mul] at h
      simpa only [add_assoc] using h
    have hno_w5 : V.valuation (w 5) = b := by
      apply (gw 5).antisymm (le_of_not_gt fun h5lt => ?_)
      have hw12_opp : V.valuation (w r₁ + w r₂) < b := by
        have : w r₁ + w r₂ = (w r₁ + w r₂ + m μ 5 * w 5) - m μ 5 * w 5 := by ring
        rw [this]
        exact V.valuation.map_sub_lt hwU_sum (by rw [map_mul, mval H.hv H.hm, one_mul]; exact h5lt)
      have hw1_eq : V.valuation (w r₁) = b := (gw r₁).antisymm (le_of_not_gt fun h1lt =>
        (V.valuation.map_sub_lt h1lt h5lt).ne hw15)
      have hrew : realK (α - 1) * w r₁ =
          ((w r₂ - w 5) - realK α * (w 5 - w r₁)) - (w r₁ + w r₂) + realK (α + 1) * w 5 := by
        rw [map_sub, map_add, map_one]; ring
      have hlt_b : V.valuation (realK (α - 1) * w r₁) < b := by
        rw [hrew]
        apply V.valuation.map_add_lt (V.valuation.map_sub_lt hw_ratio_lt hw12_opp)
        rw [map_mul]
        exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
          (by simpa only [one_mul] using h5lt)
      rw [map_mul, realK_val H (sub_ne_zero.mpr hα_ne1),
        one_mul, hw1_eq] at hlt_b
      exact lt_irrefl b hlt_b
    have hno_wr1 : V.valuation (w r₁) = b := by
      apply (gw r₁).antisymm (le_of_not_gt fun h1lt => ?_)
      have hrew : realK (α + 1 + μ) * w 5 =
          (w r₁ + w r₂ + m μ 5 * w 5) - ((w r₂ - w 5) - realK α * (w 5 - w r₁)) -
          realK (1 - α) * w r₁ := by
        rw [← real_mass μ 5, hm_five, map_add, map_add, map_sub, map_one]; ring
      have hlt_b : V.valuation (realK (α + 1 + μ) * w 5) < b := by
        rw [hrew]
        apply V.valuation.map_sub_lt (V.valuation.map_sub_lt hwU_sum hw_ratio_lt)
        rw [map_mul]
        exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
          (by simpa only [one_mul] using h1lt)
      rw [map_mul, realK_val H (by linarith), one_mul, hno_w5] at hlt_b
      exact lt_irrefl b hlt_b
    have hno_wr2 : V.valuation (w r₂) = b := by
      apply (gw r₂).antisymm (le_of_not_gt fun h2lt => ?_)
      have hrew : realK (1 + α * (1 + μ)) * w 5 =
          realK α * (w r₁ + w r₂ + m μ 5 * w 5) - ((w r₂ - w 5) - realK α * (w 5 - w r₁)) -
          realK (α - 1) * w r₂ := by
        rw [← real_mass μ 5, hm_five, map_add, map_mul, map_add, map_sub, map_one]; ring
      have hlt_b : V.valuation (realK (1 + α * (1 + μ)) * w 5) < b := by
        rw [hrew]
        apply V.valuation.map_sub_lt
        · apply V.valuation.map_sub_lt _ hw_ratio_lt
          rw [map_mul]
          exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
            (by simpa only [one_mul] using hwU_sum)
        · rw [map_mul]
          exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
            (by simpa only [one_mul] using h2lt)
      have hpos : 0 < 1 + α * (1 + μ) := by positivity
      rw [map_mul, realK_val H hpos.ne', one_mul, hno_w5] at hlt_b
      exact lt_irrefl b hlt_b
    refine ⟨fun r hr => ?_, fun x hx y hy hxy => ?_⟩
    · rw [hU1_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · apply (V.valuation.map_add_le (gw x) (gw y)).antisymm (le_of_not_gt fun hopp => ?_)
      rw [hU1_eq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hkill_12 : V.valuation (w r₁ + w r₂) < b → False := fun h12o => by
        have : m μ 5 * w 5 = (w r₁ + w r₂ + m μ 5 * w 5) - (w r₁ + w r₂) := by ring
        have hlt := V.valuation.map_sub_lt hwU_sum h12o
        rw [← this, map_mul, mval H.hv H.hm, one_mul, hno_w5] at hlt
        exact lt_irrefl b hlt
      have hkill_15 : V.valuation (w r₁ + w 5) < b → False := fun h15o => by
        have hrew : realK (2 * α + μ) * w 5 =
            (w r₁ + w r₂ + m μ 5 * w 5) - ((w r₂ - w 5) - realK α * (w 5 - w r₁)) -
            realK (1 - α) * (w r₁ + w 5) := by
          rw [← real_mass μ 5, hm_five, map_add, map_sub, map_mul, map_ofNat, map_one]; ring
        have hlt_b : V.valuation (realK (2 * α + μ) * w 5) < b := by
          rw [hrew]
          apply V.valuation.map_sub_lt (V.valuation.map_sub_lt hwU_sum hw_ratio_lt)
          rw [map_mul]
          exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
            (by simpa only [one_mul] using h15o)
        rw [map_mul, realK_val H (by linarith), one_mul, hno_w5] at hlt_b
        exact lt_irrefl b hlt_b
      have hkill_25 : V.valuation (w r₂ + w 5) < b → False := fun h25o => by
        have hrew : realK (2 + α * μ) * w 5 =
            realK α * (w r₁ + w r₂ + m μ 5 * w 5) - ((w r₂ - w 5) - realK α * (w 5 - w r₁)) -
            realK (α - 1) * (w r₂ + w 5) := by
          rw [← real_mass μ 5, hm_five, map_add, map_sub, map_mul, map_ofNat, map_one]; ring
        have hlt_b : V.valuation (realK (2 + α * μ) * w 5) < b := by
          rw [hrew]
          apply V.valuation.map_sub_lt
          · apply V.valuation.map_sub_lt _ hw_ratio_lt
            rw [map_mul]
            exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
              (by simpa only [one_mul] using hwU_sum)
          · rw [map_mul]
            exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
              (by simpa only [one_mul] using h25o)
        have hpos : 0 < 2 + α * μ := by positivity
        rw [map_mul, realK_val H hpos.ne', one_mul, hno_w5] at hlt_b
        exact lt_irrefl b hlt_b
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hopp hxy
      · exact hxy rfl
      · exact hkill_12 hopp
      · exact hkill_15 hopp
      · exact hkill_12 (by rwa [add_comm])
      · exact hxy rfl
      · exact hkill_25 hopp
      · exact hkill_15 (by rwa [add_comm])
      · exact hkill_25 (by rwa [add_comm])
      · exact hxy rfl
  -- Step 1: C ≠ 0, i.e., `V(z 5) = a` (hence `∀ l ∈ Z₀, V(z l) = a`).
  have hz5a : V.valuation (z 5) = a := by
    apply (gz 5).antisymm (le_of_not_gt fun hz5_lt => ?_)
    have hZ0_lt : ∀ l ∈ Z₀, V.valuation (z l) < a := fun l hl => by
      simpa only [sub_add_cancel] using V.valuation.map_add_lt (Finset.mem_filter.mp hl).2 hz5_lt
    -- Each of the 3 w-fibres of U₁ must contain a label in Z₀ᶜ with V(z) = a!
    have hex_out : ∀ r ∈ U₁, V.valuation (A_sum r) = a →
        ∃ o ∈ Z₀ᶜ, V.valuation (w o - w r) < b ∧ V.valuation (z o) = a := by
      intro r _ hAr
      by_contra! hall
      have hlt : V.valuation (A_sum r) < a := by
        apply smallSum H.ap; intro l hl
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hl0 : l ∈ Z₀
        · exact hZ0_lt l hl0
        · exact (gz l).lt_of_ne (hall l (Finset.mem_compl.mpr hl0) (Finset.mem_filter.mp hl).2)
      exact hlt.ne hAr
    obtain ⟨o₁, ho₁, hwo₁, hzo₁⟩ := hex_out r₁ hr1U hA1_val
    obtain ⟨o₂, ho₂, hwo₂, hzo₂⟩ := hex_out r₂ hr2U hA2_val
    obtain ⟨o₅, ho₅, hwo₅, hzo₅⟩ := hex_out 5 h5U hA5_val
    have ho_ne : ∀ {x y r s : I}, r ∈ U₁ → s ∈ U₁ → r ≠ s →
        V.valuation (w x - w r) < b → V.valuation (w y - w s) < b → x ≠ y := by
      intro x y r s hr hs hrs hxr hys heq; subst y
      rw [V.valuation.map_sub_swap (w x) (w r)] at hxr
      exact (V.valuation.map_add_lt hxr hys).ne (by
        rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hr hs hrs)
    have ho12 : o₁ ≠ o₂ := ho_ne hr1U hr2U h12 hwo₁ hwo₂
    have ho15 : o₁ ≠ o₅ := ho_ne hr1U h5U h15 hwo₁ hwo₅
    have ho25 : o₂ ≠ o₅ := ho_ne hr2U h5U h25 hwo₂ hwo₅
    have hZ0c_card_le : Z₀ᶜ.card ≤ 3 := by have := card_compl_of_card (n := Z₀.card) rfl; omega
    have hZ0c_eq : Z₀ᶜ = {o₁, o₂, o₅} := (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [ho12, ho15]), Finset.card_pair ho25]; exact hZ0c_card_le)).symm
    have hZ0_eq : Z₀ = U₁ := (Finset.eq_of_subset_of_card_le hU1_Z0 (by
      have hc' : Z₀ᶜ.card = 3 := by
        rw [hZ0c_eq, Finset.card_insert_of_notMem (by simp [ho12, ho15]), Finset.card_pair ho25]
      have hs : Z₀.card + Z₀ᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I_s]
      omega)).symm
    have ⟨hwU_b, _⟩ := hk3_w_props hZ0_eq
    have hwo_b : ∀ o ∈ Z₀ᶜ, V.valuation (w o) = b := fun o ho => by
      rw [hZ0c_eq] at ho; simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl | rfl
      · simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwo₁.trans_eq (hwU_b r₁ hr1U).symm)).trans (hwU_b r₁ hr1U)
      · simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwo₂.trans_eq (hwU_b r₂ hr2U).symm)).trans (hwU_b r₂ hr2U)
      · simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwo₅.trans_eq (hwU_b 5 h5U).symm)).trans (hwU_b 5 h5U)
    -- No o ∈ Z₀ᶜ can be a singleton z-fibre (would force V(w o) < b)!
    have hno_sing : ∀ o ∈ Z₀ᶜ, 2 ≤ (Finset.univ.filter fun l => V.valuation (z l - z o) < a).card := by
      intro o ho
      let Zo := Finset.univ.filter fun l => V.valuation (z l - z o) < a
      by_contra! hlt2
      change Zo.card < 2 at hlt2
      have hZo_eq : Zo = {o} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩, fun y hy =>
          Finset.card_le_one.mp (by omega) y hy o (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩)⟩
      have hwo_lt := hzFib_sum_w o
      change V.valuation (∑ l ∈ Zo, m μ l * w l) < b at hwo_lt
      rw [hZo_eq, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hwo_lt
      exact hwo_lt.ne (hwo_b o ho)
    -- Every z-fibre of o ∈ Z₀ᶜ is contained in Z₀ᶜ (which has size 3), so all 3 share ONE z-fibre!
    have hZo_sub : ∀ o ∈ Z₀ᶜ, (Finset.univ.filter fun l => V.valuation (z l - z o) < a) ⊆ Z₀ᶜ := by
      intro o ho l hl
      refine Finset.mem_compl.mpr fun hl0 => ?_
      have h1 := (Finset.mem_filter.mp hl).2
      have h2 := hZ0_lt l hl0
      have hzo_a : V.valuation (z o) = a := by
        rw [hZ0c_eq] at ho; simp only [Finset.mem_insert, Finset.mem_singleton] at ho
        rcases ho with rfl | rfl | rfl <;> assumption
      have := V.valuation.map_sub_eq_of_lt_right (x := z l) (y := z o) (h2.trans_eq hzo_a.symm)
      rw [hzo_a] at this; exact h1.ne this
    have hz_all_same : V.valuation (z o₂ - z o₁) < a ∧ V.valuation (z o₅ - z o₁) < a := by
      have hc1' := hno_sing o₁ ho₁
      have hc2' := hno_sing o₂ ho₂
      have hc5' := hno_sing o₅ ho₅
      -- Any two distinct z-fibres inside Z₀ᶜ (size 3) have disjoint union ≤ 3, impossible if both ≥ 2!
      have hsame : ∀ x ∈ Z₀ᶜ, V.valuation (z x - z o₁) < a := fun x hx => by
        by_contra hge
        have hdisj : Disjoint (Finset.univ.filter fun l => V.valuation (z l - z x) < a)
            (Finset.univ.filter fun l => V.valuation (z l - z o₁) < a) :=
          Finset.disjoint_left.mpr fun l hl1 hl2 => by
            have e1 := (Finset.mem_filter.mp hl1).2
            have e2 := (Finset.mem_filter.mp hl2).2
            rw [V.valuation.map_sub_swap (z l) (z x)] at e1
            exact hge (by simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2)
        have hle := Finset.card_le_card (Finset.union_subset (hZo_sub x hx) (hZo_sub o₁ ho₁))
        rw [Finset.card_union_of_disjoint hdisj] at hle
        have h1 := hno_sing x hx
        have hc3 : Z₀ᶜ.card = 3 := by
          rw [hZ0c_eq, Finset.card_insert_of_notMem (by simp [ho12, ho15]), Finset.card_pair ho25]
        omega
      exact ⟨hsame o₂ ho₂, hsame o₅ ho₅⟩
    -- Total z-centering gives `3 * z o₁ ≈ 0`, contradicting `V(z o₁) = a`!
    have hM_out := mass_sum_val H (show Z₀ᶜ.Nonempty from ⟨o₁, ho₁⟩)
    have hcent : (∑ l ∈ Z₀ᶜ, m μ l) * z o₁ =
        -(∑ l ∈ Z₀, m μ l * z l) - (∑ l ∈ Z₀ᶜ, m μ l * (z l - z o₁)) := by
      have htot := H.E.left.1
      rw [← Finset.sum_add_sum_compl Z₀ (fun l => m μ l * z l)] at htot
      have hdiff : ∑ l ∈ Z₀ᶜ, m μ l * (z l - z o₁) =
          (∑ l ∈ Z₀ᶜ, m μ l * z l) - (∑ l ∈ Z₀ᶜ, m μ l) * z o₁ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linear_combination hdiff + htot
    have hval := congrArg V.valuation hcent
    rw [map_mul, hM_out.2, one_mul, hzo₁] at hval
    have hlt_a : V.valuation (-(∑ l ∈ Z₀, m μ l * z l) - (∑ l ∈ Z₀ᶜ, m μ l * (z l - z o₁))) < a := by
      apply V.valuation.map_sub_lt
      · rw [V.valuation.map_neg]
        exact smallSum H.ap fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hZ0_lt l hl
      · exact smallSum H.ap fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          rw [hZ0c_eq] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · simp [H.ap]
          · exact hz_all_same.1
          · exact hz_all_same.2
    exact hlt_a.ne hval.symm
  -- Helper: every label in Z₀ has V(z l) = a, and every label in Z₀ᶜ has V(z l - z x) = a for x ∈ Z₀.
  have hZ0_za : ∀ l ∈ Z₀, V.valuation (z l) = a := fun l hl => by
    have h1 := (Finset.mem_filter.mp hl).2
    simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (h1.trans_eq hz5a.symm)).trans hz5a
  have hZ0_gap : ∀ x ∈ Z₀, ∀ y ∈ Z₀ᶜ, V.valuation (z x - z y) = a := fun x hx y hy => by
    have hx5 := (Finset.mem_filter.mp hx).2
    have hy5 : V.valuation (z y - z 5) = a := (V.valuation.map_sub_le (gz y) (gz 5)).antisymm
      (le_of_not_gt fun hlt => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    rw [show z x - z y = (z x - z 5) - (z y - z 5) by ring,
      V.valuation.map_sub_eq_of_lt_right (hx5.trans_eq hy5.symm), hy5]
  -- Helper: at most one w-fibre of U₁ can be unmatched by U₁ᶜ (works for ALL μ ≠ 1/4!).
  have hat_most_one_unm : ∀ (x y t : I), U₁ = {x, y, t} → x ≠ y → x ≠ t → y ≠ t →
      (∀ l ∉ U₁, V.valuation (w x - w l) = b) →
      (∀ l ∉ U₁, V.valuation (w y - w l) = b) → False := by
    intro x y t hUeq hxy hxt hyt hunm_x hunm_y
    have hxU : x ∈ U₁ := by rw [hUeq]; simp
    have hyU : y ∈ U₁ := by rw [hUeq]; simp
    have hTx := light_active_cancelling_triple M H hne gz gw hU₁ hUeq hxy hxt hyt
    obtain ⟨gx, gy, _, px, py, _, lam', v', hgx_e, hgy_e, _, _, _, _, _, _, _, _, _, _, hlam'n,
      hpx_e, hpy_e, _, hpx_r, hpy_r, _, _, _, hdist'⟩ := hTx.triple_z_forces_prop_ne_quarter hne
    have hAx := hA_match hUeq hxy hxt hyt
    have hAy := hA_match (hUeq.trans triple_rot1) hyt hxy.symm hxt.symm
    -- W_x = {x}, W_y = {y}!
    have hWx_eq : (Finset.univ.filter fun l => V.valuation (w l - w x) < b) = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩,
        fun l hl => by
          by_contra hlx
          by_cases hlU : l ∈ U₁
          · exact (Finset.mem_filter.mp hl).2.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hlU hxU hlx)
          · have := hunm_x l hlU; rw [V.valuation.map_sub_swap] at this
            exact (Finset.mem_filter.mp hl).2.ne this⟩
    have hWy_eq : (Finset.univ.filter fun l => V.valuation (w l - w y) < b) = {y} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩,
        fun l hl => by
          by_contra hly
          by_cases hlU : l ∈ U₁
          · exact (Finset.mem_filter.mp hl).2.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hlU hyU hly)
          · have := hunm_y l hlU; rw [V.valuation.map_sub_swap] at this
            exact (Finset.mem_filter.mp hl).2.ne this⟩
    have hx_cl : V.valuation (z x - CancellingTriple.zNet μ u z x y t) < a := by
      have : m μ x * (z x - CancellingTriple.zNet μ u z x y t) =
          A_sum x - m μ x * CancellingTriple.zNet μ u z x y t := by
        dsimp only [A_sum]; rw [hWx_eq, Finset.sum_singleton]; ring
      have hv := congrArg V.valuation this
      rw [map_mul, mval H.hv H.hm, one_mul] at hv
      rwa [hv]
    have hy_cl : V.valuation (z y - CancellingTriple.zNet μ u z y t x) < a := by
      have : m μ y * (z y - CancellingTriple.zNet μ u z y t x) =
          A_sum y - m μ y * CancellingTriple.zNet μ u z y t x := by
        dsimp only [A_sum]; rw [hWy_eq, Finset.sum_singleton]; ring
      have hv := congrArg V.valuation this
      rw [map_mul, mval H.hv H.hm, one_mul] at hv
      rwa [hv]
    have hdiff_net : V.valuation (CancellingTriple.zNet μ u z x y t - CancellingTriple.zNet μ u z y t x) < a := by
      have hrew : CancellingTriple.zNet μ u z x y t - CancellingTriple.zNet μ u z y t x =
          -(z x - CancellingTriple.zNet μ u z x y t) + (z x - z y) + (z y - CancellingTriple.zNet μ u z y t x) := by ring
      rw [hrew]
      exact V.valuation.map_add_lt
        (V.valuation.map_add_lt (by rwa [V.valuation.map_neg]) ((hU₁.close hxU hyU).trans_lt hδa)) hy_cl
    -- Thus residue V gx = residue V gy!
    have hxy_zval : V.valuation (u t x ^ 3 * (z t - z x)) = a := by
      have htx : t ≠ x := hxt.symm
      have htU : t ∈ U₁ := by rw [hUeq]; simp
      have hwt : V.valuation (w t - w x) = b := light_no_duplicate_in_active M H hne gz gw hU₁ htU hxU htx
      have hut : V.valuation (u t x) = d := (M.w_force_eq_peak_of_z_le_delta H hwt (hU₁.close htU hxU)).1
      have hmet := Cancellation.metric H.E V htx
      rw [hut, hwt] at hmet
      rw [map_mul, map_pow, hut, ← hdb_eq, eq_div_iff H.bp.ne']
      calc d ^ 3 * V.valuation (z t - z x) * b
          = d * (d ^ 2 * V.valuation (z t - z x) * b) := by
            rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
        _ = d := by rw [hmet, mul_one]
    have hgx_gy : residue V gx = residue V gy := by
      apply sub_eq_zero.mp
      rw [← map_sub, res_zero]
      change V.valuation ((gx : K) - (gy : K)) < 1
      rw [hgx_e, hgy_e, ← sub_div, V.valuation.map_div, hxy_zval, div_lt_one₀ H.ap]
      exact hdiff_net
    -- Substitute into `hpx_e`, `hpy_e` -> `v' / mass x = 1 / mass y`, contradicting `hdist'.1`!
    have hmx_ne : (mass μ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos_of_pos H.hm x).ne'
    have hmy_ne : (mass μ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos_of_pos H.hm y).ne'
    have hbm_eq : baseMap H.hv (v' / (mass μ x : ℂ)) = baseMap H.hv (1 / (mass μ y : ℂ)) := by
      rw [map_div₀, map_div₀, map_one]
      have h1 : baseMap H.hv v' * (baseMap H.hv (mass μ y : ℂ) * residue V gy) =
          1 * (baseMap H.hv (mass μ x : ℂ) * residue V gx) := by
        rw [hpx_e, hpy_e, hpx_r, hpy_r]; ring
      rw [hgx_gy] at h1
      have hgy_nz : residue V gy ≠ 0 := by
        intro h0; rw [h0, mul_zero, hpy_r, mul_one] at hpy_e; exact hlam'n hpy_e.symm
      have h2 : baseMap H.hv v' * baseMap H.hv (mass μ y : ℂ) = baseMap H.hv (mass μ x : ℂ) :=
        mul_right_cancel₀ hgy_nz (by linear_combination h1)
      have hmx' : baseMap H.hv (mass μ x : ℂ) ≠ 0 := (map_ne_zero (baseMap H.hv)).mpr hmx_ne
      have hmy' : baseMap H.hv (mass μ y : ℂ) ≠ 0 := (map_ne_zero (baseMap H.hv)).mpr hmy_ne
      field_simp [hmx', hmy']; linear_combination h2
    exact hdist'.1 ((baseMap H.hv).injective hbm_eq)
  exact ⟨α, ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
    h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
    hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
    hzNet_vals.2.2, hreal_prop,
    hw_ratio_lt, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩⟩

/-! ### Part 2: Case `k = 3` (`Z₀ = U₁`, `Z₀ᶜ = {o₁, o₂, o₃}`) -/

private lemma collinear_k3 {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (hk3 : (mainZClass z V a).card = 3) : False := by
    rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
      h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
      hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
      hzNet5_val, hreal_prop,
      hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
    let A_sum : I → K := fun p =>
      ∑ l ∈ Finset.univ.filter (fun l => V.valuation (w l - w p) < b), m μ l * z l
    set Z₀ := mainZClass z V a
    have hZ0_eq : Z₀ = U₁ := (Finset.eq_of_subset_of_card_le hU1_Z0 (by omega)).symm
    have ⟨hwU_b, hwU_no_opp⟩ := hk3_w_props hZ0_eq
    have hZ0c_card : Z₀ᶜ.card = 3 := card_compl_of_card hk3
    -- First show ALL 3 outsiders in Z₀ᶜ share ONE z-fibre!
    have hall_same_z : ∀ x ∈ Z₀ᶜ, ∀ y ∈ Z₀ᶜ, V.valuation (z x - z y) < a := by
      -- If some singleton z-fibre {s} exists in Z₀ᶜ, then V(w s) < b, so s misses all w-fibres of U₁;
      -- the other two {t₁, t₂} either are singletons (both V(w) < b, leaving all 3 U₁ unmatched)
      -- or share a z-fibre (w t₁ + w t₂ ≈ 0, matching at most 1 w-fibre of U₁ by hwU_no_opp),
      -- contradicting hat_most_one_unm!
      have hno_sing : ∀ s ∈ Z₀ᶜ, 2 ≤ (Finset.univ.filter fun l => V.valuation (z l - z s) < a).card := by
        intro s hs
        by_contra! hlt2
        let Zs := Finset.univ.filter fun l => V.valuation (z l - z s) < a
        change Zs.card < 2 at hlt2
        have hZs_eq : Zs = {s} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩, fun y hy =>
            Finset.card_le_one.mp (by omega) y hy s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩)⟩
        have hws_lt : V.valuation (w s) < b := by
          have hw := hzFib_sum_w s
          change V.valuation (∑ l ∈ Zs, m μ l * w l) < b at hw
          rwa [hZs_eq, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw
        have hrest_card : (Z₀ᶜ.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, hZ0c_card]
        obtain ⟨t₁, t₂, ht12, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
        have ht1c : t₁ ∈ Z₀ᶜ := Finset.mem_of_mem_erase (by rw [hrest_eq]; simp)
        have ht2c : t₂ ∈ Z₀ᶜ := Finset.mem_of_mem_erase (by rw [hrest_eq]; simp)
        have hst1 : s ≠ t₁ := (Finset.mem_erase.mp (by rw [hrest_eq]; simp)).1.symm
        have hst2 : s ≠ t₂ := (Finset.mem_erase.mp (by rw [hrest_eq]; simp)).1.symm
        have hZ0c_3 : Z₀ᶜ = {s, t₁, t₂} := by
          rw [← Finset.insert_erase hs, hrest_eq]
        have hnot_match_s : ∀ r ∈ U₁, V.valuation (w r - w s) = b := fun r hr => by
          rw [V.valuation.map_sub_eq_of_lt_left (hws_lt.trans_eq (hwU_b r hr).symm), hwU_b r hr]
        -- Helper: at most 1 element of U₁ is w-matched by {t₁, t₂}!
        have hmatch_le1 : ∀ r ∈ U₁, ∀ r' ∈ U₁, r ≠ r' →
            (∃ t ∈ ({t₁, t₂} : Finset I), V.valuation (w r - w t) < b) →
            (∃ t ∈ ({t₁, t₂} : Finset I), V.valuation (w r' - w t) < b) → False := by
          intro r hr r' hr' hrr' ⟨ta, hta, hwa⟩ ⟨tb, htb, hwb⟩
          have htab : ta ≠ tb := fun e => by
            subst e
            rw [V.valuation.map_sub_swap (w r') (w ta)] at hwb
            exact (V.valuation.map_add_lt hwa hwb).ne (by
              rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hr hr' hrr')
          have hta_w : V.valuation (w ta) = b := by
            rw [V.valuation.map_sub_swap] at hwa
            simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwa.trans_eq (hwU_b r hr).symm)).trans (hwU_b r hr)
          have htb_w : V.valuation (w tb) = b := by
            rw [V.valuation.map_sub_swap] at hwb
            simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwb.trans_eq (hwU_b r' hr').symm)).trans (hwU_b r' hr')
          -- Since V(w ta) = b, ta cannot be a singleton z-fibre! And ta ∉ Z₀ and ta ∉ Zs = {s}, so z-fibre(ta) = {t₁, t₂}!
          have hZt_sub : (Finset.univ.filter fun l => V.valuation (z l - z ta) < a) ⊆ {t₁, t₂} := by
            intro l hl
            have h1 := (Finset.mem_filter.mp hl).2
            have hl_notZ0 : l ∉ Z₀ := fun hl0 => by
              have hta_c : ta ∈ Z₀ᶜ := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hta
                rcases hta with rfl | rfl <;> assumption
              exact h1.ne (hZ0_gap l hl0 ta hta_c)
            have hl_nes : l ≠ s := fun e => by
              subst e
              have hta_s : ta ∈ Zs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [V.valuation.map_sub_swap]⟩
              rw [hZs_eq, Finset.mem_singleton] at hta_s
              simp only [Finset.mem_insert, Finset.mem_singleton] at hta
              rcases hta with rfl | rfl
              · exact hst1 hta_s.symm
              · exact hst2 hta_s.symm
            have hl_c : l ∈ Z₀ᶜ := Finset.mem_compl.mpr hl_notZ0
            rw [hZ0c_3] at hl_c; simp only [Finset.mem_insert, Finset.mem_singleton] at hl_c ⊢
            rcases hl_c with rfl | rfl | rfl
            · exact (hl_nes rfl).elim
            · exact .inl rfl
            · exact .inr rfl
          have hZt_eq : (Finset.univ.filter fun l => V.valuation (z l - z ta) < a) = {ta, tb} := by
            have hpair : ({ta, tb} : Finset I) = {t₁, t₂} := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hta htb
              rcases hta with rfl | rfl <;> rcases htb with rfl | rfl
              · exact (htab rfl).elim
              · rfl
              · exact Finset.pair_comm _ _
              · exact (htab rfl).elim
            rw [hpair]
            apply Finset.Subset.antisymm hZt_sub
            intro l hl
            have hta_in : ta ∈ Finset.univ.filter (fun l => V.valuation (z l - z ta) < a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap]⟩
            by_contra hnot
            have hsing : (Finset.univ.filter fun l => V.valuation (z l - z ta) < a) = {ta} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨hta_in, fun y hy => by
                have hy' := hZt_sub hy
                rw [← hpair] at hy' hl
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hl
                rcases hy' with rfl | rfl
                · rfl
                · rcases hl with rfl | rfl
                  · exact (hnot hta_in).elim
                  · exact (hnot hy).elim⟩
            have hw := hzFib_sum_w ta
            rw [hsing, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw
            exact hw.ne hta_w
          -- Now hzFib_sum_w ta gives w ta + w tb < b (since both ta, tb ≠ 5)!
          have hta5 : ta ≠ 5 := fun e => by
            have hta_c : ta ∈ Z₀ᶜ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hta
              rcases hta with rfl | rfl <;> assumption
            exact (Finset.mem_compl.mp hta_c) (e ▸ hU1_Z0 h5U)
          have htb5 : tb ≠ 5 := fun e => by
            have htb_c : tb ∈ Z₀ᶜ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at htb
              rcases htb with rfl | rfl <;> assumption
            exact (Finset.mem_compl.mp htb_c) (e ▸ hU1_Z0 h5U)
          have hw_ab : V.valuation (w ta + w tb) < b := by
            have hw := hzFib_sum_w ta
            rw [hZt_eq, Finset.sum_pair htab, mass_eq_one_m hta5, mass_eq_one_m htb5, one_mul, one_mul] at hw
            exact hw
          have hw_rr' : V.valuation (w r + w r') < b := by
            rw [show w r + w r' = (w r - w ta) + (w r' - w tb) + (w ta + w tb) by ring]
            exact V.valuation.map_add_lt (V.valuation.map_add_lt hwa hwb) hw_ab
          exact hw_rr'.ne (hwU_no_opp r hr r' hr' hrr')
        -- Now by pigeonhole among {r₁, r₂, 5}, at least two are unmatched by U₁ᶜ = Z₀ᶜ!
        have hunm_of_no : ∀ r ∈ U₁, (¬ ∃ t ∈ ({t₁, t₂} : Finset I), V.valuation (w r - w t) < b) →
            ∀ l ∉ U₁, V.valuation (w r - w l) = b := fun r hr hno l hl => by
          have hl' : l ∈ Z₀ᶜ := Finset.mem_compl.mpr (hZ0_eq.symm ▸ hl)
          rw [hZ0c_3] at hl'; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
          rcases hl' with h | h | h
          · rw [h]; exact hnot_match_s r hr
          · rw [h]; exact (V.valuation.map_sub_le (gw r) (gw t₁)).antisymm
              (le_of_not_gt fun hlt => hno ⟨t₁, by simp, hlt⟩)
          · rw [h]; exact (V.valuation.map_sub_le (gw r) (gw t₂)).antisymm
              (le_of_not_gt fun hlt => hno ⟨t₂, by simp, hlt⟩)
        by_cases hm1 : ∃ t ∈ ({t₁, t₂} : Finset I), V.valuation (w r₁ - w t) < b
        · exact hat_most_one_unm r₂ 5 r₁ (hU1_eq.trans triple_rot1)
            h25 h12.symm h15.symm
            (hunm_of_no r₂ hr2U fun hm2 => hmatch_le1 r₁ hr1U r₂ hr2U h12 hm1 hm2)
            (hunm_of_no 5 h5U fun hm5 => hmatch_le1 r₁ hr1U 5 h5U h15 hm1 hm5)
        · by_cases hm2 : ∃ t ∈ ({t₁, t₂} : Finset I), V.valuation (w r₂ - w t) < b
          · exact hat_most_one_unm r₁ 5 r₂ (hU1_eq.trans triple_swap23)
              h15 h12 h25.symm
              (hunm_of_no r₁ hr1U hm1)
              (hunm_of_no 5 h5U fun hm5 => hmatch_le1 r₂ hr2U 5 h5U h25 hm2 hm5)
          · exact hat_most_one_unm r₁ r₂ 5 hU1_eq h12 h15 h25
              (hunm_of_no r₁ hr1U hm1) (hunm_of_no r₂ hr2U hm2)
      -- Now every z-fibre in Z₀ᶜ has card ≥ 2 and lies inside Z₀ᶜ (card 3), so all share one z-fibre!
      intro x hx y hy
      by_contra hge
      have hsub : ∀ p ∈ Z₀ᶜ, (Finset.univ.filter fun l => V.valuation (z l - z p) < a) ⊆ Z₀ᶜ := by
        intro p hp l hl
        exact Finset.mem_compl.mpr fun hl0 => (Finset.mem_filter.mp hl).2.ne (hZ0_gap l hl0 p hp)
      have hdisj : Disjoint (Finset.univ.filter fun l => V.valuation (z l - z x) < a)
          (Finset.univ.filter fun l => V.valuation (z l - z y) < a) :=
        Finset.disjoint_left.mpr fun l hl1 hl2 => by
          have e1 := (Finset.mem_filter.mp hl1).2
          have e2 := (Finset.mem_filter.mp hl2).2
          rw [V.valuation.map_sub_swap (z l) (z x)] at e1
          exact hge (by simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2)
      have hle := Finset.card_le_card (Finset.union_subset (hsub x hx) (hsub y hy))
      rw [Finset.card_union_of_disjoint hdisj, hZ0c_card] at hle
      have h1 := hno_sing x hx
      have h2 := hno_sing y hy
      omega
    -- All 3 outsiders in Z₀ᶜ share one z-fibre with V(z o) = a!
    obtain ⟨o₁, o₂, o₃, ho12, ho13, ho23, hZ0c_eq⟩ := Finset.card_eq_three.mp hZ0c_card
    have ho1c : o₁ ∈ Z₀ᶜ := by rw [hZ0c_eq]; simp
    have ho2c : o₂ ∈ Z₀ᶜ := by rw [hZ0c_eq]; simp
    have ho3c : o₃ ∈ Z₀ᶜ := by rw [hZ0c_eq]; simp
    have hzo_a : ∀ o ∈ Z₀ᶜ, V.valuation (z o) = a := by
      -- Total z-centering: `(∑ Z₀ᶜ m) * z o₁ + (∑ Z₀ m) * z 5 ≈ 0`!
      have hM_out := mass_sum_val H (show Z₀ᶜ.Nonempty from ⟨o₁, ho1c⟩)
      have hM_in := mass_sum_val H (show Z₀.Nonempty from ⟨5, hU1_Z0 h5U⟩)
      have hcent : (∑ l ∈ Z₀ᶜ, m μ l) * z o₁ + (∑ l ∈ Z₀, m μ l) * z 5 =
          -(∑ l ∈ Z₀ᶜ, m μ l * (z l - z o₁)) - (∑ l ∈ Z₀, m μ l * (z l - z 5)) := by
        have htot := H.E.left.1
        rw [← Finset.sum_add_sum_compl Z₀ (fun l => m μ l * z l)] at htot
        have d1 : ∑ l ∈ Z₀ᶜ, m μ l * (z l - z o₁) = (∑ l ∈ Z₀ᶜ, m μ l * z l) - (∑ l ∈ Z₀ᶜ, m μ l) * z o₁ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have d2 : ∑ l ∈ Z₀, m μ l * (z l - z 5) = (∑ l ∈ Z₀, m μ l * z l) - (∑ l ∈ Z₀, m μ l) * z 5 := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        linear_combination htot + d1 + d2
      have hlt : V.valuation ((∑ l ∈ Z₀ᶜ, m μ l) * z o₁ + (∑ l ∈ Z₀, m μ l) * z 5) < a := by
        rw [hcent]
        apply V.valuation.map_sub_lt
        · rw [V.valuation.map_neg]
          exact smallSum H.ap fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact hall_same_z l hl o₁ ho1c
        · exact smallSum H.ap fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
      have hzo1_a : V.valuation (z o₁) = a := by
        have h2 : V.valuation ((∑ l ∈ Z₀, m μ l) * z 5) = a := by rw [map_mul, hM_in.2, one_mul, hz5a]
        have h1 := V.valuation.map_sub_eq_of_lt_right (hlt.trans_eq h2.symm)
        rw [add_sub_cancel_right, map_mul, hM_out.2, one_mul, h2] at h1
        exact h1
      intro o ho
      simpa only [sub_add_cancel] using
        (V.valuation.map_add_eq_of_lt_right ((hall_same_z o ho o₁ ho1c).trans_eq hzo1_a.symm)).trans hzo1_a
    -- Every o ∈ Z₀ᶜ must lie in a w-fibre of U₁ (else W_o ⊆ Z₀ᶜ gives V(A_sum o) = a, contradicting hA_out!).
    have ho_in_U1w : ∀ o ∈ Z₀ᶜ, ∃ r ∈ U₁, V.valuation (w o - w r) < b := by
      intro o ho
      by_contra! hall
      have hsep : ∀ r ∈ U₁, V.valuation (w o - w r) = b := fun r hr =>
        (V.valuation.map_sub_le (gw o) (gw r)).antisymm (hall r hr)
      have hlt := hA_out o hsep
      let Wo := Finset.univ.filter fun l => V.valuation (w l - w o) < b
      have hWo_sub : Wo ⊆ Z₀ᶜ := fun l hl => Finset.mem_compl.mpr fun hl0 => by
        have h1 := (Finset.mem_filter.mp hl).2
        rw [V.valuation.map_sub_swap] at h1
        exact h1.ne (hsep l (hZ0_eq ▸ hl0))
      have hWo_ne : Wo.Nonempty := ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩⟩
      have hM_Wo := mass_sum_val H hWo_ne
      have hrew : (∑ l ∈ Wo, m μ l) * z o = A_sum o - ∑ l ∈ Wo, m μ l * (z l - z o) := by
        have hA_eq : A_sum o = ∑ l ∈ Wo, m μ l * z l := rfl
        have : ∑ l ∈ Wo, m μ l * (z l - z o) = (∑ l ∈ Wo, m μ l * z l) - (∑ l ∈ Wo, m μ l) * z o := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hA_eq]; linear_combination this
      have hval := congrArg V.valuation hrew
      rw [map_mul, hM_Wo.2, one_mul, hzo_a o ho] at hval
      have hsm : V.valuation (A_sum o - ∑ l ∈ Wo, m μ l * (z l - z o)) < a :=
        V.valuation.map_sub_lt hlt (smallSum H.ap fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hall_same_z l (hWo_sub hl) o ho)
      exact hsm.ne hval.symm
    obtain ⟨f₁, hf1U, hwf1⟩ := ho_in_U1w o₁ ho1c
    obtain ⟨f₂, hf2U, hwf2⟩ := ho_in_U1w o₂ ho2c
    obtain ⟨f₃, hf3U, hwf3⟩ := ho_in_U1w o₃ ho3c
    -- They cannot all be distinct (would force w r₁ + w r₂ + w 5 ≈ 0, contradicting w r₁ + w r₂ + μ w 5 ≈ 0!).
    have hnot_all_dist : ¬(f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃) := by
      rintro ⟨hf12, hf13, hf23⟩
      have hU_f : U₁ = {f₁, f₂, f₃} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hf12, hf13]), Finset.card_pair hf23, hc1])).symm
      have ho5_ne : ∀ o ∈ Z₀ᶜ, o ≠ 5 := fun o ho e => (Finset.mem_compl.mp ho) (e ▸ hU1_Z0 h5U)
      have hZ0c_fib : (Finset.univ.filter fun l => V.valuation (z l - z o₁) < a) = Z₀ᶜ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => Finset.mem_compl.mpr fun hl0 => h.ne (hZ0_gap l hl0 o₁ ho1c),
               fun hl => hall_same_z l hl o₁ ho1c⟩
      have hw_out : V.valuation (w o₁ + w o₂ + w o₃) < b := by
        have h := hzFib_sum_w o₁
        rw [hZ0c_fib, hZ0c_eq, Finset.sum_insert (by simp [ho12, ho13]), Finset.sum_pair ho23,
          mass_eq_one_m (ho5_ne o₁ ho1c), mass_eq_one_m (ho5_ne o₂ ho2c),
          mass_eq_one_m (ho5_ne o₃ ho3c), one_mul, one_mul, one_mul] at h
        simpa only [add_assoc] using h
      have hw_sum_U : V.valuation (w r₁ + w r₂ + w 5) < b := by
        have hsum_eq : w f₁ + w f₂ + w f₃ = w r₁ + w r₂ + w 5 := by
          have : ∑ r ∈ U₁, w r = w f₁ + w f₂ + w f₃ := by
            rw [hU_f, Finset.sum_insert (by simp [hf12, hf13]), Finset.sum_pair hf23]; ring
          rw [← this, hU1_eq, Finset.sum_insert (by simp [h12, h15]), Finset.sum_pair h25]; ring
        rw [← hsum_eq, show w f₁ + w f₂ + w f₃ = (w o₁ + w o₂ + w o₃) - (w o₁ - w f₁) -
            (w o₂ - w f₂) - (w o₃ - w f₃) by ring]
        exact V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt hw_out hwf1) hwf2) hwf3
      have hw_U1 : V.valuation (w r₁ + w r₂ + m μ 5 * w 5) < b := by
        have h := hzFib_sum_w 5
        change V.valuation (∑ l ∈ Z₀, m μ l * w l) < b at h
        rw [hZ0_eq, hU1_eq, Finset.sum_insert (by simp [h12, h15]), Finset.sum_pair h25,
          mass_eq_one_m h15, mass_eq_one_m h25, one_mul, one_mul] at h
        simpa only [add_assoc] using h
      have hdiff : realK (1 - μ) * w 5 = (w r₁ + w r₂ + w 5) - (w r₁ + w r₂ + m μ 5 * w 5) := by
        rw [← real_mass μ 5, hm_five, map_sub, map_one]; ring
      have hlt := V.valuation.map_sub_lt hw_sum_U hw_U1
      rw [← hdiff, map_mul, realK_val H (by linarith),
        one_mul, hwU_b 5 h5U] at hlt
      exact lt_irrefl b hlt
    -- They cannot all be equal (would leave 2 of U₁ unmatched, contradicting hat_most_one_unm!).
    have hnot_all_eq : ¬(f₁ = f₂ ∧ f₁ = f₃) := by
      rintro ⟨hf12, hf13⟩
      have hother_unm : ∀ r ∈ U₁, r ≠ f₁ → ∀ l ∉ U₁, V.valuation (w r - w l) = b := by
        intro r hr hrf l hl
        have hl' : l ∈ Z₀ᶜ := Finset.mem_compl.mpr (hZ0_eq.symm ▸ hl)
        have hwl_f1 : V.valuation (w l - w f₁) < b := by
          rw [hZ0c_eq] at hl'; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
          rcases hl' with rfl | rfl | rfl
          · exact hwf1
          · rwa [← hf12] at hwf2
          · rwa [← hf13] at hwf3
        have hrf_b := light_no_duplicate_in_active M H hne gz gw hU₁ hr hf1U hrf
        rw [show w r - w l = (w r - w f₁) - (w l - w f₁) by ring,
          V.valuation.map_sub_eq_of_lt_left (hwl_f1.trans_eq hrf_b.symm), hrf_b]
      rw [hU1_eq] at hf1U; simp only [Finset.mem_insert, Finset.mem_singleton] at hf1U
      rcases hf1U with h | h | h
      · exact hat_most_one_unm r₂ 5 f₁ ((h ▸ hU1_eq).trans triple_rot1)
          h25 (h ▸ h12.symm) (h ▸ h15.symm) (hother_unm r₂ hr2U (h ▸ h12.symm)) (hother_unm 5 h5U (h ▸ h15.symm))
      · exact hat_most_one_unm r₁ 5 f₁ ((h ▸ hU1_eq).trans triple_swap23)
          h15 (h ▸ h12) (h ▸ h25.symm) (hother_unm r₁ hr1U (h ▸ h12)) (hother_unm 5 h5U (h ▸ h25.symm))
      · exact hat_most_one_unm r₁ r₂ f₁ (h ▸ hU1_eq) h12 (h ▸ h15) (h ▸ h25)
          (hother_unm r₁ hr1U (h ▸ h15)) (hother_unm r₂ hr2U (h ▸ h25))
    -- Therefore {o₁, o₂, o₃} forms a double {d₁, d₂} in W_h and a single {g} in W_v (h, v ∈ U₁, h ≠ v)!
    have hex_dg : ∃ (d₁ d₂ g h v : I),
        Z₀ᶜ = {d₁, d₂, g} ∧ d₁ ≠ d₂ ∧ d₁ ≠ g ∧ d₂ ≠ g ∧
        h ∈ U₁ ∧ v ∈ U₁ ∧ h ≠ v ∧
        V.valuation (w d₁ - w h) < b ∧ V.valuation (w d₂ - w h) < b ∧
        V.valuation (w g - w v) < b := by
      by_cases e12 : f₁ = f₂
      · have e13 : f₁ ≠ f₃ := fun h => hnot_all_eq ⟨e12, h⟩
        exact ⟨o₁, o₂, o₃, f₁, f₃, hZ0c_eq, ho12, ho13, ho23, hf1U, hf3U, e13, hwf1, e12 ▸ hwf2, hwf3⟩
      · by_cases e13 : f₁ = f₃
        · exact ⟨o₁, o₃, o₂, f₁, f₂, hZ0c_eq.trans triple_swap23, ho13, ho12, ho23.symm,
            hf1U, hf2U, e12, hwf1, e13 ▸ hwf3, hwf2⟩
        · have e23 : f₂ = f₃ := by
            by_contra hne23; exact hnot_all_dist ⟨e12, e13, hne23⟩
          exact ⟨o₂, o₃, o₁, f₂, f₁, hZ0c_eq.trans triple_rot1, ho23, ho12.symm, ho13.symm,
            hf2U, hf1U, Ne.symm e12, hwf2, e23 ▸ hwf3, hwf1⟩
    obtain ⟨d₁, d₂, g, h, v, hZ0c_dg, hd12, hd1g, hd2g, hhU, hvU, hhv, hwd1h, hwd2h, hwgv⟩ := hex_dg
    have hd1c : d₁ ∈ Z₀ᶜ := by rw [hZ0c_dg]; simp
    have hd2c : d₂ ∈ Z₀ᶜ := by rw [hZ0c_dg]; simp
    have hgc : g ∈ Z₀ᶜ := by rw [hZ0c_dg]; simp
    -- Pick the 3rd vertex u₀ of U₁.
    have hex_u0 : ∃ u₀ ∈ U₁, U₁ = {h, v, u₀} ∧ h ≠ u₀ ∧ v ≠ u₀ := by
      have hc' : ((U₁.erase h).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hhv.symm, hvU⟩),
          Finset.card_erase_of_mem hhU, hc1]
      obtain ⟨u₀, hu0_eq⟩ := Finset.card_eq_one.mp hc'
      have hu0_mem : u₀ ∈ (U₁.erase h).erase v := by rw [hu0_eq]; simp
      have hu0v : u₀ ≠ v := (Finset.mem_erase.mp hu0_mem).1
      have hu0h : u₀ ≠ h := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu0_mem)).1
      have hu0U : u₀ ∈ U₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu0_mem)
      refine ⟨u₀, hu0U, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, hu0h.symm, hu0v.symm⟩
      · intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hhv, hu0h.symm]), Finset.card_pair hu0v.symm, hc1]
    obtain ⟨u₀, hu0U, hU1_hvu, hhu0, hvu0⟩ := hex_u0
    -- Basic w-gaps and z-gaps for {d₁, d₂, g} vs {h, v, u₀}.
    have hwg_b : V.valuation (w g) = b := by
      simpa only [sub_add_cancel] using
        (V.valuation.map_add_eq_of_lt_right (hwgv.trans_eq (hwU_b v hvU).symm)).trans (hwU_b v hvU)
    have hwd1_b : V.valuation (w d₁) = b := by
      simpa only [sub_add_cancel] using
        (V.valuation.map_add_eq_of_lt_right (hwd1h.trans_eq (hwU_b h hhU).symm)).trans (hwU_b h hhU)
    have hwd2_b : V.valuation (w d₂) = b := by
      simpa only [sub_add_cancel] using
        (V.valuation.map_add_eq_of_lt_right (hwd2h.trans_eq (hwU_b h hhU).symm)).trans (hwU_b h hhU)
    have hwhv : V.valuation (w h - w v) = b := light_no_duplicate_in_active M H hne gz gw hU₁ hhU hvU hhv
    have hwd12_lt : V.valuation (w d₁ - w d₂) < b := by
      rw [show w d₁ - w d₂ = (w d₁ - w h) - (w d₂ - w h) by ring]
      exact V.valuation.map_sub_lt hwd1h hwd2h
    have hwd1g : V.valuation (w d₁ - w g) = b := by
      rw [show w d₁ - w g = (w d₁ - w h) + (w h - w v) - (w g - w v) by ring]
      have h1 : V.valuation ((w d₁ - w h) + (w h - w v)) = b := by
        rw [V.valuation.map_add_eq_of_lt_right (hwd1h.trans_eq hwhv.symm), hwhv]
      rw [V.valuation.map_sub_eq_of_lt_left (hwgv.trans_eq h1.symm), h1]
    have hwd2g : V.valuation (w d₂ - w g) = b := by
      rw [show w d₂ - w g = (w d₂ - w h) + (w h - w v) - (w g - w v) by ring]
      have h1 : V.valuation ((w d₂ - w h) + (w h - w v)) = b := by
        rw [V.valuation.map_add_eq_of_lt_right (hwd2h.trans_eq hwhv.symm), hwhv]
      rw [V.valuation.map_sub_eq_of_lt_left (hwgv.trans_eq h1.symm), h1]
    have hw_sep_cross : ∀ x ∈ Z₀ᶜ, ∀ r ∈ U₁,
        (x = d₁ ∨ x = d₂ → r ≠ h) → (x = g → r ≠ v) → V.valuation (w x - w r) = b := by
      intro x hx r hr h1 h2
      rw [hZ0c_dg] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx' | hx' | hx'
      · have hhr := light_no_duplicate_in_active M H hne gz gw hU₁ hhU hr (h1 (.inl hx')).symm
        rw [hx', show w d₁ - w r = (w d₁ - w h) + (w h - w r) by ring,
          V.valuation.map_add_eq_of_lt_right (hwd1h.trans_eq hhr.symm), hhr]
      · have hhr := light_no_duplicate_in_active M H hne gz gw hU₁ hhU hr (h1 (.inr hx')).symm
        rw [hx', show w d₂ - w r = (w d₂ - w h) + (w h - w r) by ring,
          V.valuation.map_add_eq_of_lt_right (hwd2h.trans_eq hhr.symm), hhr]
      · have hvr := light_no_duplicate_in_active M H hne gz gw hU₁ hvU hr (h2 hx').symm
        rw [hx', show w g - w r = (w g - w v) + (w v - w r) by ring,
          V.valuation.map_add_eq_of_lt_right (hwgv.trans_eq hvr.symm), hvr]
    have hnotU : ∀ x ∈ Z₀ᶜ, x ∉ U₁ := fun x hx h => (Finset.mem_compl.mp hx) (hU1_Z0 h)
    have hne_cU : ∀ x ∈ Z₀ᶜ, ∀ r ∈ U₁, x ≠ r := fun x hx r hr e => hnotU x hx (e ▸ hr)
    -- Step 2a: Horizontal duplicate domination on (d₁, d₂, h) -> V(u d₁ h) ≤ 1 ∧ V(u d₂ h) ≤ 1!
    have hhoriz_le : V.valuation (u d₁ h) ≤ 1 ∧ V.valuation (u d₂ h) ≤ 1 := by
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have hnet_h : V.valuation (CancellingTriple.zNet μ u z h v u₀) = a := by
        have hTh := light_active_cancelling_triple M H hne gz gw hU₁ hU1_hvu hhv hhu0 hvu0
        have hwvu := light_no_duplicate_in_active M H hne gz gw hU₁ hvU hu0U hvu0
        have huvu : V.valuation (u v u₀) = d := (M.w_force_eq_peak_of_z_le_delta H hwvu (hU₁.close hvU hu0U)).1
        have hmet := Cancellation.metric H.E V hvu0
        rw [huvu, hwvu] at hmet
        have hZ_eq : V.valuation (u v u₀) ^ 3 * V.valuation (z v - z u₀) = a := by
          rw [huvu, ← hdb_eq, eq_div_iff H.bp.ne']
          calc d ^ 3 * V.valuation (z v - z u₀) * b
              = d * (d ^ 2 * V.valuation (z v - z u₀) * b) := by
                rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
            _ = d := by rw [hmet, mul_one]
        exact (hTh.triple_z_noncancel_ne_quarter hne).1.trans hZ_eq
      have hrow_h : V.valuation (m μ d₁ * force u z h d₁ + m μ d₂ * force u z h d₂) ≤ a := by
        have htot := L.row h
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z h l)] at htot
        have hU_s : ∑ l ∈ U₁, m μ l * force u z h l = CancellingTriple.zNet μ u z h v u₀ := by
          rw [hU1_hvu, Finset.sum_insert (by simp [hhv, hhu0]), Finset.sum_pair hvu0]
          unfold CancellingTriple.zNet; simp [force]
        have hUc_s : ∑ l ∈ U₁ᶜ, m μ l * force u z h l =
            m μ d₁ * force u z h d₁ + m μ d₂ * force u z h d₂ + m μ g * force u z h g := by
          rw [show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq], hZ0c_dg,
            Finset.sum_insert (by simp [hd12, hd1g]), Finset.sum_pair hd2g]; ring
        rw [hU_s, hUc_s] at htot
        have heq : m μ d₁ * force u z h d₁ + m μ d₂ * force u z h d₂ =
            z h - CancellingTriple.zNet μ u z h v u₀ - m μ g * force u z h g := by linear_combination htot
        rw [heq]
        apply V.valuation.map_sub_le (V.valuation.map_sub_le (gz h) hnet_h.le)
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact (hno_out_z h g (by rw [V.valuation.map_sub_swap]; exact hw_sep_cross g hgc h hhU (by simp [hd1g.symm, hd2g.symm]) (fun _ => hhv)) (.inr (hnotU g hgc))).le
      have hrow_d1 : V.valuation (m μ d₂ * force u z d₁ d₂ + m μ h * force u z d₁ h) ≤ a := by
        have htot := L.row d₁
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z d₁ l),
          show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq], hU1_hvu, hZ0c_dg,
          Finset.sum_insert (by simp [hhv, hhu0]), Finset.sum_pair hvu0,
          Finset.sum_insert (by simp [hd12, hd1g]), Finset.sum_pair hd2g] at htot
        have hdiag : force u z d₁ d₁ = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ d₂ * force u z d₁ d₂ + m μ h * force u z d₁ h =
            z d₁ - m μ v * force u z d₁ v - m μ u₀ * force u z d₁ u₀ - m μ g * force u z d₁ g := by
          linear_combination htot
        rw [heq]
        apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz d₁) ?_) ?_) ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z d₁ v (hw_sep_cross d₁ hd1c v hvU (fun _ => hhv.symm) (by simp [hd1g])) (.inl (hnotU d₁ hd1c))).le
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z d₁ u₀ (hw_sep_cross d₁ hd1c u₀ hu0U (fun _ => hhu0.symm) (by simp [hd1g])) (.inl (hnotU d₁ hd1c))).le
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z d₁ g hwd1g (.inl (hnotU d₁ hd1c))).le
      have hdom := dup_domination_z H hd12 (hne_cU d₁ hd1c h hhU) (hne_cU d₂ hd2c h hhU)
        (hall_same_z d₁ hd1c d₂ hd2c)
        (by rw [V.valuation.map_sub_swap]; exact hZ0_gap h (hU1_Z0 hhU) d₁ hd1c)
        (by rw [V.valuation.map_sub_swap]; exact hZ0_gap h (hU1_Z0 hhU) d₂ hd2c)
        hrow_h hrow_d1
      exact ⟨hdom.1, hdom.2.1⟩
    -- Step 2b: Vertical duplicate domination on (d₁, d₂, g) (using H.swap!) ->
    -- V(u d₁ g) ≤ 1, V(u d₂ g) ≤ 1, and NOT BOTH = 1; hence one of them < 1!
    have hvert : V.valuation (u d₁ g) ≤ 1 ∧ V.valuation (u d₂ g) ≤ 1 ∧
        (V.valuation (u d₁ g) < 1 ∨ V.valuation (u d₂ g) < 1) := by
      have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
      have hrow_g : V.valuation (m μ d₁ * force u w g d₁ + m μ d₂ * force u w g d₂) ≤ b := by
        have htot := L.row g
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w g l),
          show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq], hZ0c_dg,
          Finset.sum_insert (by simp [hd12, hd1g]), Finset.sum_pair hd2g] at htot
        have hdiag : force u w g g = 0 := by simp [force]
        rw [hdiag, mul_zero, add_zero] at htot
        have heq : m μ d₁ * force u w g d₁ + m μ d₂ * force u w g d₂ =
            w g - ∑ l ∈ U₁, m μ l * force u w g l := by linear_combination htot
        rw [heq]
        apply V.valuation.map_sub_le (gw g)
        exact sum_val_le fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_w_pair g l (by rw [V.valuation.map_sub_swap]; exact hZ0_gap l (hU1_Z0 hl) g hgc)).le
      have hrow_d1w : V.valuation (m μ d₂ * force u w d₁ d₂ + m μ g * force u w d₁ g) ≤ b := by
        have htot := L.row d₁
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w d₁ l),
          show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq], hZ0c_dg,
          Finset.sum_insert (by simp [hd12, hd1g]), Finset.sum_pair hd2g] at htot
        have hdiag : force u w d₁ d₁ = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ d₂ * force u w d₁ d₂ + m μ g * force u w d₁ g =
            w d₁ - ∑ l ∈ U₁, m μ l * force u w d₁ l := by linear_combination htot
        rw [heq]
        apply V.valuation.map_sub_le (gw d₁)
        exact sum_val_le fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_w_pair d₁ l (by rw [V.valuation.map_sub_swap]; exact hZ0_gap l (hU1_Z0 hl) d₁ hd1c)).le
      have hdom := dup_domination_z H.swap hd12 hd1g hd2g hwd12_lt hwd1g hwd2g hrow_g hrow_d1w
      refine ⟨hdom.1, hdom.2.1, ?_⟩
      by_cases h1 : V.valuation (u d₁ g) = 1
      · exact .inr (hdom.2.1.lt_of_ne fun h2 => hdom.2.2 ⟨h1, h2⟩)
      · exact .inl (hdom.1.lt_of_ne h1)
    -- Step 2c: The vertically unlinked member d ∈ {d₁, d₂} with V(u d g) < 1 has
    -- V(force u w d d') = b in its w-row, forcing 1 < V(u d₁ d₂)!
    have hu_d12_gt1 : 1 < V.valuation (u d₁ d₂) := by
      have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
      have hstep : ∀ (x y : I), ({x, y} : Finset I) = {d₁, d₂} → x ≠ y →
          x ∈ Z₀ᶜ → V.valuation (w x) = b → V.valuation (w x - w g) = b →
          V.valuation (u x g) < 1 → V.valuation (w x - w y) < b → 1 < V.valuation (u x y) := by
        intro x y hpair hxy hxc hwx hwg_x huxg hwxy
        have htot := L.row x
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w x l),
          show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq]] at htot
        have hZ0c_xy : Z₀ᶜ = {x, y, g} := hZ0c_dg.trans (triple_of_pair hpair).symm
        have hxg : x ≠ g := by
          intro e; subst e
          have : x ∈ ({d₁, d₂} : Finset I) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hd1g h'.symm
          · exact hd2g h'.symm
        have hyg : y ≠ g := by
          intro e; subst e
          have : y ∈ ({d₁, d₂} : Finset I) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hd1g h'.symm
          · exact hd2g h'.symm
        rw [hZ0c_xy, Finset.sum_insert (by simp [hxy, hxg]), Finset.sum_pair hyg] at htot
        have hdiag : force u w x x = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ y * force u w x y =
            w x - m μ g * force u w x g - ∑ l ∈ U₁, m μ l * force u w x l := by linear_combination htot
        have hfg_lt : V.valuation (m μ g * force u w x g) < b := by
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwg_x]
          have : V.valuation (u x g) ^ 3 < 1 := by
            have := pow_lt_pow_left₀ huxg zero_le (by decide : 3 ≠ 0)
            simpa only [one_pow] using this
          simpa only [one_mul] using vg_mul_lt_r this H.bp
        have hU_lt : V.valuation (∑ l ∈ U₁, m μ l * force u w x l) < b :=
          smallSum H.bp fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact hno_w_pair x l (by rw [V.valuation.map_sub_swap]; exact hZ0_gap l (hU1_Z0 hl) x hxc)
        have hFxy_eq : V.valuation (force u w x y) = b := by
          have hv := congrArg V.valuation heq
          rw [map_mul, mval H.hv H.hm, one_mul] at hv
          rw [hv, V.valuation.map_sub_eq_of_lt_left
            (by rw [V.valuation.map_sub_eq_of_lt_left (hfg_lt.trans_eq hwx.symm), hwx]; exact hU_lt),
            V.valuation.map_sub_eq_of_lt_left (hfg_lt.trans_eq hwx.symm), hwx]
        by_contra! hle1
        have hlt : V.valuation (force u w x y) < b := by
          rw [force, map_mul, map_pow]
          exact (vg_mul_le_r (pow_le_one' hle1 3)).trans_lt (by simpa only [one_mul] using hwxy)
        exact hlt.ne hFxy_eq
      rcases hvert.2.2 with h1 | h2
      · exact hstep d₁ d₂ rfl hd12 hd1c hwd1_b hwd1g h1 hwd12_lt
      · rw [H.E.symm d₁ d₂]
        exact hstep d₂ d₁ (Finset.pair_comm _ _) hd12.symm hd2c hwd2_b hwd2g h2
          (by rwa [V.valuation.map_sub_swap])
    -- Step 2d: Check V(u g v) = 1 from g's z-row, so EVERY edge except (d₁, d₂) has V(u) ≤ 1!
    have hu_gv_le1 : V.valuation (u g v) ≤ 1 := by
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have htot := L.row g
      rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z g l),
        show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq], hU1_hvu, hZ0c_dg,
        Finset.sum_insert (by simp [hhv, hhu0]), Finset.sum_pair hvu0,
        Finset.sum_insert (by simp [hd12, hd1g]), Finset.sum_pair hd2g] at htot
      have hdiag : force u z g g = 0 := by simp [force]
      rw [hdiag, mul_zero, add_zero] at htot
      have heq : m μ v * force u z g v = z g - m μ h * force u z g h - m μ u₀ * force u z g u₀ -
          m μ d₁ * force u z g d₁ - m μ d₂ * force u z g d₂ := by linear_combination htot
      have hFgv_le : V.valuation (force u z g v) ≤ a := by
        have hv := congrArg V.valuation heq
        rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
        apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz g) ?_) ?_) ?_) ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z g h (hw_sep_cross g hgc h hhU (by simp [hd1g.symm, hd2g.symm]) (fun _ => hhv)) (.inl (hnotU g hgc))).le
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z g u₀ (hw_sep_cross g hgc u₀ hu0U (by simp [hd1g.symm, hd2g.symm]) (fun _ => hvu0.symm)) (.inl (hnotU g hgc))).le
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z g d₁ (by rwa [V.valuation.map_sub_swap]) (.inl (hnotU g hgc))).le
        · rw [map_mul, mval H.hv H.hm, one_mul]
          exact (hno_out_z g d₂ (by rwa [V.valuation.map_sub_swap]) (.inl (hnotU g hgc))).le
      rw [force, map_mul, map_pow, V.valuation.map_sub_swap (z g), hZ0_gap v (hU1_Z0 hvU) g hgc] at hFgv_le
      by_contra! hgt1
      exact (vg_mul_lt_r (one_lt_pow₀ hgt1 (by decide : 3 ≠ 0)) H.ap).not_ge
        (by simpa only [one_mul] using hFgv_le)
    -- Every cross edge between U₁ and Z₀ᶜ has V(u) ≤ 1!
    have hcross_le1 : ∀ p ∈ U₁, ∀ q ∉ U₁, V.valuation (u p q) ≤ 1 := by
      intro p hp q hq
      have hqc : q ∈ Z₀ᶜ := Finset.mem_compl.mpr (hZ0_eq.symm ▸ hq)
      rw [H.E.symm p q]
      rw [hZ0c_dg] at hqc; simp only [Finset.mem_insert, Finset.mem_singleton] at hqc
      rcases hqc with hq' | hq' | hq'
      · rw [hq']; by_cases hph : p = h
        · rw [hph]; exact hhoriz_le.1
        · exact (small_inv_of_sep_s H (by rw [V.valuation.map_sub_swap]; exact hZ0_gap p (hU1_Z0 hp) d₁ hd1c)
            (hw_sep_cross d₁ hd1c p hp (fun _ => hph) (by simp [hd1g]))).le
      · rw [hq']; by_cases hph : p = h
        · rw [hph]; exact hhoriz_le.2
        · exact (small_inv_of_sep_s H (by rw [V.valuation.map_sub_swap]; exact hZ0_gap p (hU1_Z0 hp) d₂ hd2c)
            (hw_sep_cross d₂ hd2c p hp (fun _ => hph) (by simp [hd2g]))).le
      · rw [hq']; by_cases hpv : p = v
        · rw [hpv]; exact hu_gv_le1
        · exact (small_inv_of_sep_s H (by rw [V.valuation.map_sub_swap]; exact hZ0_gap p (hU1_Z0 hp) g hgc)
            (hw_sep_cross g hgc p hp (by simp [hd1g.symm, hd2g.symm]) (fun _ => hpv))).le
    -- Total energy contradiction: V(sectionEnergy U₁ U₁) < 1, all cross ≤ 1, (d₁,g),(d₂,g) ≤ 1,
    -- V(2c) ≤ 1, leaving ONLY 2 m d₁ m d₂ u d₁ d₂ of valuation > 1!
    have hU1_en : V.valuation (sectionEnergy μ u U₁ U₁) < 1 :=
      u1_energy_lt H M gw hU₁ h5U le_rfl (fun p hp _ q hq => hcross_le1 p hp q hq)
    have hpart := energy_partition H.E (S := U₁) rfl
    have hUc_en : sectionEnergy μ u U₁ᶜ U₁ᶜ =
        2 * Cut.pair (m μ) u d₁ d₂ + 2 * Cut.pair (m μ) u d₁ g + 2 * Cut.pair (m μ) u d₂ g := by
      unfold sectionEnergy
      rw [show U₁ᶜ = Z₀ᶜ by rw [hZ0_eq], hZ0c_dg,
        Finset.sum_insert (by simp [hd12, hd1g]), Finset.sum_pair hd2g]
      simp only [Finset.sum_insert (show d₁ ∉ ({d₂, g} : Finset I) by simp [hd12, hd1g]),
        Finset.sum_pair hd2g, Cut.pair, H.E.diag, mul_zero, zero_add, add_zero,
        H.E.symm d₂ d₁, H.E.symm g d₁, H.E.symm g d₂]
      ring
    have hpair_le : ∀ x y : I, V.valuation (u x y) ≤ 1 → V.valuation (Cut.pair (m μ) u x y) ≤ 1 := fun x y hxy => by
      rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hxy
    have h2v : V.valuation (2 : K) = 1 := by
      rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
    have hcross_en : V.valuation (sectionEnergy μ u U₁ U₁ᶜ) ≤ 1 :=
      sum_val_le fun p hp => sum_val_le fun q hq => hpair_le p q (hcross_le1 p hp q (Finset.mem_compl.mp hq))
    have hrest_le : V.valuation (realK (2 * c) - sectionEnergy μ u U₁ U₁ -
        (sectionEnergy μ u U₁ U₁ᶜ + sectionEnergy μ u U₁ U₁ᶜ) -
        2 * Cut.pair (m μ) u d₁ g - 2 * Cut.pair (m μ) u d₂ g) ≤ 1 := by
      apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le
        (V.valuation.map_sub_le ((V.valuation_le_one_iff _).mpr (H.hv _)) hU1_en.le)
        (V.valuation.map_add_le hcross_en hcross_en)) ?_) ?_
      · rw [map_mul, h2v, one_mul]; exact hpair_le d₁ g hvert.1
      · rw [map_mul, h2v, one_mul]; exact hpair_le d₂ g hvert.2.1
    have heq_d12 : 2 * Cut.pair (m μ) u d₁ d₂ =
        realK (2 * c) - sectionEnergy μ u U₁ U₁ -
        (sectionEnergy μ u U₁ U₁ᶜ + sectionEnergy μ u U₁ U₁ᶜ) -
        2 * Cut.pair (m μ) u d₁ g - 2 * Cut.pair (m μ) u d₂ g := by
      rw [hUc_en] at hpart; linear_combination hpart
    rw [← heq_d12, map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul,
      mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul] at hrest_le
    exact hu_d12_gt1.not_ge hrest_le

/-! ### Part 3: Case `k = 4` (`Z₀ = U₁ ∪ {B}`, `Z₀ᶜ = {F₁, F₂}`) -/

private structure K4Data (μ : ℝ) (z w : Point) (u : Edges) (V : ValuationSubring K)
    (a b : V.ValueGroup) (U₁ : Finset I) (F₁ F₂ B : I) : Prop where
  hF12 : F₁ ≠ F₂
  hZ0c_eq : (mainZClass z V a)ᶜ = {F₁, F₂}
  hF1c : F₁ ∈ (mainZClass z V a)ᶜ
  hF2c : F₂ ∈ (mainZClass z V a)ᶜ
  hBZ0 : B ∈ mainZClass z V a
  hBnU : B ∉ U₁
  hZ0_eq : mainZClass z V a = insert B U₁
  hB5 : B ≠ 5
  hF15 : F₁ ≠ 5
  hF25 : F₂ ≠ 5
  hBF1 : B ≠ F₁
  hBF2 : B ≠ F₂
  hF1nU : F₁ ∉ U₁
  hF2nU : F₂ ∉ U₁
  hzF_sum : V.valuation ((z F₁ + z F₂) - realK (-(3 + μ)) * z 5) < a
  hB_endpt_props : ∀ (E r_oth : I), U₁ = {E, r_oth, 5} → E ≠ r_oth → E ≠ 5 → r_oth ≠ 5 →
      V.valuation (w B - w E) < b → V.valuation (w E) = b →
      V.valuation (force u w B E) = b ∧ 1 < V.valuation (u B E) ∧
        V.valuation (u B r_oth) < 1 ∧ V.valuation (u B 5) < 1
  hF_split : (V.valuation (w F₁) < b ∧ V.valuation (w F₂) < b) ∨
      (V.valuation (z F₁ - z F₂) < a ∧ V.valuation (w F₁) = b ∧ V.valuation (w F₂) = b ∧
        V.valuation (w F₁ + w F₂) < b ∧
        V.valuation (z F₁ - realK (-((3 + μ) / 2)) * z 5) < a ∧
        V.valuation (z F₂ - realK (-((3 + μ) / 2)) * z 5) < a)

private lemma mkK4Data {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (hk4 : (mainZClass z V a).card = 4) :
    ∃ F₁ F₂ B : I, K4Data μ z w u V a b U₁ F₁ F₂ B := by
    rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
      h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
      hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
      hzNet5_val, hreal_prop,
      hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
    set Z₀ := mainZClass z V a
    have hZ0c_card : Z₀ᶜ.card = 2 := card_compl_of_card hk4
    obtain ⟨F₁, F₂, hF12, hZ0c_eq⟩ := Finset.card_eq_two.mp hZ0c_card
    have hF1c : F₁ ∈ Z₀ᶜ := by rw [hZ0c_eq]; simp
    have hF2c : F₂ ∈ Z₀ᶜ := by rw [hZ0c_eq]; simp
    have hB_card : (Z₀ \ U₁).card = 1 := by rw [Finset.card_sdiff_of_subset hU1_Z0, hk4, hc1]
    obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp hB_card
    have hB_mem : B ∈ Z₀ \ U₁ := by rw [hB_eq]; simp
    have hBZ0 : B ∈ Z₀ := (Finset.mem_sdiff.mp hB_mem).1
    have hBnU : B ∉ U₁ := (Finset.mem_sdiff.mp hB_mem).2
    have hZ0_eq : Z₀ = insert B U₁ := by
      rw [← Finset.sdiff_union_of_subset hU1_Z0, hB_eq, Finset.singleton_union]
    have hB5 : B ≠ 5 := fun e => hBnU (e ▸ h5U)
    have hF15 : F₁ ≠ 5 := fun e => (Finset.mem_compl.mp hF1c) (e ▸ hU1_Z0 h5U)
    have hF25 : F₂ ≠ 5 := fun e => (Finset.mem_compl.mp hF2c) (e ▸ hU1_Z0 h5U)
    have hBF1 : B ≠ F₁ := fun e => (Finset.mem_compl.mp hF1c) (e ▸ hBZ0)
    have hBF2 : B ≠ F₂ := fun e => (Finset.mem_compl.mp hF2c) (e ▸ hBZ0)
    have hF1nU : F₁ ∉ U₁ := fun h => (Finset.mem_compl.mp hF1c) (hU1_Z0 h)
    have hF2nU : F₂ ∉ U₁ := fun h => (Finset.mem_compl.mp hF2c) (hU1_Z0 h)
    -- Total z-centering: `z F₁ + z F₂ ≈ -(3 + μ) * z 5`.
    have hzF_sum : V.valuation ((z F₁ + z F₂) - realK (-(3 + μ)) * z 5) < a := by
      have htot := H.E.left.1
      rw [← Finset.sum_add_sum_compl Z₀ (fun l => m μ l * z l), hZ0c_eq,
        Finset.sum_pair hF12, mass_eq_one_m hF15, mass_eq_one_m hF25, one_mul, one_mul] at htot
      have hM_Z0 : ∑ l ∈ Z₀, m μ l = realK (3 + μ) := by
        rw [hZ0_eq, Finset.sum_insert hBnU, hU1_eq, Finset.sum_insert (by simp [h12, h15]),
          Finset.sum_pair h25, mass_eq_one_m hB5, mass_eq_one_m h15, mass_eq_one_m h25,
          ← real_mass μ 5, hm_five, map_add, map_ofNat]; ring
      have hrew : (z F₁ + z F₂) - realK (-(3 + μ)) * z 5 = -(∑ l ∈ Z₀, m μ l * (z l - z 5)) := by
        have hdiff : ∑ l ∈ Z₀, m μ l * (z l - z 5) = (∑ l ∈ Z₀, m μ l * z l) - realK (3 + μ) * z 5 := by
          rw [← hM_Z0, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [map_neg]; linear_combination htot + hdiff
      rw [hrew, V.valuation.map_neg]
      exact smallSum H.ap fun l hl => by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
    -- Split into `4-zero` (V(w F₁) < b ∧ V(w F₂) < b) vs `4-opp` (V(z F₁ - z F₂) < a ∧ V(w F₁) = b ∧ V(w F₂) = b ∧ V(w F₁ + w F₂) < b)!
    have hF_split : (V.valuation (w F₁) < b ∧ V.valuation (w F₂) < b) ∨
        (V.valuation (z F₁ - z F₂) < a ∧ V.valuation (w F₁) = b ∧ V.valuation (w F₂) = b ∧
          V.valuation (w F₁ + w F₂) < b ∧
          V.valuation (z F₁ - realK (-((3 + μ) / 2)) * z 5) < a ∧
          V.valuation (z F₂ - realK (-((3 + μ) / 2)) * z 5) < a) := by
      by_cases hsame : V.valuation (z F₁ - z F₂) < a
      · have hZF1 : (Finset.univ.filter fun l => V.valuation (z l - z F₁) < a) = {F₁, F₂} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hl
            have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => hl.ne (hZ0_gap l hl0 F₁ hF1c)
            rw [hZ0c_eq] at hlc; simpa using hlc
          · rintro (rfl | rfl)
            · simp [H.ap]
            · rwa [V.valuation.map_sub_swap]
        have hw12_s : V.valuation (w F₁ + w F₂) < b := by
          have hw := hzFib_sum_w F₁
          rw [hZF1, Finset.sum_pair hF12, mass_eq_one_m hF15, mass_eq_one_m hF25, one_mul, one_mul] at hw
          exact hw
        by_cases hw1b : V.valuation (w F₁) = b
        · have hw2b : V.valuation (w F₂) = b := by
            have := V.valuation.map_sub_eq_of_lt_right (x := w F₁ + w F₂) (y := w F₁) (hw12_s.trans_eq hw1b.symm)
            rwa [add_sub_cancel_left, hw1b] at this
          have hz1_half : V.valuation (z F₁ - realK (-((3 + μ) / 2)) * z 5) < a := by
            have h2v : V.valuation (2 : K) = 1 := by
              rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
            have hrew : (2 : K) * (z F₁ - realK (-((3 + μ) / 2)) * z 5) =
                ((z F₁ + z F₂) - realK (-(3 + μ)) * z 5) + (z F₁ - z F₂) := by
              have h2r : (2 : K) * realK (-((3 + μ) / 2)) = realK (-(3 + μ)) := by
                rw [show (2 : K) = realK 2 from (map_ofNat constC 2).symm, ← map_mul]; congr 1; ring
              linear_combination -z 5 * h2r
            have hlt := V.valuation.map_add_lt hzF_sum hsame
            rw [← hrew, map_mul, h2v, one_mul] at hlt
            exact hlt
          have hz2_half : V.valuation (z F₂ - realK (-((3 + μ) / 2)) * z 5) < a := by
            rw [show z F₂ - realK (-((3 + μ) / 2)) * z 5 =
              (z F₁ - realK (-((3 + μ) / 2)) * z 5) - (z F₁ - z F₂) by ring]
            exact V.valuation.map_sub_lt hz1_half hsame
          exact .inr ⟨hsame, hw1b, hw2b, hw12_s, hz1_half, hz2_half⟩
        · have hw1lt := (gw F₁).lt_of_ne hw1b
          have hw2lt : V.valuation (w F₂) < b := by
            rw [show w F₂ = (w F₁ + w F₂) - w F₁ by ring]
            exact V.valuation.map_sub_lt hw12_s hw1lt
          exact .inl ⟨hw1lt, hw2lt⟩
      · have hZF1 : (Finset.univ.filter fun l => V.valuation (z l - z F₁) < a) = {F₁} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hl => ?_, fun e => by subst e; simp [H.ap]⟩
          have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => hl.ne (hZ0_gap l hl0 F₁ hF1c)
          rw [hZ0c_eq] at hlc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
          rcases hlc with rfl | rfl
          · rfl
          · exact (hsame (by rwa [V.valuation.map_sub_swap])).elim
        have hZF2 : (Finset.univ.filter fun l => V.valuation (z l - z F₂) < a) = {F₂} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hl => ?_, fun e => by subst e; simp [H.ap]⟩
          have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => hl.ne (hZ0_gap l hl0 F₂ hF2c)
          rw [hZ0c_eq] at hlc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
          rcases hlc with rfl | rfl
          · exact (hsame hl).elim
          · rfl
        have hw1 := hzFib_sum_w F₁; rw [hZF1, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw1
        have hw2 := hzFib_sum_w F₂; rw [hZF2, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw2
        exact .inl ⟨hw1, hw2⟩
    -- Common B-duplication helper: once B duplicates an endpoint E ∈ {r₁, r₂} with V(w E) = b,
    -- B's w-row forces V(force u w B E) = b, K := V(u B E) > 1, and V(u B r) < 1 for r ∈ U₁ \ {E}!
    have hB_endpt_props : ∀ (E r_oth : I), U₁ = {E, r_oth, 5} → E ≠ r_oth → E ≠ 5 → r_oth ≠ 5 →
        V.valuation (w B - w E) < b → V.valuation (w E) = b →
        V.valuation (force u w B E) = b ∧ 1 < V.valuation (u B E) ∧
          V.valuation (u B r_oth) < 1 ∧ V.valuation (u B 5) < 1 := by
      intro E r_oth hU1_E hEr hE5 hr5 hwBE hwEb
      have hEU : E ∈ U₁ := by rw [hU1_E]; simp
      have hroU : r_oth ∈ U₁ := by rw [hU1_E]; simp
      have hBE : B ≠ E := fun e => hBnU (e ▸ hEU)
      have hBro : B ≠ r_oth := fun e => hBnU (e ▸ hroU)
      have hwBb : V.valuation (w B) = b := by
        simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq hwEb.symm)).trans hwEb
      have hs_gt_δ : delta d b < V.valuation (z B - z E) := by
        rw [V.valuation.map_sub_swap]; exact hU₁.out_gt hEU hBnU
      have hz_eq_r : ∀ r ∈ U₁, V.valuation (z B - z r) = V.valuation (z B - z E) := fun r hr => by
        rw [show z B - z r = (z B - z E) + (z E - z r) by ring,
          V.valuation.map_add_eq_of_lt_left ((hU₁.close hEU hr).trans_lt hs_gt_δ)]
      have hw_Br : ∀ r ∈ U₁, r ≠ E → V.valuation (w B - w r) = b := fun r hr hrE => by
        have hEr' := light_no_duplicate_in_active M H hne gz gw hU₁ hEU hr hrE.symm
        rw [show w B - w r = (w B - w E) + (w E - w r) by ring,
          V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq hEr'.symm), hEr']
      have hdom_ro := w_force_dom H hBro hBE (hz_eq_r r_oth hroU) (hwBE.trans_eq (hw_Br r_oth hroU hEr.symm).symm)
      have hdom_5 := w_force_dom H hB5 hBE (hz_eq_r 5 h5U) (hwBE.trans_eq (hw_Br 5 h5U hE5.symm).symm)
      -- B's w-row forces V(force u w B E) = b!
      have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
      have hFBE_eq : V.valuation (force u w B E) = b := by
        have hUc_eq : U₁ᶜ = {B, F₁, F₂} := by
          ext l; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
          by_cases hl0 : l ∈ Z₀
          · rw [hZ0_eq] at hl0; simp only [Finset.mem_insert] at hl0
            constructor
            · intro h; rcases hl0 with rfl | h'
              · exact .inl rfl
              · exact (h h').elim
            · rintro (rfl | rfl | rfl)
              · exact hBnU
              · exact hF1nU
              · exact hF2nU
          · have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr hl0
            rw [hZ0c_eq] at hlc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
            constructor
            · intro _; rcases hlc with rfl | rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl)
            · intro _ h; exact hl0 (hU1_Z0 h)
        have htot := L.row B
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w B l),
          hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [hBF1, hBF2]), Finset.sum_pair hF12] at htot
        have hdiag : force u w B B = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ E * force u w B E + m μ r_oth * force u w B r_oth + m μ 5 * force u w B 5 =
            w B - m μ F₁ * force u w B F₁ - m μ F₂ * force u w B F₂ := by linear_combination htot
        have hF1_lt : V.valuation (m μ F₁ * force u w B F₁) < b := by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_w_pair B F₁ (hZ0_gap B hBZ0 F₁ hF1c)
        have hF2_lt : V.valuation (m μ F₂ * force u w B F₂) < b := by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_w_pair B F₂ (hZ0_gap B hBZ0 F₂ hF2c)
        have hRHS_b : V.valuation (w B - m μ F₁ * force u w B F₁ - m μ F₂ * force u w B F₂) = b := by
          rw [V.valuation.map_sub_eq_of_lt_left
            (by rw [V.valuation.map_sub_eq_of_lt_left (hF1_lt.trans_eq hwBb.symm), hwBb]; exact hF2_lt),
            V.valuation.map_sub_eq_of_lt_left (hF1_lt.trans_eq hwBb.symm), hwBb]
        have hLHS_eq : V.valuation (m μ E * force u w B E + m μ r_oth * force u w B r_oth + m μ 5 * force u w B 5) =
            V.valuation (force u w B E) := by
          have he1 : V.valuation (m μ E * force u w B E) = V.valuation (force u w B E) := by
            rw [map_mul, mval H.hv H.hm, one_mul]
          have he2 : V.valuation (m μ r_oth * force u w B r_oth) < V.valuation (m μ E * force u w B E) := by
            rw [he1, map_mul, mval H.hv H.hm, one_mul]; exact hdom_ro.2
          have he3 : V.valuation (m μ 5 * force u w B 5) < V.valuation (m μ E * force u w B E) := by
            rw [he1, map_mul, mval H.hv H.hm, one_mul]; exact hdom_5.2
          rw [V.valuation.map_add_eq_of_lt_left
            (by rw [V.valuation.map_add_eq_of_lt_left he2]; exact he3),
            V.valuation.map_add_eq_of_lt_left he2, he1]
        rw [← hLHS_eq, heq, hRHS_b]
      have hK_gt1 : 1 < V.valuation (u B E) := by
        by_contra! hle
        have hlt : V.valuation (force u w B E) < b := by
          rw [force, map_mul, map_pow]
          exact (vg_mul_le_r (pow_le_one' hle 3)).trans_lt (by simpa only [one_mul] using hwBE)
        exact hlt.ne hFBE_eq
      -- Since `u B E = force u w B E * (z B - z E)`, `V(u B E) = b * V(z B - z E) > 1`!
      have hK_eq : V.valuation (u B E) = b * V.valuation (z B - z E) := by
        have hw_id : force u w B E * (z B - z E) = u B E := by
          have := L.work B E hBE; unfold force at this ⊢; exact this
        rw [← hw_id, map_mul, hFBE_eq]
      have huBr_lt1 : ∀ r ∈ U₁, r ≠ E → V.valuation (u B r) < 1 := fun r hr hrE => by
        have hBr : B ≠ r := fun e => hBnU (e ▸ hr)
        have hmet := Cancellation.metric H.E V hBr
        rw [hz_eq_r r hr, hw_Br r hr hrE, mul_assoc, mul_comm (V.valuation (z B - z E)) b, ← hK_eq] at hmet
        by_contra! hge
        have h1 : 1 < V.valuation (u B r) ^ 2 * V.valuation (u B E) := by
          calc (1 : V.ValueGroup) < V.valuation (u B E) := hK_gt1
            _ = 1 * V.valuation (u B E) := (one_mul _).symm
            _ ≤ V.valuation (u B r) ^ 2 * V.valuation (u B E) := vg_mul_le_r (one_le_pow₀ hge)
        exact h1.ne' hmet
      exact ⟨hFBE_eq, hK_gt1, huBr_lt1 r_oth hroU hEr.symm, huBr_lt1 5 h5U hE5.symm⟩
    exact ⟨F₁, F₂, B, ⟨hF12, hZ0c_eq, hF1c, hF2c, hBZ0, hBnU, hZ0_eq, hB5, hF15, hF25,
      hBF1, hBF2, hF1nU, hF2nU, hzF_sum, hB_endpt_props, hF_split⟩⟩

private lemma collinear_k4_zero {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ} {F₁ F₂ B : I}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (D : K4Data μ z w u V a b U₁ F₁ F₂ B)
    (hwF1_lt : V.valuation (w F₁) < b) (hwF2_lt : V.valuation (w F₂) < b) : False := by
      rcases D with ⟨hF12, hZ0c_eq, hF1c, hF2c, hBZ0, hBnU, hZ0_eq, hB5, hF15, hF25,
        hBF1, hBF2, hF1nU, hF2nU, hzF_sum, hB_endpt_props, _⟩
      rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
        h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
        hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
        hzNet5_val, hreal_prop,
        hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
      set A_sum := wFibreZSum μ z w V b
      set Z₀ := mainZClass z V a
      -- First: B must lie in a w-fibre of U₁ (else A_sum B ≈ z 5 has valuation a, contradicting hA_out!).
      have hB_in_U1w : ∃ r ∈ U₁, V.valuation (w B - w r) < b := by
        by_contra! hall
        have hsep : ∀ r ∈ U₁, V.valuation (w B - w r) = b := fun r hr =>
          (V.valuation.map_sub_le (gw B) (gw r)).antisymm (hall r hr)
        have hlt := hA_out B hsep
        let WB := Finset.univ.filter fun l => V.valuation (w l - w B) < b
        have hWB_sub : WB ⊆ {B, F₁, F₂} := fun l hl => by
          by_cases hlU : l ∈ U₁
          · have h1 := (Finset.mem_filter.mp hl).2; rw [V.valuation.map_sub_swap] at h1
            exact (h1.ne (hsep l hlU)).elim
          · by_cases hl0 : l ∈ Z₀
            · rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
              · simp
              · exact (hlU h).elim
            · have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_eq] at hlc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlc ⊢
              rcases hlc with rfl | rfl <;> simp
        have hB_in : B ∈ WB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩
        by_cases hwB_lt : V.valuation (w B) < b
        · -- WB = {B, F₁, F₂}! A_sum B ≈ (1 - (3 + μ)) z 5 = -(2 + μ) z 5 of valuation a!
          have hWB_eq : WB = {B, F₁, F₂} := Finset.Subset.antisymm hWB_sub (by
            intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl
            · exact hB_in
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.valuation.map_sub_lt hwF1_lt hwB_lt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.valuation.map_sub_lt hwF2_lt hwB_lt⟩)
          have hA_val : V.valuation (A_sum B - realK (-(2 + μ)) * z 5) < a := by
            change V.valuation ((∑ l ∈ WB, m μ l * z l) - realK (-(2 + μ)) * z 5) < a
            rw [hWB_eq, Finset.sum_insert (by simp [hBF1, hBF2]), Finset.sum_pair hF12,
              mass_eq_one_m hB5, mass_eq_one_m hF15, mass_eq_one_m hF25, one_mul, one_mul, one_mul]
            have hrew : z B + (z F₁ + z F₂) - realK (-(2 + μ)) * z 5 =
                (z B - z 5) + ((z F₁ + z F₂) - realK (-(3 + μ)) * z 5) := by
              rw [show realK (-(2 + μ)) = realK 1 + realK (-(3 + μ)) by rw [← map_add]; congr 1; ring,
                map_one]; ring
            rw [hrew]; exact V.valuation.map_add_lt (Finset.mem_filter.mp hBZ0).2 hzF_sum
          have h1 : V.valuation (realK (-(2 + μ)) * z 5) < a := by
            rw [show realK (-(2 + μ)) * z 5 = A_sum B - (A_sum B - realK (-(2 + μ)) * z 5) by ring]
            exact V.valuation.map_sub_lt hlt hA_val
          rw [map_mul, realK_val H (by linarith), one_mul, hz5a] at h1
          exact lt_irrefl a h1
        · -- V(w B) = b, so F₁, F₂ ∉ WB, hence WB = {B} and A_sum B = z B of valuation a!
          have hwBb : V.valuation (w B) = b := (gw B).antisymm (le_of_not_gt hwB_lt)
          have hWB_eq : WB = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB_in, fun l hl => by
            have hl' := hWB_sub hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
            rcases hl' with rfl | rfl | rfl
            · rfl
            · exact ((Finset.mem_filter.mp hl).2.ne (by
                rw [V.valuation.map_sub_eq_of_lt_right (hwF1_lt.trans_eq hwBb.symm), hwBb])).elim
            · exact ((Finset.mem_filter.mp hl).2.ne (by
                rw [V.valuation.map_sub_eq_of_lt_right (hwF2_lt.trans_eq hwBb.symm), hwBb])).elim⟩
          have hAB : A_sum B = z B := by
            change ∑ l ∈ WB, m μ l * z l = z B
            rw [hWB_eq, Finset.sum_singleton, mass_eq_one_m hB5, one_mul]
          rw [hAB, hZ0_za B hBZ0] at hlt; exact lt_irrefl a hlt
      -- Next: F₁, F₂ must lie in a w-fibre of U₁ (since V(w F₁), V(w F₂) < b and z F₁ + z F₂ ≈ -(3+μ) z 5).
      have h0_in_U1 : ∃ r₀ ∈ U₁, V.valuation (w r₀) < b := by
        by_contra! hall
        have hsep : ∀ r ∈ U₁, V.valuation (w F₁ - w r) = b := fun r hr => by
          have hrb : V.valuation (w r) = b := (gw r).antisymm (hall r hr)
          rw [V.valuation.map_sub_eq_of_lt_right (hwF1_lt.trans_eq hrb.symm), hrb]
        have hlt := hA_out F₁ hsep
        let WF := Finset.univ.filter fun l => V.valuation (w l - w F₁) < b
        have hWF_eq : WF = {F₁, F₂} := by
          ext l; dsimp only [WF]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hl
            by_cases hlU : l ∈ U₁
            · rw [V.valuation.map_sub_swap] at hl; exact (hl.ne (hsep l hlU)).elim
            · by_cases hlB : l = B
              · subst l
                obtain ⟨r, hrU, hwr⟩ := hB_in_U1w
                have hrb : V.valuation (w r) = b := (gw r).antisymm (hall r hrU)
                have hwBb : V.valuation (w B) = b := by
                  simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwr.trans_eq hrb.symm)).trans hrb
                exact (hl.ne (by rw [V.valuation.map_sub_eq_of_lt_left (hwF1_lt.trans_eq hwBb.symm), hwBb])).elim
              · have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => by
                  rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
                  · exact hlB rfl
                  · exact hlU h
                rw [hZ0c_eq] at hlc; simpa using hlc
          · rintro (rfl | rfl)
            · simp [H.bp]
            · exact V.valuation.map_sub_lt hwF2_lt hwF1_lt
        have hAF : A_sum F₁ = z F₁ + z F₂ := by
          change ∑ l ∈ WF, m μ l * z l = z F₁ + z F₂
          rw [hWF_eq, Finset.sum_pair hF12, mass_eq_one_m hF15, mass_eq_one_m hF25, one_mul, one_mul]
        have h1 : V.valuation (realK (-(3 + μ)) * z 5) < a := by
          rw [show realK (-(3 + μ)) * z 5 = A_sum F₁ - ((z F₁ + z F₂) - realK (-(3 + μ)) * z 5) by rw [hAF]; ring]
          exact V.valuation.map_sub_lt hlt hzF_sum
        rw [map_mul, realK_val H (by linarith), one_mul, hz5a] at h1
        exact lt_irrefl a h1
      obtain ⟨rB, hrBU, hwBrB⟩ := hB_in_U1w
      obtain ⟨r₀, hr0U, hwr0_lt⟩ := h0_in_U1
      -- Compute exact real coefficients c₁, c₂, c₅ of A_sum r₁, A_sum r₂, A_sum 5 / z 5!
      have hA_coeff : ∀ r ∈ U₁,
          V.valuation (A_sum r - realK (mass μ r + (if r = rB then 1 else 0) -
            (if r = r₀ then 3 + μ else 0)) * z 5) < a := by
        intro r hr
        let Wr := Finset.univ.filter fun l => V.valuation (w l - w r) < b
        have hWr_mem : ∀ l : I, l ∈ Wr ↔
            l = r ∨ (l = B ∧ r = rB) ∨ ((l = F₁ ∨ l = F₂) ∧ r = r₀) := by
          intro l; simp only [Wr, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hl
            by_cases hlU : l ∈ U₁
            · left; by_contra hlr
              exact hl.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hlU hr hlr)
            · by_cases hlB : l = B
              · subst l; right; left; refine ⟨rfl, ?_⟩
                by_contra hrrB
                rw [V.valuation.map_sub_swap (w B) (w rB)] at hwBrB
                exact (V.valuation.map_add_lt hwBrB hl).ne (by
                  rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hrBU hr (Ne.symm hrrB))
              · have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => by
                  rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
                  · exact hlB rfl
                  · exact hlU h
                rw [hZ0c_eq] at hlc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
                right; right
                have hwl_lt : V.valuation (w l) < b := by rcases hlc with rfl | rfl <;> assumption
                refine ⟨hlc, ?_⟩
                by_contra hrr0
                have hr_b : V.valuation (w r) = b := (gw r).antisymm (le_of_not_gt fun hlt =>
                  (V.valuation.map_sub_lt hlt hwr0_lt).ne
                    (light_no_duplicate_in_active M H hne gz gw hU₁ hr hr0U hrr0))
                exact hl.ne (by rw [V.valuation.map_sub_eq_of_lt_right (hwl_lt.trans_eq hr_b.symm), hr_b])
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
            · simp [H.bp]
            · exact hwBrB
            · exact V.valuation.map_sub_lt hwF1_lt hwr0_lt
            · exact V.valuation.map_sub_lt hwF2_lt hwr0_lt
        have hsum_Wr : A_sum r = m μ r * z r + (if r = rB then z B else 0) +
            (if r = r₀ then z F₁ + z F₂ else 0) := by
          change ∑ l ∈ Wr, m μ l * z l = _
          have hWr_eq : Wr = insert r ((if r = rB then {B} else ∅) ∪ (if r = r₀ then {F₁, F₂} else ∅)) := by
            ext l; rw [hWr_mem]
            simp only [Finset.mem_insert, Finset.mem_union, mem_if_singleton, mem_if_pair]
          rw [hWr_eq, Finset.sum_insert (by
            split_ifs <;> simp [show r ≠ B from fun e => hBnU (e ▸ hr),
              show r ≠ F₁ from fun e => hF1nU (e ▸ hr), show r ≠ F₂ from fun e => hF2nU (e ▸ hr)]),
            Finset.sum_union (by
              split_ifs <;> simp [hBF1, hBF2])]
          split_ifs <;> simp [mass_eq_one_m hB5, mass_eq_one_m hF15, mass_eq_one_m hF25,
            Finset.sum_pair hF12, add_assoc]
        rw [hsum_Wr]
        have hrew : m μ r * z r + (if r = rB then z B else 0) + (if r = r₀ then z F₁ + z F₂ else 0) -
            realK (mass μ r + (if r = rB then 1 else 0) - (if r = r₀ then 3 + μ else 0)) * z 5 =
            m μ r * (z r - z 5) + (if r = rB then z B - z 5 else 0) +
            (if r = r₀ then (z F₁ + z F₂) - realK (-(3 + μ)) * z 5 else 0) := by
          split_ifs <;> simp only [map_sub, map_add, map_neg, map_zero, map_one, real_mass] <;> ring
        rw [hrew]
        apply V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hU1_Z0 hr)).2
        · split_ifs
          · exact (Finset.mem_filter.mp hBZ0).2
          · simp [H.ap]
        · split_ifs
          · exact hzF_sum
          · simp [H.ap]
      have ⟨hc1_eq, hc5_eq, hc2_ne⟩ := hreal_prop hz5a _ _ _
        (hA_coeff r₁ hr1U) (hA_coeff r₂ hr2U) (hA_coeff 5 h5U)
      -- By signs: r₀ MUST be 5, and rB MUST be r₁ or r₂!
      have hr0_5 : r₀ = 5 := by
        rw [hU1_eq] at hr0U hrBU; simp only [Finset.mem_insert, Finset.mem_singleton] at hr0U hrBU
        rcases hr0U with rfl | rfl | rfl
        · rcases hrBU with rfl | rfl | rfl <;>
            simp [h12, h12.symm, h15, h15.symm, h25, h25.symm, hm_one_of_ne5, hm_five] at hc1_eq hc5_eq <;>
            nlinarith
        · rcases hrBU with rfl | rfl | rfl <;>
            simp [h12, h12.symm, h15, h15.symm, h25, h25.symm, hm_one_of_ne5, hm_five] at hc1_eq hc5_eq <;>
            nlinarith
        · rfl
      subst hr0_5
      have hrB_endpt : rB = r₁ ∨ rB = r₂ := by
        rw [hU1_eq] at hrBU; simp only [Finset.mem_insert, Finset.mem_singleton] at hrBU
        rcases hrBU with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · simp [h15, h25, hm_one_of_ne5] at hc1_eq
          exact (hα_ne1 (by linarith)).elim
      -- WLOG let E = rB and r_oth be the other endpoint in {r₁, r₂}!
      have hex_E : ∃ E r_oth : I, U₁ = {E, r_oth, 5} ∧ E ≠ r_oth ∧ E ≠ 5 ∧ r_oth ≠ 5 ∧
          V.valuation (w B - w E) < b ∧ V.valuation (w E) = b ∧ V.valuation (w r_oth) = b := by
        have hwr1_b : V.valuation (w r₁) = b := (gw r₁).antisymm (le_of_not_gt fun hlt =>
          (V.valuation.map_sub_lt hlt hwr0_lt).ne hw15)
        have hwr2_b : V.valuation (w r₂) = b := (gw r₂).antisymm (le_of_not_gt fun hlt =>
          (V.valuation.map_sub_lt hlt hwr0_lt).ne hw25)
        rcases hrB_endpt with h | h
        · exact ⟨r₁, r₂, hU1_eq, h12, h15, h25, h ▸ hwBrB, hwr1_b, hwr2_b⟩
        · exact ⟨r₂, r₁, hU1_eq.trans triple_swap12, h12.symm, h25, h15, h ▸ hwBrB, hwr2_b, hwr1_b⟩
      obtain ⟨E, r_oth, hU1_E, hEr, hE5, hr5, hwBE, hwEb, hwro_b⟩ := hex_E
      have ⟨hFBE_w, hK_gt1, huBro_lt1, huB5_lt1⟩ := hB_endpt_props E r_oth hU1_E hEr hE5 hr5 hwBE hwEb
      set K := V.valuation (u B E)
      have hEU : E ∈ U₁ := by rw [hU1_E]; simp
      have hroU : r_oth ∈ U₁ := by rw [hU1_E]; simp
      have hBE : B ≠ E := fun e => hBnU (e ▸ hEU)
      have hwBb : V.valuation (w B) = b := by
        simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq hwEb.symm)).trans hwEb
      -- Check w-gaps from {B, E, r_oth} to {F₁, F₂} are all = b, so those inverse distances are < 1 < K!
      have hw_xF : ∀ x ∈ ({B, E, r_oth} : Finset I), ∀ F ∈ ({F₁, F₂} : Finset I),
          V.valuation (w x - w F) = b := by
        intro x hx F hF
        have hxb : V.valuation (w x) = b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hFlt : V.valuation (w F) < b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> assumption
        rw [V.valuation.map_sub_eq_of_lt_left (hFlt.trans_eq hxb.symm), hxb]
      have hu_xF_lt1 : ∀ x ∈ ({B, E, r_oth} : Finset I), ∀ F ∈ ({F₁, F₂} : Finset I),
          V.valuation (u x F) < 1 := fun x hx F hF => by
        have hx0 : x ∈ Z₀ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hBZ0
          · exact hU1_Z0 hEU
          · exact hU1_Z0 hroU
        have hFc : F ∈ Z₀ᶜ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> assumption
        exact small_inv_of_sep_s H (hZ0_gap x hx0 F hFc) (hw_xF x hx F hF)
      -- B's z-row forces V(force u z B E) = a, hence K^4 = a * b!
      have hK4_eq : K ^ 4 = a * b := by
        have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have htot := L.row B
        have hUc_eq : U₁ᶜ = {B, F₁, F₂} := by
          ext l; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
          by_cases hl0 : l ∈ Z₀
          · rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
            · simp [hBnU]
            · simp [h, show l ≠ B from fun e => hBnU (e ▸ h), show l ≠ F₁ from fun e => hF1nU (e ▸ h),
                show l ≠ F₂ from fun e => hF2nU (e ▸ h)]
          · have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_eq] at hlc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
            rcases hlc with rfl | rfl <;> simp [hF1nU, hF2nU]
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z B l),
          hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [hBF1, hBF2]), Finset.sum_pair hF12] at htot
        have hdiag : force u z B B = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ E * force u z B E = z B - m μ r_oth * force u z B r_oth - m μ 5 * force u z B 5 -
            m μ F₁ * force u z B F₁ - m μ F₂ * force u z B F₂ := by linear_combination htot
        have hB_za : V.valuation (z B) = a := hZ0_za B hBZ0
        have hwBro : V.valuation (w B - w r_oth) = b := by
          have h1 := light_no_duplicate_in_active M H hne gz gw hU₁ hEU hroU hEr
          rw [show w B - w r_oth = (w B - w E) + (w E - w r_oth) by ring,
            V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq h1.symm), h1]
        have hwB5 : V.valuation (w B - w 5) = b := by
          rw [V.valuation.map_sub_eq_of_lt_left (hwr0_lt.trans_eq hwBb.symm), hwBb]
        have hFz_lt : ∀ x : I, V.valuation (w B - w x) = b → V.valuation (m μ x * force u z B x) < a := fun x hx => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z B x hx (.inl hBnU)
        have hFBE_z : V.valuation (force u z B E) = a := by
          have hv := congrArg V.valuation heq
          rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
          have e1 := hFz_lt r_oth hwBro
          have e2 := hFz_lt 5 hwB5
          have e3 := hFz_lt F₁ (hw_xF B (by simp) F₁ (by simp))
          have e4 := hFz_lt F₂ (hw_xF B (by simp) F₂ (by simp))
          have s1 : V.valuation (z B - m μ r_oth * force u z B r_oth) = a := by
            rw [V.valuation.map_sub_eq_of_lt_left (e1.trans_eq hB_za.symm), hB_za]
          have s2 : V.valuation (z B - m μ r_oth * force u z B r_oth - m μ 5 * force u z B 5) = a := by
            rw [V.valuation.map_sub_eq_of_lt_left (e2.trans_eq s1.symm), s1]
          have s3 : V.valuation (z B - m μ r_oth * force u z B r_oth - m μ 5 * force u z B 5 -
              m μ F₁ * force u z B F₁) = a := by
            rw [V.valuation.map_sub_eq_of_lt_left (e3.trans_eq s2.symm), s2]
          rw [V.valuation.map_sub_eq_of_lt_left (e4.trans_eq s3.symm), s3]
        have hprod : force u z B E * force u w B E = u B E ^ 4 := by
          unfold force; have hd := H.E.dist B E hBE
          calc u B E ^ 3 * (z B - z E) * (u B E ^ 3 * (w B - w E))
              = u B E ^ 4 * (u B E ^ 2 * ((z B - z E) * (w B - w E))) := by ring
            _ = u B E ^ 4 := by rw [hd, mul_one]
        have hv := congrArg V.valuation hprod
        rw [map_mul, map_pow, hFBE_z, hFBE_w] at hv
        exact hv.symm
      -- Now prove `V(sectionEnergy μ u T T) < K` for `T = {F₁, F₂, 5}`!
      let T : Finset I := {F₁, F₂, 5}
      have hT_en_lt : V.valuation (sectionEnergy μ u T T) < K := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have hF_row : ∀ x ∈ ({F₁, F₂} : Finset I),
            V.valuation (∑ y ∈ T, m μ y * force u z x y) ≤ a := by
          intro x hx
          have htot := Lz.row x
          rw [← Finset.sum_add_sum_compl T (fun y => m μ y * force u z x y)] at htot
          have heq : ∑ y ∈ T, m μ y * force u z x y = z x - ∑ y ∈ Tᶜ, m μ y * force u z x y := by
            linear_combination htot
          rw [heq]
          apply V.valuation.map_sub_le (gz x)
          exact sum_val_le fun y hy => by
            rw [map_mul, mval H.hv H.hm, one_mul]
            have hy_mem : y ∈ ({B, E, r_oth} : Finset I) := by
              have hny : y ∉ T := Finset.mem_compl.mp hy
              simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hny
              by_cases hy0 : y ∈ Z₀
              · rw [hZ0_eq, hU1_E] at hy0; simp only [Finset.mem_insert, Finset.mem_singleton] at hy0 ⊢
                rcases hy0 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr (.inl rfl)
                · exact .inr (.inr rfl)
                · exact (hny.2.2 rfl).elim
              · have hyc := Finset.mem_compl.mpr hy0; rw [hZ0c_eq] at hyc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hyc
                rcases hyc with rfl | rfl
                · exact (hny.1 rfl).elim
                · exact (hny.2.1 rfl).elim
            have hxnU : x ∉ U₁ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            exact (hno_out_z x y (by rw [V.valuation.map_sub_swap]; exact hw_xF y hy_mem x hx) (.inl hxnU)).le
        by_cases hdist_F : V.valuation (z F₁ - z F₂) = a
        · -- Subcase `4-zero-A`: distinct outsider z's (`V(z F₁ - z F₂) = a`).
          set MT := max (V.valuation (u F₁ 5)) (max (V.valuation (u F₂ 5)) (V.valuation (u F₁ F₂)))
          by_cases hMT_le1 : MT ≤ 1
          · apply (sum_val_le fun p hp => sum_val_le fun q hq => ?_).trans_lt hK_gt1
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · simp [H.E.diag]
            · exact ((le_max_right ..).trans (le_max_right ..)).trans hMT_le1
            · exact (le_max_left ..).trans hMT_le1
            · rw [H.E.symm]; exact ((le_max_right ..).trans (le_max_right ..)).trans hMT_le1
            · simp [H.E.diag]
            · exact ((le_max_left ..).trans (le_max_right ..)).trans hMT_le1
            · rw [H.E.symm]; exact (le_max_left ..).trans hMT_le1
            · rw [H.E.symm]; exact ((le_max_left ..).trans (le_max_right ..)).trans hMT_le1
            · simp [H.E.diag]
          · push Not at hMT_le1
            -- Every edge of T must achieve MT > 1 (from F₁ and F₂'s z-rows)!
            have hz15 : V.valuation (z F₁ - z 5) = a := by
              rw [V.valuation.map_sub_swap]; exact hZ0_gap 5 (hU1_Z0 h5U) F₁ hF1c
            have hz25 : V.valuation (z F₂ - z 5) = a := by
              rw [V.valuation.map_sub_swap]; exact hZ0_gap 5 (hU1_Z0 h5U) F₂ hF2c
            have hT_tie : ∀ (x y : I), ({x, y} : Finset I) = {F₁, F₂} → x ≠ y →
                V.valuation (z x - z 5) = a → V.valuation (z x - z y) = a →
                (V.valuation (u x 5) = MT → V.valuation (u x y) = MT) ∧
                (V.valuation (u x y) = MT → V.valuation (u x 5) = MT) := by
              intro x y hpair hxy hzx5 hzxy
              have hx_in : x ∈ ({F₁, F₂} : Finset I) := by rw [← hpair]; simp
              have hrx := hF_row x hx_in
              have hT_xy : T = {x, y, 5} := (triple_of_pair hpair).symm
              have hx5 : x ≠ 5 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
                rcases hx_in with rfl | rfl <;> assumption
              have hy5 : y ≠ 5 := by
                have hy_in : y ∈ ({F₁, F₂} : Finset I) := by rw [← hpair]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
                rcases hy_in with rfl | rfl <;> assumption
              rw [hT_xy, Finset.sum_insert (by simp [hxy, hx5]), Finset.sum_pair hy5] at hrx
              have hdiag : force u z x x = 0 := by simp [force]
              rw [hdiag, mul_zero, zero_add] at hrx
              have hv_y : V.valuation (m μ y * force u z x y) = V.valuation (u x y) ^ 3 * a := by
                rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzxy]
              have hv_5 : V.valuation (m μ 5 * force u z x 5) = V.valuation (u x 5) ^ 3 * a := by
                rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzx5]
              have hMT3 : a < MT ^ 3 * a := by
                calc a = 1 * a := (one_mul a).symm
                  _ < MT ^ 3 * a := vg_mul_lt_r (one_lt_pow₀ hMT_le1 (by decide : 3 ≠ 0)) H.ap
              have hux5_le : V.valuation (u x 5) ≤ MT := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
                rcases hx_in with rfl | rfl
                · exact le_max_left ..
                · exact (le_max_left ..).trans (le_max_right ..)
              have huxy_le : V.valuation (u x y) ≤ MT := by
                have : u x y = u F₁ F₂ := by
                  have hx' : x = F₁ ∨ x = F₂ := by simpa using hx_in
                  have hy' : y = F₁ ∨ y = F₂ := by
                    have : y ∈ ({F₁, F₂} : Finset I) := by rw [← hpair]; simp
                    simpa using this
                  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
                  · exact (hxy (hx'.trans hy'.symm)).elim
                  · rw [hx', hy']
                  · rw [hx', hy']; exact H.E.symm F₂ F₁
                  · exact (hxy (hx'.trans hy'.symm)).elim
                rw [this]; exact (le_max_right ..).trans (le_max_right ..)
              constructor
              · intro h5eq
                apply huxy_le.eq_of_not_lt; intro hlt
                have hlt' : V.valuation (m μ y * force u z x y) < V.valuation (m μ 5 * force u z x 5) := by
                  rw [hv_y, hv_5, h5eq]; exact vg_mul_lt_r (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
                rw [V.valuation.map_add_eq_of_lt_right hlt', hv_5, h5eq] at hrx
                exact hMT3.not_ge hrx
              · intro hyeq
                apply hux5_le.eq_of_not_lt; intro hlt
                have hlt' : V.valuation (m μ 5 * force u z x 5) < V.valuation (m μ y * force u z x y) := by
                  rw [hv_y, hv_5, hyeq]; exact vg_mul_lt_r (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
                rw [V.valuation.map_add_eq_of_lt_left hlt', hv_y, hyeq] at hrx
                exact hMT3.not_ge hrx
            have ht1 := hT_tie F₁ F₂ rfl hF12 hz15 hdist_F
            have ht2 := hT_tie F₂ F₁ (Finset.pair_comm _ _) hF12.symm hz25 (by rwa [V.valuation.map_sub_swap])
            have hall_MT : V.valuation (u F₁ 5) = MT ∧ V.valuation (u F₂ 5) = MT := by
              rcases max_choice (V.valuation (u F₁ 5)) (max (V.valuation (u F₂ 5)) (V.valuation (u F₁ F₂))) with h1 | h23
              · have h12 := ht1.1 h1.symm
                rw [H.E.symm F₁ F₂] at h12
                exact ⟨h1.symm, ht2.2 h12⟩
              · rcases max_choice (V.valuation (u F₂ 5)) (V.valuation (u F₁ F₂)) with h2 | h3
                · have h2e : V.valuation (u F₂ 5) = MT := h2.symm.trans h23.symm
                  have h12 := ht2.1 h2e
                  rw [H.E.symm F₂ F₁] at h12
                  exact ⟨ht1.2 h12, h2e⟩
                · have h3e : V.valuation (u F₁ F₂) = MT := h3.symm.trans h23.symm
                  exact ⟨ht1.2 h3e, ht2.2 (by rwa [H.E.symm F₂ F₁])⟩
            -- Translated-z work identity on T with basepoint 5 gives V(sectionEnergy T T) < 1 < K!
            have hw_gap_T : ∀ x ∈ ({F₁, F₂} : Finset I), V.valuation (w x - w 5) = (MT ^ 2 * a)⁻¹ := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · have hm := Cancellation.metric H.E V hF15
                rw [hall_MT.1, hz15] at hm; exact eq_inv_of_mul_eq_one_right hm
              · have hm := Cancellation.metric H.E V hF25
                rw [hall_MT.2, hz25] at hm; exact eq_inv_of_mul_eq_one_right hm
            have hT_id := sectionEnergy_translated_w H.E.swap T 5
            change sectionEnergy μ u T T = (2 : Six.K) * ∑ p ∈ T, m μ p * (∑ q ∈ T, m μ q * force u z p q) * (w p - w 5) at hT_id
            rw [hT_id, map_mul]
            have h2le : V.valuation (2 : Six.K) ≤ 1 := by
              have : (2 : Six.K) = constC (2 : ℂ) := by rw [map_ofNat]
              rw [this]; exact (V.valuation_le_one_iff _).mpr (H.hv _)
            have hsum_lt1 : V.valuation (∑ p ∈ T, m μ p * (∑ q ∈ T, m μ q * force u z p q) * (w p - w 5)) < 1 := by
              apply smallSum zero_lt_one; intro p hp
              by_cases hp5 : p = 5
              · subst hp5; simp
              · have hpF : p ∈ ({F₁, F₂} : Finset I) := by
                  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
                  rcases hp with rfl | rfl | rfl
                  · exact .inl rfl
                  · exact .inr rfl
                  · exact (hp5 rfl).elim
                rw [map_mul, map_mul, mval H.hv H.hm, one_mul, hw_gap_T p hpF]
                have hprod : a * (MT ^ 2 * a)⁻¹ = (MT ^ 2)⁻¹ := by
                  rw [mul_inv, mul_comm (MT ^ 2)⁻¹ a⁻¹, ← mul_assoc, mul_inv_cancel₀ H.ap.ne', one_mul]
                exact (vg_mul_le_r (hF_row p hpF)).trans_lt
                  (hprod.symm ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ hMT_le1 (by decide : 2 ≠ 0)))
            exact ((vg_mul_le_r h2le).trans_lt (by simpa only [one_mul] using hsum_lt1)).trans hK_gt1
        · -- Subcase `4-zero-B`: equal outsider z's (`V(z F₁ - z F₂) < a`)!
          have hzF12_lt' : V.valuation (z F₁ - z F₂) < a := (V.valuation.map_sub_le (gz F₁) (gz F₂)).lt_of_ne hdist_F
          -- Duplicate domination on (F₁, F₂, 5) gives V(u F₁ 5) ≤ 1 and V(u F₂ 5) ≤ 1!
          have hrow_5 : V.valuation (m μ F₁ * force u z 5 F₁ + m μ F₂ * force u z 5 F₂) ≤ a := by
            have hUc_eq : U₁ᶜ = {B, F₁, F₂} := by
              ext l; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
              by_cases hl0 : l ∈ Z₀
              · rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
                · simp [hBnU]
                · simp [h, show l ≠ B from fun e => hBnU (e ▸ h), show l ≠ F₁ from fun e => hF1nU (e ▸ h),
                    show l ≠ F₂ from fun e => hF2nU (e ▸ h)]
              · have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_eq] at hlc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
                rcases hlc with rfl | rfl <;> simp [hF1nU, hF2nU]
            have htot := Lz.row 5
            rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z 5 l),
              hUc_eq, hU1_eq, Finset.sum_insert (by simp [h12, h15]), Finset.sum_pair h25,
              Finset.sum_insert (by simp [hBF1, hBF2]), Finset.sum_pair hF12] at htot
            have hU_5 : m μ r₁ * force u z 5 r₁ + (m μ r₂ * force u z 5 r₂ + m μ 5 * force u z 5 5) =
                CancellingTriple.zNet μ u z 5 r₁ r₂ := by
              unfold CancellingTriple.zNet; simp [force]
            rw [hU_5] at htot
            have heq : m μ F₁ * force u z 5 F₁ + m μ F₂ * force u z 5 F₂ =
                z 5 - CancellingTriple.zNet μ u z 5 r₁ r₂ - m μ B * force u z 5 B := by linear_combination htot
            rw [heq]
            apply V.valuation.map_sub_le (V.valuation.map_sub_le (gz 5) hzNet5_val.le)
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z 5 B (by rw [V.valuation.map_sub_swap, V.valuation.map_sub_eq_of_lt_left (hwr0_lt.trans_eq hwBb.symm), hwBb]) (.inr hBnU)).le
          have hrow_F1 : V.valuation (m μ F₂ * force u z F₁ F₂ + m μ 5 * force u z F₁ 5) ≤ a := by
            have h := hF_row F₁ (by simp)
            simp only [T, Finset.sum_insert (show F₁ ∉ ({F₂, 5} : Finset I) by simp [hF12, hF15]),
              Finset.sum_pair hF25] at h
            have hdiag : force u z F₁ F₁ = 0 := by simp [force]
            rwa [hdiag, mul_zero, zero_add] at h
          have hdom5 := dup_domination_z H hF12 hF15 hF25 hzF12_lt'
            (by rw [V.valuation.map_sub_swap]; exact hZ0_gap 5 (hU1_Z0 h5U) F₁ hF1c)
            (by rw [V.valuation.map_sub_swap]; exact hZ0_gap 5 (hU1_Z0 h5U) F₂ hF2c)
            hrow_5 hrow_F1
          -- Now F₁'s z-row gives V(force u z F₁ F₂) ≤ a, and F₁'s w-row gives V(force u w F₁ F₂) < b!
          have hF12_z : V.valuation (force u z F₁ F₂) ≤ a := by
            have h5_le : V.valuation (m μ 5 * force u z F₁ 5) ≤ a := by
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow,
                V.valuation.map_sub_swap (z F₁), hZ0_gap 5 (hU1_Z0 h5U) F₁ hF1c]
              exact (vg_mul_le_r (pow_le_one' hdom5.1 3)).trans (by rw [one_mul])
            have h1 := V.valuation.map_sub_le hrow_F1 h5_le
            rwa [add_sub_cancel_right, map_mul, mval H.hv H.hm, one_mul] at h1
          have hF12_w : V.valuation (force u w F₁ F₂) < b := by
            have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
            have htot := Lw.row F₁
            rw [← Finset.sum_add_sum_compl Z₀ (fun l => m μ l * force u w F₁ l),
              hZ0c_eq, Finset.sum_pair hF12] at htot
            have hdiag : force u w F₁ F₁ = 0 := by simp [force]
            rw [hdiag, mul_zero, zero_add] at htot
            have heq : m μ F₂ * force u w F₁ F₂ = w F₁ - ∑ l ∈ Z₀, m μ l * force u w F₁ l := by
              linear_combination htot
            have hv := congrArg V.valuation heq
            rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
            apply V.valuation.map_sub_lt hwF1_lt
            exact smallSum H.bp fun l hl => by
              rw [map_mul, mval H.hv H.hm, one_mul]
              exact hno_w_pair F₁ l (by rw [V.valuation.map_sub_swap]; exact hZ0_gap l hl F₁ hF1c)
          -- Multiply: V(u F₁ F₂)^4 = V(force u z F₁ F₂) * V(force u w F₁ F₂) < a * b = K^4 -> V(u F₁ F₂) < K!
          have huF12_ltK : V.valuation (u F₁ F₂) < K := by
            have hprod : force u z F₁ F₂ * force u w F₁ F₂ = u F₁ F₂ ^ 4 := by
              unfold force; have hd := H.E.dist F₁ F₂ hF12
              calc u F₁ F₂ ^ 3 * (z F₁ - z F₂) * (u F₁ F₂ ^ 3 * (w F₁ - w F₂))
                  = u F₁ F₂ ^ 4 * (u F₁ F₂ ^ 2 * ((z F₁ - z F₂) * (w F₁ - w F₂))) := by ring
                _ = u F₁ F₂ ^ 4 := by rw [hd, mul_one]
            have h4 : V.valuation (u F₁ F₂) ^ 4 < K ^ 4 := by
              rw [← map_pow, ← hprod, map_mul, hK4_eq]
              exact (vg_mul_le_r hF12_z).trans_lt (vg_mul_lt_l hF12_w H.ap)
            by_contra! hge
            exact h4.not_ge (pow_le_pow_left' hge 4)
          -- All 3 edges of T have V(u) < K -> V(sectionEnergy T T) < K!
          have hKp : 0 < K := zero_lt_one.trans hK_gt1
          apply smallSum hKp; intro p hp; apply smallSum hKp; intro q hq
          rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · simp [H.E.diag, hKp]
          · exact huF12_ltK
          · exact hdom5.1.trans_lt hK_gt1
          · rw [H.E.symm]; exact huF12_ltK
          · simp [H.E.diag, hKp]
          · exact hdom5.2.1.trans_lt hK_gt1
          · rw [H.E.symm]; exact hdom5.1.trans_lt hK_gt1
          · rw [H.E.symm]; exact hdom5.2.1.trans_lt hK_gt1
          · simp [H.E.diag, hKp]
      -- Total energy contradiction in `4-zero`:
      -- Partition all 15 pairs into U₁, T = {F₁, F₂, 5}, {(B, E)}, and the other 8 pairs (all < 1 < K)!
      have hU1_en : V.valuation (sectionEnergy μ u U₁ U₁) < K := by
        apply u1_energy_lt H M gw hU₁ h5U hK_gt1.le
        intro p hp hp5 q hq
        have hqc : q ∈ ({B, F₁, F₂} : Finset I) := by
          by_cases hq0 : q ∈ Z₀
          · rw [hZ0_eq] at hq0; rcases Finset.mem_insert.mp hq0 with rfl | h
            · simp
            · exact (hq h).elim
          · have hqc' := Finset.mem_compl.mpr hq0; rw [hZ0c_eq] at hqc'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqc' ⊢
            rcases hqc' with rfl | rfl <;> simp
        have hp_mem : p ∈ ({E, r_oth} : Finset I) := by
          rw [hU1_E] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          rcases hp with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
          · exact (hp5 rfl).elim
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hqc
        rcases hp_mem with hp' | hp' <;> rcases hqc with hq' | hq' | hq' <;> rw [hp', hq']
        · rw [H.E.symm]
        · exact (hu_xF_lt1 E (by simp) F₁ (by simp)).le.trans hK_gt1.le
        · exact (hu_xF_lt1 E (by simp) F₂ (by simp)).le.trans hK_gt1.le
        · rw [H.E.symm]; exact huBro_lt1.le.trans hK_gt1.le
        · exact (hu_xF_lt1 r_oth (by simp) F₁ (by simp)).le.trans hK_gt1.le
        · exact (hu_xF_lt1 r_oth (by simp) F₂ (by simp)).le.trans hK_gt1.le
      have hpart := energy_partition H.E (S := U₁) rfl
      have hUc_eq : U₁ᶜ = {B, F₁, F₂} := by
        ext l; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
        by_cases hl0 : l ∈ Z₀
        · rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
          · simp [hBnU]
          · simp [h, show l ≠ B from fun e => hBnU (e ▸ h), show l ≠ F₁ from fun e => hF1nU (e ▸ h),
              show l ≠ F₂ from fun e => hF2nU (e ▸ h)]
        · have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_eq] at hlc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
          rcases hlc with rfl | rfl <;> simp [hF1nU, hF2nU]
      -- Expand sectionEnergy univ = sectionEnergy U₁ + sectionEnergy T + 2 * pair B E + 2 * (8 tiny pairs)!
      have h2_BE : 2 * Cut.pair (m μ) u B E =
          realK (2 * c) - sectionEnergy μ u U₁ U₁ - sectionEnergy μ u T T -
          2 * Cut.pair (m μ) u B r_oth - 2 * Cut.pair (m μ) u B 5 -
          2 * Cut.pair (m μ) u B F₁ - 2 * Cut.pair (m μ) u B F₂ -
          2 * Cut.pair (m μ) u E F₁ - 2 * Cut.pair (m μ) u E F₂ -
          2 * Cut.pair (m μ) u r_oth F₁ - 2 * Cut.pair (m μ) u r_oth F₂ := by
        have hT_exp : sectionEnergy μ u T T =
            2 * Cut.pair (m μ) u F₁ F₂ + 2 * Cut.pair (m μ) u 5 F₁ + 2 * Cut.pair (m μ) u 5 F₂ := by
          unfold sectionEnergy
          simp only [T, Finset.sum_insert (show F₁ ∉ ({F₂, 5} : Finset I) by simp [hF12, hF15]),
            Finset.sum_pair hF25, Cut.pair, H.E.diag, mul_zero, zero_add, add_zero,
            H.E.symm F₂ F₁, H.E.symm F₁ 5, H.E.symm F₂ 5]
          ring
        have hUc_exp : sectionEnergy μ u U₁ᶜ U₁ᶜ =
            2 * Cut.pair (m μ) u B F₁ + 2 * Cut.pair (m μ) u B F₂ + 2 * Cut.pair (m μ) u F₁ F₂ := by
          unfold sectionEnergy
          rw [hUc_eq]
          simp only [Finset.sum_insert (show B ∉ ({F₁, F₂} : Finset I) by simp [hBF1, hBF2]),
            Finset.sum_pair hF12, Cut.pair, H.E.diag, mul_zero, zero_add, add_zero,
            H.E.symm F₁ B, H.E.symm F₂ B, H.E.symm F₂ F₁]
          ring
        have hcr_exp : sectionEnergy μ u U₁ U₁ᶜ =
            Cut.pair (m μ) u B E + Cut.pair (m μ) u E F₁ + Cut.pair (m μ) u E F₂ +
            Cut.pair (m μ) u B r_oth + Cut.pair (m μ) u r_oth F₁ + Cut.pair (m μ) u r_oth F₂ +
            Cut.pair (m μ) u B 5 + Cut.pair (m μ) u 5 F₁ + Cut.pair (m μ) u 5 F₂ := by
          unfold sectionEnergy
          rw [hUc_eq, hU1_E]
          simp only [Finset.sum_insert (show E ∉ ({r_oth, 5} : Finset I) by simp [hEr, hE5]),
            Finset.sum_pair hr5, Finset.sum_insert (show B ∉ ({F₁, F₂} : Finset I) by simp [hBF1, hBF2]),
            Finset.sum_pair hF12, Cut.pair, H.E.symm E B, H.E.symm r_oth B, H.E.symm 5 B]
          ring
        rw [hUc_exp, hcr_exp] at hpart
        linear_combination hpart + hT_exp
      have h2v : V.valuation (2 : Six.K) = 1 := by
        rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
      have h2p_ltK : ∀ x y : I, V.valuation (u x y) < K → V.valuation (2 * Cut.pair (m μ) u x y) < K := fun x y hxy => by
        rw [map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hxy
      have hRHS_ltK : V.valuation (2 * Cut.pair (m μ) u B E) < K := by
        rw [h2_BE]
        exact V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt hK_gt1) hU1_en)
          hT_en_lt)
          (h2p_ltK B r_oth (huBro_lt1.trans hK_gt1)))
          (h2p_ltK B 5 (huB5_lt1.trans hK_gt1)))
          (h2p_ltK B F₁ ((hu_xF_lt1 B (by simp) F₁ (by simp)).trans hK_gt1)))
          (h2p_ltK B F₂ ((hu_xF_lt1 B (by simp) F₂ (by simp)).trans hK_gt1)))
          (h2p_ltK E F₁ ((hu_xF_lt1 E (by simp) F₁ (by simp)).trans hK_gt1)))
          (h2p_ltK E F₂ ((hu_xF_lt1 E (by simp) F₂ (by simp)).trans hK_gt1)))
          (h2p_ltK r_oth F₁ ((hu_xF_lt1 r_oth (by simp) F₁ (by simp)).trans hK_gt1)))
          (h2p_ltK r_oth F₂ ((hu_xF_lt1 r_oth (by simp) F₂ (by simp)).trans hK_gt1))
      rw [map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul,
        mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul] at hRHS_ltK
      exact lt_irrefl K hRHS_ltK

private lemma collinear_k4_opp {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ} {F₁ F₂ B : I}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (D : K4Data μ z w u V a b U₁ F₁ F₂ B)
    (hzF12_lt : V.valuation (z F₁ - z F₂) < a)
    (hwF1_b : V.valuation (w F₁) = b) (hwF2_b : V.valuation (w F₂) = b)
    (hwF12_opp : V.valuation (w F₁ + w F₂) < b)
    (hzF1_h : V.valuation (z F₁ - realK (-((3 + μ) / 2)) * z 5) < a)
    (hzF2_h : V.valuation (z F₂ - realK (-((3 + μ) / 2)) * z 5) < a) : False := by
      rcases D with ⟨hF12, hZ0c_eq, hF1c, hF2c, hBZ0, hBnU, hZ0_eq, hB5, hF15, hF25,
        hBF1, hBF2, hF1nU, hF2nU, hzF_sum, hB_endpt_props, _⟩
      rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
        h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
        hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
        hzNet5_val, hreal_prop,
        hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
      set A_sum := wFibreZSum μ z w V b
      set Z₀ := mainZClass z V a
      have hwF12_b : V.valuation (w F₁ - w F₂) = b := by
        have h2v : V.valuation (2 : K) = 1 := by
          rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
        have h2w : V.valuation (2 * w F₁) = b := by rw [map_mul, h2v, one_mul, hwF1_b]
        rw [show w F₁ - w F₂ = 2 * w F₁ - (w F₁ + w F₂) by ring,
          V.valuation.map_sub_eq_of_lt_left (hwF12_opp.trans_eq h2w.symm), h2w]
      -- First prove F₁, F₂, B all lie in w-fibres of U₁!
      have hF_in_U1w : ∀ F ∈ ({F₁, F₂} : Finset I), ∃ r ∈ U₁, V.valuation (w F - w r) < b := by
        intro F hF
        have hFz : V.valuation (z F - realK (-((3 + μ) / 2)) * z 5) < a := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> assumption
        have hF_oth : ∀ F' ∈ ({F₁, F₂} : Finset I), F' ≠ F → V.valuation (w F' - w F) = b := fun F' hF' hne' => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF hF'
          rcases hF with rfl | rfl <;> rcases hF' with rfl | rfl
          · exact (hne' rfl).elim
          · rwa [V.valuation.map_sub_swap]
          · exact hwF12_b
          · exact (hne' rfl).elim
        by_contra! hall
        have hsep : ∀ r ∈ U₁, V.valuation (w F - w r) = b := fun r hr =>
          (V.valuation.map_sub_le (gw F) (gw r)).antisymm (hall r hr)
        have hlt := hA_out F hsep
        let WF := Finset.univ.filter fun l => V.valuation (w l - w F) < b
        have hWF_sub : WF ⊆ {F, B} := fun l hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hlU : l ∈ U₁
          · have h1 := (Finset.mem_filter.mp hl).2; rw [V.valuation.map_sub_swap] at h1
            exact (h1.ne (hsep l hlU)).elim
          · by_cases hlB : l = B
            · exact .inr hlB
            · have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => by
                rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
                · exact hlB rfl
                · exact hlU h
              rw [hZ0c_eq] at hlc
              left; by_contra hlF
              exact (Finset.mem_filter.mp hl).2.ne (hF_oth l hlc hlF)
        have hF_in : F ∈ WF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩
        have hF5 : F ≠ 5 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF; rcases hF with rfl | rfl <;> assumption
        have hFB : F ≠ B := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl
          · exact hBF1.symm
          · exact hBF2.symm
        by_cases hB_in : B ∈ WF
        · have hWF_eq : WF = {F, B} := Finset.Subset.antisymm hWF_sub
            (Finset.insert_subset_iff.mpr ⟨hF_in, Finset.singleton_subset_iff.mpr hB_in⟩)
          have hA_cl : V.valuation (A_sum F - realK (-((1 + μ) / 2)) * z 5) < a := by
            change V.valuation ((∑ l ∈ WF, m μ l * z l) - realK (-((1 + μ) / 2)) * z 5) < a
            rw [hWF_eq, Finset.sum_pair hFB, mass_eq_one_m hF5, mass_eq_one_m hB5, one_mul, one_mul]
            have hrew : z F + z B - realK (-((1 + μ) / 2)) * z 5 =
                (z F - realK (-((3 + μ) / 2)) * z 5) + (z B - z 5) := by
              rw [show realK (-((1 + μ) / 2)) = realK (-((3 + μ) / 2)) + realK 1 by rw [← map_add]; congr 1; ring,
                map_one]; ring
            rw [hrew]; exact V.valuation.map_add_lt hFz (Finset.mem_filter.mp hBZ0).2
          have h1 : V.valuation (realK (-((1 + μ) / 2)) * z 5) < a := by
            rw [show realK (-((1 + μ) / 2)) * z 5 = A_sum F - (A_sum F - realK (-((1 + μ) / 2)) * z 5) by ring]
            exact V.valuation.map_sub_lt hlt hA_cl
          rw [map_mul, realK_val H (by linarith), one_mul, hz5a] at h1
          exact lt_irrefl a h1
        · have hWF_eq : WF = {F} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hF_in, fun l hl => by
            have hl' := hWF_sub hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
            rcases hl' with rfl | rfl
            · rfl
            · exact (hB_in hl).elim⟩
          have hAF : A_sum F = z F := by
            change ∑ l ∈ WF, m μ l * z l = z F
            rw [hWF_eq, Finset.sum_singleton, mass_eq_one_m hF5, one_mul]
          have h1 : V.valuation (realK (-((3 + μ) / 2)) * z 5) < a := by
            rw [show realK (-((3 + μ) / 2)) * z 5 = A_sum F - (z F - realK (-((3 + μ) / 2)) * z 5) by rw [hAF]; ring]
            exact V.valuation.map_sub_lt hlt hFz
          rw [map_mul, realK_val H (by linarith), one_mul, hz5a] at h1
          exact lt_irrefl a h1
      obtain ⟨s₁, hs1U, hwF1s1⟩ := hF_in_U1w F₁ (by simp)
      obtain ⟨s₂, hs2U, hwF2s2⟩ := hF_in_U1w F₂ (by simp)
      have hs12 : s₁ ≠ s₂ := fun e => by
        subst e
        rw [V.valuation.map_sub_swap (w F₂) (w s₁)] at hwF2s2
        exact (V.valuation.map_add_lt hwF1s1 hwF2s2).ne (by rwa [sub_add_sub_cancel])
      have hB_in_U1w : ∃ rB ∈ U₁, V.valuation (w B - w rB) < b := by
        by_contra! hall
        have hsep : ∀ r ∈ U₁, V.valuation (w B - w r) = b := fun r hr =>
          (V.valuation.map_sub_le (gw B) (gw r)).antisymm (hall r hr)
        have hlt := hA_out B hsep
        let WB := Finset.univ.filter fun l => V.valuation (w l - w B) < b
        have hWB_eq : WB = {B} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩, fun l hl => by
            by_contra hlB
            by_cases hlU : l ∈ U₁
            · have h1 := (Finset.mem_filter.mp hl).2; rw [V.valuation.map_sub_swap] at h1
              exact h1.ne (hsep l hlU)
            · have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => by
                rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
                · exact hlB rfl
                · exact hlU h
              rw [hZ0c_eq] at hlc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
              rcases hlc with rfl | rfl
              · have h1 := (Finset.mem_filter.mp hl).2; rw [V.valuation.map_sub_swap] at h1
                exact (V.valuation.map_add_lt h1 hwF1s1).ne (by rw [sub_add_sub_cancel]; exact hsep s₁ hs1U)
              · have h1 := (Finset.mem_filter.mp hl).2; rw [V.valuation.map_sub_swap] at h1
                exact (V.valuation.map_add_lt h1 hwF2s2).ne (by rw [sub_add_sub_cancel]; exact hsep s₂ hs2U)⟩
        have hAB : A_sum B = z B := by
          change ∑ l ∈ WB, m μ l * z l = z B
          rw [hWB_eq, Finset.sum_singleton, mass_eq_one_m hB5, one_mul]
        rw [hAB, hZ0_za B hBZ0] at hlt; exact lt_irrefl a hlt
      obtain ⟨rB, hrBU, hwBrB⟩ := hB_in_U1w
      -- Exact real coefficients of A_sum r / z 5!
      have hA_coeff : ∀ r ∈ U₁,
          V.valuation (A_sum r - realK (mass μ r + (if r = rB then 1 else 0) -
            (if r = s₁ ∨ r = s₂ then (3 + μ) / 2 else 0)) * z 5) < a := by
        intro r hr
        let Wr := Finset.univ.filter fun l => V.valuation (w l - w r) < b
        have hWr_mem : ∀ l : I, l ∈ Wr ↔
            l = r ∨ (l = B ∧ r = rB) ∨ (l = F₁ ∧ r = s₁) ∨ (l = F₂ ∧ r = s₂) := by
          intro l; simp only [Wr, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hl
            by_cases hlU : l ∈ U₁
            · left; by_contra hlr
              exact hl.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hlU hr hlr)
            · by_cases hlB : l = B
              · subst l; right; left; refine ⟨rfl, ?_⟩
                by_contra hrrB
                rw [V.valuation.map_sub_swap (w B) (w rB)] at hwBrB
                exact (V.valuation.map_add_lt hwBrB hl).ne (by
                  rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hrBU hr (Ne.symm hrrB))
              · have hlc : l ∈ Z₀ᶜ := Finset.mem_compl.mpr fun hl0 => by
                  rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
                  · exact hlB rfl
                  · exact hlU h
                rw [hZ0c_eq] at hlc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
                rcases hlc with hl' | hl'
                · right; right; left; refine ⟨hl', ?_⟩
                  by_contra hrr1
                  have hswap : V.valuation (w s₁ - w F₁) < b := by rwa [V.valuation.map_sub_swap]
                  exact (V.valuation.map_add_lt hswap (hl' ▸ hl)).ne (by
                    rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hs1U hr (Ne.symm hrr1))
                · right; right; right; refine ⟨hl', ?_⟩
                  by_contra hrr2
                  have hswap : V.valuation (w s₂ - w F₂) < b := by rwa [V.valuation.map_sub_swap]
                  exact (V.valuation.map_add_lt hswap (hl' ▸ hl)).ne (by
                    rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hs2U hr (Ne.symm hrr2))
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · simp [H.bp]
            · exact hwBrB
            · exact hwF1s1
            · exact hwF2s2
        have hsum_Wr : A_sum r = m μ r * z r + (if r = rB then z B else 0) +
            (if r = s₁ then z F₁ else 0) + (if r = s₂ then z F₂ else 0) := by
          change ∑ l ∈ Wr, m μ l * z l = _
          have hWr_eq : Wr = insert r ((if r = rB then {B} else ∅) ∪
              ((if r = s₁ then {F₁} else ∅) ∪ (if r = s₂ then {F₂} else ∅))) := by
            ext l; rw [hWr_mem]
            simp only [Finset.mem_insert, Finset.mem_union, mem_if_singleton]
          rw [hWr_eq, Finset.sum_insert (by
            split_ifs <;> simp [show r ≠ B from fun e => hBnU (e ▸ hr),
              show r ≠ F₁ from fun e => hF1nU (e ▸ hr), show r ≠ F₂ from fun e => hF2nU (e ▸ hr)]),
            Finset.sum_union (by split_ifs <;> simp [hBF1, hBF2]),
            Finset.sum_union (by split_ifs <;> simp [hF12])]
          split_ifs <;> simp [mass_eq_one_m hB5, mass_eq_one_m hF15, mass_eq_one_m hF25, add_assoc]
        rw [hsum_Wr]
        have hif_or : (if r = s₁ ∨ r = s₂ then (3 + μ) / 2 else (0 : ℝ)) =
            (if r = s₁ then (3 + μ) / 2 else 0) + (if r = s₂ then (3 + μ) / 2 else 0) := by
          by_cases e1 : r = s₁
          · have e2 : r ≠ s₂ := fun h => hs12 (e1.symm.trans h)
            rw [if_pos (.inl e1), if_pos e1, if_neg e2, add_zero]
          · by_cases e2 : r = s₂
            · rw [if_pos (.inr e2), if_neg e1, if_pos e2, zero_add]
            · rw [if_neg (not_or.mpr ⟨e1, e2⟩), if_neg e1, if_neg e2, add_zero]
        rw [hif_or]
        have hrew : m μ r * z r + (if r = rB then z B else 0) +
            (if r = s₁ then z F₁ else 0) + (if r = s₂ then z F₂ else 0) -
            realK (mass μ r + (if r = rB then 1 else 0) -
              ((if r = s₁ then (3 + μ) / 2 else 0) + (if r = s₂ then (3 + μ) / 2 else 0))) * z 5 =
            m μ r * (z r - z 5) + (if r = rB then z B - z 5 else 0) +
            (if r = s₁ then z F₁ - realK (-((3 + μ) / 2)) * z 5 else 0) +
            (if r = s₂ then z F₂ - realK (-((3 + μ) / 2)) * z 5 else 0) := by
          split_ifs <;> simp only [map_sub, map_add, map_neg, map_zero, map_one, real_mass] <;> ring
        rw [hrew]
        apply V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_) ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hU1_Z0 hr)).2
        · split_ifs
          · exact (Finset.mem_filter.mp hBZ0).2
          · simp [H.ap]
        · split_ifs
          · exact hzF1_h
          · simp [H.ap]
        · split_ifs
          · exact hzF2_h
          · simp [H.ap]
      have ⟨hc1_eq, hc5_eq, hc2_ne⟩ := hreal_prop hz5a _ _ _
        (hA_coeff r₁ hr1U) (hA_coeff r₂ hr2U) (hA_coeff 5 h5U)
      -- Deduce: rB ∈ {r₁, r₂}, and {s₁, s₂} = {rB, 5}!
      have hws1s2_opp : V.valuation (w s₁ + w s₂) < b := by
        rw [show w s₁ + w s₂ = (w F₁ + w F₂) - (w F₁ - w s₁) - (w F₂ - w s₂) by ring]
        exact V.valuation.map_sub_lt (V.valuation.map_sub_lt hwF12_opp hwF1s1) hwF2s2
      have hZ0_wsum : V.valuation (w r₁ + w r₂ + m μ 5 * w 5 + w rB) < b := by
        have h := hzFib_sum_w 5
        change V.valuation (∑ l ∈ Z₀, m μ l * w l) < b at h
        rw [hZ0_eq, Finset.sum_insert hBnU, hU1_eq, Finset.sum_insert (by simp [h12, h15]),
          Finset.sum_pair h25, mass_eq_one_m hB5, mass_eq_one_m h15, mass_eq_one_m h25,
          one_mul, one_mul, one_mul] at h
        have hrew : w r₁ + w r₂ + m μ 5 * w 5 + w rB =
            (w B + (w r₁ + (w r₂ + m μ 5 * w 5))) - (w B - w rB) := by ring
        rw [hrew]; exact V.valuation.map_sub_lt h hwBrB
      have hmatch_case : (rB = r₁ ∧ ({s₁, s₂} : Finset I) = {r₁, 5}) ∨
          (rB = r₂ ∧ ({s₁, s₂} : Finset I) = {r₂, 5}) := by
        have hs1_in := hs1U; have hs2_in := hs2U; have hrB_in := hrBU
        rw [hU1_eq] at hs1_in hs2_in hrB_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs1_in hs2_in hrB_in
        -- Helper: if {s₁, s₂} = {r₁, r₂} and rB = 5, then w r₁ + w r₂ ≈ 0 -> V(w 5) < b -> α = 1!
        have hnot_r1r2_5 : rB = 5 → V.valuation (w r₁ + w r₂) < b → False := fun hrB5 hopp => by
          have hw5_lt : V.valuation (w 5) < b := by
            have hrew : realK (1 + μ) * w 5 = (w r₁ + w r₂ + m μ 5 * w 5 + w rB) - (w r₁ + w r₂) := by
              rw [hrB5, ← real_mass μ 5, hm_five, map_add, map_one]; ring
            have hlt := V.valuation.map_sub_lt hZ0_wsum hopp
            rw [← hrew, map_mul, realK_val H (by linarith), one_mul] at hlt
            exact hlt
          have hw1_b : V.valuation (w r₁) = b := (gw r₁).antisymm (le_of_not_gt fun h1lt =>
            (V.valuation.map_sub_lt h1lt hw5_lt).ne hw15)
          have hrew : realK (α - 1) * w r₁ =
              ((w r₂ - w 5) - realK α * (w 5 - w r₁)) - (w r₁ + w r₂) + realK (α + 1) * w 5 := by
            rw [map_sub, map_add, map_one]; ring
          have hterm5 : V.valuation (realK (α + 1) * w 5) < b := by
            rw [map_mul]; exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv ((α + 1 : ℝ) : ℂ)))).trans_lt
              (by simpa only [one_mul] using hw5_lt)
          have hlt := V.valuation.map_add_lt (V.valuation.map_sub_lt hw_ratio hopp) hterm5
          rw [← hrew, map_mul, realK_val H (sub_ne_zero.mpr hα_ne1),
            one_mul, hw1_b] at hlt
          exact lt_irrefl b hlt
        rcases hrB_in with rfl | rfl | rfl <;>
        rcases hs1_in with rfl | rfl | rfl <;>
        rcases hs2_in with rfl | rfl | rfl
        all_goals try exact (hs12 rfl).elim
        all_goals try (simp [h12, h12.symm, h15, h15.symm, h25, h25.symm, hm_one_of_ne5, hm_five] at hc1_eq hc5_eq; nlinarith)
        · exact .inl ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, Finset.pair_comm _ _⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, Finset.pair_comm _ _⟩
        · exact (hnot_r1r2_5 rfl hws1s2_opp).elim
        · exact (hnot_r1r2_5 rfl (by rwa [add_comm])).elim
      -- Symmetrize into E = rB, r_oth = other endpoint, FE ∈ {F₁, F₂} matching E, F5 ∈ {F₁, F₂} matching 5!
      have hex_sym : ∃ (E r_oth FE F5 : I),
          U₁ = {E, r_oth, 5} ∧ E ≠ r_oth ∧ E ≠ 5 ∧ r_oth ≠ 5 ∧
          Z₀ᶜ = {FE, F5} ∧ FE ≠ F5 ∧
          V.valuation (w B - w E) < b ∧ V.valuation (w FE - w E) < b ∧
          V.valuation (w F5 - w 5) < b ∧ V.valuation (w E) = b ∧ V.valuation (w 5) = b ∧
          V.valuation (z FE - z F5) < a ∧ V.valuation (w FE - w F5) = b := by
        have hpack : ∀ (E r_oth : I), U₁ = {E, r_oth, 5} → E ≠ r_oth → E ≠ 5 → r_oth ≠ 5 →
            rB = E → ({s₁, s₂} : Finset I) = {E, 5} →
            ∃ FE F5 : I, Z₀ᶜ = {FE, F5} ∧ FE ≠ F5 ∧
              V.valuation (w FE - w E) < b ∧ V.valuation (w F5 - w 5) < b ∧
              V.valuation (w E) = b ∧ V.valuation (w 5) = b ∧
              V.valuation (z FE - z F5) < a ∧ V.valuation (w FE - w F5) = b := by
          intro E r_oth _ _ hE5 _ _ hpair
          have hs1_in : s₁ ∈ ({E, 5} : Finset I) := by rw [← hpair]; simp
          have hs2_in : s₂ ∈ ({E, 5} : Finset I) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs1_in hs2_in
          rcases hs1_in with h1 | h1 <;> rcases hs2_in with h2 | h2
          · exact (hs12 (h1.trans h2.symm)).elim
          · have hF1E : V.valuation (w F₁ - w E) < b := h1 ▸ hwF1s1
            have hF25 : V.valuation (w F₂ - w 5) < b := h2 ▸ hwF2s2
            have hwEb : V.valuation (w E) = b := by
              have hswap : V.valuation (w E - w F₁) < b := by rwa [V.valuation.map_sub_swap]
              simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hswap.trans_eq hwF1_b.symm)).trans hwF1_b
            have hw5b : V.valuation (w 5) = b := by
              have hswap : V.valuation (w 5 - w F₂) < b := by rwa [V.valuation.map_sub_swap]
              simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hswap.trans_eq hwF2_b.symm)).trans hwF2_b
            exact ⟨F₁, F₂, hZ0c_eq, hF12, hF1E, hF25, hwEb, hw5b, hzF12_lt, hwF12_b⟩
          · have hF2E : V.valuation (w F₂ - w E) < b := h2 ▸ hwF2s2
            have hF15 : V.valuation (w F₁ - w 5) < b := h1 ▸ hwF1s1
            have hwEb : V.valuation (w E) = b := by
              have hswap : V.valuation (w E - w F₂) < b := by rwa [V.valuation.map_sub_swap]
              simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hswap.trans_eq hwF2_b.symm)).trans hwF2_b
            have hw5b : V.valuation (w 5) = b := by
              have hswap : V.valuation (w 5 - w F₁) < b := by rwa [V.valuation.map_sub_swap]
              simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hswap.trans_eq hwF1_b.symm)).trans hwF1_b
            exact ⟨F₂, F₁, by rw [hZ0c_eq, Finset.pair_comm], hF12.symm, hF2E, hF15, hwEb, hw5b,
              by rwa [V.valuation.map_sub_swap], by rwa [V.valuation.map_sub_swap]⟩
          · exact (hs12 (h1.trans h2.symm)).elim
        rcases hmatch_case with ⟨hrB1, hp1⟩ | ⟨hrB2, hp2⟩
        · obtain ⟨FE, F5, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpack r₁ r₂ hU1_eq h12 h15 h25 hrB1 hp1
          exact ⟨r₁, r₂, FE, F5, hU1_eq, h12, h15, h25, h1, h2, hrB1 ▸ hwBrB, h3, h4, h5, h6, h7, h8⟩
        · have hU1_2 : U₁ = {r₂, r₁, 5} := hU1_eq.trans triple_swap12
          obtain ⟨FE, F5, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpack r₂ r₁ hU1_2 h12.symm h25 h15 hrB2 hp2
          exact ⟨r₂, r₁, FE, F5, hU1_2, h12.symm, h25, h15, h1, h2, hrB2 ▸ hwBrB, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨E, r_oth, FE, F5, hU1_E, hEr, hE5, hr5, hZ0c_EF, hFEF5, hwBE, hwFEE, hwF55, hwEb, hw5b, hzFEF5, hwFEF5⟩ := hex_sym
      have ⟨_, hK_gt1, huBro_lt1, huB5_lt1⟩ := hB_endpt_props E r_oth hU1_E hEr hE5 hr5 hwBE hwEb
      set K := V.valuation (u B E)
      have hEU : E ∈ U₁ := by rw [hU1_E]; simp
      have hroU : r_oth ∈ U₁ := by rw [hU1_E]; simp
      have hFEc : FE ∈ Z₀ᶜ := by rw [hZ0c_EF]; simp
      have hF5c : F5 ∈ Z₀ᶜ := by rw [hZ0c_EF]; simp
      have hFEnU : FE ∉ U₁ := fun h => (Finset.mem_compl.mp hFEc) (hU1_Z0 h)
      have hF5nU : F5 ∉ U₁ := fun h => (Finset.mem_compl.mp hF5c) (hU1_Z0 h)
      have hBE : B ≠ E := fun e => hBnU (e ▸ hEU)
      have hBFE : B ≠ FE := fun e => (Finset.mem_compl.mp hFEc) (e ▸ hBZ0)
      have hBF5 : B ≠ F5 := fun e => (Finset.mem_compl.mp hF5c) (e ▸ hBZ0)
      have hEFE : E ≠ FE := fun e => hFEnU (e ▸ hEU)
      have hUc_eq : U₁ᶜ = {B, FE, F5} := by
        ext l; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
        by_cases hl0 : l ∈ Z₀
        · rw [hZ0_eq] at hl0; rcases Finset.mem_insert.mp hl0 with rfl | h
          · simp [hBnU]
          · simp [h, show l ≠ B from fun e => hBnU (e ▸ h), show l ≠ FE from fun e => hFEnU (e ▸ h),
              show l ≠ F5 from fun e => hF5nU (e ▸ h)]
        · have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_EF] at hlc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
          rcases hlc with rfl | rfl <;> simp [hFEnU, hF5nU]
      -- Cross w-gaps = b for non-matching pairs between Z₀ and {FE, F5}:
      have hw_BE_F5 : V.valuation (w B - w F5) = b := by
        have hE5w := light_no_duplicate_in_active M H hne gz gw hU₁ hEU h5U hE5
        rw [show w B - w F5 = (w B - w E) + (w E - w 5) - (w F5 - w 5) by ring]
        have h1 : V.valuation ((w B - w E) + (w E - w 5)) = b := by
          rw [V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq hE5w.symm), hE5w]
        rw [V.valuation.map_sub_eq_of_lt_left (hwF55.trans_eq h1.symm), h1]
      have hw_E_F5 : V.valuation (w E - w F5) = b := by
        have hE5w := light_no_duplicate_in_active M H hne gz gw hU₁ hEU h5U hE5
        rw [show w E - w F5 = (w E - w 5) - (w F5 - w 5) by ring,
          V.valuation.map_sub_eq_of_lt_left (hwF55.trans_eq hE5w.symm), hE5w]
      have hw_ro_FE : V.valuation (w r_oth - w FE) = b := by
        have hroEw := light_no_duplicate_in_active M H hne gz gw hU₁ hroU hEU hEr.symm
        rw [show w r_oth - w FE = (w r_oth - w E) - (w FE - w E) by ring,
          V.valuation.map_sub_eq_of_lt_left (hwFEE.trans_eq hroEw.symm), hroEw]
      have hw_ro_F5 : V.valuation (w r_oth - w F5) = b := by
        have hro5w := light_no_duplicate_in_active M H hne gz gw hU₁ hroU h5U hr5
        rw [show w r_oth - w F5 = (w r_oth - w 5) - (w F5 - w 5) by ring,
          V.valuation.map_sub_eq_of_lt_left (hwF55.trans_eq hro5w.symm), hro5w]
      have hw_5_FE : V.valuation (w 5 - w FE) = b := by
        have h5Ew := light_no_duplicate_in_active M H hne gz gw hU₁ h5U hEU hE5.symm
        rw [show w 5 - w FE = (w 5 - w E) - (w FE - w E) by ring,
          V.valuation.map_sub_eq_of_lt_left (hwFEE.trans_eq h5Ew.symm), h5Ew]
      have hw_B_ro : V.valuation (w B - w r_oth) = b := by
        have hEro := light_no_duplicate_in_active M H hne gz gw hU₁ hEU hroU hEr
        rw [show w B - w r_oth = (w B - w E) + (w E - w r_oth) by ring,
          V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq hEro.symm), hEro]
      have hw_B_5 : V.valuation (w B - w 5) = b := by
        have hE5w := light_no_duplicate_in_active M H hne gz gw hU₁ hEU h5U hE5
        rw [show w B - w 5 = (w B - w E) + (w E - w 5) by ring,
          V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq hE5w.symm), hE5w]
      -- Bound ALL remaining edges outside U₁ ∪ {(B, E)} by ≤ 1 < K!
      -- 1. Duplicate domination on (B, E, FE) -> V(u B FE) ≤ 1 ∧ V(u E FE) ≤ 1!
      have hdom_FE : V.valuation (u B FE) ≤ 1 ∧ V.valuation (u E FE) ≤ 1 := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have hrow_FE : V.valuation (m μ B * force u z FE B + m μ E * force u z FE E) ≤ a := by
          have htot := Lz.row FE
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z FE l),
            hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hBFE, hBF5]), Finset.sum_pair hFEF5] at htot
          have hdiag : force u z FE FE = 0 := by simp [force]
          rw [hdiag, mul_zero, zero_add] at htot
          have heq : m μ B * force u z FE B + m μ E * force u z FE E =
              z FE - m μ r_oth * force u z FE r_oth - m μ 5 * force u z FE 5 -
              m μ F5 * force u z FE F5 := by linear_combination htot
          rw [heq]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz FE) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z FE r_oth (by rwa [V.valuation.map_sub_swap]) (.inl hFEnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z FE 5 (by rwa [V.valuation.map_sub_swap]) (.inl hFEnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z FE F5 hwFEF5 (.inl hFEnU)).le
        have hrow_B : V.valuation (m μ E * force u z B E + m μ FE * force u z B FE) ≤ a := by
          have htot := Lz.row B
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z B l),
            hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hBFE, hBF5]), Finset.sum_pair hFEF5] at htot
          have hdiag : force u z B B = 0 := by simp [force]
          rw [hdiag, mul_zero, zero_add] at htot
          have heq : m μ E * force u z B E + m μ FE * force u z B FE =
              z B - m μ r_oth * force u z B r_oth - m μ 5 * force u z B 5 -
              m μ F5 * force u z B F5 := by linear_combination htot
          rw [heq]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz B) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z B r_oth hw_B_ro (.inl hBnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z B 5 hw_B_5 (.inl hBnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z B F5 hw_BE_F5 (.inl hBnU)).le
        have hzBE : V.valuation (z B - z E) < a := by
          rw [show z B - z E = (z B - z 5) - (z E - z 5) by ring]
          exact V.valuation.map_sub_lt (Finset.mem_filter.mp hBZ0).2 (Finset.mem_filter.mp (hU1_Z0 hEU)).2
        have hdom := dup_domination_z H hBE hBFE hEFE hzBE
          (hZ0_gap B hBZ0 FE hFEc) (hZ0_gap E (hU1_Z0 hEU) FE hFEc) hrow_FE hrow_B
        exact ⟨hdom.1, hdom.2.1⟩
      -- 2. FE's w-row gives V(u FE F5) ≤ 1!
      have huFEF5_le1 : V.valuation (u FE F5) ≤ 1 := by
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have htot := Lw.row FE
        rw [← Finset.sum_add_sum_compl Z₀ (fun l => m μ l * force u w FE l),
          hZ0c_EF, Finset.sum_pair hFEF5] at htot
        have hdiag : force u w FE FE = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ F5 * force u w FE F5 = w FE - ∑ l ∈ Z₀, m μ l * force u w FE l := by
          linear_combination htot
        have hF_le : V.valuation (force u w FE F5) ≤ b := by
          have hv := congrArg V.valuation heq
          rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
          apply V.valuation.map_sub_le (gw FE)
          exact sum_val_le fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_w_pair FE l (by rw [V.valuation.map_sub_swap]; exact hZ0_gap l hl FE hFEc)).le
        rw [force, map_mul, map_pow, hwFEF5] at hF_le
        by_contra! hgt1
        exact (vg_mul_lt_r (one_lt_pow₀ hgt1 (by decide : 3 ≠ 0)) H.bp).not_ge
          (by simpa only [one_mul] using hF_le)
      -- 3. F5's z-row gives V(u F5 5) ≤ 1!
      have huF55_le1 : V.valuation (u F5 5) ≤ 1 := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have htot := Lz.row F5
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z F5 l),
          hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [hBFE, hBF5]), Finset.sum_pair hFEF5] at htot
        have hdiag : force u z F5 F5 = 0 := by simp [force]
        rw [hdiag, mul_zero, add_zero] at htot
        have heq : m μ 5 * force u z F5 5 = z F5 - m μ E * force u z F5 E -
            m μ r_oth * force u z F5 r_oth - m μ B * force u z F5 B -
            m μ FE * force u z F5 FE := by linear_combination htot
        have hF_le : V.valuation (force u z F5 5) ≤ a := by
          have hv := congrArg V.valuation heq
          rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz F5) ?_) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F5 E (by rwa [V.valuation.map_sub_swap]) (.inl hF5nU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F5 r_oth (by rwa [V.valuation.map_sub_swap]) (.inl hF5nU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F5 B (by rwa [V.valuation.map_sub_swap]) (.inl hF5nU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F5 FE (by rwa [V.valuation.map_sub_swap]) (.inl hF5nU)).le
        rw [force, map_mul, map_pow, V.valuation.map_sub_swap (z F5), hZ0_gap 5 (hU1_Z0 h5U) F5 hF5c] at hF_le
        by_contra! hgt1
        exact (vg_mul_lt_r (one_lt_pow₀ hgt1 (by decide : 3 ≠ 0)) H.ap).not_ge
          (by simpa only [one_mul] using hF_le)
      -- 4. All other 5 cross edges have Δz = a and Δw = b -> V(u) < 1!
      have hu_BF5_lt : V.valuation (u B F5) < 1 := small_inv_of_sep_s H (hZ0_gap B hBZ0 F5 hF5c) hw_BE_F5
      have hu_EF5_lt : V.valuation (u E F5) < 1 := small_inv_of_sep_s H (hZ0_gap E (hU1_Z0 hEU) F5 hF5c) hw_E_F5
      have hu_roFE_lt : V.valuation (u r_oth FE) < 1 := small_inv_of_sep_s H (hZ0_gap r_oth (hU1_Z0 hroU) FE hFEc) hw_ro_FE
      have hu_roF5_lt : V.valuation (u r_oth F5) < 1 := small_inv_of_sep_s H (hZ0_gap r_oth (hU1_Z0 hroU) F5 hF5c) hw_ro_F5
      have hu_5FE_lt : V.valuation (u 5 FE) < 1 := small_inv_of_sep_s H (hZ0_gap 5 (hU1_Z0 h5U) FE hFEc) hw_5_FE
      -- 5. Apply u1_energy_lt with T = K and basepoint E -> V(sectionEnergy U₁ U₁) < K!
      have hU1_en : V.valuation (sectionEnergy μ u U₁ U₁) < K := by
        apply u1_energy_lt H M gw hU₁ hEU hK_gt1.le
        intro p hp hpE q hq
        have hqc : q ∈ ({B, FE, F5} : Finset I) := by rw [← hUc_eq]; exact Finset.mem_compl.mpr hq
        have hp_mem : p ∈ ({r_oth, 5} : Finset I) := by
          rw [hU1_E] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          rcases hp with rfl | rfl | rfl
          · exact (hpE rfl).elim
          · exact .inl rfl
          · exact .inr rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hqc
        rcases hp_mem with rfl | rfl <;> rcases hqc with rfl | rfl | rfl
        · rw [H.E.symm]; exact huBro_lt1.le.trans hK_gt1.le
        · exact hu_roFE_lt.le.trans hK_gt1.le
        · exact hu_roF5_lt.le.trans hK_gt1.le
        · rw [H.E.symm]; exact huB5_lt1.le.trans hK_gt1.le
        · exact hu_5FE_lt.le.trans hK_gt1.le
        · rw [H.E.symm]; exact huF55_le1.trans hK_gt1.le
      -- 6. Total energy contradiction: ONLY (B, E) has V(u) = K, every other term < K!
      have hpart := energy_partition H.E (S := U₁) rfl
      have h2_BE : 2 * Cut.pair (m μ) u B E =
          realK (2 * c) - sectionEnergy μ u U₁ U₁ -
          2 * Cut.pair (m μ) u B FE - 2 * Cut.pair (m μ) u B F5 - 2 * Cut.pair (m μ) u FE F5 -
          2 * Cut.pair (m μ) u E FE - 2 * Cut.pair (m μ) u E F5 -
          2 * Cut.pair (m μ) u B r_oth - 2 * Cut.pair (m μ) u r_oth FE - 2 * Cut.pair (m μ) u r_oth F5 -
          2 * Cut.pair (m μ) u B 5 - 2 * Cut.pair (m μ) u 5 FE - 2 * Cut.pair (m μ) u F5 5 := by
        have hUc_exp : sectionEnergy μ u U₁ᶜ U₁ᶜ =
            2 * Cut.pair (m μ) u B FE + 2 * Cut.pair (m μ) u B F5 + 2 * Cut.pair (m μ) u FE F5 := by
          unfold sectionEnergy; rw [hUc_eq]
          simp only [Finset.sum_insert (show B ∉ ({FE, F5} : Finset I) by simp [hBFE, hBF5]),
            Finset.sum_pair hFEF5, Cut.pair, H.E.diag, mul_zero, zero_add, add_zero,
            H.E.symm FE B, H.E.symm F5 B, H.E.symm F5 FE]
          ring
        have hcr_exp : sectionEnergy μ u U₁ U₁ᶜ =
            Cut.pair (m μ) u B E + Cut.pair (m μ) u E FE + Cut.pair (m μ) u E F5 +
            Cut.pair (m μ) u B r_oth + Cut.pair (m μ) u r_oth FE + Cut.pair (m μ) u r_oth F5 +
            Cut.pair (m μ) u B 5 + Cut.pair (m μ) u 5 FE + Cut.pair (m μ) u F5 5 := by
          unfold sectionEnergy; rw [hUc_eq, hU1_E]
          simp only [Finset.sum_insert (show E ∉ ({r_oth, 5} : Finset I) by simp [hEr, hE5]),
            Finset.sum_pair hr5, Finset.sum_insert (show B ∉ ({FE, F5} : Finset I) by simp [hBFE, hBF5]),
            Finset.sum_pair hFEF5, Cut.pair, H.E.symm E B, H.E.symm r_oth B, H.E.symm 5 B, H.E.symm 5 F5]
          ring
        rw [hUc_exp, hcr_exp] at hpart; linear_combination hpart
      have h2v : V.valuation (2 : Six.K) = 1 := by
        rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
      have h2p_ltK : ∀ x y : I, V.valuation (u x y) ≤ 1 → V.valuation (2 * Cut.pair (m μ) u x y) < K := fun x y hxy => by
        rw [map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
        exact hxy.trans_lt hK_gt1
      have hRHS_ltK : V.valuation (2 * Cut.pair (m μ) u B E) < K := by
        rw [h2_BE]
        exact V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt hK_gt1) hU1_en)
          (h2p_ltK B FE hdom_FE.1))
          (h2p_ltK B F5 hu_BF5_lt.le))
          (h2p_ltK FE F5 huFEF5_le1))
          (h2p_ltK E FE hdom_FE.2))
          (h2p_ltK E F5 hu_EF5_lt.le))
          (h2p_ltK B r_oth huBro_lt1.le))
          (h2p_ltK r_oth FE hu_roFE_lt.le))
          (h2p_ltK r_oth F5 hu_roF5_lt.le))
          (h2p_ltK B 5 huB5_lt1.le))
          (h2p_ltK 5 FE hu_5FE_lt.le))
          (h2p_ltK F5 5 huF55_le1)
      rw [map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul,
        mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul] at hRHS_ltK
      exact lt_irrefl K hRHS_ltK

/-! ### Part 4: Case `k = 5` (`Z₀ = U₁ ∪ {e₁, e₂}`, `Z₀ᶜ = {F}`) -/

private structure K5Data (μ : ℝ) (z w : Point) (V : ValuationSubring K)
    (a b : V.ValueGroup) (U₁ : Finset I) (F e₁ e₂ : I) : Prop where
  hZ0c_eq : (mainZClass z V a)ᶜ = {F}
  hFc : F ∈ (mainZClass z V a)ᶜ
  hFnU : F ∉ U₁
  hF5 : F ≠ 5
  he12 : e₁ ≠ e₂
  he1Z0 : e₁ ∈ mainZClass z V a
  he2Z0 : e₂ ∈ mainZClass z V a
  he1nU : e₁ ∉ U₁
  he2nU : e₂ ∉ U₁
  he15 : e₁ ≠ 5
  he25 : e₂ ≠ 5
  he1F : e₁ ≠ F
  he2F : e₂ ≠ F
  hZ0_eq : mainZClass z V a = insert e₁ (insert e₂ U₁)
  hUc_eq : U₁ᶜ = {e₁, e₂, F}
  hwF_lt : V.valuation (w F) < b
  hzF_cl : V.valuation (z F - realK (-(4 + μ)) * z 5) < a
  hwr0_lt : V.valuation (w 5) < b
  h5_cases : (∃ E r_oth : I, U₁ = {E, r_oth, 5} ∧ E ≠ r_oth ∧ E ≠ 5 ∧ r_oth ≠ 5 ∧
        V.valuation (w E) = b ∧ V.valuation (w r_oth) = b ∧
        V.valuation (w e₁ - w E) < b ∧ V.valuation (w e₂ - w E) < b) ∨
      (∃ E r_oth x₁ x₂ : I, U₁ = {E, r_oth, 5} ∧ E ≠ r_oth ∧ E ≠ 5 ∧ r_oth ≠ 5 ∧
        ({x₁, x₂} : Finset I) = {e₁, e₂} ∧ x₁ ≠ x₂ ∧
        V.valuation (w E) = b ∧ V.valuation (w r_oth) = b ∧
        V.valuation (w x₁ - w E) < b ∧ V.valuation (w x₂ - w 5) < b)

private lemma mkK5Data {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (hk5 : (mainZClass z V a).card = 5) :
    ∃ F e₁ e₂ : I, K5Data μ z w V a b U₁ F e₁ e₂ := by
    rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
      h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
      hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
      hzNet5_val, hreal_prop,
      hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
    set A_sum := wFibreZSum μ z w V b
    set Z₀ := mainZClass z V a
    have hZ0c_card : Z₀ᶜ.card = 1 := card_compl_of_card hk5
    obtain ⟨F, hZ0c_eq⟩ := Finset.card_eq_one.mp hZ0c_card
    have hFc : F ∈ Z₀ᶜ := by rw [hZ0c_eq]; simp
    have hFnU : F ∉ U₁ := fun h => (Finset.mem_compl.mp hFc) (hU1_Z0 h)
    have hF5 : F ≠ 5 := fun e => hFnU (e ▸ h5U)
    have hE_card : (Z₀ \ U₁).card = 2 := by rw [Finset.card_sdiff_of_subset hU1_Z0, hk5, hc1]
    obtain ⟨e₁, e₂, he12, hE_eq⟩ := Finset.card_eq_two.mp hE_card
    have he1_m : e₁ ∈ Z₀ \ U₁ := by rw [hE_eq]; simp
    have he2_m : e₂ ∈ Z₀ \ U₁ := by rw [hE_eq]; simp
    have he1Z0 : e₁ ∈ Z₀ := (Finset.mem_sdiff.mp he1_m).1
    have he2Z0 : e₂ ∈ Z₀ := (Finset.mem_sdiff.mp he2_m).1
    have he1nU : e₁ ∉ U₁ := (Finset.mem_sdiff.mp he1_m).2
    have he2nU : e₂ ∉ U₁ := (Finset.mem_sdiff.mp he2_m).2
    have he15 : e₁ ≠ 5 := fun e => he1nU (e ▸ h5U)
    have he25 : e₂ ≠ 5 := fun e => he2nU (e ▸ h5U)
    have he1F : e₁ ≠ F := fun e => (Finset.mem_compl.mp hFc) (e ▸ he1Z0)
    have he2F : e₂ ≠ F := fun e => (Finset.mem_compl.mp hFc) (e ▸ he2Z0)
    have hZ0_eq : Z₀ = insert e₁ (insert e₂ U₁) := by
      rw [← Finset.sdiff_union_of_subset hU1_Z0, hE_eq, Finset.insert_union, Finset.singleton_union]
    have hUc_eq : U₁ᶜ = {e₁, e₂, F} := by
      ext l; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      by_cases hl0 : l ∈ Z₀
      · rw [hZ0_eq] at hl0; simp only [Finset.mem_insert] at hl0
        rcases hl0 with rfl | rfl | h
        · simp [he1nU]
        · simp [he2nU]
        · simp [h, show l ≠ e₁ from fun e => he1nU (e ▸ h), show l ≠ e₂ from fun e => he2nU (e ▸ h),
            show l ≠ F from fun e => hFnU (e ▸ h)]
      · have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_eq, Finset.mem_singleton] at hlc
        subst hlc; simp [hFnU]
    -- F is a singleton z-fibre -> V(w F) < b, and total z-centering -> z F ≈ -(4 + μ) z 5!
    have hwF_lt : V.valuation (w F) < b := by
      have hZF : (Finset.univ.filter fun l => V.valuation (z l - z F) < a) = {F} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hl => ?_, fun e => by subst e; simp [H.ap]⟩
        have hlc := Finset.mem_compl.mpr (fun hl0 => hl.ne (hZ0_gap l hl0 F hFc))
        rwa [hZ0c_eq, Finset.mem_singleton] at hlc
      have hw := hzFib_sum_w F
      rwa [hZF, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul] at hw
    have hzF_cl : V.valuation (z F - realK (-(4 + μ)) * z 5) < a := by
      have htot := H.E.left.1
      rw [← Finset.sum_add_sum_compl Z₀ (fun l => m μ l * z l), hZ0c_eq,
        Finset.sum_singleton, mass_eq_one_m hF5, one_mul] at htot
      have hM_Z0 : ∑ l ∈ Z₀, m μ l = realK (4 + μ) := by
        rw [hZ0_eq, Finset.sum_insert (by simp [he12, he1nU]), Finset.sum_insert he2nU,
          hU1_eq, Finset.sum_insert (by simp [h12, h15]), Finset.sum_pair h25,
          mass_eq_one_m he15, mass_eq_one_m he25, mass_eq_one_m h15, mass_eq_one_m h25,
          ← real_mass μ 5, hm_five, map_add, map_ofNat]; ring
      have hrew : z F - realK (-(4 + μ)) * z 5 = -(∑ l ∈ Z₀, m μ l * (z l - z 5)) := by
        have hdiff : ∑ l ∈ Z₀, m μ l * (z l - z 5) = (∑ l ∈ Z₀, m μ l * z l) - realK (4 + μ) * z 5 := by
          rw [← hM_Z0, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [map_neg]; linear_combination htot + hdiff
      rw [hrew, V.valuation.map_neg]
      exact smallSum H.ap fun l hl => by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
    have hzFa : V.valuation (z F) = a := by
      have h1 : V.valuation (realK (-(4 + μ)) * z 5) = a := by
        rw [map_mul, realK_val H (by linarith), one_mul, hz5a]
      simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hzF_cl.trans_eq h1.symm)).trans h1
    -- All three of F, e₁, e₂ must lie in w-fibres of U₁!
    have h0_in_U1 : ∃ r₀ ∈ U₁, V.valuation (w r₀) < b := by
      by_contra! hall
      have hsep : ∀ r ∈ U₁, V.valuation (w F - w r) = b := fun r hr => by
        have hrb : V.valuation (w r) = b := (gw r).antisymm (hall r hr)
        rw [V.valuation.map_sub_eq_of_lt_right (hwF_lt.trans_eq hrb.symm), hrb]
      have hlt := hA_out F hsep
      let WF := Finset.univ.filter fun l => V.valuation (w l - w F) < b
      have hWF_sub : WF ⊆ {e₁, e₂, F} := fun l hl => by
        rw [← hUc_eq]; exact Finset.mem_compl.mpr fun hlU => by
          have h1 := (Finset.mem_filter.mp hl).2; rw [V.valuation.map_sub_swap] at h1
          exact h1.ne (hsep l hlU)
      have hF_in : F ∈ WF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩
      set n₀ : ℝ := (if e₁ ∈ WF then 1 else 0) + (if e₂ ∈ WF then 1 else 0)
      have hAF_cl : V.valuation (A_sum F - realK (n₀ - (4 + μ)) * z 5) < a := by
        have hWF_eq : WF = insert F ((if e₁ ∈ WF then {e₁} else ∅) ∪ (if e₂ ∈ WF then {e₂} else ∅)) := by
          ext l; constructor
          · intro hl; have hl' := hWF_sub hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
            rcases hl' with rfl | rfl | rfl <;> simp [hl]
          · intro hl; simp only [Finset.mem_insert, Finset.mem_union] at hl
            rcases hl with rfl | h1 | h2
            · exact hF_in
            · split_ifs at h1 with he1
              · rw [Finset.mem_singleton] at h1; rwa [h1]
              · simp at h1
            · split_ifs at h2 with he2
              · rw [Finset.mem_singleton] at h2; rwa [h2]
              · simp at h2
        change V.valuation ((∑ l ∈ WF, m μ l * z l) - realK (n₀ - (4 + μ)) * z 5) < a
        rw [hWF_eq, Finset.sum_insert (by split_ifs <;> simp [he1F.symm, he2F.symm]),
          Finset.sum_union (by split_ifs <;> simp [he12])]
        have hrew : m μ F * z F + (∑ x ∈ (if e₁ ∈ WF then ({e₁} : Finset I) else ∅), m μ x * z x) +
            (∑ x ∈ (if e₂ ∈ WF then ({e₂} : Finset I) else ∅), m μ x * z x) -
            realK (n₀ - (4 + μ)) * z 5 =
            (z F - realK (-(4 + μ)) * z 5) +
            (if e₁ ∈ WF then z e₁ - z 5 else 0) + (if e₂ ∈ WF then z e₂ - z 5 else 0) := by
          dsimp only [n₀]
          split_ifs <;> simp [mass_eq_one_m hF5, mass_eq_one_m he15, mass_eq_one_m he25] <;> ring
        rw [← add_assoc, hrew]
        apply V.valuation.map_add_lt (V.valuation.map_add_lt hzF_cl ?_) ?_
        · split_ifs
          · exact (Finset.mem_filter.mp he1Z0).2
          · simp [H.ap]
        · split_ifs
          · exact (Finset.mem_filter.mp he2Z0).2
          · simp [H.ap]
      have hn0_ne : n₀ - (4 + μ) ≠ 0 := by
        dsimp only [n₀]; split_ifs <;> linarith
      have h1 : V.valuation (realK (n₀ - (4 + μ)) * z 5) < a := by
        rw [show realK (n₀ - (4 + μ)) * z 5 = A_sum F - (A_sum F - realK (n₀ - (4 + μ)) * z 5) by ring]
        exact V.valuation.map_sub_lt hlt hAF_cl
      rw [map_mul, realK_val H hn0_ne, one_mul, hz5a] at h1
      exact lt_irrefl a h1
    obtain ⟨r₀, hr0U, hwr0_lt⟩ := h0_in_U1
    have he_in_U1w : ∀ e ∈ ({e₁, e₂} : Finset I), ∃ r ∈ U₁, V.valuation (w e - w r) < b := by
      intro e he
      by_contra! hall
      have hsep : ∀ r ∈ U₁, V.valuation (w e - w r) = b := fun r hr =>
        (V.valuation.map_sub_le (gw e) (gw r)).antisymm (hall r hr)
      have hlt := hA_out e hsep
      let We := Finset.univ.filter fun l => V.valuation (w l - w e) < b
      have hWe_sub : We ⊆ Z₀ := fun l hl => by
        by_contra hl0
        have hlc := Finset.mem_compl.mpr hl0; rw [hZ0c_eq, Finset.mem_singleton] at hlc; subst l
        have h1 := (Finset.mem_filter.mp hl).2
        have h2 := V.valuation.map_sub_lt hwF_lt hwr0_lt
        rw [V.valuation.map_sub_swap (w F) (w e)] at h1
        exact (V.valuation.map_add_lt h1 h2).ne (by rw [sub_add_sub_cancel]; exact hsep r₀ hr0U)
      have hWe_ne : We.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.bp]⟩⟩
      have hM_We := mass_sum_val H hWe_ne
      have hrew : (∑ l ∈ We, m μ l) * z 5 = A_sum e - ∑ l ∈ We, m μ l * (z l - z 5) := by
        have hA_eq : A_sum e = ∑ l ∈ We, m μ l * z l := rfl
        have : ∑ l ∈ We, m μ l * (z l - z 5) = (∑ l ∈ We, m μ l * z l) - (∑ l ∈ We, m μ l) * z 5 := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hA_eq]; linear_combination this
      have hval := congrArg V.valuation hrew
      rw [map_mul, hM_We.2, one_mul, hz5a] at hval
      have hsm : V.valuation (A_sum e - ∑ l ∈ We, m μ l * (z l - z 5)) < a :=
        V.valuation.map_sub_lt hlt (smallSum H.ap fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hWe_sub hl)).2)
      exact hsm.ne hval.symm
    obtain ⟨re₁, hre1U, hwe1r1⟩ := he_in_U1w e₁ (by simp)
    obtain ⟨re₂, hre2U, hwe2r2⟩ := he_in_U1w e₂ (by simp)
    -- Compute real coefficients of A_sum r / z 5 -> r₀ = 5, and {re₁, re₂} is either {E, E} or {E, 5}!
    have hA_coeff : ∀ r ∈ U₁,
        V.valuation (A_sum r - realK (mass μ r + (if r = re₁ then 1 else 0) +
          (if r = re₂ then 1 else 0) - (if r = r₀ then 4 + μ else 0)) * z 5) < a := by
      intro r hr
      let Wr := Finset.univ.filter fun l => V.valuation (w l - w r) < b
      have hWr_mem : ∀ l : I, l ∈ Wr ↔
          l = r ∨ (l = e₁ ∧ r = re₁) ∨ (l = e₂ ∧ r = re₂) ∨ (l = F ∧ r = r₀) := by
        intro l; simp only [Wr, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hl
          by_cases hlU : l ∈ U₁
          · left; by_contra hlr
            exact hl.ne (light_no_duplicate_in_active M H hne gz gw hU₁ hlU hr hlr)
          · have hlc : l ∈ ({e₁, e₂, F} : Finset I) := hUc_eq ▸ Finset.mem_compl.mpr hlU
            simp only [Finset.mem_insert, Finset.mem_singleton] at hlc
            rcases hlc with hl' | hl' | hl'
            · right; left; refine ⟨hl', ?_⟩
              by_contra hrr1
              have hswap : V.valuation (w re₁ - w e₁) < b := by rwa [V.valuation.map_sub_swap]
              exact (V.valuation.map_add_lt hswap (hl' ▸ hl)).ne (by
                rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hre1U hr (Ne.symm hrr1))
            · right; right; left; refine ⟨hl', ?_⟩
              by_contra hrr2
              have hswap : V.valuation (w re₂ - w e₂) < b := by rwa [V.valuation.map_sub_swap]
              exact (V.valuation.map_add_lt hswap (hl' ▸ hl)).ne (by
                rw [sub_add_sub_cancel]; exact light_no_duplicate_in_active M H hne gz gw hU₁ hre2U hr (Ne.symm hrr2))
            · right; right; right; refine ⟨hl', ?_⟩
              by_contra hrr0
              have hr_b : V.valuation (w r) = b := (gw r).antisymm (le_of_not_gt fun hlt =>
                (V.valuation.map_sub_lt hlt hwr0_lt).ne
                  (light_no_duplicate_in_active M H hne gz gw hU₁ hr hr0U hrr0))
              exact (hl' ▸ hl).ne (by rw [V.valuation.map_sub_eq_of_lt_right (hwF_lt.trans_eq hr_b.symm), hr_b])
        · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · simp [H.bp]
          · exact hwe1r1
          · exact hwe2r2
          · exact V.valuation.map_sub_lt hwF_lt hwr0_lt
      have hsum_Wr : A_sum r = m μ r * z r + (if r = re₁ then z e₁ else 0) +
          (if r = re₂ then z e₂ else 0) + (if r = r₀ then z F else 0) := by
        change ∑ l ∈ Wr, m μ l * z l = _
        have hWr_eq : Wr = insert r ((if r = re₁ then {e₁} else ∅) ∪
            ((if r = re₂ then {e₂} else ∅) ∪ (if r = r₀ then {F} else ∅))) := by
          ext l; rw [hWr_mem]
          simp only [Finset.mem_insert, Finset.mem_union, mem_if_singleton]
        rw [hWr_eq, Finset.sum_insert (by
          split_ifs <;> simp [show r ≠ e₁ from fun e => he1nU (e ▸ hr),
            show r ≠ e₂ from fun e => he2nU (e ▸ hr), show r ≠ F from fun e => hFnU (e ▸ hr)]),
          Finset.sum_union (by split_ifs <;> simp [he12, he1F]),
          Finset.sum_union (by split_ifs <;> simp [he2F])]
        split_ifs <;> simp [mass_eq_one_m he15, mass_eq_one_m he25, mass_eq_one_m hF5, add_assoc]
      rw [hsum_Wr]
      have hrew : m μ r * z r + (if r = re₁ then z e₁ else 0) +
          (if r = re₂ then z e₂ else 0) + (if r = r₀ then z F else 0) -
          realK (mass μ r + (if r = re₁ then 1 else 0) + (if r = re₂ then 1 else 0) -
            (if r = r₀ then 4 + μ else 0)) * z 5 =
          m μ r * (z r - z 5) + (if r = re₁ then z e₁ - z 5 else 0) +
          (if r = re₂ then z e₂ - z 5 else 0) + (if r = r₀ then z F - realK (-(4 + μ)) * z 5 else 0) := by
        split_ifs <;> simp only [map_sub, map_add, map_neg, map_zero, map_one, real_mass] <;> ring
      rw [hrew]
      apply V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_) ?_
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hU1_Z0 hr)).2
      · split_ifs
        · exact (Finset.mem_filter.mp he1Z0).2
        · simp [H.ap]
      · split_ifs
        · exact (Finset.mem_filter.mp he2Z0).2
        · simp [H.ap]
      · split_ifs
        · exact hzF_cl
        · simp [H.ap]
    have ⟨hc1_eq, hc5_eq, hc2_ne⟩ := hreal_prop hz5a _ _ _
      (hA_coeff r₁ hr1U) (hA_coeff r₂ hr2U) (hA_coeff 5 h5U)
    have hr0_5 : r₀ = 5 := by
      rw [hU1_eq] at hr0U hre1U hre2U; simp only [Finset.mem_insert, Finset.mem_singleton] at hr0U hre1U hre2U
      rcases hr0U with rfl | rfl | rfl
      · rcases hre1U with rfl | rfl | rfl <;> rcases hre2U with rfl | rfl | rfl <;>
          simp [h12, h12.symm, h15, h15.symm, h25, h25.symm, hm_one_of_ne5, hm_five] at hc1_eq hc5_eq <;>
          nlinarith
      · rcases hre1U with rfl | rfl | rfl <;> rcases hre2U with rfl | rfl | rfl <;>
          simp [h12, h12.symm, h15, h15.symm, h25, h25.symm, hm_one_of_ne5, hm_five] at hc1_eq hc5_eq <;>
          nlinarith
      · rfl
    subst hr0_5
    have hwr1_b : V.valuation (w r₁) = b := (gw r₁).antisymm (le_of_not_gt fun hlt =>
      (V.valuation.map_sub_lt hlt hwr0_lt).ne hw15)
    have hwr2_b : V.valuation (w r₂) = b := (gw r₂).antisymm (le_of_not_gt fun hlt =>
      (V.valuation.map_sub_lt hlt hwr0_lt).ne hw25)
    -- Classify (re₁, re₂): either BOTH equal one endpoint E (Case 5a), or one is E and one is 5 (Case 5b)!
    have h5_cases : (∃ E r_oth : I, U₁ = {E, r_oth, 5} ∧ E ≠ r_oth ∧ E ≠ 5 ∧ r_oth ≠ 5 ∧
          V.valuation (w E) = b ∧ V.valuation (w r_oth) = b ∧
          V.valuation (w e₁ - w E) < b ∧ V.valuation (w e₂ - w E) < b) ∨
        (∃ E r_oth x₁ x₂ : I, U₁ = {E, r_oth, 5} ∧ E ≠ r_oth ∧ E ≠ 5 ∧ r_oth ≠ 5 ∧
          ({x₁, x₂} : Finset I) = {e₁, e₂} ∧ x₁ ≠ x₂ ∧
          V.valuation (w E) = b ∧ V.valuation (w r_oth) = b ∧
          V.valuation (w x₁ - w E) < b ∧ V.valuation (w x₂ - w 5) < b) := by
      have hre1_in := hre1U; have hre2_in := hre2U
      rw [hU1_eq] at hre1_in hre2_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hre1_in hre2_in
      rcases hre1_in with h1 | h1 | h1 <;> rcases hre2_in with h2 | h2 | h2
      · exact .inl ⟨r₁, r₂, hU1_eq, h12, h15, h25, hwr1_b, hwr2_b, h1 ▸ hwe1r1, h2 ▸ hwe2r2⟩
      · rw [h1, h2] at hc1_eq
        simp [h12, h12.symm, h15, h25, hm_one_of_ne5] at hc1_eq
        exact (hα_ne1 (by linarith)).elim
      · exact .inr ⟨r₁, r₂, e₁, e₂, hU1_eq, h12, h15, h25, rfl, he12, hwr1_b, hwr2_b, h1 ▸ hwe1r1, h2 ▸ hwe2r2⟩
      · rw [h1, h2] at hc1_eq
        simp [h12, h12.symm, h15, h25, hm_one_of_ne5] at hc1_eq
        exact (hα_ne1 (by linarith)).elim
      · exact .inl ⟨r₂, r₁, hU1_eq.trans triple_swap12, h12.symm, h25, h15, hwr2_b, hwr1_b, h1 ▸ hwe1r1, h2 ▸ hwe2r2⟩
      · exact .inr ⟨r₂, r₁, e₁, e₂, hU1_eq.trans triple_swap12, h12.symm, h25, h15, rfl, he12,
          hwr2_b, hwr1_b, h1 ▸ hwe1r1, h2 ▸ hwe2r2⟩
      · exact .inr ⟨r₁, r₂, e₂, e₁, hU1_eq, h12, h15, h25, Finset.pair_comm _ _, he12.symm,
          hwr1_b, hwr2_b, h2 ▸ hwe2r2, h1 ▸ hwe1r1⟩
      · exact .inr ⟨r₂, r₁, e₂, e₁, hU1_eq.trans triple_swap12, h12.symm, h25, h15,
          Finset.pair_comm _ _, he12.symm, hwr2_b, hwr1_b, h2 ▸ hwe2r2, h1 ▸ hwe1r1⟩
      · rw [h1, h2] at hc1_eq
        simp [h15, h25, hm_one_of_ne5] at hc1_eq
        exact (hα_ne1 (by linarith)).elim
    exact ⟨F, e₁, e₂, ⟨hZ0c_eq, hFc, hFnU, hF5, he12, he1Z0, he2Z0, he1nU, he2nU, he15, he25,
      he1F, he2F, hZ0_eq, hUc_eq, hwF_lt, hzF_cl, hwr0_lt, h5_cases⟩⟩

private lemma collinear_k5a {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ} {F e₁ e₂ : I}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (D : K5Data μ z w V a b U₁ F e₁ e₂)
    (E r_oth : I) (hU1_E : U₁ = {E, r_oth, 5}) (hEr : E ≠ r_oth) (hE5 : E ≠ 5) (hr5 : r_oth ≠ 5)
    (hwEb : V.valuation (w E) = b) (hwro_b : V.valuation (w r_oth) = b)
    (hwe1E : V.valuation (w e₁ - w E) < b) (hwe2E : V.valuation (w e₂ - w E) < b) : False := by
      rcases D with ⟨hZ0c_eq, hFc, hFnU, hF5, he12, he1Z0, he2Z0, he1nU, he2nU,
        he15, he25, he1F, he2F, hZ0_eq, hUc_eq, hwF_lt, hzF_cl, hwr0_lt, _⟩
      rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
        h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
        hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
        hzNet5_val, hreal_prop,
        hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
      set Z₀ := mainZClass z V a
      have hEU : E ∈ U₁ := by rw [hU1_E]; simp
      have hroU : r_oth ∈ U₁ := by rw [hU1_E]; simp
      have he1E : e₁ ≠ E := fun e => he1nU (e ▸ hEU)
      have he2E : e₂ ≠ E := fun e => he2nU (e ▸ hEU)
      have he1ro : e₁ ≠ r_oth := fun e => he1nU (e ▸ hroU)
      have he2ro : e₂ ≠ r_oth := fun e => he2nU (e ▸ hroU)
      have hwe1_b : V.valuation (w e₁) = b := by
        simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwe1E.trans_eq hwEb.symm)).trans hwEb
      have hwe2_b : V.valuation (w e₂) = b := by
        simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwe2E.trans_eq hwEb.symm)).trans hwEb
      -- w-gaps from {e₁, e₂, E} to {r_oth, 5, F} are all = b!
      have hw_sep_C : ∀ x ∈ ({e₁, e₂, E} : Finset I), ∀ y ∈ ({r_oth, 5, F} : Finset I),
          V.valuation (w x - w y) = b := by
        intro x hx y hy
        have hxE : V.valuation (w x - w E) < b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hwe1E
          · exact hwe2E
          · simp [H.bp]
        have hyE : V.valuation (w E - w y) = b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact light_no_duplicate_in_active M H hne gz gw hU₁ hEU hroU hEr
          · exact light_no_duplicate_in_active M H hne gz gw hU₁ hEU h5U hE5
          · rw [V.valuation.map_sub_eq_of_lt_left (hwF_lt.trans_eq hwEb.symm), hwEb]
        rw [show w x - w y = (w x - w E) + (w E - w y) by ring,
          V.valuation.map_add_eq_of_lt_right (hxE.trans_eq hyE.symm), hyE]
      -- Step 5a-1: ForceNet in z on (e₁, e₂, E) and `1 < peak_u`!
      set Pz := Cancellation.peak V (force u z e₁ e₂) (force u z e₂ E) (force u z E e₁)
      have hFz_diff : V.valuation ((force u z e₁ e₂ + force u z e₁ E) - z e₁) < a ∧
          V.valuation ((force u z e₂ e₁ + force u z e₂ E) - z e₂) < a := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have hstep : ∀ x y : I, ({x, y} : Finset I) = {e₁, e₂} → x ≠ y → x ∉ U₁ →
            V.valuation ((force u z x y + force u z x E) - z x) < a := by
          intro x y hpair hxy hxnU
          have hx_in : x ∈ ({e₁, e₂, E} : Finset I) := by
            have : x ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp
          have hy5 : y ≠ 5 := by
            have : y ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> assumption
          have hxF : x ≠ F := by
            have : x ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> assumption
          have hyF : y ≠ F := by
            have : y ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> assumption
          have hUc_xy : U₁ᶜ = {x, y, F} := hUc_eq.trans (triple_of_pair hpair).symm
          have htot := Lz.row x
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z x l),
            hUc_xy, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hxy, hxF]), Finset.sum_pair hyF,
            mass_eq_one_m hE5, mass_eq_one_m hy5, one_mul, one_mul] at htot
          have hdiag : force u z x x = 0 := by simp [force]
          rw [hdiag, mul_zero, zero_add] at htot
          have heq : (force u z x y + force u z x E) - z x =
              -(m μ r_oth * force u z x r_oth + m μ 5 * force u z x 5 + m μ F * force u z x F) := by
            linear_combination htot
          rw [heq, V.valuation.map_neg]
          apply V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact hno_out_z x r_oth (hw_sep_C x hx_in r_oth (by simp)) (.inl hxnU)
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact hno_out_z x 5 (hw_sep_C x hx_in 5 (by simp)) (.inl hxnU)
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact hno_out_z x F (hw_sep_C x hx_in F (by simp)) (.inl hxnU)
        exact ⟨hstep e₁ e₂ rfl he12 he1nU, hstep e₂ e₁ (Finset.pair_comm _ _) he12.symm he2nU⟩
      have ha_le_Pz : a ≤ Pz := by
        by_contra! hlt
        have h1 : V.valuation (force u z e₁ e₂ + force u z e₁ E) < a := by
          apply V.valuation.map_add_lt
          · exact (le_max_left ..).trans_lt hlt
          · rw [force_flip H.E V E e₁]
            exact ((le_max_right ..).trans (le_max_right ..)).trans_lt hlt
        have hze1_lt : V.valuation (z e₁) < a := by
          rw [show z e₁ = (force u z e₁ e₂ + force u z e₁ E) - ((force u z e₁ e₂ + force u z e₁ E) - z e₁) by ring]
          exact V.valuation.map_sub_lt h1 hFz_diff.1
        exact hze1_lt.ne (hZ0_za e₁ he1Z0)
      have hFN_z : Cancellation.ForceNet V u z e₁ e₂ E := by
        left
        have hrew : force u z e₂ E + force u z E e₁ - 2 * force u z e₁ e₂ =
            ((force u z e₂ e₁ + force u z e₂ E) - z e₂) -
            ((force u z e₁ e₂ + force u z e₁ E) - z e₁) + (z e₂ - z e₁) := by
          have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          rw [Lz.flip e₂ e₁, Lz.flip E e₁]; ring
        rw [hrew]
        have hze21 : V.valuation (z e₂ - z e₁) < a := by
          rw [show z e₂ - z e₁ = (z e₂ - z 5) - (z e₁ - z 5) by ring]
          exact V.valuation.map_sub_lt (Finset.mem_filter.mp he2Z0).2 (Finset.mem_filter.mp he1Z0).2
        exact (V.valuation.map_add_lt (V.valuation.map_sub_lt hFz_diff.2 hFz_diff.1) hze21).trans_le ha_le_Pz
      -- Step 5a-2: ForceNet in w on (e₁, e₂, E)!
      set Pw := Cancellation.peak V (force u w e₁ e₂) (force u w e₂ E) (force u w E e₁)
      have hdom_w_C : ∀ x ∈ ({e₁, e₂} : Finset I), ∀ r ∈ ({r_oth, 5} : Finset I),
          V.valuation (u x r) < V.valuation (u x E) ∧
          V.valuation (force u w x r) < V.valuation (force u w x E) := by
        intro x hx r hr
        have hxnU : x ∉ U₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hrU : r ∈ U₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
        have hxE : x ≠ E := fun e => hxnU (e ▸ hEU)
        have hxr : x ≠ r := fun e => hxnU (e ▸ hrU)
        have hs_gt : delta d b < V.valuation (z x - z E) := by
          rw [V.valuation.map_sub_swap]; exact hU₁.out_gt hEU hxnU
        have hz_eq : V.valuation (z x - z r) = V.valuation (z x - z E) := by
          rw [show z x - z r = (z x - z E) + (z E - z r) by ring,
            V.valuation.map_add_eq_of_lt_left ((hU₁.close hEU hrU).trans_lt hs_gt)]
        have hwxE : V.valuation (w x - w E) < b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hwxr : V.valuation (w x - w r) = b := hw_sep_C x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp) r (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; rcases hr with rfl | rfl <;> simp)
        exact w_force_dom H hxr hxE hz_eq (hwxE.trans_eq hwxr.symm)
      have hb_le_Pw : b ≤ Pw := by
        by_contra! hlt
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have htot := Lw.row e₁
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w e₁ l),
          hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [he12, he1F]), Finset.sum_pair he2F] at htot
        have hdiag : force u w e₁ e₁ = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have hlt_E : V.valuation (force u w e₁ E) < b := by
          rw [force_flip H.E.swap V E e₁]
          exact ((le_max_right ..).trans (le_max_right ..)).trans_lt hlt
        have hlt_12 : V.valuation (force u w e₁ e₂) < b := (le_max_left ..).trans_lt hlt
        have hsum_lt : V.valuation (w e₁) < b := by
          rw [← htot]
          apply V.valuation.map_add_lt
          · apply V.valuation.map_add_lt
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact hlt_E
            · apply V.valuation.map_add_lt
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hdom_w_C e₁ (by simp) r_oth (by simp)).2.trans hlt_E
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hdom_w_C e₁ (by simp) 5 (by simp)).2.trans hlt_E
          · apply V.valuation.map_add_lt
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact hlt_12
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_w_pair e₁ F (hZ0_gap e₁ he1Z0 F hFc)
        exact hsum_lt.ne hwe1_b
      have hFN_w : Cancellation.ForceNet V u w e₁ e₂ E := by
        left
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have hstep_w : ∀ x y : I, ({x, y} : Finset I) = {e₁, e₂} → x ≠ y → x ∈ Z₀ →
            V.valuation (force u w x E) ≤ Pw →
            V.valuation ((force u w x y + force u w x E) - w x) < Pw := by
          intro x y hpair hxy hx0 hxEPw
          have hx_in : x ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
          have hy5 : y ≠ 5 := by
            have : y ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
          have hxF : x ≠ F := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in; rcases hx_in with rfl | rfl <;> assumption
          have hyF : y ≠ F := by
            have : y ∈ ({e₁, e₂} : Finset I) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
          have hUc_xy : U₁ᶜ = {x, y, F} := hUc_eq.trans (triple_of_pair hpair).symm
          have htot := Lw.row x
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w x l),
            hUc_xy, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hxy, hxF]), Finset.sum_pair hyF,
            mass_eq_one_m hE5, mass_eq_one_m hy5, one_mul, one_mul] at htot
          have hdiag : force u w x x = 0 := by simp [force]
          rw [hdiag, mul_zero, zero_add] at htot
          have heq : (force u w x y + force u w x E) - w x =
              -(m μ r_oth * force u w x r_oth + m μ 5 * force u w x 5 + m μ F * force u w x F) := by
            linear_combination htot
          rw [heq, V.valuation.map_neg]
          apply V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hdom_w_C x hx_in r_oth (by simp)).2.trans_le hxEPw
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hdom_w_C x hx_in 5 (by simp)).2.trans_le hxEPw
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_w_pair x F (hZ0_gap x hx0 F hFc)).trans_le hb_le_Pw
        have h1 := hstep_w e₁ e₂ rfl he12 he1Z0 (by
          rw [force_flip H.E.swap V E e₁]; exact (le_max_right ..).trans (le_max_right ..))
        have h2 := hstep_w e₂ e₁ (Finset.pair_comm _ _) he12.symm he2Z0
          ((le_max_left ..).trans (le_max_right ..))
        have hrew : force u w e₂ E + force u w E e₁ - 2 * force u w e₁ e₂ =
            ((force u w e₂ e₁ + force u w e₂ E) - w e₂) -
            ((force u w e₁ e₂ + force u w e₁ E) - w e₁) + (w e₂ - w e₁) := by
          rw [Lw.flip e₂ e₁, Lw.flip E e₁]; ring
        rw [hrew]
        have hwe21 : V.valuation (w e₂ - w e₁) < Pw := by
          rw [show w e₂ - w e₁ = (w e₂ - w E) - (w e₁ - w E) by ring]
          exact (V.valuation.map_sub_lt hwe2E hwe1E).trans_le hb_le_Pw
        exact V.valuation.map_add_lt (V.valuation.map_sub_lt h2 h1) hwe21
      -- Step 5a-3: `1 < peak_u` and `V(u e₁ e₂ + u e₂ E + u E e₁) < peak_u`!
      set Pu := Cancellation.peak V (u e₁ e₂) (u e₂ E) (u E e₁)
      have hPu_gt1 : 1 < Pu := by
        by_contra! hle
        have hle3 : Pu ^ 3 ≤ 1 := pow_le_one' hle 3
        have hzC : ∀ x ∈ ({e₁, e₂, E} : Finset I), ∀ y ∈ ({e₁, e₂, E} : Finset I),
            V.valuation (z x - z y) < a := fun x hx y hy => by
          have hx0 : x ∈ Z₀ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact he1Z0
            · exact he2Z0
            · exact hU1_Z0 hEU
          have hy0 : y ∈ Z₀ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact he1Z0
            · exact he2Z0
            · exact hU1_Z0 hEU
          rw [show z x - z y = (z x - z 5) - (z y - z 5) by ring]
          exact V.valuation.map_sub_lt (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hy0).2
        have hPz_lt : Pz < a := by
          apply max_lt
          · rw [force, map_mul, map_pow]
            exact (vg_mul_le_r ((pow_le_pow_left' (le_max_left ..) 3).trans hle3)).trans_lt
              (by simpa only [one_mul] using hzC e₁ (by simp) e₂ (by simp))
          · apply max_lt
            · rw [force, map_mul, map_pow]
              exact (vg_mul_le_r ((pow_le_pow_left' ((le_max_left ..).trans (le_max_right ..)) 3).trans hle3)).trans_lt
                (by simpa only [one_mul] using hzC e₂ (by simp) E (by simp))
            · rw [force, map_mul, map_pow]
              exact (vg_mul_le_r ((pow_le_pow_left' ((le_max_right ..).trans (le_max_right ..)) 3).trans hle3)).trans_lt
                (by simpa only [one_mul] using hzC E (by simp) e₁ (by simp))
        exact hPz_lt.not_ge ha_le_Pz
      -- F's z-row gives V(u F 5) ≤ 1 < Pu!
      have huF5_le1 : V.valuation (u F 5) ≤ 1 := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have htot := Lz.row F
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z F l),
          hUc_eq, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [he12, he1F]), Finset.sum_pair he2F] at htot
        have hdiag : force u z F F = 0 := by simp [force]
        rw [hdiag, mul_zero, add_zero] at htot
        have heq : m μ 5 * force u z F 5 = z F - m μ E * force u z F E -
            m μ r_oth * force u z F r_oth - m μ e₁ * force u z F e₁ -
            m μ e₂ * force u z F e₂ := by linear_combination htot
        have hF_le : V.valuation (force u z F 5) ≤ a := by
          have hv := congrArg V.valuation heq
          rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz F) ?_) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F E (by rw [V.valuation.map_sub_swap]; exact hw_sep_C E (by simp) F (by simp)) (.inl hFnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F r_oth (by rw [V.valuation.map_sub_swap, V.valuation.map_sub_eq_of_lt_left (hwF_lt.trans_eq hwro_b.symm), hwro_b]) (.inl hFnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F e₁ (by rw [V.valuation.map_sub_swap]; exact hw_sep_C e₁ (by simp) F (by simp)) (.inl hFnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hno_out_z F e₂ (by rw [V.valuation.map_sub_swap]; exact hw_sep_C e₂ (by simp) F (by simp)) (.inl hFnU)).le
        rw [force, map_mul, map_pow, V.valuation.map_sub_swap (z F), hZ0_gap 5 (hU1_Z0 h5U) F hFc] at hF_le
        by_contra! hgt1
        exact (vg_mul_lt_r (one_lt_pow₀ hgt1 (by decide : 3 ≠ 0)) H.ap).not_ge
          (by simpa only [one_mul] using hF_le)
      -- Bound U₁ energy < Pu via u1_energy_lt with basepoint E!
      have hu_e1r : ∀ r ∈ ({r_oth, 5} : Finset I), V.valuation (u e₁ r) < Pu := fun r hr =>
        (hdom_w_C e₁ (by simp) r hr).1.trans_le (by rw [H.E.symm e₁ E]; exact (le_max_right ..).trans (le_max_right ..))
      have hu_e2r : ∀ r ∈ ({r_oth, 5} : Finset I), V.valuation (u e₂ r) < Pu := fun r hr =>
        (hdom_w_C e₂ (by simp) r hr).1.trans_le ((le_max_left ..).trans (le_max_right ..))
      have hu_F_lt1 : ∀ x ∈ ({e₁, e₂, E, r_oth} : Finset I), V.valuation (u x F) < 1 := fun x hx => by
        have hx0 : x ∈ Z₀ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact he1Z0
          · exact he2Z0
          · exact hU1_Z0 hEU
          · exact hU1_Z0 hroU
        have hwxF : V.valuation (w x - w F) = b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx' | hx' | hx' | hx' <;> rw [hx']
          · exact hw_sep_C e₁ (by simp) F (by simp)
          · exact hw_sep_C e₂ (by simp) F (by simp)
          · exact hw_sep_C E (by simp) F (by simp)
          · rw [V.valuation.map_sub_eq_of_lt_left (hwF_lt.trans_eq hwro_b.symm), hwro_b]
        exact small_inv_of_sep_s H (hZ0_gap x hx0 F hFc) hwxF
      have hU1_en : V.valuation (sectionEnergy μ u U₁ U₁) < Pu := by
        apply u1_energy_lt H M gw hU₁ hEU hPu_gt1.le
        intro p hp hpE q hq
        have hqc : q ∈ ({e₁, e₂, F} : Finset I) := by rw [← hUc_eq]; exact Finset.mem_compl.mpr hq
        have hp_mem : p ∈ ({r_oth, 5} : Finset I) := by
          rw [hU1_E] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          rcases hp with rfl | rfl | rfl
          · exact (hpE rfl).elim
          · exact .inl rfl
          · exact .inr rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqc
        rcases hqc with rfl | rfl | rfl
        · rw [H.E.symm]; exact (hu_e1r p hp_mem).le
        · rw [H.E.symm]; exact (hu_e2r p hp_mem).le
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
          rcases hp_mem with hp' | hp' <;> rw [hp']
          · exact (hu_F_lt1 r_oth (by simp)).le.trans hPu_gt1.le
          · rw [H.E.symm]; exact huF5_le1.trans hPu_gt1.le
      -- Extract V(u e₁ e₂ + u e₂ E + u E e₁) < Pu from total energy!
      have hpart := energy_partition H.E (S := U₁) rfl
      have hC_eq : 2 * (u e₁ e₂ + u e₂ E + u E e₁) =
          realK (2 * c) - sectionEnergy μ u U₁ U₁ -
          2 * Cut.pair (m μ) u e₁ F - 2 * Cut.pair (m μ) u e₂ F -
          2 * Cut.pair (m μ) u E F - 2 * Cut.pair (m μ) u r_oth F - 2 * Cut.pair (m μ) u F 5 -
          2 * Cut.pair (m μ) u e₁ r_oth - 2 * Cut.pair (m μ) u e₁ 5 -
          2 * Cut.pair (m μ) u e₂ r_oth - 2 * Cut.pair (m μ) u e₂ 5 := by
        have hUc_exp : sectionEnergy μ u U₁ᶜ U₁ᶜ =
            2 * Cut.pair (m μ) u e₁ e₂ + 2 * Cut.pair (m μ) u e₁ F + 2 * Cut.pair (m μ) u e₂ F := by
          unfold sectionEnergy; rw [hUc_eq]
          simp only [Finset.sum_insert (show e₁ ∉ ({e₂, F} : Finset I) by simp [he12, he1F]),
            Finset.sum_pair he2F, Cut.pair, H.E.diag, mul_zero, zero_add, add_zero,
            H.E.symm e₂ e₁, H.E.symm F e₁, H.E.symm F e₂]
          ring
        have hcr_exp : sectionEnergy μ u U₁ U₁ᶜ =
            Cut.pair (m μ) u E e₁ + Cut.pair (m μ) u e₂ E + Cut.pair (m μ) u E F +
            Cut.pair (m μ) u e₁ r_oth + Cut.pair (m μ) u e₂ r_oth + Cut.pair (m μ) u r_oth F +
            Cut.pair (m μ) u e₁ 5 + Cut.pair (m μ) u e₂ 5 + Cut.pair (m μ) u F 5 := by
          unfold sectionEnergy; rw [hUc_eq, hU1_E]
          simp only [Finset.sum_insert (show E ∉ ({r_oth, 5} : Finset I) by simp [hEr, hE5]),
            Finset.sum_pair hr5, Finset.sum_insert (show e₁ ∉ ({e₂, F} : Finset I) by simp [he12, he1F]),
            Finset.sum_pair he2F, Cut.pair, H.E.symm E e₂, H.E.symm r_oth e₁, H.E.symm r_oth e₂,
            H.E.symm 5 e₁, H.E.symm 5 e₂, H.E.symm 5 F]
          ring
        have hC_pairs : Cut.pair (m μ) u e₁ e₂ + Cut.pair (m μ) u e₂ E + Cut.pair (m μ) u E e₁ =
            u e₁ e₂ + u e₂ E + u E e₁ := by
          unfold Cut.pair
          rw [mass_eq_one_m he15, mass_eq_one_m he25, mass_eq_one_m hE5]; ring
        rw [hUc_exp, hcr_exp] at hpart
        linear_combination hpart - 2 * hC_pairs
      have h2v : V.valuation (2 : K) = 1 := by
        rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
      have h2p_ltPu : ∀ x y : I, V.valuation (u x y) < Pu → V.valuation (2 * Cut.pair (m μ) u x y) < Pu := fun x y hxy => by
        rw [map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hxy
      have hC_small : V.valuation (u e₁ e₂ + u e₂ E + u E e₁) < Pu := by
        have h2s : V.valuation (2 * (u e₁ e₂ + u e₂ E + u E e₁)) < Pu := by
          rw [hC_eq]
          exact V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (V.valuation.map_sub_lt (((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt hPu_gt1) hU1_en)
            (h2p_ltPu e₁ F ((hu_F_lt1 e₁ (by simp)).trans hPu_gt1)))
            (h2p_ltPu e₂ F ((hu_F_lt1 e₂ (by simp)).trans hPu_gt1)))
            (h2p_ltPu E F ((hu_F_lt1 E (by simp)).trans hPu_gt1)))
            (h2p_ltPu r_oth F ((hu_F_lt1 r_oth (by simp)).trans hPu_gt1)))
            (h2p_ltPu F 5 (huF5_le1.trans_lt hPu_gt1)))
            (h2p_ltPu e₁ r_oth (hu_e1r r_oth (by simp))))
            (h2p_ltPu e₁ 5 (hu_e1r 5 (by simp))))
            (h2p_ltPu e₂ r_oth (hu_e2r r_oth (by simp))))
            (h2p_ltPu e₂ 5 (hu_e2r 5 (by simp)))
        rwa [map_mul, h2v, one_mul] at h2s
      -- Instant contradiction via Six.Cancellation.triangle_obstruction!
      exact Cancellation.triangle_obstruction H.E H.hv he12 he2E he1E hC_small hFN_z hFN_w

private lemma collinear_k5b {H : Window μ c u z w V a b} {M : Major V u z w a b d Finset.univ i₁ j₁}
    {U₁ : Finset I} {r₁ r₂ : I} {α : ℝ} {F e₁ e₂ : I}
    (C : CollinearCtx μ c z w u V a b d i₁ j₁ H M U₁ r₁ r₂ α)
    (D : K5Data μ z w V a b U₁ F e₁ e₂)
    (E r_oth x₁ x₂ : I) (hU1_E : U₁ = {E, r_oth, 5}) (hEr : E ≠ r_oth) (hE5 : E ≠ 5)
    (hr5 : r_oth ≠ 5) (hpair_x : ({x₁, x₂} : Finset I) = {e₁, e₂}) (hx12 : x₁ ≠ x₂)
    (hwEb : V.valuation (w E) = b) (hwro_b : V.valuation (w r_oth) = b)
    (hwx1E : V.valuation (w x₁ - w E) < b) (hwx25 : V.valuation (w x₂ - w 5) < b) : False := by
      rcases D with ⟨hZ0c_eq, hFc, hFnU, hF5, he12, he1Z0, he2Z0, he1nU, he2nU,
        he15, he25, he1F, he2F, hZ0_eq, hUc_eq, hwF_lt, hzF_cl, hwr0_lt, _⟩
      rcases C with ⟨hμ, hltq, hne, gz, gw, hdab, hU₁, hno_z2, hno_w, hU1_eq, hc1,
        h12, h15, h25, hα_pos, hα_ne1, hr1U, hr2U, h5U, hw12, hw15, hw25, hδa, hda_eq, hdb_eq,
        hno_out_z, hno_w_pair, hzFib_sum_w, hA_match, hA_out, hA1_val, hA2_val, hA5_val,
        hzNet5_val, hreal_prop,
        hw_ratio, hU1_Z0, hZ0_ge3, hZ0_le5, hk3_w_props, hz5a, hZ0_za, hZ0_gap, hat_most_one_unm⟩
      set Z₀ := mainZClass z V a
      have hEU : E ∈ U₁ := by rw [hU1_E]; simp
      have hroU : r_oth ∈ U₁ := by rw [hU1_E]; simp
      have hx1_in : x₁ ∈ ({e₁, e₂} : Finset I) := by rw [← hpair_x]; simp
      have hx2_in : x₂ ∈ ({e₁, e₂} : Finset I) := by rw [← hpair_x]; simp
      have hx1Z0 : x₁ ∈ Z₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in; rcases hx1_in with rfl | rfl <;> assumption
      have hx2Z0 : x₂ ∈ Z₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_in; rcases hx2_in with rfl | rfl <;> assumption
      have hx1nU : x₁ ∉ U₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in; rcases hx1_in with rfl | rfl <;> assumption
      have hx2nU : x₂ ∉ U₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_in; rcases hx2_in with rfl | rfl <;> assumption
      have hx15 : x₁ ≠ 5 := fun e => hx1nU (e ▸ h5U)
      have hx25 : x₂ ≠ 5 := fun e => hx2nU (e ▸ h5U)
      have hx1E : x₁ ≠ E := fun e => hx1nU (e ▸ hEU)
      have hx2E : x₂ ≠ E := fun e => hx2nU (e ▸ hEU)
      have hx1ro : x₁ ≠ r_oth := fun e => hx1nU (e ▸ hroU)
      have hx2ro : x₂ ≠ r_oth := fun e => hx2nU (e ▸ hroU)
      have hx1F : x₁ ≠ F := fun e => (Finset.mem_compl.mp hFc) (e ▸ hx1Z0)
      have hx2F : x₂ ≠ F := fun e => (Finset.mem_compl.mp hFc) (e ▸ hx2Z0)
      have hUc_x : U₁ᶜ = {x₁, x₂, F} := hUc_eq.trans (triple_of_pair hpair_x).symm
      have hwx1_b : V.valuation (w x₁) = b := by
        simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hwx1E.trans_eq hwEb.symm)).trans hwEb
      have hwx2_lt : V.valuation (w x₂) < b := by
        simpa only [sub_add_cancel] using V.valuation.map_add_lt hwx25 hwr0_lt
      -- w-gaps = b between distinct w-fibres {x₁, E}, {r_oth}, {x₂, 5, F}:
      have hw_x1_y : ∀ y ∈ ({r_oth, 5, x₂, F} : Finset I), V.valuation (w x₁ - w y) = b := by
        intro y hy
        have hEy : V.valuation (w E - w y) = b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact light_no_duplicate_in_active M H hne gz gw hU₁ hEU hroU hEr
          · exact light_no_duplicate_in_active M H hne gz gw hU₁ hEU h5U hE5
          · rw [V.valuation.map_sub_eq_of_lt_left (hwx2_lt.trans_eq hwEb.symm), hwEb]
          · rw [V.valuation.map_sub_eq_of_lt_left (hwF_lt.trans_eq hwEb.symm), hwEb]
        rw [show w x₁ - w y = (w x₁ - w E) + (w E - w y) by ring,
          V.valuation.map_add_eq_of_lt_right (hwx1E.trans_eq hEy.symm), hEy]
      have hw_0_y : ∀ x ∈ ({x₂, 5, F} : Finset I), ∀ y ∈ ({E, r_oth, x₁} : Finset I),
          V.valuation (w x - w y) = b := by
        intro x hx y hy
        have hxlt : V.valuation (w x) < b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hyb : V.valuation (w y) = b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        rw [V.valuation.map_sub_eq_of_lt_right (hxlt.trans_eq hyb.symm), hyb]
      -- Step 5b-1: Duplicate domination on (x₂, 5, F) -> V(u x₂ F) ≤ 1 ∧ V(u 5 F) ≤ 1 ∧ ¬both = 1!
      have hdom_F : V.valuation (u x₂ F) ≤ 1 ∧ V.valuation (u 5 F) ≤ 1 ∧
          ¬(V.valuation (u x₂ F) = 1 ∧ V.valuation (u 5 F) = 1) := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have hrow_F : V.valuation (m μ x₂ * force u z F x₂ + m μ 5 * force u z F 5) ≤ a := by
          have htot := Lz.row F
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z F l),
            hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F] at htot
          have hdiag : force u z F F = 0 := by simp [force]
          rw [hdiag, mul_zero, add_zero] at htot
          have heq : m μ x₂ * force u z F x₂ + m μ 5 * force u z F 5 =
              z F - m μ E * force u z F E - m μ r_oth * force u z F r_oth -
              m μ x₁ * force u z F x₁ := by linear_combination htot
          rw [heq]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz F) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z F E (hw_0_y F (by simp) E (by simp)) (.inl hFnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z F r_oth (hw_0_y F (by simp) r_oth (by simp)) (.inl hFnU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z F x₁ (hw_0_y F (by simp) x₁ (by simp)) (.inl hFnU)).le
        have hrow_x2 : V.valuation (m μ 5 * force u z x₂ 5 + m μ F * force u z x₂ F) ≤ a := by
          have htot := Lz.row x₂
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z x₂ l),
            hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F] at htot
          have hdiag : force u z x₂ x₂ = 0 := by simp [force]
          rw [hdiag, mul_zero, zero_add] at htot
          have heq : m μ 5 * force u z x₂ 5 + m μ F * force u z x₂ F =
              z x₂ - m μ E * force u z x₂ E - m μ r_oth * force u z x₂ r_oth -
              m μ x₁ * force u z x₂ x₁ := by linear_combination htot
          rw [heq]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le (gz x₂) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z x₂ E (hw_0_y x₂ (by simp) E (by simp)) (.inl hx2nU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z x₂ r_oth (hw_0_y x₂ (by simp) r_oth (by simp)) (.inl hx2nU)).le
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_out_z x₂ x₁ (hw_0_y x₂ (by simp) x₁ (by simp)) (.inl hx2nU)).le
        exact dup_domination_z H hx25 hx2F hF5.symm (Finset.mem_filter.mp hx2Z0).2
          (hZ0_gap x₂ hx2Z0 F hFc) (hZ0_gap 5 (hU1_Z0 h5U) F hFc) hrow_F hrow_x2
      -- Step 5b-2: Exact z-equations at x₁ (`b₁ = 1`) and x₂ (`b₂ = 1 ∨ b₂ = -(3 + μ)`)!
      have hz_eq_x1 : V.valuation (force u z x₁ E - z 5) < a := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have htot := Lz.row x₁
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z x₁ l),
          hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F,
          mass_eq_one_m hE5, one_mul] at htot
        have hdiag : force u z x₁ x₁ = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : force u z x₁ E - z 5 = (z x₁ - z 5) - m μ r_oth * force u z x₁ r_oth -
            m μ 5 * force u z x₁ 5 - m μ x₂ * force u z x₁ x₂ - m μ F * force u z x₁ F := by
          linear_combination htot
        rw [heq]
        apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (V.valuation.map_sub_lt (Finset.mem_filter.mp hx1Z0).2 ?_) ?_) ?_) ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₁ r_oth (hw_x1_y r_oth (by simp)) (.inl hx1nU)
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₁ 5 (hw_x1_y 5 (by simp)) (.inl hx1nU)
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₁ x₂ (hw_x1_y x₂ (by simp)) (.inl hx1nU)
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₁ F (hw_x1_y F (by simp)) (.inl hx1nU)
      have hz_eq_x2 : ∃ b₂ : ℝ, (b₂ = 1 ∨ b₂ = -(3 + μ)) ∧
          V.valuation (m μ 5 * force u z x₂ 5 - realK b₂ * z 5) < a := by
        have Lz : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
        have hx2_row_cl : V.valuation (m μ 5 * force u z x₂ 5 + force u z x₂ F - z 5) < a := by
          have htot := Lz.row x₂
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z x₂ l),
            hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F,
            mass_eq_one_m hF5, one_mul] at htot
          have hdiag : force u z x₂ x₂ = 0 := by simp [force]
          rw [hdiag, mul_zero, zero_add] at htot
          have heq : m μ 5 * force u z x₂ 5 + force u z x₂ F - z 5 = (z x₂ - z 5) -
              m μ E * force u z x₂ E - m μ r_oth * force u z x₂ r_oth -
              m μ x₁ * force u z x₂ x₁ := by linear_combination htot
          rw [heq]
          apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (Finset.mem_filter.mp hx2Z0).2 ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₂ E (hw_0_y x₂ (by simp) E (by simp)) (.inl hx2nU)
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₂ r_oth (hw_0_y x₂ (by simp) r_oth (by simp)) (.inl hx2nU)
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z x₂ x₁ (hw_0_y x₂ (by simp) x₁ (by simp)) (.inl hx2nU)
        by_cases hu_x2F : V.valuation (u x₂ F) < 1
        · refine ⟨1, .inl rfl, ?_⟩
          have hFx2F_lt : V.valuation (force u z x₂ F) < a := by
            rw [force, map_mul, map_pow, hZ0_gap x₂ hx2Z0 F hFc]
            have hlt1 : V.valuation (u x₂ F) ^ 3 < 1 := by
              simpa only [one_pow] using pow_lt_pow_left₀ hu_x2F zero_le (by decide : 3 ≠ 0)
            simpa only [one_mul] using vg_mul_lt_r hlt1 H.ap
          rw [map_one, one_mul, show m μ 5 * force u z x₂ 5 - z 5 =
            (m μ 5 * force u z x₂ 5 + force u z x₂ F - z 5) - force u z x₂ F by ring]
          exact V.valuation.map_sub_lt hx2_row_cl hFx2F_lt
        · have hu_x2F_eq1 : V.valuation (u x₂ F) = 1 := hdom_F.1.antisymm (le_of_not_gt hu_x2F)
          have hu_5F_lt : V.valuation (u 5 F) < 1 := hdom_F.2.1.lt_of_ne fun h51 => hdom_F.2.2 ⟨hu_x2F_eq1, h51⟩
          -- From F's z-row, force u z F x₂ ≈ z F ≈ -(4 + μ) z 5, so force u z x₂ F ≈ (4 + μ) z 5!
          have hFx2F_cl : V.valuation (force u z x₂ F - realK (4 + μ) * z 5) < a := by
            have htot := Lz.row F
            rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u z F l),
              hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
              Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F,
              mass_eq_one_m hx25, one_mul] at htot
            have hdiag : force u z F F = 0 := by simp [force]
            rw [hdiag, mul_zero, add_zero] at htot
            have hflip : force u z x₂ F = -force u z F x₂ := Lz.flip x₂ F
            have heq : force u z x₂ F - realK (4 + μ) * z 5 =
                -(z F - realK (-(4 + μ)) * z 5) + m μ E * force u z F E +
                m μ r_oth * force u z F r_oth + m μ 5 * force u z F 5 +
                m μ x₁ * force u z F x₁ := by
              rw [hflip, map_neg]; linear_combination -htot
            rw [heq]
            apply V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
              (V.valuation.map_add_lt (by rwa [V.valuation.map_neg]) ?_) ?_) ?_) ?_
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z F E (hw_0_y F (by simp) E (by simp)) (.inl hFnU)
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z F r_oth (hw_0_y F (by simp) r_oth (by simp)) (.inl hFnU)
            · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm F 5,
                V.valuation.map_sub_swap (z F), hZ0_gap 5 (hU1_Z0 h5U) F hFc]
              have hlt1 : V.valuation (u 5 F) ^ 3 < 1 := by
                simpa only [one_pow] using pow_lt_pow_left₀ hu_5F_lt zero_le (by decide : 3 ≠ 0)
              simpa only [one_mul] using vg_mul_lt_r hlt1 H.ap
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_out_z F x₁ (hw_0_y F (by simp) x₁ (by simp)) (.inl hFnU)
          refine ⟨-(3 + μ), .inr rfl, ?_⟩
          have hrew : m μ 5 * force u z x₂ 5 - realK (-(3 + μ)) * z 5 =
              (m μ 5 * force u z x₂ 5 + force u z x₂ F - z 5) - (force u z x₂ F - realK (4 + μ) * z 5) := by
            rw [show realK (-(3 + μ)) = realK 1 - realK (4 + μ) by rw [← map_sub]; congr 1; ring, map_one]; ring
          rw [hrew]; exact V.valuation.map_sub_lt hx2_row_cl hFx2F_cl
      obtain ⟨b₂, hb2_cases, hz_eq_x2⟩ := hz_eq_x2
      have hb2_ne : b₂ ≠ 0 := by rcases hb2_cases with rfl | rfl <;> linarith
      -- Step 5b-3: Scales K₁, K₂, s₁, s₂, with 1 < K_i < d and K_i^3 * s_i = a!
      set K₁ := V.valuation (u x₁ E)
      set K₂ := V.valuation (u x₂ 5)
      set s₁ := V.valuation (z x₁ - z E)
      set s₂ := V.valuation (z x₂ - z 5)
      have hs1_gt : delta d b < s₁ := by dsimp only [s₁]; rw [V.valuation.map_sub_swap]; exact hU₁.out_gt hEU hx1nU
      have hs2_gt : delta d b < s₂ := by dsimp only [s₂]; rw [V.valuation.map_sub_swap]; exact hU₁.out_gt h5U hx2nU
      have hs1_lt : s₁ < a := by
        dsimp only [s₁]
        rw [show z x₁ - z E = (z x₁ - z 5) - (z E - z 5) by ring]
        exact V.valuation.map_sub_lt (Finset.mem_filter.mp hx1Z0).2 (Finset.mem_filter.mp (hU1_Z0 hEU)).2
      have hs2_lt : s₂ < a := (Finset.mem_filter.mp hx2Z0).2
      have hK1_eq : K₁ ^ 3 * s₁ = a := by
        have hv : V.valuation (force u z x₁ E) = a := by
          simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hz_eq_x1.trans_eq hz5a.symm)).trans hz5a
        rwa [force, map_mul, map_pow] at hv
      have hK2_eq : K₂ ^ 3 * s₂ = a := by
        have hbz : V.valuation (realK b₂ * z 5) = a := by
          rw [map_mul, realK_val H hb2_ne, one_mul, hz5a]
        have hv : V.valuation (m μ 5 * force u z x₂ 5) = a := by
          simpa only [sub_add_cancel] using (V.valuation.map_add_eq_of_lt_right (hz_eq_x2.trans_eq hbz.symm)).trans hbz
        rwa [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow] at hv
      have hK1_gt1 : 1 < K₁ := by
        by_contra! hle
        exact ((vg_mul_le_r (pow_le_one' hle 3)).trans_lt (by simpa only [one_mul] using hs1_lt)).ne hK1_eq
      have hK2_gt1 : 1 < K₂ := by
        by_contra! hle
        exact ((vg_mul_le_r (pow_le_one' hle 3)).trans_lt (by simpa only [one_mul] using hs2_lt)).ne hK2_eq
      have hK1_lt_d : K₁ < d := by
        have hd_pos : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
        have h3 : K₁ ^ 3 < d ^ 3 := by
          have h1 : K₁ ^ 3 * delta d b < a := (vg_mul_lt_l hs1_gt (pow_pos (zero_lt_one.trans hK1_gt1) 3)).trans_eq hK1_eq
          have h2 := vg_mul_lt_r h1 (mul_pos (pow_pos hd_pos 2) H.bp)
          have hL : K₁ ^ 3 * delta d b * (d ^ 2 * b) = K₁ ^ 3 := by
            unfold delta; rw [mul_assoc, inv_mul_cancel₀ (mul_pos (pow_pos hd_pos 2) H.bp).ne', mul_one]
          have hR : a * (d ^ 2 * b) = d ^ 3 := by
            rw [show d ^ 3 = d * d ^ 2 by rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one], hdab]; ac_rfl
          rwa [hL, hR] at h2
        by_contra! hge; exact h3.not_ge (pow_le_pow_left' hge 3)
      have hK2_lt_d : K₂ < d := by
        have hd_pos : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
        have h3 : K₂ ^ 3 < d ^ 3 := by
          have h1 : K₂ ^ 3 * delta d b < a := (vg_mul_lt_l hs2_gt (pow_pos (zero_lt_one.trans hK2_gt1) 3)).trans_eq hK2_eq
          have h2 := vg_mul_lt_r h1 (mul_pos (pow_pos hd_pos 2) H.bp)
          have hL : K₂ ^ 3 * delta d b * (d ^ 2 * b) = K₂ ^ 3 := by
            unfold delta; rw [mul_assoc, inv_mul_cancel₀ (mul_pos (pow_pos hd_pos 2) H.bp).ne', mul_one]
          have hR : a * (d ^ 2 * b) = d ^ 3 := by
            rw [show d ^ 3 = d * d ^ 2 by rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one], hdab]; ac_rfl
          rwa [hL, hR] at h2
        by_contra! hge; exact h3.not_ge (pow_le_pow_left' hge 3)
      -- Step 5b-4: Links from x_i to U₁ \ {E_i} satisfy V(u x_i r) < K_i and V(force u w x_i r) < K_i / s_i!
      have hu_x1_oth : ∀ r ∈ ({r_oth, 5} : Finset I),
          V.valuation (u x₁ r) < K₁ ∧ V.valuation (force u w x₁ r) < V.valuation (force u w x₁ E) := by
        intro r hr
        have hrU : r ∈ U₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
        have hx1r : x₁ ≠ r := fun e => hx1nU (e ▸ hrU)
        have hz_eq : V.valuation (z x₁ - z r) = s₁ := by
          rw [show z x₁ - z r = (z x₁ - z E) + (z E - z r) by ring,
            V.valuation.map_add_eq_of_lt_left ((hU₁.close hEU hrU).trans_lt hs1_gt)]
        have hw_r : V.valuation (w x₁ - w r) = b := hw_x1_y r (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; rcases hr with rfl | rfl <;> simp)
        exact w_force_dom H hx1r hx1E hz_eq (hwx1E.trans_eq hw_r.symm)
      have hu_x2_oth : ∀ r ∈ ({E, r_oth} : Finset I),
          V.valuation (u x₂ r) < K₂ ∧ V.valuation (force u w x₂ r) < V.valuation (force u w x₂ 5) := by
        intro r hr
        have hrU : r ∈ U₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
        have hx2r : x₂ ≠ r := fun e => hx2nU (e ▸ hrU)
        have hz_eq : V.valuation (z x₂ - z r) = s₂ := by
          rw [show z x₂ - z r = (z x₂ - z 5) + (z 5 - z r) by ring,
            V.valuation.map_add_eq_of_lt_left ((hU₁.close h5U hrU).trans_lt hs2_gt)]
        have hw_r : V.valuation (w x₂ - w r) = b := hw_0_y x₂ (by simp) r (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; rcases hr with rfl | rfl <;> simp)
        exact w_force_dom H hx2r hx25 hz_eq (hwx25.trans_eq hw_r.symm)
      -- Step 5b-5: Mutual link N := V(u x₁ x₂) < K := max K₁ K₂!
      set K := max K₁ K₂
      set N := V.valuation (u x₁ x₂)
      have hK_gt1 : 1 < K := hK1_gt1.trans_le (le_max_left ..)
      have hK_lt_d : K < d := max_lt hK1_lt_d hK2_lt_d
      have hFw_x1E : V.valuation (force u w x₁ E) * s₁ = K₁ := by
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have hw := Lw.work x₁ E hx1E; unfold force at hw ⊢
        rw [← map_mul, hw]
      have hFw_x25 : V.valuation (force u w x₂ 5) * s₂ = K₂ := by
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have hw := Lw.work x₂ 5 hx25; unfold force at hw ⊢
        rw [← map_mul, hw]
      have hN_lt_K : N < K := by
        -- From x₁'s w-row: V(force u w x₁ x₂) = N^3 * b ≤ max b (V(force u w x₁ E))!
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have htot := Lw.row x₁
        rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w x₁ l),
          hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
          Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F] at htot
        have hdiag : force u w x₁ x₁ = 0 := by simp [force]
        rw [hdiag, mul_zero, zero_add] at htot
        have heq : m μ x₂ * force u w x₁ x₂ = w x₁ - m μ E * force u w x₁ E -
            m μ r_oth * force u w x₁ r_oth - m μ 5 * force u w x₁ 5 -
            m μ F * force u w x₁ F := by linear_combination htot
        have hFw_x12_le : N ^ 3 * b ≤ max b (V.valuation (force u w x₁ E)) := by
          have hv := congrArg V.valuation heq
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hw_x1_y x₂ (by simp)] at hv
          rw [hv]
          apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le
            (V.valuation.map_sub_le ((gw x₁).trans (le_max_left ..)) ?_) ?_) ?_) ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact le_max_right ..
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x1_oth r_oth (by simp)).2.le.trans (le_max_right ..)
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x1_oth 5 (by simp)).2.le.trans (le_max_right ..)
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hno_w_pair x₁ F (hZ0_gap x₁ hx1Z0 F hFc)).le.trans (le_max_left ..)
        have hN3_lt_K3 : N ^ 3 < K ^ 3 := by
          rcases le_max_iff.mp hFw_x12_le with hle_b | hle_F
          · have h1 : N ^ 3 ≤ 1 := by
              apply le_of_mul_le_mul_right _ H.bp; simpa only [one_mul] using hle_b
            exact h1.trans_lt (one_lt_pow₀ hK_gt1 (by decide : 3 ≠ 0))
          · -- N^3 * b ≤ V(force u w x₁ E) = K₁ / s₁ = K₁^4 / a -> N^3 * d ≤ K₁^4 ≤ K^4 < K^3 * d!
            have hmul := vg_mul_le_r (t := a) hle_F
            have hL : N ^ 3 * b * a = N ^ 3 * d := by rw [hdab]; ac_rfl
            have hR : V.valuation (force u w x₁ E) * a = K₁ ^ 4 := by
              calc V.valuation (force u w x₁ E) * a
                  = V.valuation (force u w x₁ E) * (K₁ ^ 3 * s₁) := by rw [hK1_eq]
                _ = (V.valuation (force u w x₁ E) * s₁) * K₁ ^ 3 := by ac_rfl
                _ = K₁ * K₁ ^ 3 := by rw [hFw_x1E]
                _ = K₁ ^ 4 := by rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
            rw [hL, hR] at hmul
            have hK4_lt : K₁ ^ 4 < K ^ 3 * d := by
              calc K₁ ^ 4 ≤ K ^ 4 := pow_le_pow_left' (le_max_left ..) 4
                _ = K ^ 3 * K := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one]
                _ < K ^ 3 * d := vg_mul_lt_l hK_lt_d (pow_pos (zero_lt_one.trans hK_gt1) 3)
            exact lt_of_mul_lt_mul_right (hmul.trans_lt hK4_lt) ((zero_lt_one.trans H.large).trans_le M.large).le
        by_contra! hge; exact hN3_lt_K3.not_ge (pow_le_pow_left' hge 3)
      -- Step 5b-6: Total energy gives V(u x₁ E + m 5 * u x₂ 5) < K -> K₁ = K₂ = K, s₁ = s₂, u x₂ 5 / u x₁ E ≈ -1/μ!
      have hu_F_oth : ∀ x ∈ ({x₁, E, r_oth} : Finset I), V.valuation (u x F) < 1 := fun x hx => by
        have hx0 : x ∈ Z₀ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hx1Z0
          · exact hU1_Z0 hEU
          · exact hU1_Z0 hroU
        exact small_inv_of_sep_s H (hZ0_gap x hx0 F hFc) (by rw [V.valuation.map_sub_swap]; exact hw_0_y F (by simp) x (triple_rot1 (x := x₁) ▸ hx))
      have hU1_en : V.valuation (sectionEnergy μ u U₁ U₁) < K := by
        apply u1_energy_lt H M gw hU₁ h5U hK_gt1.le
        intro p hp hp5 q hq
        have hqc : q ∈ ({x₁, x₂, F} : Finset I) := by rw [← hUc_x]; exact Finset.mem_compl.mpr hq
        have hp_mem : p ∈ ({E, r_oth} : Finset I) := by
          rw [hU1_E] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          rcases hp with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
          · exact (hp5 rfl).elim
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hqc
        rcases hp_mem with hp' | hp' <;> rcases hqc with hq' | hq' | hq' <;> rw [hp', hq']
        · rw [H.E.symm]; exact le_max_left ..
        · rw [H.E.symm]; exact (hu_x2_oth E (by simp)).1.le.trans (le_max_right ..)
        · exact (hu_F_oth E (by simp)).le.trans hK_gt1.le
        · rw [H.E.symm]; exact (hu_x1_oth r_oth (by simp)).1.le.trans (le_max_left ..)
        · rw [H.E.symm]; exact (hu_x2_oth r_oth (by simp)).1.le.trans (le_max_right ..)
        · exact (hu_F_oth r_oth (by simp)).le.trans hK_gt1.le
      have hcancel_u : V.valuation (u x₁ E + m μ 5 * u x₂ 5) < K := by
        have hpart := energy_partition H.E (S := U₁) rfl
        have h2_sum : 2 * (u x₁ E + m μ 5 * u x₂ 5) =
            realK (2 * c) - sectionEnergy μ u U₁ U₁ -
            2 * Cut.pair (m μ) u x₁ x₂ - 2 * Cut.pair (m μ) u x₁ F - 2 * Cut.pair (m μ) u x₂ F -
            2 * Cut.pair (m μ) u x₂ E - 2 * Cut.pair (m μ) u E F -
            2 * Cut.pair (m μ) u x₁ r_oth - 2 * Cut.pair (m μ) u x₂ r_oth - 2 * Cut.pair (m μ) u r_oth F -
            2 * Cut.pair (m μ) u x₁ 5 - 2 * Cut.pair (m μ) u 5 F := by
          have hUc_exp : sectionEnergy μ u U₁ᶜ U₁ᶜ =
              2 * Cut.pair (m μ) u x₁ x₂ + 2 * Cut.pair (m μ) u x₁ F + 2 * Cut.pair (m μ) u x₂ F := by
            unfold sectionEnergy; rw [hUc_x]
            simp only [Finset.sum_insert (show x₁ ∉ ({x₂, F} : Finset I) by simp [hx12, hx1F]),
              Finset.sum_pair hx2F, Cut.pair, H.E.diag, mul_zero, zero_add, add_zero,
              H.E.symm x₂ x₁, H.E.symm F x₁, H.E.symm F x₂]
            ring
          have hcr_exp : sectionEnergy μ u U₁ U₁ᶜ =
              Cut.pair (m μ) u x₁ E + Cut.pair (m μ) u x₂ E + Cut.pair (m μ) u E F +
              Cut.pair (m μ) u x₁ r_oth + Cut.pair (m μ) u x₂ r_oth + Cut.pair (m μ) u r_oth F +
              Cut.pair (m μ) u x₁ 5 + Cut.pair (m μ) u x₂ 5 + Cut.pair (m μ) u 5 F := by
            unfold sectionEnergy; rw [hUc_x, hU1_E]
            simp only [Finset.sum_insert (show E ∉ ({r_oth, 5} : Finset I) by simp [hEr, hE5]),
              Finset.sum_pair hr5, Finset.sum_insert (show x₁ ∉ ({x₂, F} : Finset I) by simp [hx12, hx1F]),
              Finset.sum_pair hx2F, Cut.pair, H.E.symm E x₁, H.E.symm E x₂,
              H.E.symm r_oth x₁, H.E.symm r_oth x₂, H.E.symm 5 x₁, H.E.symm 5 x₂]
            ring
          have hmain_p : Cut.pair (m μ) u x₁ E + Cut.pair (m μ) u x₂ 5 = u x₁ E + m μ 5 * u x₂ 5 := by
            unfold Cut.pair; rw [mass_eq_one_m hx15, mass_eq_one_m hE5, mass_eq_one_m hx25]; ring
          rw [hUc_exp, hcr_exp] at hpart
          linear_combination hpart - 2 * hmain_p
        have h2v : V.valuation (2 : Six.K) = 1 := by
          rw [← map_ofNat constC 2]; exact const_unit H.hv 2 (by norm_num)
        have h2p_ltK : ∀ x y : I, V.valuation (u x y) < K → V.valuation (2 * Cut.pair (m μ) u x y) < K := fun x y hxy => by
          rw [map_mul, h2v, one_mul, Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hxy
        have h2s : V.valuation (2 * (u x₁ E + m μ 5 * u x₂ 5)) < K := by
          rw [h2_sum]
          exact V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (V.valuation.map_sub_lt (V.valuation.map_sub_lt
            (((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt hK_gt1) hU1_en)
            (h2p_ltK x₁ x₂ hN_lt_K))
            (h2p_ltK x₁ F ((hu_F_oth x₁ (by simp)).trans hK_gt1)))
            (h2p_ltK x₂ F (hdom_F.1.trans_lt hK_gt1)))
            (h2p_ltK x₂ E ((hu_x2_oth E (by simp)).1.trans_le (le_max_right ..))))
            (h2p_ltK E F ((hu_F_oth E (by simp)).trans hK_gt1)))
            (h2p_ltK x₁ r_oth ((hu_x1_oth r_oth (by simp)).1.trans_le (le_max_left ..))))
            (h2p_ltK x₂ r_oth ((hu_x2_oth r_oth (by simp)).1.trans_le (le_max_right ..))))
            (h2p_ltK r_oth F ((hu_F_oth r_oth (by simp)).trans hK_gt1)))
            (h2p_ltK x₁ 5 ((hu_x1_oth 5 (by simp)).1.trans_le (le_max_left ..))))
            (h2p_ltK 5 F (hdom_F.2.1.trans_lt hK_gt1))
        rwa [map_mul, h2v, one_mul] at h2s
      have hK1_eq_K : K₁ = K := by
        apply (le_max_left ..).eq_of_not_lt; intro hlt
        have hle12 : K₁ ≤ K₂ := le_of_not_gt fun h => hlt.ne (max_eq_left h.le).symm
        have hK2_eq_K : K₂ = K := (max_eq_right hle12).symm
        have h1 : V.valuation (m μ 5 * u x₂ 5) = K := by rw [map_mul, mval H.hv H.hm, one_mul]; exact hK2_eq_K
        rw [V.valuation.map_add_eq_of_lt_right (hlt.trans_eq h1.symm), h1] at hcancel_u
        exact lt_irrefl K hcancel_u
      have hK2_eq_K : K₂ = K := by
        apply (le_max_right ..).eq_of_not_lt; intro hlt
        have h2 : V.valuation (m μ 5 * u x₂ 5) < K := by rw [map_mul, mval H.hv H.hm, one_mul]; exact hlt
        have hK1v : V.valuation (u x₁ E) = K := hK1_eq_K
        rw [V.valuation.map_add_eq_of_lt_left (h2.trans_eq hK1v.symm), hK1v] at hcancel_u
        exact lt_irrefl K hcancel_u
      have hs1_eq_s2 : s₁ = s₂ := by
        have h1 : K ^ 3 * s₁ = K ^ 3 * s₂ :=
          calc K ^ 3 * s₁ = K₁ ^ 3 * s₁ := by rw [hK1_eq_K]
            _ = a := hK1_eq
            _ = K₂ ^ 3 * s₂ := hK2_eq.symm
            _ = K ^ 3 * s₂ := by rw [hK2_eq_K]
        exact mul_left_cancel₀ (pow_pos (zero_lt_one.trans hK_gt1) 3).ne' h1
      -- Step 5b-7: From x₁ and x₂'s w-rows, V(force u w x₁ x₂) ≥ V(force u w x₂ 5) = K / s₁ -> V(z x₁ - z x₂) < s₁!
      have hFw_eq : V.valuation (force u w x₁ E) = V.valuation (force u w x₂ 5) := by
        have hs1_pos : 0 < s₁ := Cancellation.gap_pos H.E V hx1E
        apply mul_right_cancel₀ hs1_pos.ne'
        rw [hFw_x1E, hK1_eq_K, hs1_eq_s2, hFw_x25, hK2_eq_K]
      have hz12_lt_s1 : V.valuation (z x₁ - z x₂) < s₁ := by
        have Lw : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have hFw12_ge : V.valuation (force u w x₂ 5) ≤ V.valuation (force u w x₁ x₂) := by
          by_contra! hlt_Fw
          -- Also check x₂'s w-row: every term except `m 5 * force u w x₂ 5` and `m x₁ * force u w x₂ x₁`
          -- has valuation < max b (V(force u w x₂ 5)), and in fact < b for w x₂ and F, and < V(force u w x₂ 5) for E, r_oth!
          have hrow_x2w := Lw.row x₂
          rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w x₂ l),
            hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
            Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F] at hrow_x2w
          have hdiag2 : force u w x₂ x₂ = 0 := by simp [force]
          rw [hdiag2, mul_zero, zero_add] at hrow_x2w
          by_cases hb_le : b ≤ V.valuation (force u w x₂ 5)
          · -- Every term in x₂'s w-row EXCEPT `m 5 * force u w x₂ 5` is < V(force u w x₂ 5)!
            have heq : m μ 5 * force u w x₂ 5 = w x₂ - m μ E * force u w x₂ E -
                m μ r_oth * force u w x₂ r_oth - m μ x₁ * force u w x₂ x₁ -
                m μ F * force u w x₂ F := by linear_combination hrow_x2w
            have hlt_all : V.valuation (m μ 5 * force u w x₂ 5) < V.valuation (force u w x₂ 5) := by
              rw [heq]
              apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
                (V.valuation.map_sub_lt (hwx2_lt.trans_le hb_le) ?_) ?_) ?_) ?_
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x2_oth E (by simp)).2
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x2_oth r_oth (by simp)).2
              · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V x₁ x₂]; exact hlt_Fw
              · rw [map_mul, mval H.hv H.hm, one_mul]
                exact (hno_w_pair x₂ F (hZ0_gap x₂ hx2Z0 F hFc)).trans_le hb_le
            rw [map_mul, mval H.hv H.hm, one_mul] at hlt_all
            exact lt_irrefl _ hlt_all
          · push Not at hb_le
            -- V(force u w x₂ 5) < b, so x₁'s w-row forces V(force u w x₁ x₂) = b, contradicting x₂'s w-row (V(w x₂) < b)!
            have hrow_x1w := Lw.row x₁
            rw [← Finset.sum_add_sum_compl U₁ (fun l => m μ l * force u w x₁ l),
              hUc_x, hU1_E, Finset.sum_insert (by simp [hEr, hE5]), Finset.sum_pair hr5,
              Finset.sum_insert (by simp [hx12, hx1F]), Finset.sum_pair hx2F] at hrow_x1w
            have hdiag1 : force u w x₁ x₁ = 0 := by simp [force]
            rw [hdiag1, mul_zero, zero_add] at hrow_x1w
            have heq1 : m μ x₂ * force u w x₁ x₂ = w x₁ - m μ E * force u w x₁ E -
                m μ r_oth * force u w x₁ r_oth - m μ 5 * force u w x₁ 5 -
                m μ F * force u w x₁ F := by linear_combination hrow_x1w
            have hFx1E_ltb : V.valuation (force u w x₁ E) < b := hFw_eq.symm ▸ hb_le
            have hFw12_b : V.valuation (force u w x₁ x₂) = b := by
              have hv := congrArg V.valuation heq1
              rw [map_mul, mval H.hv H.hm, one_mul] at hv; rw [hv]
              have e1 : V.valuation (m μ E * force u w x₁ E) < b := by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact hFx1E_ltb
              have e2 : V.valuation (m μ r_oth * force u w x₁ r_oth) < b := by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x1_oth r_oth (by simp)).2.trans hFx1E_ltb
              have e3 : V.valuation (m μ 5 * force u w x₁ 5) < b := by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x1_oth 5 (by simp)).2.trans hFx1E_ltb
              have e4 : V.valuation (m μ F * force u w x₁ F) < b := by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_w_pair x₁ F (hZ0_gap x₁ hx1Z0 F hFc)
              have s1 : V.valuation (w x₁ - m μ E * force u w x₁ E) = b := by
                rw [V.valuation.map_sub_eq_of_lt_left (e1.trans_eq hwx1_b.symm), hwx1_b]
              have s2 : V.valuation (w x₁ - m μ E * force u w x₁ E - m μ r_oth * force u w x₁ r_oth) = b := by
                rw [V.valuation.map_sub_eq_of_lt_left (e2.trans_eq s1.symm), s1]
              have s3 : V.valuation (w x₁ - m μ E * force u w x₁ E - m μ r_oth * force u w x₁ r_oth -
                  m μ 5 * force u w x₁ 5) = b := by
                rw [V.valuation.map_sub_eq_of_lt_left (e3.trans_eq s2.symm), s2]
              rw [V.valuation.map_sub_eq_of_lt_left (e4.trans_eq s3.symm), s3]
            have heq2 : m μ x₁ * force u w x₂ x₁ = w x₂ - m μ E * force u w x₂ E -
                m μ r_oth * force u w x₂ r_oth - m μ 5 * force u w x₂ 5 -
                m μ F * force u w x₂ F := by linear_combination hrow_x2w
            have hlt_b : V.valuation (m μ x₁ * force u w x₂ x₁) < b := by
              rw [heq2]
              apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt
                (V.valuation.map_sub_lt hwx2_lt ?_) ?_) ?_) ?_
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x2_oth E (by simp)).2.trans hb_le
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hu_x2_oth r_oth (by simp)).2.trans hb_le
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact hb_le
              · rw [map_mul, mval H.hv H.hm, one_mul]; exact hno_w_pair x₂ F (hZ0_gap x₂ hx2Z0 F hFc)
            rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V x₁ x₂, hFw12_b] at hlt_b
            exact lt_irrefl b hlt_b
        -- Now K * V(z x₁ - z x₂) = V(force u w x₂ 5) * s₁ * V(z x₁ - z x₂)
        -- ≤ V(force u w x₁ x₂) * V(z x₁ - z x₂) * s₁ = N * s₁ < K * s₁!
        have hw12 : force u w x₁ x₂ * (z x₁ - z x₂) = u x₁ x₂ := by
          have := Lw.work x₁ x₂ hx12; unfold force at this ⊢; exact this
        have hs1_pos : 0 < s₁ := Cancellation.gap_pos H.E V hx1E
        have hmul : K * V.valuation (z x₁ - z x₂) < K * s₁ := by
          calc K * V.valuation (z x₁ - z x₂)
              = (V.valuation (force u w x₂ 5) * s₁) * V.valuation (z x₁ - z x₂) := by
                rw [hs1_eq_s2, hFw_x25, hK2_eq_K]
            _ = (V.valuation (force u w x₂ 5) * V.valuation (z x₁ - z x₂)) * s₁ := by ac_rfl
            _ ≤ (V.valuation (force u w x₁ x₂) * V.valuation (z x₁ - z x₂)) * s₁ :=
                vg_mul_le_r (vg_mul_le_r hFw12_ge)
            _ = N * s₁ := by rw [← map_mul, hw12]
            _ < K * s₁ := vg_mul_lt_r hN_lt_K hs1_pos
        exact lt_of_mul_lt_mul_left hmul (zero_lt_one.trans hK_gt1).le
      -- Step 5b-8: Ratio of z-equations gives b₂ = -1 / μ^2, contradicting b₂ ∈ {1, -(3 + μ)} and 0 < μ < 1/4!
      have hu1_ne : u x₁ E ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans hK1_gt1)
      have hdz1_ne : z x₁ - z E ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V hx1E)
      have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hz5a.symm)
      have hu_ratio : V.valuation (u x₂ 5 / u x₁ E - realK (-(1 / μ))) < 1 := by
        have hrew : u x₂ 5 / u x₁ E - realK (-(1 / μ)) =
            (u x₁ E + m μ 5 * u x₂ 5) / (m μ 5 * u x₁ E) := by
          have hm5_ne : m μ 5 ≠ 0 := V.valuation.pos_iff.mp (by rw [mval H.hv H.hm]; exact zero_lt_one)
          have h1 : realK (-(1 / μ)) * m μ 5 = -1 := by
            rw [← real_mass μ 5, hm_five, ← map_mul, show -(1 / μ) * μ = -1 by field_simp [hμ.ne'],
              map_neg, map_one]
          field_simp [hu1_ne, hm5_ne]; linear_combination -u x₁ E * h1
        rw [hrew, V.valuation.map_div, map_mul, mval H.hv H.hm, one_mul,
          show V.valuation (u x₁ E) = K from hK1_eq_K,
          div_lt_one₀ (zero_lt_one.trans hK_gt1)]
        exact hcancel_u
      have hdz_ratio : V.valuation ((z x₂ - z 5) / (z x₁ - z E) - 1) < 1 := by
        have hrew : (z x₂ - z 5) / (z x₁ - z E) - 1 =
            ((z x₂ - z x₁) + (z E - z 5)) / (z x₁ - z E) := by field_simp [hdz1_ne]; ring
        rw [hrew, V.valuation.map_div, div_lt_one₀ (Cancellation.gap_pos H.E V hx1E)]
        exact V.valuation.map_add_lt (by rwa [V.valuation.map_sub_swap]) ((hU₁.close hEU h5U).trans_lt hs1_gt)
      -- Compare `m 5 * (u x₂ 5 / u x₁ E)^3 * ((z x₂ - z 5) / (z x₁ - z E))` with `b₂` in `ResidueField V`!
      have hFz1_ne : force u z x₁ E ≠ 0 := by
        unfold force; exact mul_ne_zero (pow_ne_zero 3 hu1_ne) hdz1_ne
      have hFz_ratio : V.valuation ((m μ 5 * force u z x₂ 5) / (force u z x₁ E) - realK b₂) < 1 := by
        have hFz1_a : V.valuation (force u z x₁ E) = a := by rw [force, map_mul, map_pow, hK1_eq]
        have hrew : (m μ 5 * force u z x₂ 5) / (force u z x₁ E) - realK b₂ =
            ((m μ 5 * force u z x₂ 5 - realK b₂ * z 5) - realK b₂ * (force u z x₁ E - z 5)) /
            force u z x₁ E := by field_simp [hFz1_ne]; ring
        rw [hrew, V.valuation.map_div, hFz1_a, div_lt_one₀ H.ap]
        exact V.valuation.map_sub_lt hz_eq_x2 (by
          rw [map_mul]; exact (vg_mul_le_r ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt
            (by simpa only [one_mul] using hz_eq_x1))
      -- Pass to `ResidueField V`: `baseMap (-(1 / μ^2)) = baseMap b₂`!
      let rU : V := ⟨u x₂ 5 / u x₁ E, (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, show V.valuation (u x₂ 5) = K from hK2_eq_K,
          show V.valuation (u x₁ E) = K from hK1_eq_K, div_self (zero_lt_one.trans hK_gt1).ne'])⟩
      let rZ : V := ⟨(z x₂ - z 5) / (z x₁ - z E), (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, show V.valuation (z x₁ - z E) = V.valuation (z x₂ - z 5) from hs1_eq_s2,
          div_self (Cancellation.gap_pos H.E V hx25).ne'])⟩
      let rF : V := ⟨(m μ 5 * force u z x₂ 5) / force u z x₁ E, (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, map_mul, mval H.hv H.hm, one_mul, force, force, map_mul, map_mul,
          map_pow, map_pow, hK1_eq, hK2_eq, div_self H.ap.ne'])⟩
      have hrU_res : residue V rU = baseMap H.hv ((-(1 / μ) : ℝ) : ℂ) := sub_eq_zero.mp (by
        rw [show baseMap H.hv ((-(1 / μ) : ℝ) : ℂ) = residue V ⟨realK (-(1 / μ)), H.hv _⟩ from rfl,
          ← map_sub, res_zero]; exact hu_ratio)
      have hrZ_res : residue V rZ = 1 := sub_eq_zero.mp (by
        rw [← map_one (residue V), ← map_sub, res_zero]; exact hdz_ratio)
      have hrF_res : residue V rF = baseMap H.hv (b₂ : ℂ) := sub_eq_zero.mp (by
        rw [show baseMap H.hv (b₂ : ℂ) = residue V ⟨realK b₂, H.hv _⟩ from rfl,
          ← map_sub, res_zero]; exact hFz_ratio)
      have hrF_eq : rF = ⟨m μ 5, H.hv _⟩ * rU ^ 3 * rZ := Subtype.ext (by
        change (m μ 5 * force u z x₂ 5) / force u z x₁ E =
          m μ 5 * (u x₂ 5 / u x₁ E) ^ 3 * ((z x₂ - z 5) / (z x₁ - z E))
        unfold force; field_simp [hu1_ne, hdz1_ne])
      have hres_eq := congrArg (residue V) hrF_eq
      simp only [map_mul, map_pow] at hres_eq
      rw [hrF_res, hrU_res, hrZ_res, mul_one] at hres_eq
      have hm5_res : residue V ⟨m μ 5, H.hv _⟩ = baseMap H.hv (μ : ℂ) := by
        change residue V ⟨realK (mass μ 5), H.hv _⟩ = _; rw [hm_five]; rfl
      rw [hm5_res, ← map_pow, ← map_mul] at hres_eq
      have hb2_C : (b₂ : ℂ) = (μ : ℂ) * ((-(1 / μ) : ℝ) : ℂ) ^ 3 := (baseMap H.hv).injective hres_eq
      have hb2_R : b₂ = -(1 / μ ^ 2) := by
        have hcast : (b₂ : ℂ) = ((μ * (-(1 / μ)) ^ 3 : ℝ) : ℂ) := by
          rw [hb2_C]; push_cast; rfl
        have := Complex.ofReal_injective hcast
        have hsimp : μ * (-(1 / μ)) ^ 3 = -(1 / μ ^ 2) := by field_simp [hμ.ne']
        linarith
      rcases hb2_cases with rfl | rfl
      · have hpos : (0 : ℝ) < 1 / μ ^ 2 := by positivity
        linarith
      · have hmul : (3 + μ) * μ ^ 2 = 1 := by
          have : 3 + μ = 1 / μ ^ 2 := by linarith
          field_simp [hμ.ne'] at this; linarith
        nlinarith [sq_nonneg μ]

/-! ### Part 5: Main theorem assembling `k ∈ {3, 4, 5}` -/

/-- No configuration with `0 < μ < 1/4` and `d = a * b` can have a single collinear `z`-active
triple `U₁ = {r₁, r₂, 5}` and no `w`-active group (§18 of `body.tex`). -/
theorem single_collinear_z_triple_impossible
    (H : Window μ c u z w V a b)
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (hμ : 0 < μ) (hltq : μ < 1 / 4)
    (gz : Global V z a) (gw : Global V w b) (hdab : d = a * b)
    {U₁ : Finset I} (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hno_z2 : ∀ U, ActiveGroup V z w b (delta d b) U → U = U₁)
    (hno_w : ∀ U, ¬ ActiveGroup V w z a (delta d a) U)
    {r₁ r₂ : I} (hU1_eq : U₁ = {r₁, r₂, 5}) (h12 : r₁ ≠ r₂) (h15 : r₁ ≠ 5) (h25 : r₂ ≠ 5)
    {v₀ : ℂ} (hL : Lead V ((w r₂ - w 5) / (w 5 - w r₁)) v₀)
    (hvp : cyclicPoly μ μ 1 v₀ = 0) (hvim : v₀.im = 0) : False := by
  obtain ⟨α, C⟩ := mkCollinearCtx H M hμ hltq gz gw hdab hU₁ hno_z2 hno_w hU1_eq h12 h15 h25 hL hvp hvim
  have hk_cases : (mainZClass z V a).card = 3 ∨ (mainZClass z V a).card = 4 ∨
      (mainZClass z V a).card = 5 := by
    have := C.hZ0_ge3; have := C.hZ0_le5; omega
  rcases hk_cases with hk3 | hk4 | hk5
  · exact collinear_k3 C hk3
  · obtain ⟨F₁, F₂, B, D⟩ := mkK4Data C hk4
    rcases D.hF_split with ⟨hw1, hw2⟩ | ⟨hz12, hw1, hw2, hw12, hz1, hz2⟩
    · exact collinear_k4_zero C D hw1 hw2
    · exact collinear_k4_opp C D hz12 hw1 hw2 hw12 hz1 hz2
  · obtain ⟨F, e₁, e₂, D⟩ := mkK5Data C hk5
    rcases D.h5_cases with ⟨E, r_oth, hU1_E, hEr, hE5, hr5, hwEb, hwro_b, hwe1E, hwe2E⟩ |
        ⟨E, r_oth, x₁, x₂, hU1_E, hEr, hE5, hr5, hpair_x, hx12, hwEb, hwro_b, hwx1E, hwx25⟩
    · exact collinear_k5a C D E r_oth hU1_E hEr hE5 hr5 hwEb hwro_b hwe1E hwe2E
    · exact collinear_k5b C D E r_oth x₁ x₂ hU1_E hEr hE5 hr5 hpair_x hx12 hwEb hwro_b hwx1E hwx25

end
end Six.Radial
#print axioms Six.Radial.single_collinear_z_triple_impossible

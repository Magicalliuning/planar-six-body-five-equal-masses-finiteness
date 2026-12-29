import TripleMass
/-! Exclude any 4-or-more-label set `U` whose labels all satisfy `V(z p) < a`
while having pairwise `w`-gap `b`, in a global window for any `μ > 0, μ ≠ 1/4`.
This bridges `ActiveGroup` (which only guarantees `V(z p - z q) ≤ δ < a`) to
`large_active_group_impossible` (which assumes `∀ p ∈ U, V(z p) = a`). -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup}

private lemma u_lt_one_of_gaps (E : Equations μ c u z w) (hab : 1 < a * b)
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

private lemma force_z_lt_of_u_lt {p q : I} (ap : 0 < a)
    (hz : V.valuation (z p - z q) = a) (hu : V.valuation (u p q) < 1) :
    V.valuation (force u z p q) < a := by
  rw [force, map_mul, map_pow, hz]
  exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) ap).trans_eq (one_mul a)

private lemma force_w_lt_of_u_lt {p q : I} (bp : 0 < b)
    (hw : V.valuation (w p - w q) = b) (hu : V.valuation (u p q) < 1) :
    V.valuation (force u w p q) < b := by
  rw [force, map_mul, map_pow, hw]
  exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) bp).trans_eq (one_mul b)

private lemma force_w_mul_z (V : ValuationSubring K) (E : Equations μ c u z w) {p q : I} (pq : p ≠ q) :
    V.valuation (force u w p q) * V.valuation (z p - z q) = V.valuation (u p q) := by
  have h : force u w p q * (z p - z q) = u p q := by
    unfold force
    linear_combination u p q * E.dist p q pq
  simpa only [map_mul] using congrArg V.valuation h

private lemma pair_mass_unit (hm : 0 < μ) (hv : underC V) (x y : I) :
    V.valuation (m μ x + m μ y) = 1 := by
  have hpos : 0 < mass μ x + mass μ y := add_pos (mass_pos hm x) (mass_pos hm y)
  rw [← real_mass, ← real_mass, ← map_add]
  exact const_unit hv ((mass μ x + mass μ y : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')

private lemma w_gap_eq_b {p q : I} (G₂ : Global V w b) (h : ¬ V.valuation (w p - w q) < b) :
    V.valuation (w p - w q) = b :=
  le_antisymm (V.valuation.map_sub_le (G₂ p) (G₂ q)) (not_lt.mp h)

/-- Helper for Case 2 once one of `u B p₀`, `u C p₀` equals `K > 1`:
forces all three inverse distances in `{B, C, p₀}` to equal `K` and applies `triple_mass_rule`. -/
private lemma zero_case2_kill (H : Window μ c u z w V a b) (hne : μ ≠ 1 / 4)
    {B C p₀ : I} {K : V.ValueGroup} (hK : 1 < K)
    (BC : B ≠ C) (Bp₀ : B ≠ p₀) (Cp₀ : C ≠ p₀)
    (hzB : V.valuation (z B) = a) (hzC : V.valuation (z C) = a)
    (hzp₀ : V.valuation (z p₀) < a)
    (hzBC : V.valuation (z B - z C) = a)
    (hzBp₀ : V.valuation (z B - z p₀) = a)
    (hzCp₀ : V.valuation (z C - z p₀) = a)
    (hpair_z : V.valuation (m μ B * z B + m μ C * z C) < a)
    (hother : ∀ t, t ≠ B → t ≠ C → t ≠ p₀ →
      V.valuation (force u z B t) < a ∧ V.valuation (force u z C t) < a)
    (huBp₀ : V.valuation (u B p₀) = K) : False := by
  have Kpos : 0 < K := zero_lt_one.trans hK
  have hKa : a < K ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hK (by decide : 3 ≠ 0))
  have hKa_pos : 0 < K ^ 3 * a := H.ap.trans hKa
  have hB_cancel : V.valuation (m μ C * force u z B C + m μ p₀ * force u z B p₀) < K ^ 3 * a :=
    triple_force_cancel H.E H.hm H.hv H.ap Kpos BC Bp₀ Cp₀
      (hzB.trans_lt hKa) (fun t tB tC tp => (hother t tB tC tp).1.trans hKa)
  have hBp₀_val : V.valuation (m μ p₀ * force u z B p₀) = K ^ 3 * a := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, huBp₀, hzBp₀]
  have hBC_f : V.valuation (m μ C * force u z B C) = K ^ 3 * a := by
    have hsub : m μ C * force u z B C =
        (m μ C * force u z B C + m μ p₀ * force u z B p₀) - m μ p₀ * force u z B p₀ := by ring
    rw [hsub]
    exact (V.valuation.map_sub_eq_of_lt_right (hB_cancel.trans_eq hBp₀_val.symm)).trans hBp₀_val
  have huBC : V.valuation (u B C) = K := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzBC] at hBC_f
    have hpow : V.valuation (u B C) ^ 3 = K ^ 3 :=
      mul_right_cancel₀ H.ap.ne' hBC_f
    exact (pow_left_inj₀ zero_le Kpos.le (by decide : 3 ≠ 0)).mp hpow
  have hC_cancel : V.valuation (m μ B * force u z C B + m μ p₀ * force u z C p₀) < K ^ 3 * a :=
    triple_force_cancel H.E H.hm H.hv H.ap Kpos BC.symm Cp₀ Bp₀
      (hzC.trans_lt hKa) (fun t tC tB tp => (hother t tB tC tp).2.trans hKa)
  have hCB_val : V.valuation (m μ B * force u z C B) = K ^ 3 * a := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm C B, huBC,
      V.valuation.map_sub_swap, hzBC]
  have hCp₀_f : V.valuation (m μ p₀ * force u z C p₀) = K ^ 3 * a := by
    have hsub : m μ p₀ * force u z C p₀ =
        (m μ B * force u z C B + m μ p₀ * force u z C p₀) - m μ B * force u z C B := by ring
    rw [hsub]
    exact (V.valuation.map_sub_eq_of_lt_right (hC_cancel.trans_eq hCB_val.symm)).trans hCB_val
  have huCp₀ : V.valuation (u C p₀) = K := by
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzCp₀] at hCp₀_f
    have hpow : V.valuation (u C p₀) ^ 3 = K ^ 3 :=
      mul_right_cancel₀ H.ap.ne' hCp₀_f
    exact (pow_left_inj₀ zero_le Kpos.le (by decide : 3 ≠ 0)).mp hpow
  have hrule := triple_mass_rule H.E H.hm H.hv H.ap Kpos BC Bp₀ Cp₀ huBC huBp₀ huCp₀
    hzBC hzBp₀ hzCp₀ (triple_scalar_small H.hm H.hv H.ap hzBC hzp₀ hpair_z) hB_cancel hC_cancel
  exact hne hrule.2.2.2.1

/-- No set `U` of cardinality `≥ 4` can have `∀ p ∈ U, V(z p) < a` and pairwise `w`-gap `b`
in a global window for any `μ > 0, μ ≠ 1/4`. -/
theorem zero_large_active_impossible (hne : μ ≠ 1 / 4)
    (H : Window μ c u z w V a b) (G₂ : Global V w b)
    {U : Finset I} (hU4 : 4 ≤ U.card)
    (hw_sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b)
    (hU_low : ∀ p ∈ U, V.valuation (z p) < a) : False := by
  obtain ⟨B, hzB, hwB⟩ := H.attains
  have hB_not : B ∉ U := fun hB => (hU_low B hB).ne hzB
  have hB_compl : B ∈ Uᶜ := Finset.mem_compl.mpr hB_not
  have hcompl_card_le : Uᶜ.card ≤ 2 := by
    have hsum : U.card + Uᶜ.card = 6 := by
      rw [Finset.card_add_card_compl]; decide
    omega
  have hcompl_ne_one : Uᶜ.card ≠ 1 := by
    intro h1
    have hUc : Uᶜ = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB_compl, fun x hx => by
      have hcard := Finset.card_eq_one.mp h1
      obtain ⟨y, hy⟩ := hcard
      rw [hy, Finset.mem_singleton] at hx hB_compl
      exact hx.trans hB_compl.symm⟩
    have he := Finset.sum_add_sum_compl U (fun t => m μ t * z t)
    rw [hUc, Finset.sum_singleton, H.E.left.1] at he
    have hBz : m μ B * z B = -(∑ t ∈ U, m μ t * z t) := eq_neg_of_add_eq_zero_right he
    have hval := congrArg V.valuation hBz
    rw [map_mul, mval H.hv H.hm, one_mul, hzB, V.valuation.map_neg] at hval
    have hsm : V.valuation (∑ t ∈ U, m μ t * z t) < a :=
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
  -- Centre of mass in `z`: `V(m B * z B + m C * z C) < a`.
  have hpair_z : V.valuation (m μ B * z B + m μ C * z C) < a := by
    have he := Finset.sum_add_sum_compl U (fun t => m μ t * z t)
    rw [hUc, Finset.sum_pair BC, H.E.left.1] at he
    rw [eq_neg_of_add_eq_zero_right he, V.valuation.map_neg]
    exact smallSum H.ap fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hU_low t ht
  have hzC : V.valuation (z C) = a := by
    have hsub : m μ C * z C = (m μ B * z B + m μ C * z C) - m μ B * z B := by ring
    have hB_val : V.valuation (m μ B * z B) = a := by
      rw [map_mul, mval H.hv H.hm, one_mul, hzB]
    have hC_val : V.valuation (m μ C * z C) = a := by
      rw [hsub]
      exact (V.valuation.map_sub_eq_of_lt_right (hpair_z.trans_eq hB_val.symm)).trans hB_val
    rwa [map_mul, mval H.hv H.hm, one_mul] at hC_val
  have hzBC : V.valuation (z B - z C) = a := by
    have hident : m μ C * (z B - z C) = (m μ B + m μ C) * z B - (m μ B * z B + m μ C * z C) := by
      ring
    have hlead : V.valuation ((m μ B + m μ C) * z B) = a := by
      rw [map_mul, pair_mass_unit H.hm H.hv B C, one_mul, hzB]
    have hval : V.valuation (m μ C * (z B - z C)) = a := by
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
    have hlt : V.valuation (w p₁ - w p₂) < b := by
      rw [hsub]; exact V.valuation.map_sub_lt h2 h1
    exact hlt.ne (hw_sep p₁ hp₁ p₂ hp₂ hne')
  -- Split on whether `V(w B - w C) = b` or `< b`.
  by_cases hwBC : V.valuation (w B - w C) < b
  · -- Case 2: `V(w B - w C) < b`.
    have hw_sum : V.valuation (m μ B * w B + m μ C * w C) = b := by
      have hident : m μ B * w B + m μ C * w C =
          (m μ B + m μ C) * w B - m μ C * (w B - w C) := by ring
      have hlead : V.valuation ((m μ B + m μ C) * w B) = b := by
        rw [map_mul, pair_mass_unit H.hm H.hv B C, one_mul, hwB]
      have hrem : V.valuation (m μ C * (w B - w C)) < b := by
        rw [map_mul, mval H.hv H.hm, one_mul]; exact hwBC
      rw [hident]
      exact (V.valuation.map_sub_eq_of_lt_left (hrem.trans_eq hlead.symm)).trans hlead
    -- Mass-weighted sum of `w`-equations of `B` and `C`: the `(B, C)` force cancels!
    have hw_eq_sum : m μ B * w B + m μ C * w C =
        ∑ p ∈ U, m μ p * (m μ B * force u w B p + m μ C * force u w C p) := by
      have hB := congrArg (m μ B * ·) (H.E.right.2 B)
      have hC := congrArg (m μ C * ·) (H.E.right.2 C)
      have hadd := congrArg₂ (· + ·) hB hC
      simp only [Finset.mul_sum] at hadd
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl U] at hadd
      rw [hUc, Finset.sum_pair BC] at hadd
      have hcancel : (m μ B * (m μ B * u B B ^ 3 * (w B - w B)) + m μ C * (m μ B * u C B ^ 3 * (w C - w B))) +
          (m μ B * (m μ C * u B C ^ 3 * (w B - w C)) + m μ C * (m μ C * u C C ^ 3 * (w C - w C))) = 0 := by
        rw [H.E.symm C B]; ring
      rw [hcancel, add_zero] at hadd
      exact hadd.symm.trans (Finset.sum_congr rfl fun p _ => by unfold force; ring)
    -- Must exist `p₀ ∈ U` with `V(w B - w p₀) < b`.
    have hex : ∃ p₀ ∈ U, V.valuation (w B - w p₀) < b := by
      by_contra! hall
      have hsm : V.valuation (∑ p ∈ U, m μ p * (m μ B * force u w B p + m μ C * force u w C p)) < b := by
        apply smallSum H.bp; intro p hp
        rw [map_mul, mval H.hv H.hm, one_mul]
        have hwBp : V.valuation (w B - w p) = b :=
          le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ p)) (hall p hp)
        have hwCp : V.valuation (w C - w p) = b := by
          have hs : w C - w p = (w B - w p) - (w B - w C) := by ring
          rw [hs]
          exact (V.valuation.map_sub_eq_of_lt_left (hwBC.trans_eq hwBp.symm)).trans hwBp
        have hfB := force_w_lt_of_u_lt H.bp hwBp (u_lt_one_of_gaps H.E H.large (hzBp p hp) hwBp)
        have hfC := force_w_lt_of_u_lt H.bp hwCp (u_lt_one_of_gaps H.E H.large (hzCp p hp) hwCp)
        refine V.valuation.map_add_lt ?_ ?_
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact hfB
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact hfC
      rw [← hw_eq_sum] at hsm
      exact hsm.ne hw_sum
    obtain ⟨p₀, hp₀, hwBp₀⟩ := hex
    have Bp₀ : B ≠ p₀ := fun h => hB_not (h ▸ hp₀)
    have Cp₀ : C ≠ p₀ := fun h => hC_not (h ▸ hp₀)
    have hother : ∀ t, t ≠ B → t ≠ C → t ≠ p₀ →
        V.valuation (force u z B t) < a ∧ V.valuation (force u z C t) < a ∧
        V.valuation (force u w B t) < b ∧ V.valuation (force u w C t) < b := by
      intro t tB tC tp₀
      have htU : t ∈ U := hmem_U t tB tC
      have hwBt : V.valuation (w B - w t) = b :=
        w_gap_eq_b G₂ fun hlt => tp₀ (hw_uniq B t htU p₀ hp₀ hlt hwBp₀)
      have hwCt : V.valuation (w C - w t) = b := by
        have hs : w C - w t = (w B - w t) - (w B - w C) := by ring
        rw [hs]
        exact (V.valuation.map_sub_eq_of_lt_left (hwBC.trans_eq hwBt.symm)).trans hwBt
      have huBt := u_lt_one_of_gaps H.E H.large (hzBp t htU) hwBt
      have huCt := u_lt_one_of_gaps H.E H.large (hzCp t htU) hwCt
      exact ⟨force_z_lt_of_u_lt H.ap (hzBp t htU) huBt,
        force_z_lt_of_u_lt H.ap (hzCp t htU) huCt,
        force_w_lt_of_u_lt H.bp hwBt huBt,
        force_w_lt_of_u_lt H.bp hwCt huCt⟩
    -- From `hw_eq_sum`, `b ≤ V(m B * force u w B p₀ + m C * force u w C p₀)`.
    have hp₀_big : b ≤ V.valuation (m μ B * force u w B p₀ + m μ C * force u w C p₀) := by
      by_contra! hlt
      have hsm : V.valuation (∑ p ∈ U, m μ p * (m μ B * force u w B p + m μ C * force u w C p)) < b := by
        apply smallSum H.bp; intro p hp
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hpp : p = p₀
        · exact hpp ▸ hlt
        · have hB_ne : p ≠ B := fun h => hB_not (h ▸ hp)
          have hC_ne : p ≠ C := fun h => hC_not (h ▸ hp)
          have ho := hother p hB_ne hC_ne hpp
          refine V.valuation.map_add_lt ?_ ?_
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact ho.2.2.1
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact ho.2.2.2
      rw [← hw_eq_sum] at hsm
      exact hsm.ne hw_sum
    have hmax_f : b ≤ max (V.valuation (force u w B p₀)) (V.valuation (force u w C p₀)) := by
      refine hp₀_big.trans ((V.valuation.map_add _ _).trans ?_)
      rw [map_mul, mval H.hv H.hm, one_mul, map_mul, mval H.hv H.hm, one_mul]
    have hmulB := force_w_mul_z V H.E Bp₀
    rw [hzBp p₀ hp₀] at hmulB
    have hmulC := force_w_mul_z V H.E Cp₀
    rw [hzCp p₀ hp₀] at hmulC
    rcases le_total (V.valuation (u C p₀)) (V.valuation (u B p₀)) with hle | hle
    · -- `K = V(u B p₀)`
      have hK_ge : a * b ≤ V.valuation (u B p₀) := by
        have hfb : b ≤ V.valuation (force u w B p₀) := by
          rcases le_total (V.valuation (force u w B p₀)) (V.valuation (force u w C p₀)) with hfc | hfc
          · have h1 : V.valuation (force u w C p₀) * a ≤ V.valuation (force u w B p₀) * a := by
              rw [hmulC, hmulB]; exact hle
            have h2 := le_of_mul_le_mul_right h1 H.ap
            rw [max_eq_right hfc] at hmax_f; exact hmax_f.trans h2
          · rwa [max_eq_left hfc] at hmax_f
        calc a * b = b * a := mul_comm a b
          _ ≤ V.valuation (force u w B p₀) * a := mul_le_mul_of_nonneg_right hfb H.ap.le
          _ = V.valuation (u B p₀) := hmulB
      exact zero_case2_kill H hne (H.large.trans_le hK_ge) BC Bp₀ Cp₀
        hzB hzC (hU_low p₀ hp₀) hzBC (hzBp p₀ hp₀) (hzCp p₀ hp₀) hpair_z
        (fun t tB tC tp => ⟨(hother t tB tC tp).1, (hother t tB tC tp).2.1⟩) rfl
    · -- `K = V(u C p₀)` (swap `B` and `C`)
      have hK_ge : a * b ≤ V.valuation (u C p₀) := by
        have hfc : b ≤ V.valuation (force u w C p₀) := by
          rcases le_total (V.valuation (force u w B p₀)) (V.valuation (force u w C p₀)) with hle' | hle'
          · rwa [max_eq_right hle'] at hmax_f
          · have h1 : V.valuation (force u w B p₀) * a ≤ V.valuation (force u w C p₀) * a := by
              rw [hmulB, hmulC]; exact hle
            have h2 := le_of_mul_le_mul_right h1 H.ap
            rw [max_eq_left hle'] at hmax_f; exact hmax_f.trans h2
        calc a * b = b * a := mul_comm a b
          _ ≤ V.valuation (force u w C p₀) * a := mul_le_mul_of_nonneg_right hfc H.ap.le
          _ = V.valuation (u C p₀) := hmulC
      exact zero_case2_kill H hne (H.large.trans_le hK_ge) BC.symm Cp₀ Bp₀
        hzC hzB (hU_low p₀ hp₀) ((V.valuation.map_sub_swap ..).trans hzBC)
        (hzCp p₀ hp₀) (hzBp p₀ hp₀) (by rwa [add_comm])
        (fun t tC tB tp => ⟨(hother t tB tC tp).2.1, (hother t tB tC tp).1⟩) rfl
  · -- Case 1: `V(w B - w C) = b`.
    have hwBC_eq : V.valuation (w B - w C) = b := w_gap_eq_b G₂ hwBC
    have huBC_lt : V.valuation (u B C) < 1 := u_lt_one_of_gaps H.E H.large hzBC hwBC_eq
    have hfzBC : V.valuation (force u z B C) < a := force_z_lt_of_u_lt H.ap hzBC huBC_lt
    have hfwBC : V.valuation (force u w B C) < b := force_w_lt_of_u_lt H.bp hwBC_eq huBC_lt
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
            w_gap_eq_b G₂ fun hlt => tp₀ (hw_uniq B t htU p₀ hp₀ hlt hwBp₀)
          have huBt := u_lt_one_of_gaps H.E H.large (hzBp t htU) hwBt
          exact ⟨force_z_lt_of_u_lt H.ap (hzBp t htU) huBt,
            force_w_lt_of_u_lt H.bp hwBt huBt⟩
      -- `B`'s `z`-equation forces `V(u B p₀) = 1`.
      have hfz_rem : V.valuation (z B - m μ p₀ * force u z B p₀) < a := by
        have he := H.E.left.2 B
        have hsplit : z B - m μ p₀ * force u z B p₀ =
            ∑ t ∈ Finset.univ.erase p₀, m μ t * force u z B t := by
          have hsum : z B = ∑ t, m μ t * force u z B t :=
            (H.E.left.2 B).symm.trans (Finset.sum_congr rfl fun t _ => by unfold force; ring)
          rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]; ring
        rw [hsplit]
        apply smallSum H.ap; intro t ht
        have tp₀ : t ≠ p₀ := (Finset.mem_erase.mp ht).1
        by_cases tB : t = B
        · subst tB; simp [force, H.ap]
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hother_B t tB tp₀).1
      have hfz_p₀ : V.valuation (m μ p₀ * force u z B p₀) = a := by
        have hs : m μ p₀ * force u z B p₀ = z B - (z B - m μ p₀ * force u z B p₀) := by ring
        rw [hs]
        exact (V.valuation.map_sub_eq_of_lt_left (hfz_rem.trans_eq hzB.symm)).trans hzB
      have huBp₀_one : V.valuation (u B p₀) = 1 := by
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzBp p₀ hp₀] at hfz_p₀
        have hpow : V.valuation (u B p₀) ^ 3 = 1 ^ 3 := by
          rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (hfz_p₀.trans (one_mul a).symm)
        exact (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp hpow
      -- Therefore `V(force u w B p₀) = a⁻¹ < b`, contradicting `B`'s `w`-equation!
      have hfw_p₀ : V.valuation (force u w B p₀) < b := by
        have hmul := force_w_mul_z V H.E Bp₀
        rw [hzBp p₀ hp₀, huBp₀_one] at hmul
        exact lt_of_mul_lt_mul_right (hmul.trans_lt (H.large.trans_eq (mul_comm a b))) H.ap.le
      have hBw_sm : V.valuation (w B) < b := by
        have hsum : w B = ∑ t, m μ t * force u w B t :=
          (H.E.right.2 B).symm.trans (Finset.sum_congr rfl fun t _ => by unfold force; ring)
        rw [hsum]
        apply smallSum H.bp; intro t _
        by_cases tB : t = B
        · subst tB; simp [force, H.bp]
        · by_cases tp₀ : t = p₀
          · subst tp₀; rw [map_mul, mval H.hv H.hm, one_mul]; exact hfw_p₀
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hother_B t tB tp₀).2
      exact hBw_sm.ne hwB
    · -- No `p₀ ∈ U` with `V(w B - w p₀) < b`: every `z`-force at `B` is `< a`!
      push Not at hex
      have hBz_sm : V.valuation (z B) < a := by
        have hsum : z B = ∑ t, m μ t * force u z B t :=
          (H.E.left.2 B).symm.trans (Finset.sum_congr rfl fun t _ => by unfold force; ring)
        rw [hsum]
        apply smallSum H.ap; intro t _
        by_cases tB : t = B
        · subst tB; simp [force, H.ap]
        · by_cases tC : t = C
          · subst tC; rw [map_mul, mval H.hv H.hm, one_mul]; exact hfzBC
          · have htU : t ∈ U := hmem_U t tB tC
            have hwBt : V.valuation (w B - w t) = b :=
              le_antisymm (V.valuation.map_sub_le (G₂ B) (G₂ t)) (hex t htU)
            have huBt := u_lt_one_of_gaps H.E H.large (hzBp t htU) hwBt
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact force_z_lt_of_u_lt H.ap (hzBp t htU) huBt
      exact hBz_sm.ne hzB

end
end Six.Radial
#print axioms Six.Radial.zero_large_active_impossible

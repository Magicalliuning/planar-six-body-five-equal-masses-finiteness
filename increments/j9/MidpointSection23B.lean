import MidpointSection23A
/-! Part IV (§23 "One or two at W zero") at `μ = 1/4`: completes the exclusion of EVERY
5-member main `z`-class `C_z = {F}ᶜ` containing body `5` (both duplicate-cell and
vertical-midpoint-triangle cases).

Exports:
* `k5_n12_cell_impossible`
* `k5_n12_vertical_impossible`
* `midpoint_k5_cell_impossible`
* `midpoint_k5_vertical_impossible` -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b d : V.ValueGroup}

private lemma vg_le_inv' {x y : V.ValueGroup} (hy : 0 < y) : x ≤ y⁻¹ ↔ x * y ≤ 1 :=
  ⟨fun h => (mul_le_mul_of_nonneg_right h hy.le).trans_eq (inv_mul_cancel₀ hy.ne'),
   fun h => le_of_mul_le_mul_right (h.trans_eq (inv_mul_cancel₀ hy.ne').symm) hy⟩

private lemma vg_lt_le' {x y s t : V.ValueGroup} (h1 : x < y) (h2 : s ≤ t) (ht : 0 < t) :
    x * s < y * t :=
  (mul_le_mul_of_nonneg_left h2 zero_le).trans_lt (mul_lt_mul_of_pos_right h1 ht)

private lemma vg_le_lt' {x y s t : V.ValueGroup} (h1 : x ≤ y) (h2 : s < t) (hy : 0 < y) :
    x * s < y * t :=
  (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt (mul_lt_mul_of_pos_left h2 hy)

private lemma realK_val (hv : underC V) {r : ℝ} (hr : r ≠ 0) :
    V.valuation (realK r) = 1 :=
  const_unit hv (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)

private lemma sectionEnergy_insert_eq (E : Equations (1 / 4) c u z w) {S : Finset I} {e : I}
    (he : e ∉ S) :
    sectionEnergy (1 / 4) u (insert e S) (insert e S) =
      sectionEnergy (1 / 4) u S S + 2 * ∑ x ∈ S, m (1 / 4) e * m (1 / 4) x * u e x := by
  unfold sectionEnergy Cut.pair
  rw [Finset.sum_insert he]
  have h1 : ∑ j ∈ insert e S, m (1 / 4) e * m (1 / 4) j * u e j =
      ∑ x ∈ S, m (1 / 4) e * m (1 / 4) x * u e x := by
    rw [Finset.sum_insert he, E.diag, mul_zero, zero_add]
  have h2 : ∑ i ∈ S, ∑ j ∈ insert e S, m (1 / 4) i * m (1 / 4) j * u i j =
      (∑ i ∈ S, ∑ j ∈ S, m (1 / 4) i * m (1 / 4) j * u i j) +
      ∑ x ∈ S, m (1 / 4) e * m (1 / 4) x * u e x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_insert he, E.symm i e]; ring
  rw [h1, h2]; ring

/-- Helper: if `C_z = insert B C₄` with `B ∉ C₄`, every `x ∈ C₄` has `V(z x - z 5) < b⁻¹`,
every `x ∈ C₄` has `V(u B x) ≤ 1` and `V(w B - w x) = b`, `V(u F B) = 1`, `∀ l ∈ C₄, V(u F l) < 1`,
and `b⁻¹ ≤ V(z B - z 5)`, then `V(sectionEnergy C_z C_z) < 1`. -/
private lemma k5_far_single_link_energy_lt (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {F B : I} (B5 : K5Basic c u z w V a b F) (hBF : B ≠ F)
    {C₄ : Finset I} (hB_not : B ∉ C₄) (hC_eq : ({F}ᶜ : Finset I) = insert B C₄)
    (hspan4 : ∀ x ∈ C₄, V.valuation (z x - z 5) < b⁻¹)
    (hB_far : b⁻¹ ≤ V.valuation (z B - z 5))
    (hwBx : ∀ x ∈ C₄, V.valuation (w B - w x) = b)
    (huFB : V.valuation (u F B) = 1)
    (huF4 : ∀ x ∈ C₄, V.valuation (u F x) < 1) :
    V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < 1 := by
  have huBx_le : ∀ x ∈ C₄, V.valuation (u B x) ≤ 1 := fun x hx => by
    have hBx : B ≠ x := fun e => hB_not (e ▸ hx)
    have hzBx : b⁻¹ ≤ V.valuation (z B - z x) := by
      rw [show z B - z x = (z B - z 5) - (z x - z 5) by ring,
        V.valuation.map_sub_eq_of_lt_left ((hspan4 x hx).trans_le hB_far)]
      exact hB_far
    have hm := Cancellation.metric H.E V hBx
    rw [hwBx x hx] at hm
    by_contra! hgt1
    have h1 : 1 < V.valuation (u B x) ^ 2 * V.valuation (z B - z x) * b := by
      calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
        _ ≤ V.valuation (z B - z x) * b := mul_le_mul_of_nonneg_right hzBx H.bp.le
        _ < V.valuation (u B x) ^ 2 * (V.valuation (z B - z x) * b) :=
            lt_mul_of_one_lt_left (mul_pos ((inv_pos.mpr H.bp).trans_le hzBx) H.bp)
              (one_lt_pow₀ hgt1 (by decide))
        _ = V.valuation (u B x) ^ 2 * V.valuation (z B - z x) * b := (mul_assoc _ _ _).symm
    exact h1.ne' hm
  have hE4 : V.valuation (sectionEnergy (1 / 4) u C₄ C₄) < 1 := by
    apply work_bound H C₄ (z 5)
    · intro x hx
      exact (mul_lt_mul_of_pos_right (hspan4 x hx) H.bp).trans_eq (inv_mul_cancel₀ H.bp.ne')
    · intro x hx
      have hxF : x ≠ F := by
        have hmem : x ∈ ({F}ᶜ : Finset I) := hC_eq ▸ Finset.mem_insert_of_mem hx
        simpa using hmem
      have htot := H.E.right.2 x
      have hsum : ∑ q : I, m (1 / 4) q * force u w x q = w x := by
        rw [← htot]; exact Finset.sum_congr rfl fun q _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC_eq,
        Finset.sum_insert hB_not, B5.hmF, one_mul] at hsum
      have hrew : ∑ q ∈ C₄, m (1 / 4) q * force u w x q =
          w x - force u w x F - m (1 / 4) B * force u w x B := by linear_combination hsum
      rw [hrew]
      apply V.valuation.map_sub_le (V.valuation.map_sub_le (gw x) _)
      · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm x B,
          V.valuation.map_sub_swap, hwBx x hx]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le (huBx_le x hx)) H.bp.le).trans_eq (one_mul b)
      · have hmul := force_w_mul_z_eq (V := V) H.E hxF
        rw [V.valuation.map_sub_swap, B5.hz_gap x hxF, H.E.symm x F] at hmul
        have hle_ainv : V.valuation (force u w x F) ≤ a⁻¹ := by
          rw [vg_le_inv' H.ap, hmul]; exact (huF4 x hx).le
        exact hle_ainv.trans (lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le).le
  -- Cross energy: multiply B's w-row by m B * (z B - z 5)!
  have hwF_le : V.valuation (w F) ≤ a⁻¹ := by
    have hsum : ∑ l : I, m (1 / 4) l * force u w F l = w F := by
      rw [← H.E.right.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← hsum]
    apply V.valuation.map_sum_le; intro l _
    by_cases hlF : l = F
    · rw [hlF]; simp [force]
    · rw [map_mul, mval H.hv H.hm, one_mul]
      have hmul := force_w_mul_z_eq (V := V) H.E (Ne.symm hlF)
      rw [B5.hz_gap l hlF] at hmul
      rw [vg_le_inv' H.ap, hmul]
      have hl_mem : l ∈ insert B C₄ := hC_eq ▸ (by simpa using hlF)
      rcases Finset.mem_insert.mp hl_mem with rfl | hl4
      · exact huFB.le
      · exact (huF4 l hl4).le
  have hwB_le : V.valuation (w B) ≤ a⁻¹ := by
    have hm := Cancellation.metric H.E V hBF.symm
    rw [huFB, one_pow, one_mul, B5.hz_gap B hBF] at hm
    have hwfB : V.valuation (w F - w B) = a⁻¹ := eq_inv_of_mul_eq_one_right hm
    rw [show w B = w F - (w F - w B) by ring]
    exact V.valuation.map_sub_le hwF_le hwfB.le
  have hcross_lt : V.valuation (∑ x ∈ C₄, m (1 / 4) B * m (1 / 4) x * u B x) < 1 := by
    have htot := congrArg (m (1 / 4) B * (z B - z 5) * ·) (H.E.right.2 B)
    rw [Finset.mul_sum, ← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC_eq,
      Finset.sum_insert hB_not, sub_self, mul_zero, mul_zero, zero_add] at htot
    have hsplit : ∑ x ∈ C₄, m (1 / 4) B * (z B - z 5) * (m (1 / 4) x * u B x ^ 3 * (w B - w x)) =
        (∑ x ∈ C₄, m (1 / 4) B * m (1 / 4) x * u B x) +
        ∑ x ∈ C₄, m (1 / 4) B * m (1 / 4) x * force u w B x * (z x - z 5) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hBx : B ≠ x := fun e => hB_not (e ▸ hx)
      unfold force
      linear_combination m (1 / 4) B * m (1 / 4) x * u B x * H.E.dist B x hBx
    have hrew : ∑ x ∈ C₄, m (1 / 4) B * m (1 / 4) x * u B x =
        m (1 / 4) B * (z B - z 5) * (w B - force u w B F) -
        ∑ x ∈ C₄, m (1 / 4) B * m (1 / 4) x * force u w B x * (z x - z 5) := by
      have hFterm : m (1 / 4) B * (z B - z 5) * (m (1 / 4) F * u B F ^ 3 * (w B - w F)) =
          m (1 / 4) B * (z B - z 5) * force u w B F := by
        rw [B5.hmF, one_mul]; unfold force; ring
      linear_combination htot - hsplit - hFterm
    rw [hrew]
    apply V.valuation.map_sub_lt
    · rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
      have hfwBF : V.valuation (force u w B F) ≤ a⁻¹ := by
        have hmul := force_w_mul_z_eq (V := V) H.E hBF
        rw [V.valuation.map_sub_swap, B5.hz_gap B hBF, H.E.symm B F, huFB] at hmul
        exact (vg_le_inv' H.ap).mpr hmul.le
      exact (vg_lt_le' (B5.hz_class B hBF) (V.valuation.map_sub_le hwB_le hfwBF) (inv_pos.mpr H.ap)).trans_eq
        (mul_inv_cancel₀ H.ap.ne')
    · apply smallSum one_pos; intro x hx
      rw [map_mul, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      have hBx : B ≠ x := fun e => hB_not (e ▸ hx)
      have hzBx : b⁻¹ ≤ V.valuation (z B - z x) := by
        rw [show z B - z x = (z B - z 5) - (z x - z 5) by ring,
          V.valuation.map_sub_eq_of_lt_left ((hspan4 x hx).trans_le hB_far)]
        exact hB_far
      have hfwBx : V.valuation (force u w B x) ≤ b := by
        have hmul := force_w_mul_z_eq (V := V) H.E hBx
        have hle1 : V.valuation (force u w B x) * b⁻¹ ≤ 1 := by
          calc V.valuation (force u w B x) * b⁻¹
              ≤ V.valuation (force u w B x) * V.valuation (z B - z x) := mul_le_mul_of_nonneg_left hzBx zero_le
            _ = V.valuation (u B x) := hmul
            _ ≤ 1 := huBx_le x hx
        exact le_of_mul_le_mul_right (hle1.trans_eq (mul_inv_cancel₀ H.bp.ne').symm) (inv_pos.mpr H.bp)
      exact (vg_le_lt' hfwBx (hspan4 x hx) H.bp).trans_eq (mul_inv_cancel₀ H.bp.ne')
  rw [hC_eq, sectionEnergy_insert_eq H.E hB_not]
  exact V.valuation.map_add_lt hE4 (by rw [map_mul, val_two H.hv, one_mul]; exact hcross_lt)

/-! ### Part 1: `k = 5, n ∈ {1, 2}` with duplicate midpoint cell -/

theorem k5_n12_cell_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    {i₁ j₁ F p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    (hN0_le2 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card ≤ 2)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U) (hU4 : 4 ≤ U.card)
    (hT_sub_U : ({p₁, p₂, 5} : Finset I) ⊆ U)
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (he₀ : V.valuation (w p₁ - w 5) = V.valuation (w p₁ - w p₂) ∧
           V.valuation (w p₂ - w 5) = V.valuation (w p₁ - w p₂) ∧
           V.valuation (w p₁ - w p₂) < b) : False := by
  set δ := delta d b
  have hδ_lt_binv : δ < b⁻¹ := by
    have hd1 : 1 < d := H.large.trans_le M.large
    have h1 : δ * b < 1 := by
      dsimp only [δ, delta]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hd1 (by decide))
    exact lt_of_mul_lt_mul_right (by rwa [inv_mul_cancel₀ H.bp.ne']) H.bp.le
  have h5U : 5 ∈ U := hT_sub_U (by simp)
  have hU_sub_C : U ⊆ ({F}ᶜ : Finset I) := fun x hx => by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro hxe; rw [hxe] at hx
    exact ((hU.close hx h5U).trans_lt (delta_lt_a H M.large)).ne (B5.hz_gap 5 B5.hF5.symm)
  have hT_sub_C : ({p₁, p₂, 5} : Finset I) ⊆ ({F}ᶜ : Finset I) := hT_sub_U.trans hU_sub_C
  have hT_card : ({p₁, p₂, 5} : Finset I).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
  set N0 := ({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b
  -- 1. V(w 5) = b (else T ⊆ N0 => 3 ≤ |N0|)!
  have hw5 : V.valuation (w 5) = b := by
    by_contra hne
    have hlt5 : V.valuation (w 5) < b := (gw 5).lt_of_ne hne
    have hT_sub_N0 : ({p₁, p₂, 5} : Finset I) ⊆ N0 := fun x hx => by
      refine Finset.mem_filter.mpr ⟨hT_sub_C hx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hx2 | hx5
      · rw [hx1, show w p₁ = (w p₁ - w 5) + w 5 by ring]; exact V.valuation.map_add_lt (he₀.1.symm ▸ he₀.2.2) hlt5
      · rw [hx2, show w p₂ = (w p₂ - w 5) + w 5 by ring]; exact V.valuation.map_add_lt (he₀.2.1.symm ▸ he₀.2.2) hlt5
      · rw [hx5]; exact hlt5
    have h3 : 3 ≤ N0.card := hT_card.symm.trans_le (Finset.card_le_card hT_sub_N0)
    omega
  have hw_T_close : ∀ x ∈ ({p₁, p₂, 5} : Finset I), V.valuation (w x - w 5) < b := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact he₀.1.symm ▸ he₀.2.2
    · exact he₀.2.1.symm ▸ he₀.2.2
    · simp [H.bp]
  -- 2. C_z \ T has card 2 = {A, B}; show N0 = {B} (card 1) and V(w A - w x) = b for all x ∈ T ∪ {B}!
  have hS_card : (({F}ᶜ : Finset I) \ {p₁, p₂, 5}).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hT_sub_C
    have hFc : ({F}ᶜ : Finset I).card = 5 := by rw [Finset.card_compl, Finset.card_singleton]; decide
    omega
  obtain ⟨x₁, x₂, hx12, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hN0_sub_S : N0 ⊆ {x₁, x₂} := fun t ht => by
    rw [← hS_eq]; refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ht).1, fun htT => ?_⟩
    have hwt : V.valuation (w t) < b := (Finset.mem_filter.mp ht).2
    have h5lt : V.valuation (w 5) < b := by
      rw [show w 5 = w t - (w t - w 5) by ring]
      exact V.valuation.map_sub_lt hwt (hw_T_close t htT)
    exact h5lt.ne hw5
  -- By w-centering, at least one of {x₁, x₂} is NOT in N0 (else (9/4) w 5 < b)!
  have hT_wsum : V.valuation ((∑ x ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) x * w x) - realK (9 / 4) * w 5) < b := by
    have hmT : ∑ x ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) x = realK (9 / 4) := by
      rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
        ← real_mass, ordinary (1 / 4) hmid.2.1, ← real_mass, ordinary (1 / 4) hmid.2.2.1,
        ← real_mass, Disk.last_mass]
      rw [← map_add, ← map_add]; congr 1; norm_num
    have hrew : (∑ x ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) x * w x) - realK (9 / 4) * w 5 =
        ∑ x ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) x * (w x - w 5) := by
      rw [← hmT, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    exact smallSum H.bp fun x hx => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hw_T_close x hx
  have hnot_both : ¬(x₁ ∈ N0 ∧ x₂ ∈ N0) := by
    rintro ⟨h1N, h2N⟩
    have htot := H.E.right.1
    rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton,
      ← Finset.sum_sdiff hT_sub_C, hS_eq, Finset.sum_pair hx12] at htot
    have h94 : V.valuation (realK (9 / 4 : ℝ) * w 5) < b := by
      have hrew : realK (9 / 4 : ℝ) * w 5 =
          -(m (1 / 4) F * w F + m (1 / 4) x₁ * w x₁ + m (1 / 4) x₂ * w x₂) -
          ((∑ x ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) x * w x) - realK (9 / 4) * w 5) := by
        linear_combination htot
      rw [hrew]
      apply V.valuation.map_sub_lt _ hT_wsum
      rw [V.valuation.map_neg]
      apply V.valuation.map_add_lt (V.valuation.map_add_lt _ _)
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp h2N).2
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp h1N).2
    have h94_val : V.valuation (realK (9 / 4 : ℝ)) = 1 := const_unit H.hv ((9 / 4 : ℝ) : ℂ) (by norm_num)
    rw [map_mul, h94_val, one_mul] at h94
    exact h94.ne hw5
  -- Pick B ∈ N0 and A = the other element of {x₁, x₂}!
  obtain ⟨B, hBN0⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one B5.hN0_ge)
  have hBS : B ∈ ({x₁, x₂} : Finset I) := hN0_sub_S hBN0
  obtain ⟨A, hAB, hS_AB⟩ : ∃ A : I, A ≠ B ∧ ({F}ᶜ : Finset I) \ {p₁, p₂, 5} = {A, B} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBS
    rcases hBS with rfl | rfl
    · exact ⟨x₂, hx12.symm, by rw [hS_eq, Finset.pair_comm]⟩
    · exact ⟨x₁, hx12, hS_eq⟩
  have hA_notN0 : A ∉ N0 := fun hAN0 => by
    have h12 : x₁ ∈ N0 ∧ x₂ ∈ N0 := by
      have : ({x₁, x₂} : Finset I) = {A, B} := hS_eq.symm.trans hS_AB
      have h1 : x₁ ∈ ({A, B} : Finset I) := this ▸ by simp
      have h2 : x₂ ∈ ({A, B} : Finset I) := this ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      exact ⟨by rcases h1 with rfl | rfl <;> assumption, by rcases h2 with rfl | rfl <;> assumption⟩
    exact hnot_both h12
  have hA_in_S : A ∈ ({F}ᶜ : Finset I) \ {p₁, p₂, 5} := by rw [hS_AB]; simp
  have hB_in_S : B ∈ ({F}ᶜ : Finset I) \ {p₁, p₂, 5} := by rw [hS_AB]; simp
  have hAF : A ≠ F := by simpa using (Finset.mem_sdiff.mp hA_in_S).1
  have hBF : B ≠ F := by simpa using (Finset.mem_sdiff.mp hB_in_S).1
  have hA_notT : A ∉ ({p₁, p₂, 5} : Finset I) := (Finset.mem_sdiff.mp hA_in_S).2
  have hB_notT : B ∉ ({p₁, p₂, 5} : Finset I) := (Finset.mem_sdiff.mp hB_in_S).2
  have hA5 : A ≠ 5 := fun e => hA_notT (e ▸ by simp)
  have hwB : V.valuation (w B) < b := (Finset.mem_filter.mp hBN0).2
  have hwA : V.valuation (w A) = b := (gw A).antisymm (not_lt.mp fun hlt =>
    hA_notN0 (Finset.mem_filter.mpr ⟨by simpa using hAF, hlt⟩))
  have hN0_eq : N0 = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hBN0, fun t ht => by
    have htAB : t ∈ ({A, B} : Finset I) := (hS_eq.symm.trans hS_AB) ▸ hN0_sub_S ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at htAB
    exact htAB.resolve_left (fun e => hA_notN0 (e ▸ ht))⟩
  -- w-centering: w A + (9/4) w 5 < b => V(w A - w 5) = b!
  have hwA_T : ∀ x ∈ ({p₁, p₂, 5} : Finset I), V.valuation (w A - w x) = b := by
    have hcenA : V.valuation (w A + realK (9 / 4) * w 5) < b := by
      have htot := H.E.right.1
      rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton,
        ← Finset.sum_sdiff hT_sub_C, hS_AB, Finset.sum_pair hAB] at htot
      have hmA : m (1 / 4) A = 1 := by rw [← real_mass, ordinary (1 / 4) hA5, map_one]
      rw [hmA, one_mul] at htot
      have hrew : w A + realK (9 / 4) * w 5 =
          -(m (1 / 4) F * w F + m (1 / 4) B * w B) -
          ((∑ x ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) x * w x) - realK (9 / 4) * w 5) := by
        linear_combination htot
      rw [hrew]
      apply V.valuation.map_sub_lt _ hT_wsum
      rw [V.valuation.map_neg]
      apply V.valuation.map_add_lt
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hwB
    have hwA5 : V.valuation (w A - w 5) = b := by
      have hrew : w A - w 5 = (w A + realK (9 / 4) * w 5) - realK (13 / 4) * w 5 := by
        have h1 : realK (13 / 4 : ℝ) = realK (9 / 4) + 1 := by rw [← map_one realK, ← map_add]; congr 1; norm_num
        rw [h1]; ring
      have h13 : V.valuation (realK (13 / 4 : ℝ) * w 5) = b := by
        rw [map_mul, realK_val H.hv (by norm_num), one_mul, hw5]
      rw [hrew]; exact (V.valuation.map_sub_eq_of_lt_right (hcenA.trans_eq h13.symm)).trans h13
    intro x hx
    rw [show w A - w x = (w A - w 5) - (w x - w 5) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left ((hw_T_close x hx).trans_eq hwA5.symm)).trans hwA5
  have hwAB : V.valuation (w A - w B) = b :=
    (V.valuation.map_sub_eq_of_lt_left (hwB.trans_eq hwA.symm)).trans hwA
  -- 3. Every l ∈ C_z \ {B} has V(u F l) < 1, and V(u F B) = 1!
  have huF_other : ∀ l : I, l ≠ F → l ≠ B → V.valuation (u F l) < 1 := fun l hlF hlB => by
    have hnot : l ∉ N0 := by rw [hN0_eq]; simp [hlB]
    have hwl : V.valuation (w l) = b := (gw l).antisymm (not_lt.mp fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨by simpa using hlF, hlt⟩))
    exact B5.hu_out l hlF hwl
  have huFB : V.valuation (u F B) = 1 := by
    have hrem : V.valuation (z F - m (1 / 4) B * force u z F B) < a := by
      have hsplit : z F - m (1 / 4) B * force u z F B =
          ∑ l ∈ Finset.univ.erase B, m (1 / 4) l * force u z F l := by
        have hsum : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
          rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B)] at hsum; linear_combination -hsum
      rw [hsplit]; apply smallSum H.ap; intro l hl
      have hlB : l ≠ B := (Finset.mem_erase.mp hl).1
      by_cases hlF : l = F
      · rw [hlF]; simp [force, H.ap]
      · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlF]
        exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_other l hlF hlB) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
    have hval : V.valuation (m (1 / 4) B * force u z F B) = a := by
      rw [show m (1 / 4) B * force u z F B = z F - (z F - m (1 / 4) B * force u z F B) by ring]
      exact (V.valuation.map_sub_eq_of_lt_left (hrem.trans_eq B5.hzF.symm)).trans B5.hzF
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap B hBF] at hval
    exact (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp
      (by rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (hval.trans (one_mul a).symm))
  -- 4. Prove V(z A - z 5) < b⁻¹!
  have hzA_lt : V.valuation (z A - z 5) < b⁻¹ := by
    by_cases hAU : A ∈ U
    · exact (hU.close hAU h5U).trans_lt hδ_lt_binv
    · -- Then U = insert B {p₁, p₂, 5} (since 4 ≤ |U| and U ⊆ C_z \ {A})!
      have hU_eq : U = insert B ({p₁, p₂, 5} : Finset I) := by
        have hsub : U ⊆ insert B ({p₁, p₂, 5} : Finset I) := fun x hx => by
          by_cases hxT : x ∈ ({p₁, p₂, 5} : Finset I)
          · exact Finset.mem_insert_of_mem hxT
          · have hxS : x ∈ ({A, B} : Finset I) := hS_AB ▸ Finset.mem_sdiff.mpr ⟨hU_sub_C hx, hxT⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
            exact Finset.mem_insert_self _ _ |> fun h => (hxS.resolve_left fun e => hAU (e ▸ hx)) ▸ h
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hB_notT, hT_card]; omega)
      by_contra! hge
      have hzA_lt' : V.valuation (z A) < a := by
        rw [← H.E.left.2 A]
        apply smallSum H.ap; intro x _
        by_cases hxA : x = A
        · rw [hxA]; simp [H.ap]
        rw [show m (1 / 4) x * u A x ^ 3 * (z A - z x) = m (1 / 4) x * force u z A x by unfold force; ring]
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hxF : x = F
        · rw [hxF, force, map_mul, map_pow, H.E.symm A F, V.valuation.map_sub_swap, B5.hz_gap A hAF]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_other A hAF hAB) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
        · have hxU : x ∈ U := by
            by_cases hxT : x ∈ ({p₁, p₂, 5} : Finset I)
            · exact hT_sub_U hxT
            · have hxS : x ∈ ({A, B} : Finset I) := hS_AB ▸ Finset.mem_sdiff.mpr ⟨by simpa using hxF, hxT⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
              rw [hU_eq, hxS.resolve_left hxA]; simp
          have hzx : b⁻¹ ≤ V.valuation (z A - z x) := by
            have hx5 : V.valuation (z x - z 5) < b⁻¹ := (hU.close hxU h5U).trans_lt hδ_lt_binv
            rw [show z A - z x = (z A - z 5) - (z x - z 5) by ring,
              V.valuation.map_sub_eq_of_lt_left (hx5.trans_le hge)]
            exact hge
          have hwx : V.valuation (w A - w x) = b := by
            rw [hU_eq] at hxU
            rcases Finset.mem_insert.mp hxU with rfl | hxT
            · exact hwAB
            · exact hwA_T x hxT
          have hux_le : V.valuation (u A x) ≤ 1 := by
            have hm := Cancellation.metric H.E V (Ne.symm hxA)
            rw [hwx] at hm
            by_contra! hgt1
            have h1 : 1 < V.valuation (u A x) ^ 2 * V.valuation (z A - z x) * b := by
              calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
                _ ≤ V.valuation (z A - z x) * b := mul_le_mul_of_nonneg_right hzx H.bp.le
                _ < V.valuation (u A x) ^ 2 * (V.valuation (z A - z x) * b) :=
                    lt_mul_of_one_lt_left (mul_pos ((inv_pos.mpr H.bp).trans_le hzx) H.bp)
                      (one_lt_pow₀ hgt1 (by decide))
                _ = V.valuation (u A x) ^ 2 * V.valuation (z A - z x) * b := (mul_assoc _ _ _).symm
            exact h1.ne' hm
          have hmul := force_z_mul_w_eq (V := V) H.E (Ne.symm hxA)
          rw [hwx] at hmul
          have hle_binv : V.valuation (force u z A x) ≤ b⁻¹ := by
            rw [vg_le_inv' H.bp, hmul]; exact hux_le
          exact hle_binv.trans_lt (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
      exact hzA_lt'.ne (B5.hz_in A hAF)
  -- 5. Split on V(z B - z 5) < b⁻¹ vs b⁻¹ ≤ V(z B - z 5), obtain V(sectionEnergy C_z C_z) < 1, apply k5_single_link_kill!
  have hE_lt : V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < 1 := by
    by_cases hB_lt : V.valuation (z B - z 5) < b⁻¹
    · apply k5_main_potential_small H gw B5 le_rfl
      · intro l hlF
        by_cases hlT : l ∈ ({p₁, p₂, 5} : Finset I)
        · exact (hU.close (hT_sub_U hlT) h5U).trans_lt hδ_lt_binv
        · have hlS : l ∈ ({A, B} : Finset I) := hS_AB ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, hlT⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlS
          rcases hlS with rfl | rfl <;> assumption
      · intro l hlF
        by_cases hlB : l = B
        · exact (hlB ▸ huFB).le
        · exact (huF_other l hlF hlB).le
    · push Not at hB_lt
      let C₄ : Finset I := insert A ({p₁, p₂, 5} : Finset I)
      have hB_not4 : B ∉ C₄ := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hAB.symm h1
        · exact hB_notT h2
      have hC_eq : ({F}ᶜ : Finset I) = insert B C₄ := by
        ext l; constructor
        · intro hl
          by_cases hlT : l ∈ ({p₁, p₂, 5} : Finset I)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hlT)
          · have hlS : l ∈ ({A, B} : Finset I) := hS_AB ▸ Finset.mem_sdiff.mpr ⟨hl, hlT⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hlS
            rcases hlS with rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_self _ _
        · intro hl
          rcases Finset.mem_insert.mp hl with rfl | hl4
          · simpa using hBF
          · rcases Finset.mem_insert.mp hl4 with rfl | hlT
            · simpa using hAF
            · exact hT_sub_C hlT
      apply k5_far_single_link_energy_lt H gw B5 hBF hB_not4 hC_eq
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hzA_lt
        · exact (hU.close (hT_sub_U hxT) h5U).trans_lt hδ_lt_binv
      · exact hB_lt
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · rw [V.valuation.map_sub_swap]; exact hwAB
        · have hwx : V.valuation (w x) = b := by
            rw [show w x = (w x - w 5) + w 5 by ring]
            exact (V.valuation.map_add_eq_of_lt_right ((hw_T_close x hxT).trans_eq hw5.symm)).trans hw5
          exact (V.valuation.map_sub_eq_of_lt_right (hwB.trans_eq hwx.symm)).trans hwx
      · exact huFB
      · intro x hx
        have hxB : x ≠ B := fun e => hB_not4 (e ▸ hx)
        have hxF : x ≠ F := by
          have : x ∈ ({F}ᶜ : Finset I) := hC_eq ▸ Finset.mem_insert_of_mem hx
          simpa using this
        exact huF_other x hxF hxB
  exact k5_single_link_kill H hc strict B5 hBF hE_lt huF_other

/-! ### Part 2: `k = 5, n ∈ {1, 2}` with vertical midpoint triangle `U = {p₁, p₂, 5}` -/

/-- Helper: in `k = 5` with vertical midpoint triangle `U = {p₁, p₂, 5}` (`w`-separated),
the two extras `E₁, E₂ ∈ C_z \ U` CANNOT both duplicate the same label `x ∈ U` when `N0.card ≤ 2`. -/
private lemma k5_extras_no_common_dup (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {F p₁ p₂ E₁ E₂ : I} (B5 : K5Basic c u z w V a b F)
    (hN0_le2 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card ≤ 2)
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hC_eq : ({F}ᶜ : Finset I) = {p₁, p₂, 5, E₁, E₂})
    (hE12 : E₁ ≠ E₂) (hE1U : E₁ ∉ ({p₁, p₂, 5} : Finset I)) (hE2U : E₂ ∉ ({p₁, p₂, 5} : Finset I))
    (hw_sep : ∀ x ∈ ({p₁, p₂, 5} : Finset I), ∀ y ∈ ({p₁, p₂, 5} : Finset I), x ≠ y → V.valuation (w x - w y) = b)
    {x : I} (hxU : x ∈ ({p₁, p₂, 5} : Finset I))
    (h1 : V.valuation (w E₁ - w x) < b) (h2 : V.valuation (w E₂ - w x) < b) : False := by
  have hE15 : E₁ ≠ 5 := fun e => hE1U (e ▸ by simp)
  have hE25 : E₂ ≠ 5 := fun e => hE2U (e ▸ by simp)
  have hE1p1 : E₁ ≠ p₁ := fun e => hE1U (e ▸ by simp)
  have hE1p2 : E₁ ≠ p₂ := fun e => hE1U (e ▸ by simp)
  have hE2p1 : E₂ ≠ p₁ := fun e => hE2U (e ▸ by simp)
  have hE2p2 : E₂ ≠ p₂ := fun e => hE2U (e ▸ by simp)
  have hwx : V.valuation (w x) = b := by
    by_contra hne
    have hltx : V.valuation (w x) < b := (gw x).lt_of_ne hne
    have hsub : ({x, E₁, E₂} : Finset I) ⊆ ({F}ᶜ : Finset I).filter (fun l => V.valuation (w l) < b) := by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      refine Finset.mem_filter.mpr ⟨by
        rw [hC_eq]
        rcases hl with hl | hl | hl
        · rw [hl]; simp only [Finset.mem_insert, Finset.mem_singleton] at hxU ⊢; rcases hxU with hx | hx | hx <;> simp [hx]
        · simp [hl]
        · simp [hl], ?_⟩
      rcases hl with hl | hl | hl
      · rw [hl]; exact hltx
      · rw [hl, show w E₁ = (w E₁ - w x) + w x by ring]; exact V.valuation.map_add_lt h1 hltx
      · rw [hl, show w E₂ = (w E₂ - w x) + w x by ring]; exact V.valuation.map_add_lt h2 hltx
    have hxE1 : x ≠ E₁ := fun e => hE1U (e ▸ hxU)
    have hxE2 : x ≠ E₂ := fun e => hE2U (e ▸ hxU)
    have h3 : 3 ≤ (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card := by
      have hc : ({x, E₁, E₂} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxE1, hxE2]), Finset.card_pair hE12]
      exact hc.symm.trans_le (Finset.card_le_card hsub)
    omega
  -- Midpoint relation: w p₁ + w p₂ - 2 w 5 < b.
  have hmid_w : V.valuation (w p₁ + w p₂ - 2 * w 5) < b := by
    have hw12 : V.valuation (w p₁ - w p₂) = b := hw_sep p₁ (by simp) p₂ (by simp) hmid.1
    have hw12_ne : w p₁ - w p₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12.symm)
    have hrew : w p₁ + w p₂ - 2 * w 5 =
        2 * ((w p₁ - w 5) / (w p₁ - w p₂) - constC (1 / 2 : ℂ)) * (w p₁ - w p₂) := by
      have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by rw [← map_ofNat constC 2, ← map_mul]; norm_num
      field_simp [hw12_ne]; linear_combination (w p₁ - w p₂) * hhalf
    rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hw12]
    exact (mul_lt_mul_of_pos_right hmid.2.2.2.1 H.bp).trans_eq (one_mul b)
  -- w-centering on C_z: w p₁ + w p₂ + (1/4) w 5 + w E₁ + w E₂ < b!
  have hcen_w : V.valuation (w p₁ + w p₂ + realK (1 / 4) * w 5 + w E₁ + w E₂) < b := by
    have htot := H.E.right.1
    rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC_eq,
      Finset.sum_insert (by simp [hmid.1, hmid.2.1, hE1p1.symm, hE2p1.symm]),
      Finset.sum_insert (by simp [hmid.2.2.1, hE1p2.symm, hE2p2.symm]),
      Finset.sum_insert (by simp [hE15.symm, hE25.symm]),
      Finset.sum_pair hE12] at htot
    have hm1 : m (1 / 4) p₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
    have hm2 : m (1 / 4) p₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
    have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
    have hmE1 : m (1 / 4) E₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hE15, map_one]
    have hmE2 : m (1 / 4) E₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hE25, map_one]
    rw [hm1, hm2, hm5, hmE1, hmE2, one_mul, one_mul, one_mul, one_mul] at htot
    have hrew : w p₁ + w p₂ + realK (1 / 4) * w 5 + w E₁ + w E₂ = -(m (1 / 4) F * w F) := by linear_combination htot
    rw [hrew, V.valuation.map_neg, map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
  -- Combine: (9/4) w 5 + 2 w x < b!
  have hsum_wx : V.valuation (realK (9 / 4) * w 5 + 2 * w x) < b := by
    have hrew : realK (9 / 4) * w 5 + 2 * w x =
        (w p₁ + w p₂ + realK (1 / 4) * w 5 + w E₁ + w E₂) - (w p₁ + w p₂ - 2 * w 5) - (w E₁ - w x) - (w E₂ - w x) := by
      have h9 : realK (9 / 4 : ℝ) = realK (1 / 4) + 2 := by rw [← map_ofNat realK 2, ← map_add]; congr 1; norm_num
      rw [h9]; ring
    rw [hrew]; exact V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt hcen_w hmid_w) h1) h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
  rcases hxU with hx1 | hx2 | hx5
  · -- x = p₁: (9/4) w 5 + 2 w p₁ < b => ALL 5 labels in C_z have V(w) = b, contradicting 1 ≤ |N0|!
    rw [hx1] at hwx h1 h2 hsum_wx
    have hw5_eq : V.valuation (w 5) = b := by
      have h1' : V.valuation (2 * w p₁) = b := by rw [map_mul, val_two H.hv, one_mul, hwx]
      have h2' : V.valuation (realK (9 / 4) * w 5) = b := by
        rw [show realK (9 / 4) * w 5 = (realK (9 / 4) * w 5 + 2 * w p₁) - 2 * w p₁ by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hsum_wx.trans_eq h1'.symm)).trans h1'
      rwa [map_mul, realK_val H.hv (by norm_num), one_mul] at h2'
    have hwp2_eq : V.valuation (w p₂) = b := by
      -- 2 w p₂ = 2(w p₁ + w p₂ - 2 w 5) + 4 w 5 - 2 w p₁ = ... + (25/4) w 5!
      have hrew : 2 * w p₂ = 2 * (w p₁ + w p₂ - 2 * w 5) - (realK (9 / 4) * w 5 + 2 * w p₁) + realK (25 / 4) * w 5 := by
        have h25 : realK (25 / 4 : ℝ) = realK (9 / 4) + 4 := by rw [← map_ofNat realK 4, ← map_add]; congr 1; norm_num
        rw [h25]; ring
      have h25v : V.valuation (realK (25 / 4) * w 5) = b := by
        rw [map_mul, realK_val H.hv (by norm_num), one_mul, hw5_eq]
      have hlt : V.valuation (2 * (w p₁ + w p₂ - 2 * w 5) - (realK (9 / 4) * w 5 + 2 * w p₁)) < b :=
        V.valuation.map_sub_lt (by rw [map_mul, val_two H.hv, one_mul]; exact hmid_w) hsum_wx
      have h2p2 : V.valuation (2 * w p₂) = b := by
        rw [hrew]; exact (V.valuation.map_add_eq_of_lt_right (hlt.trans_eq h25v.symm)).trans h25v
      rwa [map_mul, val_two H.hv, one_mul] at h2p2
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one B5.hN0_ge)
    obtain ⟨hlC, hwl⟩ := Finset.mem_filter.mp hl
    rw [hC_eq] at hlC; simp only [Finset.mem_insert, Finset.mem_singleton] at hlC
    rcases hlC with hl | hl | hl | hl | hl
    · rw [hl] at hwl; exact hwl.ne hwx
    · rw [hl] at hwl; exact hwl.ne hwp2_eq
    · rw [hl] at hwl; exact hwl.ne hw5_eq
    · rw [hl] at hwl
      have hE1 : V.valuation (w E₁) = b := by
        rw [show w E₁ = (w E₁ - w p₁) + w p₁ by ring]; exact (V.valuation.map_add_eq_of_lt_right (h1.trans_eq hwx.symm)).trans hwx
      exact hwl.ne hE1
    · rw [hl] at hwl
      have hE2 : V.valuation (w E₂) = b := by
        rw [show w E₂ = (w E₂ - w p₁) + w p₁ by ring]; exact (V.valuation.map_add_eq_of_lt_right (h2.trans_eq hwx.symm)).trans hwx
      exact hwl.ne hE2
  · -- x = p₂: symmetric!
    rw [hx2] at hwx h1 h2 hsum_wx
    have hw5_eq : V.valuation (w 5) = b := by
      have h1' : V.valuation (2 * w p₂) = b := by rw [map_mul, val_two H.hv, one_mul, hwx]
      have h2' : V.valuation (realK (9 / 4) * w 5) = b := by
        rw [show realK (9 / 4) * w 5 = (realK (9 / 4) * w 5 + 2 * w p₂) - 2 * w p₂ by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hsum_wx.trans_eq h1'.symm)).trans h1'
      rwa [map_mul, realK_val H.hv (by norm_num), one_mul] at h2'
    have hwp1_eq : V.valuation (w p₁) = b := by
      have hrew : 2 * w p₁ = 2 * (w p₁ + w p₂ - 2 * w 5) - (realK (9 / 4) * w 5 + 2 * w p₂) + realK (25 / 4) * w 5 := by
        have h25 : realK (25 / 4 : ℝ) = realK (9 / 4) + 4 := by rw [← map_ofNat realK 4, ← map_add]; congr 1; norm_num
        rw [h25]; ring
      have h25v : V.valuation (realK (25 / 4) * w 5) = b := by
        rw [map_mul, realK_val H.hv (by norm_num), one_mul, hw5_eq]
      have hlt : V.valuation (2 * (w p₁ + w p₂ - 2 * w 5) - (realK (9 / 4) * w 5 + 2 * w p₂)) < b :=
        V.valuation.map_sub_lt (by rw [map_mul, val_two H.hv, one_mul]; exact hmid_w) hsum_wx
      have h2p1 : V.valuation (2 * w p₁) = b := by
        rw [hrew]; exact (V.valuation.map_add_eq_of_lt_right (hlt.trans_eq h25v.symm)).trans h25v
      rwa [map_mul, val_two H.hv, one_mul] at h2p1
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one B5.hN0_ge)
    obtain ⟨hlC, hwl⟩ := Finset.mem_filter.mp hl
    rw [hC_eq] at hlC; simp only [Finset.mem_insert, Finset.mem_singleton] at hlC
    rcases hlC with hl | hl | hl | hl | hl
    · rw [hl] at hwl; exact hwl.ne hwp1_eq
    · rw [hl] at hwl; exact hwl.ne hwx
    · rw [hl] at hwl; exact hwl.ne hw5_eq
    · rw [hl] at hwl
      have hE1 : V.valuation (w E₁) = b := by
        rw [show w E₁ = (w E₁ - w p₂) + w p₂ by ring]; exact (V.valuation.map_add_eq_of_lt_right (h1.trans_eq hwx.symm)).trans hwx
      exact hwl.ne hE1
    · rw [hl] at hwl
      have hE2 : V.valuation (w E₂) = b := by
        rw [show w E₂ = (w E₂ - w p₂) + w p₂ by ring]; exact (V.valuation.map_add_eq_of_lt_right (h2.trans_eq hwx.symm)).trans hwx
      exact hwl.ne hE2
  · -- x = 5: (17/4) w 5 < b, contradicts V(w 5) = b!
    rw [hx5] at hwx hsum_wx
    have h17 : realK (9 / 4 : ℝ) * w 5 + 2 * w 5 = realK (17 / 4) * w 5 := by
      have h1 : realK (17 / 4 : ℝ) = realK (9 / 4) + 2 := by rw [← map_ofNat realK 2, ← map_add]; congr 1; norm_num
      rw [h1]; ring
    rw [h17, map_mul, realK_val H.hv (by norm_num), one_mul] at hsum_wx
    exact hsum_wx.ne hwx

/-- Helper for `n = 2` with vertical midpoint `U = {p₁, p₂, 5}`:
forces a UNIQUE `F`-link `l₀` with `V(u F l₀) = 1` (all others `< 1`), AND forces one extra
`E ∈ {E₁, E₂}` to be close (`V(z E - z 5) ≤ (a^2 * b^3)⁻¹ < b⁻¹`)! -/
private lemma k5_n2_vertical_single_F_link (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {i₁ j₁ F p₁ p₂ E₁ E₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    (hN0_2 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card = 2)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U) (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b)
    (hC_eq : ({F}ᶜ : Finset I) = {p₁, p₂, 5, E₁, E₂})
    (hE12 : E₁ ≠ E₂) (hE1U : E₁ ∉ U) (hE2U : E₂ ∉ U) :
    (∃ l₀ : I, l₀ ≠ F ∧ V.valuation (u F l₀) = 1 ∧ ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1) ∧
    (∃ E ∈ ({E₁, E₂} : Finset I), V.valuation (z E - z 5) < b⁻¹) := by
  set N0 := ({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b
  have h5U : 5 ∈ U := by rw [hU_eq]; simp
  have hp1U : p₁ ∈ U := by rw [hU_eq]; simp
  have hp2U : p₂ ∈ U := by rw [hU_eq]; simp
  have hE15 : E₁ ≠ 5 := fun e => hE1U (e ▸ h5U)
  have hE25 : E₂ ≠ 5 := fun e => hE2U (e ▸ h5U)
  have hE1p1 : E₁ ≠ p₁ := fun e => hE1U (e ▸ hp1U)
  have hE1p2 : E₁ ≠ p₂ := fun e => hE1U (e ▸ hp2U)
  have hE2p1 : E₂ ≠ p₁ := fun e => hE2U (e ▸ hp1U)
  have hE2p2 : E₂ ≠ p₂ := fun e => hE2U (e ▸ hp2U)
  have hE1F : E₁ ≠ F := by
    have h : E₁ ∈ ({F}ᶜ : Finset I) := hC_eq ▸ by simp
    simpa using h
  have hE2F : E₂ ≠ F := by
    have h : E₂ ∈ ({F}ᶜ : Finset I) := hC_eq ▸ by simp
    simpa using h
  have hp1F : p₁ ≠ F := by
    have h : p₁ ∈ ({F}ᶜ : Finset I) := hC_eq ▸ by simp
    simpa using h
  have hp2F : p₂ ≠ F := by
    have h : p₂ ∈ ({F}ᶜ : Finset I) := hC_eq ▸ by simp
    simpa using h
  -- Midpoint w-relation and w-centering on C_z:
  have hmid_w : V.valuation (w p₁ + w p₂ - 2 * w 5) < b := by
    have hw12 : V.valuation (w p₁ - w p₂) = b := hw_sep p₁ hp1U p₂ hp2U hmid.1
    have hw12_ne : w p₁ - w p₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12.symm)
    have hrew : w p₁ + w p₂ - 2 * w 5 =
        2 * ((w p₁ - w 5) / (w p₁ - w p₂) - constC (1 / 2 : ℂ)) * (w p₁ - w p₂) := by
      have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by rw [← map_ofNat constC 2, ← map_mul]; norm_num
      field_simp [hw12_ne]; linear_combination (w p₁ - w p₂) * hhalf
    rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hw12]
    exact (mul_lt_mul_of_pos_right hmid.2.2.2.1 H.bp).trans_eq (one_mul b)
  have hcen_w : V.valuation (w p₁ + w p₂ + realK (1 / 4) * w 5 + w E₁ + w E₂) < b := by
    have htot := H.E.right.1
    rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC_eq,
      Finset.sum_insert (by simp [hmid.1, hmid.2.1, hE1p1.symm, hE2p1.symm]),
      Finset.sum_insert (by simp [hmid.2.2.1, hE1p2.symm, hE2p2.symm]),
      Finset.sum_insert (by simp [hE15.symm, hE25.symm]),
      Finset.sum_pair hE12] at htot
    have hm1 : m (1 / 4) p₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
    have hm2 : m (1 / 4) p₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
    have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
    have hmE1 : m (1 / 4) E₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hE15, map_one]
    have hmE2 : m (1 / 4) E₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hE25, map_one]
    rw [hm1, hm2, hm5, hmE1, hmE2, one_mul, one_mul, one_mul, one_mul] at htot
    have hrew : w p₁ + w p₂ + realK (1 / 4) * w 5 + w E₁ + w E₂ = -(m (1 / 4) F * w F) := by linear_combination htot
    rw [hrew, V.valuation.map_neg, map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
  have hcomb : V.valuation (realK (9 / 4) * w 5 + w E₁ + w E₂) < b := by
    have hrew : realK (9 / 4) * w 5 + w E₁ + w E₂ =
        (w p₁ + w p₂ + realK (1 / 4) * w 5 + w E₁ + w E₂) - (w p₁ + w p₂ - 2 * w 5) := by
      have h9 : realK (9 / 4 : ℝ) = realK (1 / 4) + 2 := by rw [← map_ofNat realK 2, ← map_add]; congr 1; norm_num
      rw [h9]; ring
    rw [hrew]; exact V.valuation.map_sub_lt hcen_w hmid_w
  -- Show 5 ∉ N0 and (U ∩ N0).card = 1!
  have hU_inter_le1 : (U ∩ N0).card ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (U ∩ N0).card)
    exact (V.valuation.map_sub_lt (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2).ne
      (hw_sep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy)
  have h5_notN0 : 5 ∉ N0 := fun h5N => by
    have hw5 : V.valuation (w 5) < b := (Finset.mem_filter.mp h5N).2
    have hEsum : V.valuation (w E₁ + w E₂) < b := by
      rw [show w E₁ + w E₂ = (realK (9 / 4) * w 5 + w E₁ + w E₂) - realK (9 / 4) * w 5 by ring]
      exact V.valuation.map_sub_lt hcomb (by rw [map_mul, realK_val H.hv (by norm_num), one_mul]; exact hw5)
    -- Since |N0| = 2 and U ∩ N0 = {5}, exactly ONE of E₁, E₂ is in N0!
    have h1_in : (E₁ ∈ N0 ∧ E₂ ∉ N0) ∨ (E₂ ∈ N0 ∧ E₁ ∉ N0) := by
      have hp1not : p₁ ∉ N0 := fun h => by
        have h2 : 2 ≤ (U ∩ N0).card := (Finset.card_pair hmid.2.1).symm.trans_le
          (Finset.card_le_card fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩)
        omega
      have hp2not : p₂ ∉ N0 := fun h => by
        have h2 : 2 ≤ (U ∩ N0).card := (Finset.card_pair hmid.2.2.1).symm.trans_le
          (Finset.card_le_card fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩)
        omega
      by_cases h1 : E₁ ∈ N0
      · by_cases h2 : E₂ ∈ N0
        · exfalso
          have hsub : ({5, E₁, E₂} : Finset I) ⊆ N0 := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have h3 : 3 ≤ N0.card := (by rw [Finset.card_insert_of_notMem (by simp [hE15.symm, hE25.symm]), Finset.card_pair hE12] : ({5, E₁, E₂} : Finset I).card = 3).symm.trans_le (Finset.card_le_card hsub)
          omega
        · exact .inl ⟨h1, h2⟩
      · by_cases h2 : E₂ ∈ N0
        · exact .inr ⟨h2, h1⟩
        · exfalso
          have hsub : N0 ⊆ {5} := fun t ht => by
            have htC := (Finset.mem_filter.mp ht).1
            rw [hC_eq] at htC; simp only [Finset.mem_insert, Finset.mem_singleton] at htC
            rcases htC with rfl | rfl | rfl | rfl | rfl
            · exact (hp1not ht).elim
            · exact (hp2not ht).elim
            · simp
            · exact (h1 ht).elim
            · exact (h2 ht).elim
          have hle1 : N0.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 5)
          omega
    rcases h1_in with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hw1 : V.valuation (w E₁) < b := (Finset.mem_filter.mp h1).2
      have hw2 : V.valuation (w E₂) = b := (gw E₂).antisymm (not_lt.mp fun hlt => h2 (Finset.mem_filter.mpr ⟨by simpa using hE2F, hlt⟩))
      exact ((V.valuation.map_add_eq_of_lt_right (hw1.trans_eq hw2.symm)).trans hw2).symm.trans_lt hEsum |> lt_irrefl b
    · have hw2 : V.valuation (w E₂) < b := (Finset.mem_filter.mp h2).2
      have hw1 : V.valuation (w E₁) = b := (gw E₁).antisymm (not_lt.mp fun hlt => h1 (Finset.mem_filter.mpr ⟨by simpa using hE1F, hlt⟩))
      exact ((V.valuation.map_add_eq_of_lt_left (hw2.trans_eq hw1.symm)).trans hw1).symm.trans_lt hEsum |> lt_irrefl b
  have hw5 : V.valuation (w 5) = b := (gw 5).antisymm (not_lt.mp fun hlt =>
    h5_notN0 (Finset.mem_filter.mpr ⟨by simpa using B5.hF5.symm, hlt⟩))
  have hnot_both_E : ¬(E₁ ∈ N0 ∧ E₂ ∈ N0) := by
    rintro ⟨h1, h2⟩
    have h94 : V.valuation (realK (9 / 4 : ℝ) * w 5) < b := by
      rw [show realK (9 / 4) * w 5 = (realK (9 / 4) * w 5 + w E₁ + w E₂) - w E₁ - w E₂ by ring]
      exact V.valuation.map_sub_lt (V.valuation.map_sub_lt hcomb (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
    rw [map_mul, realK_val H.hv (by norm_num), one_mul] at h94
    exact h94.ne hw5
  -- Therefore N0 = {q₁, Ea} with q₁ ∈ {p₁, p₂} and Ea ∈ {E₁, E₂}, and the other extra Eb has unique W!
  have hsolve : ∀ (q₁ q₂ Ea Eb : I),
      U = {q₁, q₂, 5} → ({E₁, E₂} : Finset I) = {Ea, Eb} →
      q₁ ∈ N0 → Ea ∈ N0 → q₂ ∉ N0 → Eb ∉ N0 →
      (∃ l₀ : I, l₀ ≠ F ∧ V.valuation (u F l₀) = 1 ∧ ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1) ∧
      V.valuation (z Eb - z 5) < b⁻¹ := by
    intro q₁ q₂ Ea Eb hUq hEeq hq1N hEaN hq2not hEbnot
    have hq1U : q₁ ∈ U := by rw [hUq]; simp
    have hq2U : q₂ ∈ U := by rw [hUq]; simp
    have hq12 : q₁ ≠ q₂ := fun e => hq2not (e ▸ hq1N)
    have hq15 : q₁ ≠ 5 := fun e => h5_notN0 (e ▸ hq1N)
    have hq25 : q₂ ≠ 5 := fun e => by
      have hU3 : U.card = 3 := by
        rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
      have h2 : ({q₁, q₂, 5} : Finset I).card ≤ 2 := by
        rw [e, show ({q₁, 5, 5} : Finset I) = {q₁, 5} by ext l; simp]; exact Finset.card_le_two
      rw [hUq] at hU3; omega
    have hEaEb : Ea ≠ Eb := fun e => hEbnot (e ▸ hEaN)
    have hEa_in : Ea ∈ ({E₁, E₂} : Finset I) := by rw [hEeq]; simp
    have hEb_in : Eb ∈ ({E₁, E₂} : Finset I) := by rw [hEeq]; simp
    have hEaU : Ea ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEa_in; rcases hEa_in with rfl | rfl <;> assumption
    have hEbU : Eb ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEb_in; rcases hEb_in with rfl | rfl <;> assumption
    have hq1F : q₁ ≠ F := by simpa using (Finset.mem_filter.mp hq1N).1
    have hEaF : Ea ≠ F := by simpa using (Finset.mem_filter.mp hEaN).1
    have hEbF : Eb ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEb_in; rcases hEb_in with rfl | rfl <;> assumption
    have hq2F : q₂ ≠ F := by
      have : q₂ ∈ ({p₁, p₂, 5} : Finset I) := hU_eq ▸ hq2U
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> [exact hp1F; exact hp2F; exact B5.hF5.symm]
    have hN0_pair : N0 = {q₁, Ea} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hq1N, Finset.singleton_subset_iff.mpr hEaN⟩)
      (by rw [Finset.card_pair (show q₁ ≠ Ea from fun e => hEaU (e ▸ hq1U)), hN0_2])).symm
    have hC_q : ({F}ᶜ : Finset I) = {q₁, q₂, 5, Ea, Eb} := by
      rw [hC_eq]; ext l
      have hU_mem : l ∈ ({p₁, p₂, 5} : Finset I) ↔ l ∈ ({q₁, q₂, 5} : Finset I) := by rw [← hU_eq, ← hUq]
      have hE_mem : l ∈ ({E₁, E₂} : Finset I) ↔ l ∈ ({Ea, Eb} : Finset I) := by rw [hEeq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU_mem hE_mem ⊢
      constructor
      · rintro (h | h | h | h | h)
        · rcases hU_mem.mp (.inl h) with h' | h' | h' <;> simp [h']
        · rcases hU_mem.mp (.inr (.inl h)) with h' | h' | h' <;> simp [h']
        · rcases hU_mem.mp (.inr (.inr h)) with h' | h' | h' <;> simp [h']
        · rcases hE_mem.mp (.inl h) with h' | h' <;> simp [h']
        · rcases hE_mem.mp (.inr h) with h' | h' <;> simp [h']
      · rintro (h | h | h | h | h)
        · rcases hU_mem.mpr (.inl h) with h' | h' | h' <;> simp [h']
        · rcases hU_mem.mpr (.inr (.inl h)) with h' | h' | h' <;> simp [h']
        · rcases hU_mem.mpr (.inr (.inr h)) with h' | h' | h' <;> simp [h']
        · rcases hE_mem.mpr (.inl h) with h' | h' <;> simp [h']
        · rcases hE_mem.mpr (.inr h) with h' | h' <;> simp [h']
    have hwq1 : V.valuation (w q₁) < b := (Finset.mem_filter.mp hq1N).2
    have hwEa : V.valuation (w Ea) < b := (Finset.mem_filter.mp hEaN).2
    have hwq2_approx : V.valuation (w q₂ - 2 * w 5) < b := by
      have h1 : w q₁ + w q₂ = w p₁ + w p₂ := by
        have hp1_in : p₁ ∈ ({q₁, q₂, 5} : Finset I) := hUq ▸ hp1U
        have hp2_in : p₂ ∈ ({q₁, q₂, 5} : Finset I) := hUq ▸ hp2U
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_in hp2_in
        rcases hp1_in with h1 | h1 | h1
        · rcases hp2_in with h2 | h2 | h2
          · exact (hmid.1 (h1.trans h2.symm)).elim
          · rw [h1, h2]
          · exact (hmid.2.2.1 h2).elim
        · rcases hp2_in with h2 | h2 | h2
          · rw [h1, h2]; ring
          · exact (hmid.1 (h1.trans h2.symm)).elim
          · exact (hmid.2.2.1 h2).elim
        · exact (hmid.2.1 h1).elim
      rw [show w q₂ - 2 * w 5 = (w q₁ + w q₂ - 2 * w 5) - w q₁ by ring, h1]
      exact V.valuation.map_sub_lt hmid_w hwq1
    have hwEb_approx : V.valuation (w Eb + realK (9 / 4) * w 5) < b := by
      have h1 : w Ea + w Eb = w E₁ + w E₂ := by
        have h1_in : E₁ ∈ ({Ea, Eb} : Finset I) := hEeq ▸ by simp
        have h2_in : E₂ ∈ ({Ea, Eb} : Finset I) := hEeq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
        rcases h1_in with h1 | h1 <;> rcases h2_in with h2 | h2
        · exact (hE12 (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2]; ring
        · exact (hE12 (h1.trans h2.symm)).elim
      rw [show w Eb + realK (9 / 4) * w 5 = (realK (9 / 4) * w 5 + w E₁ + w E₂) - w Ea by linear_combination h1]
      exact V.valuation.map_sub_lt hcomb hwEa
    -- Eb has UNIQUE W-value: ∀ l ≠ Eb, V(w Eb - w l) = b!
    have hwEb_uniq : ∀ l : I, l ≠ Eb → V.valuation (w Eb - w l) = b := by
      have hwEb_b : V.valuation (w Eb) = b := by
        have h94 : V.valuation (realK (9 / 4) * w 5) = b := by
          rw [map_mul, realK_val H.hv (by norm_num), one_mul, hw5]
        rw [show w Eb = (w Eb + realK (9 / 4) * w 5) - realK (9 / 4) * w 5 by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hwEb_approx.trans_eq h94.symm)).trans h94
      intro l hlEb
      by_cases hlF : l = F
      · rw [hlF]; exact (V.valuation.map_sub_eq_of_lt_left (B5.hwF.trans_eq hwEb_b.symm)).trans hwEb_b
      have hmem : l ∈ ({q₁, q₂, 5, Ea, Eb} : Finset I) := hC_q ▸ (by simpa using hlF)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hl | hl | hl | hl | hl
      · rw [hl]; exact (V.valuation.map_sub_eq_of_lt_left (hwq1.trans_eq hwEb_b.symm)).trans hwEb_b
      · rw [hl]
        have hrew : w Eb - w q₂ = (w Eb + realK (9 / 4) * w 5) - (w q₂ - 2 * w 5) - realK (17 / 4) * w 5 := by
          have h17 : realK (17 / 4 : ℝ) = realK (9 / 4) + 2 := by rw [← map_ofNat realK 2, ← map_add]; congr 1; norm_num
          rw [h17]; ring
        have h17v : V.valuation (realK (17 / 4) * w 5) = b := by
          rw [map_mul, realK_val H.hv (by norm_num), one_mul, hw5]
        rw [hrew]; exact (V.valuation.map_sub_eq_of_lt_right ((V.valuation.map_sub_lt hwEb_approx hwq2_approx).trans_eq h17v.symm)).trans h17v
      · rw [hl]
        have hrew : w Eb - w 5 = (w Eb + realK (9 / 4) * w 5) - realK (13 / 4) * w 5 := by
          have h13 : realK (13 / 4 : ℝ) = realK (9 / 4) + 1 := by rw [← map_one realK, ← map_add]; congr 1; norm_num
          rw [h13]; ring
        have h13v : V.valuation (realK (13 / 4) * w 5) = b := by
          rw [map_mul, realK_val H.hv (by norm_num), one_mul, hw5]
        rw [hrew]; exact (V.valuation.map_sub_eq_of_lt_right (hwEb_approx.trans_eq h13v.symm)).trans h13v
      · rw [hl]; exact (V.valuation.map_sub_eq_of_lt_left (hwEa.trans_eq hwEb_b.symm)).trans hwEb_b
      · exact (hlEb hl).elim
    -- From Eb's z-row and w-row: s₂ := V(z Eb - z 5) ≤ (a^2 * b^3)⁻¹ AND s₂ ≤ V(z Eb - z Ea)!
    have hEb_dist : V.valuation (z Eb - z 5) ≤ (a ^ 2 * b ^ 3)⁻¹ ∧
        V.valuation (z Eb - z 5) ≤ V.valuation (z Eb - z Ea) := by
      have hEb_U_eq : ∀ x ∈ U, V.valuation (z Eb - z x) = V.valuation (z Eb - z 5) := fun x hx => by
        have hgt : delta d b < V.valuation (z Eb - z 5) :=
          (hU.out_gt h5U hEbU).trans_eq (V.valuation.map_sub_swap ..)
        rw [show z Eb - z x = (z Eb - z 5) - (z x - z 5) by ring]
        exact V.valuation.map_sub_eq_of_lt_left ((hU.close hx h5U).trans_lt hgt)
      -- First: Eb cannot be closer to Ea than to U (else Ea is unique max in Eb's w-row)!
      have hle_Ea : V.valuation (z Eb - z 5) ≤ V.valuation (z Eb - z Ea) := by
        by_contra! hlt
        have hEb5 : Eb ≠ 5 := fun e => hEbU (e ▸ h5U)
        have h_u_gt : ∀ x ∈ U, V.valuation (u Eb x) < V.valuation (u Eb Ea) := fun x hx => by
          have hEbx : Eb ≠ x := fun e => hEbU (e ▸ hx)
          have hm1 := Cancellation.metric H.E V hEbx; rw [hEb_U_eq x hx, hwEb_uniq x hEbx.symm] at hm1
          have hm2 := Cancellation.metric H.E V hEaEb.symm; rw [hwEb_uniq Ea hEaEb] at hm2
          have hsq : V.valuation (u Eb x) ^ 2 < V.valuation (u Eb Ea) ^ 2 := by
            by_contra! hge
            have h1 : V.valuation (u Eb Ea) ^ 2 * V.valuation (z Eb - z Ea) * b <
                V.valuation (u Eb x) ^ 2 * V.valuation (z Eb - z 5) * b :=
              mul_lt_mul_of_pos_right (vg_le_lt' hge hlt (pow_pos (Cancellation.inverse_pos H.E V hEbx) 2)) H.bp
            rw [hm1, hm2] at h1; exact lt_irrefl 1 h1
          exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
        -- Also Eb's z-row needs V(force u z Eb Ea) ≥ a (since V(u Eb F) < 1 and V(u Eb x) < V(u Eb Ea)), hence V(u Eb Ea) ≥ a * b > 1!
        have huEa_gt1 : 1 < V.valuation (u Eb Ea) := by
          by_contra! hle1
          have hzEb_lt : V.valuation (z Eb) < a := by
            rw [← H.E.left.2 Eb]; apply smallSum H.ap; intro l _
            by_cases hlEb : l = Eb
            · rw [hlEb]; simp [H.ap]
            rw [show m (1 / 4) l * u Eb l ^ 3 * (z Eb - z l) = m (1 / 4) l * force u z Eb l by unfold force; ring]
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlF : l = F
            · rw [hlF, force, map_mul, map_pow, H.E.symm Eb F, V.valuation.map_sub_swap, B5.hz_gap Eb hEbF]
              have hwb : V.valuation (w Eb) = b := by
                have h := hwEb_uniq F hEbF.symm
                by_contra hne; exact (V.valuation.map_sub_lt ((gw Eb).lt_of_ne hne) B5.hwF).ne h
              exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (B5.hu_out Eb hEbF hwb) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
            · have hmul := force_z_mul_w_eq (V := V) H.E (Ne.symm hlEb)
              rw [hwEb_uniq l hlEb] at hmul
              have hul_le : V.valuation (u Eb l) ≤ 1 := by
                by_cases hlEa : l = Ea
                · exact hlEa ▸ hle1
                · have hlU : l ∈ U := by
                    have hmem : l ∈ ({q₁, q₂, 5, Ea, Eb} : Finset I) := hC_q ▸ (by simpa using hlF)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                    rcases hmem with hl | hl | hl | hl | hl <;> [exact (by rw [hUq, hl]; simp); exact (by rw [hUq, hl]; simp); exact (by rw [hUq, hl]; simp); exact (hlEa hl).elim; exact (hlEb hl).elim]
                  exact (h_u_gt l hlU).le.trans hle1
              have hle_binv : V.valuation (force u z Eb l) ≤ b⁻¹ := by rw [vg_le_inv' H.bp, hmul]; exact hul_le
              exact hle_binv.trans_lt (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
          exact hzEb_lt.ne (B5.hz_in Eb hEbF)
        -- Then force u w Eb Ea = u^3 * b > b strictly dominates EVERY other w-force at Eb!
        set M_w := V.valuation (u Eb Ea) ^ 3 * b
        have hMw_gt : b < M_w := lt_mul_of_one_lt_left H.bp (one_lt_pow₀ huEa_gt1 (by decide : 3 ≠ 0))
        have hfw_Ea : V.valuation (m (1 / 4) Ea * force u w Eb Ea) = M_w := by
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwEb_uniq Ea hEaEb]
        have hrem : V.valuation (m (1 / 4) Ea * force u w Eb Ea) < M_w := by
          have hsplit : m (1 / 4) Ea * force u w Eb Ea =
              w Eb - ∑ l ∈ Finset.univ.erase Ea, m (1 / 4) l * force u w Eb l := by
            have hsum : ∑ l : I, m (1 / 4) l * force u w Eb l = w Eb := by
              rw [← H.E.right.2 Eb]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Ea)] at hsum; linear_combination hsum
          rw [hsplit]; apply V.valuation.map_sub_lt ((gw Eb).trans_lt hMw_gt)
          apply smallSum (H.bp.trans hMw_gt); intro l hl
          have hlEa : l ≠ Ea := (Finset.mem_erase.mp hl).1
          by_cases hlEb : l = Eb
          · rw [hlEb]; simp [force, H.bp.trans hMw_gt]
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwEb_uniq l hlEb]
          have hult : V.valuation (u Eb l) < V.valuation (u Eb Ea) := by
            by_cases hlF : l = F
            · rw [hlF, H.E.symm]
              have hwb : V.valuation (w Eb) = b := by
                have h := hwEb_uniq F hEbF.symm
                by_contra hne; exact (V.valuation.map_sub_lt ((gw Eb).lt_of_ne hne) B5.hwF).ne h
              exact (B5.hu_out Eb hEbF hwb).trans huEa_gt1
            · have hlU : l ∈ U := by
                have hmem : l ∈ ({q₁, q₂, 5, Ea, Eb} : Finset I) := hC_q ▸ (by simpa using hlF)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hl | hl | hl | hl | hl <;> [exact (by rw [hUq, hl]; simp); exact (by rw [hUq, hl]; simp); exact (by rw [hUq, hl]; simp); exact (hlEa hl).elim; exact (hlEb hl).elim]
              exact h_u_gt l hlU
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hult zero_le (by decide : 3 ≠ 0)) H.bp
        exact hrem.ne hfw_Ea
      -- Second: from Eb's z-row, V(u Eb 5) ≥ a * b => V(z Eb - z 5) ≤ (a^2 * b^3)⁻¹!
      have huEb5_ge : a * b ≤ V.valuation (u Eb 5) := by
        by_contra! hlt
        have hlt_a : V.valuation (u Eb 5) / b < a := (div_lt_iff₀ H.bp).mpr hlt
        have hzEb_lt : V.valuation (z Eb) < a := by
          rw [← H.E.left.2 Eb]; apply smallSum H.ap; intro l _
          by_cases hlEb : l = Eb
          · rw [hlEb]; simp [H.ap]
          rw [show m (1 / 4) l * u Eb l ^ 3 * (z Eb - z l) = m (1 / 4) l * force u z Eb l by unfold force; ring]
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hlF : l = F
          · rw [hlF, force, map_mul, map_pow, H.E.symm Eb F, V.valuation.map_sub_swap, B5.hz_gap Eb hEbF]
            have hwb : V.valuation (w Eb) = b := by
              have h := hwEb_uniq F hEbF.symm
              by_contra hne; exact (V.valuation.map_sub_lt ((gw Eb).lt_of_ne hne) B5.hwF).ne h
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (B5.hu_out Eb hEbF hwb) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
          · have hmul := force_z_mul_w_eq (V := V) H.E (Ne.symm hlEb)
            rw [hwEb_uniq l hlEb] at hmul
            have hzl_ge : V.valuation (z Eb - z 5) ≤ V.valuation (z Eb - z l) := by
              by_cases hlEa : l = Ea
              · exact hlEa ▸ hle_Ea
              · have hlU : l ∈ U := by
                  have hmem : l ∈ ({q₁, q₂, 5, Ea, Eb} : Finset I) := hC_q ▸ (by simpa using hlF)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with hl | hl | hl | hl | hl <;> [exact (by rw [hUq, hl]; simp); exact (by rw [hUq, hl]; simp); exact (by rw [hUq, hl]; simp); exact (hlEa hl).elim; exact (hlEb hl).elim]
                exact (hEb_U_eq l hlU).ge
            have hul_le : V.valuation (u Eb l) ≤ V.valuation (u Eb 5) := by
              have hEb5 : Eb ≠ 5 := fun e => hEbU (e ▸ h5U)
              have hm1 := Cancellation.metric H.E V (Ne.symm hlEb); rw [hwEb_uniq l hlEb] at hm1
              have hm5 := Cancellation.metric H.E V hEb5; rw [hwEb_uniq 5 hEb5.symm] at hm5
              have hsq : V.valuation (u Eb l) ^ 2 ≤ V.valuation (u Eb 5) ^ 2 := by
                by_contra! hgt
                have h1 : V.valuation (u Eb 5) ^ 2 * V.valuation (z Eb - z 5) * b <
                    V.valuation (u Eb l) ^ 2 * V.valuation (z Eb - z l) * b :=
                  mul_lt_mul_of_pos_right (vg_lt_le' hgt hzl_ge (Cancellation.gap_pos H.E V (Ne.symm hlEb))) H.bp
                rw [hm1, hm5] at h1; exact lt_irrefl 1 h1
              exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
            have hfz_le : V.valuation (force u z Eb l) ≤ V.valuation (u Eb 5) / b := by
              rw [le_div_iff₀ H.bp, hmul]; exact hul_le
            exact hfz_le.trans_lt hlt_a
        exact hzEb_lt.ne (B5.hz_in Eb hEbF)
      have hEb5 : Eb ≠ 5 := fun e => hEbU (e ▸ h5U)
      have hm5 := Cancellation.metric H.E V hEb5; rw [hwEb_uniq 5 hEb5.symm] at hm5
      refine ⟨?_, hle_Ea⟩
      rw [vg_le_inv' (mul_pos (pow_pos H.ap 2) (pow_pos H.bp 3))]
      calc V.valuation (z Eb - z 5) * (a ^ 2 * b ^ 3)
          = (a * b) ^ 2 * V.valuation (z Eb - z 5) * b := by
              rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ V.valuation (u Eb 5) ^ 2 * V.valuation (z Eb - z 5) * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans H.large).le huEb5_ge 2) zero_le) H.bp.le
        _ = 1 := hm5
    have hEb_lt_binv : V.valuation (z Eb - z 5) < b⁻¹ := hEb_dist.1.trans_lt (by
      rw [inv_lt_inv₀ (mul_pos (pow_pos H.ap 2) (pow_pos H.bp 3)) H.bp]
      calc b < (a * b) ^ 2 * b := lt_mul_of_one_lt_left H.bp (one_lt_pow₀ H.large (by decide : 2 ≠ 0))
        _ = a ^ 2 * b ^ 3 := by rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm])
    -- Now prove at most ONE of {q₁, Ea} achieves K_F := max 1 (max (V(u F q₁)) (V(u F Ea)))!
    set K_F : V.ValueGroup := max 1 (max (V.valuation (u F q₁)) (V.valuation (u F Ea)))
    have hKF_ge1 : 1 ≤ K_F := le_max_left _ _
    have hKFp : 0 < K_F := zero_lt_one.trans_le hKF_ge1
    have hout_lt : ∀ l : I, l ≠ F → l ≠ q₁ → l ≠ Ea → V.valuation (u F l) < 1 := fun l hlF h1 h2 => by
      have hnot : l ∉ N0 := by rw [hN0_pair]; simp [h1, h2]
      exact B5.hu_out l hlF ((gw l).antisymm (not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨by simpa using hlF, hlt⟩)))
    have hnot_both_KF : ¬(V.valuation (u F q₁) = K_F ∧ V.valuation (u F Ea) = K_F) := by
      rintro ⟨huq1, huEa⟩
      -- Then V(w Ea - w q₁) ≤ (K_F^2 * a)⁻¹, so force u z Ea q₁ dominates EVERY other z-term at Ea!
      set j : V.ValueGroup := V.valuation (z Ea - z 5)
      have hj_gt : delta d b < j := (hU.out_gt h5U hEaU).trans_eq (V.valuation.map_sub_swap ..)
      have hjp : 0 < j := (inv_pos.mpr (mul_pos (pow_pos (zero_lt_one.trans (H.large.trans_le M.large)) 2) H.bp)).trans hj_gt
      have hj_lt_a : j < a := B5.hz_class Ea hEaF
      have hzEa_q1 : V.valuation (z Ea - z q₁) = j := by
        rw [show z Ea - z q₁ = (z Ea - z 5) - (z q₁ - z 5) by ring]
        exact V.valuation.map_sub_eq_of_lt_left ((hU.close hq1U h5U).trans_lt hj_gt)
      have hwEa_q1 : V.valuation (w Ea - w q₁) ≤ (K_F ^ 2 * a)⁻¹ := by
        have hm1 := Cancellation.metric H.E V hq1F.symm; rw [huq1, B5.hz_gap q₁ hq1F] at hm1
        have hm2 := Cancellation.metric H.E V hEaF.symm; rw [huEa, B5.hz_gap Ea hEaF] at hm2
        rw [show w Ea - w q₁ = (w F - w q₁) - (w F - w Ea) by ring]
        exact V.valuation.map_sub_le (eq_inv_of_mul_eq_one_right hm1).le (eq_inv_of_mul_eq_one_right hm2).le
      have hEa_q1_ne : Ea ≠ q₁ := fun e => hEaU (e ▸ hq1U)
      have hfz_big : K_F ^ 6 * a ^ 3 / j ≤ V.valuation (force u z Ea q₁) ^ 2 := by
        have hm := Cancellation.metric H.E V hEa_q1_ne
        have hf := force_z_mul_w_eq (V := V) H.E hEa_q1_ne
        have h1 : V.valuation (force u z Ea q₁) ^ 2 * (V.valuation (w Ea - w q₁) ^ 3 * j) = 1 := by
          calc V.valuation (force u z Ea q₁) ^ 2 * (V.valuation (w Ea - w q₁) ^ 3 * j)
              = (V.valuation (force u z Ea q₁) * V.valuation (w Ea - w q₁)) ^ 2 * j * V.valuation (w Ea - w q₁) := by
                  rw [mul_pow, pow_succ (V.valuation (w Ea - w q₁)) 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = 1 := by rw [hf, ← hzEa_q1, hm]
        have hbd : V.valuation (w Ea - w q₁) ^ 3 * j ≤ j / (K_F ^ 6 * a ^ 3) := by
          calc V.valuation (w Ea - w q₁) ^ 3 * j
              ≤ ((K_F ^ 2 * a)⁻¹) ^ 3 * j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hwEa_q1 3) hjp.le
            _ = j / (K_F ^ 6 * a ^ 3) := by rw [inv_pow, mul_pow, ← pow_mul, div_eq_mul_inv, mul_comm]
        have hmul : K_F ^ 6 * a ^ 3 / j * (V.valuation (w Ea - w q₁) ^ 3 * j) ≤ 1 := by
          calc K_F ^ 6 * a ^ 3 / j * (V.valuation (w Ea - w q₁) ^ 3 * j)
              ≤ K_F ^ 6 * a ^ 3 / j * (j / (K_F ^ 6 * a ^ 3)) := mul_le_mul_of_nonneg_left hbd zero_le
            _ = 1 := by
                rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc j⁻¹, inv_mul_cancel₀ hjp.ne', one_mul,
                  mul_inv_cancel₀ (mul_pos (pow_pos hKFp 6) (pow_pos H.ap 3)).ne']
        rw [← h1] at hmul
        exact le_of_mul_le_mul_right hmul (mul_pos (pow_pos (Cancellation.gap_pos H.E.swap V hEa_q1_ne) 3) hjp)
      set B_f := V.valuation (force u z Ea q₁)
      have hBf_pos : 0 < B_f := by
        dsimp only [B_f]; rw [force, map_mul, map_pow]
        exact mul_pos (pow_pos (Cancellation.inverse_pos H.E V hEa_q1_ne) 3) (Cancellation.gap_pos H.E V hEa_q1_ne)
      have hlt_Bf : ∀ r : V.ValueGroup, r ^ 2 < K_F ^ 6 * a ^ 3 / j → r < B_f := fun r hr =>
        (pow_lt_pow_iff_left₀ zero_le hBf_pos.le (by decide : 2 ≠ 0)).mp (hr.trans_le hfz_big)
      have hKF6 : 1 ≤ K_F ^ 6 := one_le_pow₀ hKF_ge1
      -- Show m q₁ * force u z Ea q₁ = z Ea - ∑_{l ≠ q₁} ... has valuation < B_f, contradiction!
      have hrem : V.valuation (m (1 / 4) q₁ * force u z Ea q₁) < B_f := by
        have hsplit : m (1 / 4) q₁ * force u z Ea q₁ =
            z Ea - ∑ l ∈ Finset.univ.erase q₁, m (1 / 4) l * force u z Ea l := by
          have hsum : ∑ l : I, m (1 / 4) l * force u z Ea l = z Ea := by
            rw [← H.E.left.2 Ea]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)] at hsum; linear_combination hsum
        rw [hsplit]
        apply V.valuation.map_sub_lt (hlt_Bf _ (by
          rw [B5.hz_in Ea hEaF, lt_div_iff₀ hjp]
          calc a ^ 2 * j < a ^ 2 * a := mul_lt_mul_of_pos_left hj_lt_a (pow_pos H.ap 2)
            _ = a ^ 3 := (pow_succ a 2).symm
            _ ≤ K_F ^ 6 * a ^ 3 := le_mul_of_one_le_left (pow_pos H.ap 3).le hKF6))
        apply smallSum hBf_pos; intro l hl
        have hlq1 : l ≠ q₁ := (Finset.mem_erase.mp hl).1
        by_cases hlEa : l = Ea
        · rw [hlEa]; simp [force, hBf_pos]
        rw [map_mul, mval H.hv H.hm, one_mul]
        apply hlt_Bf
        by_cases hlF : l = F
        · rw [hlF, force, map_mul, map_pow, H.E.symm Ea F, huEa, V.valuation.map_sub_swap, B5.hz_gap Ea hEaF,
            mul_pow, ← pow_mul, lt_div_iff₀ hjp]
          calc K_F ^ 6 * a ^ 2 * j < K_F ^ 6 * a ^ 2 * a := mul_lt_mul_of_pos_left hj_lt_a (mul_pos (pow_pos hKFp 6) (pow_pos H.ap 2))
            _ = K_F ^ 6 * a ^ 3 := by rw [mul_assoc, ← pow_succ a 2]
        · -- l ∈ {q₂, 5, Eb}: V(w Ea - w l) = b and j ≤ V(z Ea - z l)!
          have hl_mem : l ∈ ({q₁, q₂, 5, Ea, Eb} : Finset I) := hC_q ▸ (by simpa using hlF)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl_mem
          have hwl_b : V.valuation (w Ea - w l) = b := by
            rcases hl_mem with hl | hl | hl | hl | hl
            · exact (hlq1 hl).elim
            · rw [hl]
              have hwq2 : V.valuation (w q₂) = b := (gw q₂).antisymm (not_lt.mp fun hlt => hq2not (Finset.mem_filter.mpr ⟨by simpa using hq2F, hlt⟩))
              exact (V.valuation.map_sub_eq_of_lt_right (hwEa.trans_eq hwq2.symm)).trans hwq2
            · rw [hl]; exact (V.valuation.map_sub_eq_of_lt_right (hwEa.trans_eq hw5.symm)).trans hw5
            · exact (hlEa hl).elim
            · rw [hl, V.valuation.map_sub_swap]; exact hwEb_uniq Ea hEaEb
          have hzl_ge : j ≤ V.valuation (z Ea - z l) := by
            rcases hl_mem with hl | hl | hl | hl | hl
            · exact (hlq1 hl).elim
            · rw [hl, show z Ea - z q₂ = (z Ea - z 5) - (z q₂ - z 5) by ring,
                V.valuation.map_sub_eq_of_lt_left ((hU.close hq2U h5U).trans_lt hj_gt)]
            · rw [hl]
            · exact (hlEa hl).elim
            · rw [hl, V.valuation.map_sub_swap]
              rcases lt_or_ge (V.valuation (z Eb - z 5)) j with hlt | hge
              · rw [show z Eb - z Ea = (z Eb - z 5) - (z Ea - z 5) by ring,
                  V.valuation.map_sub_eq_of_lt_right hlt]
              · exact hge.trans hEb_dist.2
          have hm := Cancellation.metric H.E V (Ne.symm hlEa)
          rw [hwl_b] at hm
          have hf := force_z_mul_w_eq (V := V) H.E (Ne.symm hlEa)
          rw [hwl_b] at hf
          have hsq_le : V.valuation (force u z Ea l) ^ 2 * (j * b ^ 3) ≤ 1 := by
            calc V.valuation (force u z Ea l) ^ 2 * (j * b ^ 3)
                ≤ V.valuation (force u z Ea l) ^ 2 * (V.valuation (z Ea - z l) * b ^ 3) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzl_ge (pow_pos H.bp 3).le) zero_le
              _ = (V.valuation (force u z Ea l) * b) ^ 2 * V.valuation (z Ea - z l) * b := by
                    rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
              _ = 1 := by rw [hf, hm]
          rw [lt_div_iff₀ hjp]
          have hlt1 : V.valuation (force u z Ea l) ^ 2 * j * b ^ 3 < K_F ^ 6 * a ^ 3 * b ^ 3 := by
            calc V.valuation (force u z Ea l) ^ 2 * j * b ^ 3
                = V.valuation (force u z Ea l) ^ 2 * (j * b ^ 3) := mul_assoc _ _ _
              _ ≤ 1 := hsq_le
              _ < (a * b) ^ 3 := one_lt_pow₀ H.large (by decide : 3 ≠ 0)
              _ ≤ K_F ^ 6 * (a * b) ^ 3 := le_mul_of_one_le_left (pow_pos (zero_lt_one.trans H.large) 3).le hKF6
              _ = K_F ^ 6 * a ^ 3 * b ^ 3 := by rw [mul_pow, mul_assoc]
          exact lt_of_mul_lt_mul_right hlt1 (pow_pos H.bp 3).le
      rw [map_mul, mval H.hv H.hm, one_mul] at hrem
      exact lt_irrefl _ hrem
    -- Therefore K_F = 1 (else unique max contradicts F's z-row), and unique l₀ ∈ {q₁, Ea} attains 1!
    have hKF_eq1 : K_F = 1 := by
      rcases hKF_ge1.eq_or_lt with h1 | hgt
      · exact h1.symm
      · exfalso
        have hex : ∃ l₀ ∈ ({q₁, Ea} : Finset I), V.valuation (u F l₀) = K_F := by
          dsimp only [K_F] at hgt ⊢
          rcases max_choice 1 (max (V.valuation (u F q₁)) (V.valuation (u F Ea))) with h | h
          · exact (hgt.ne h.symm).elim
          · rcases max_choice (V.valuation (u F q₁)) (V.valuation (u F Ea)) with h' | h'
            · exact ⟨q₁, by simp, h'.symm.trans h.symm⟩
            · exact ⟨Ea, by simp, h'.symm.trans h.symm⟩
        obtain ⟨l₀, hl₀, hul₀⟩ := hex
        have hl₀F : l₀ ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀; rcases hl₀ with rfl | rfl <;> assumption
        have hK3a : a < K_F ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hgt (by decide : 3 ≠ 0))
        have hbig : V.valuation (m (1 / 4) l₀ * force u z F l₀) = K_F ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hul₀, B5.hz_gap l₀ hl₀F]
        have hrem : V.valuation (m (1 / 4) l₀ * force u z F l₀) < K_F ^ 3 * a := by
          have hsplit : m (1 / 4) l₀ * force u z F l₀ =
              z F - ∑ l ∈ Finset.univ.erase l₀, m (1 / 4) l * force u z F l := by
            have hsum : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
              rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at hsum; linear_combination hsum
          rw [hsplit]; apply V.valuation.map_sub_lt (B5.hzF.trans_lt hK3a)
          apply smallSum (H.ap.trans hK3a); intro l hl
          have hll₀ : l ≠ l₀ := (Finset.mem_erase.mp hl).1
          by_cases hlF : l = F
          · rw [hlF]; simp [force, H.ap.trans hK3a]
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlF]
          have hult : V.valuation (u F l) < K_F := by
            by_cases hl1 : l = q₁
            · rw [hl1]
              have hle : V.valuation (u F q₁) ≤ K_F := (le_max_left _ _).trans (le_max_right _ _)
              exact hle.lt_of_ne fun heq => hnot_both_KF ⟨heq, by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀
                rcases hl₀ with rfl | rfl
                · exact (hll₀ hl1).elim
                · exact hul₀⟩
            by_cases hl2 : l = Ea
            · rw [hl2]
              have hle : V.valuation (u F Ea) ≤ K_F := (le_max_right _ _).trans (le_max_right _ _)
              exact hle.lt_of_ne fun heq => hnot_both_KF ⟨by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀
                rcases hl₀ with rfl | rfl
                · exact hul₀
                · exact (hll₀ hl2).elim, heq⟩
            exact (hout_lt l hlF hl1 hl2).trans hgt
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hult zero_le (by decide : 3 ≠ 0)) H.ap
        exact hrem.ne hbig
    have huq1_le : V.valuation (u F q₁) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hKF_eq1
    have huEa_le : V.valuation (u F Ea) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans_eq hKF_eq1
    have hex1 : ∃ l₀ : I, l₀ ≠ F ∧ V.valuation (u F l₀) = 1 ∧ ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1 := by
      by_cases h1 : V.valuation (u F q₁) = 1
      · refine ⟨q₁, hq1F, h1, fun l hlF hlq => ?_⟩
        by_cases h2 : l = Ea
        · rw [h2]; exact huEa_le.lt_of_ne fun he => hnot_both_KF ⟨h1.trans hKF_eq1.symm, he.trans hKF_eq1.symm⟩
        · exact hout_lt l hlF hlq h2
      · have h2 : V.valuation (u F Ea) = 1 := by
          by_contra h2ne
          have hzF_lt : V.valuation (z F) < a := by
            rw [← H.E.left.2 F]; apply smallSum H.ap; intro l _
            by_cases hlF : l = F
            · rw [hlF]; simp [H.ap]
            rw [show m (1 / 4) l * u F l ^ 3 * (z F - z l) = m (1 / 4) l * force u z F l by unfold force; ring]
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlF]
            have hlt1 : V.valuation (u F l) < 1 := by
              by_cases hlq : l = q₁
              · exact hlq ▸ huq1_le.lt_of_ne h1
              by_cases hlE : l = Ea
              · exact hlE ▸ huEa_le.lt_of_ne h2ne
              exact hout_lt l hlF hlq hlE
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hlt1 (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
          exact hzF_lt.ne B5.hzF
        refine ⟨Ea, hEaF, h2, fun l hlF hlE => ?_⟩
        by_cases hlq : l = q₁
        · rw [hlq]; exact huq1_le.lt_of_ne h1
        · exact hout_lt l hlF hlq hlE
    exact ⟨hex1, hEb_lt_binv⟩
  -- Dispatch on which q₁ ∈ {p₁, p₂} and Ea ∈ {E₁, E₂} belong to N0!
  have hdisj_U : (p₁ ∈ N0 ∧ p₂ ∉ N0) ∨ (p₂ ∈ N0 ∧ p₁ ∉ N0) := by
    by_cases h1 : p₁ ∈ N0
    · refine .inl ⟨h1, fun h2 => ?_⟩
      have hsub : ({p₁, p₂} : Finset I) ⊆ U ∩ N0 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have := (Finset.card_pair hmid.1).symm.trans_le (Finset.card_le_card hsub); omega
    · by_cases h2 : p₂ ∈ N0
      · exact .inr ⟨h2, h1⟩
      · exfalso
        have hsub : N0 ⊆ {E₁, E₂} := fun t ht => by
          have htC := (Finset.mem_filter.mp ht).1
          rw [hC_eq] at htC; simp only [Finset.mem_insert, Finset.mem_singleton] at htC
          rcases htC with rfl | rfl | rfl | rfl | rfl
          · exact (h1 ht).elim
          · exact (h2 ht).elim
          · exact (h5_notN0 ht).elim
          · simp
          · simp
        have hN_eq : N0 = {E₁, E₂} := Finset.eq_of_subset_of_card_le hsub (by rw [hN0_2, Finset.card_pair hE12])
        exact hnot_both_E ⟨hN_eq ▸ by simp, hN_eq ▸ by simp⟩
  have hdisj_E : (E₁ ∈ N0 ∧ E₂ ∉ N0) ∨ (E₂ ∈ N0 ∧ E₁ ∉ N0) := by
    by_cases h1 : E₁ ∈ N0
    · exact .inl ⟨h1, fun h2 => hnot_both_E ⟨h1, h2⟩⟩
    · by_cases h2 : E₂ ∈ N0
      · exact .inr ⟨h2, h1⟩
      · exfalso
        have hsub : N0 ⊆ U ∩ N0 := fun t ht => by
          refine Finset.mem_inter.mpr ⟨?_, ht⟩
          have htC := (Finset.mem_filter.mp ht).1
          rw [hC_eq] at htC; simp only [Finset.mem_insert, Finset.mem_singleton] at htC
          rcases htC with rfl | rfl | rfl | rfl | rfl
          · exact hp1U
          · exact hp2U
          · exact h5U
          · exact (h1 ht).elim
          · exact (h2 ht).elim
        have h2le : 2 ≤ (U ∩ N0).card := hN0_2 ▸ Finset.card_le_card hsub
        omega
  rcases hdisj_U with ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩ <;> rcases hdisj_E with ⟨hE1, hE2⟩ | ⟨hE2, hE1⟩
  · have ⟨h1, h2⟩ := hsolve p₁ p₂ E₁ E₂ hU_eq rfl hq1 hE1 hq2 hE2; exact ⟨h1, E₂, by simp, h2⟩
  · have ⟨h1, h2⟩ := hsolve p₁ p₂ E₂ E₁ hU_eq (by rw [Finset.pair_comm]) hq1 hE2 hq2 hE1; exact ⟨h1, E₁, by simp, h2⟩
  · have ⟨h1, h2⟩ := hsolve p₂ p₁ E₁ E₂ (by rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm) rfl hq2 hE1 hq1 hE2
    exact ⟨h1, E₂, by simp, h2⟩
  · have ⟨h1, h2⟩ := hsolve p₂ p₁ E₂ E₁ (by rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm) (by rw [Finset.pair_comm]) hq2 hE2 hq1 hE1
    exact ⟨h1, E₁, by simp, h2⟩

/-- Helper for `k = 5, n ∈ {1, 2}`: kills the sole `F`-link vertex `l₀ ∈ U` whenever
`V(zNet_z(U, l₀)) < a` and both extras `{E₁, E₂}` have `V(force u z l₀ E_k) < a`!
(Since `F`'s `z`-row supplies `-(17/4)/m_{l₀} ≠ -1`!) -/
private lemma k5_F_link_z_row_kill (H : Window (1 / 4) c u z w V a b)
    {F l₀ x₁ x₂ E₁ E₂ : I} (B5 : K5Basic c u z w V a b F)
    (hl₀F : l₀ ≠ F) (hC_eq : ({F}ᶜ : Finset I) = {l₀, x₁, x₂, E₁, E₂})
    (h_ne1 : l₀ ≠ x₁) (h_ne2 : l₀ ≠ x₂) (h_ne3 : l₀ ≠ E₁) (h_ne4 : l₀ ≠ E₂)
    (h_x12 : x₁ ≠ x₂) (h_x1E1 : x₁ ≠ E₁) (h_x1E2 : x₁ ≠ E₂) (h_x2E1 : x₂ ≠ E₁) (h_x2E2 : x₂ ≠ E₂) (h_E12 : E₁ ≠ E₂)
    (huF_oth : ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1)
    (hnet_lt : V.valuation (CancellingTriple.zNet (1 / 4) u z l₀ x₁ x₂) < a)
    (hE1_lt : V.valuation (force u z l₀ E₁) < a)
    (hE2_lt : V.valuation (force u z l₀ E₂) < a) : False := by
  -- From F's z-row: V(m l₀ * force u z F l₀ - z F) < a.
  have hF_row : V.valuation (m (1 / 4) l₀ * force u z F l₀ - z F) < a := by
    have hsplit : m (1 / 4) l₀ * force u z F l₀ - z F =
        -(∑ l ∈ Finset.univ.erase l₀, m (1 / 4) l * force u z F l) := by
      have hsum : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
        rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at hsum; linear_combination hsum
    rw [hsplit, V.valuation.map_neg]
    apply smallSum H.ap; intro l hl
    have hll₀ : l ≠ l₀ := (Finset.mem_erase.mp hl).1
    by_cases hlF : l = F
    · rw [hlF]; simp [force, H.ap]
    · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlF]
      exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_oth l hlF hll₀) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
  -- From l₀'s z-row: V(force u z l₀ F - z l₀) < a, i.e., V(m l₀ * force u z l₀ F - m l₀ * z l₀) < a!
  have hl0_row : V.valuation (force u z l₀ F - z l₀) < a := by
    have hsum : ∑ l : I, m (1 / 4) l * force u z l₀ l = z l₀ := by
      rw [← H.E.left.2 l₀]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC_eq,
      Finset.sum_insert (by simp [h_ne1, h_ne2, h_ne3, h_ne4]),
      Finset.sum_insert (by simp [h_x12, h_x1E1, h_x1E2]),
      Finset.sum_insert (by simp [h_x2E1, h_x2E2]),
      Finset.sum_pair h_E12, B5.hmF, one_mul] at hsum
    have hrew : force u z l₀ F - z l₀ =
        -(CancellingTriple.zNet (1 / 4) u z l₀ x₁ x₂ + m (1 / 4) E₁ * force u z l₀ E₁ + m (1 / 4) E₂ * force u z l₀ E₂) := by
      unfold CancellingTriple.zNet; simp only [force, sub_self, mul_zero, zero_add] at hsum ⊢
      linear_combination hsum
    rw [hrew, V.valuation.map_neg]
    apply V.valuation.map_add_lt (V.valuation.map_add_lt hnet_lt _)
    · rw [map_mul, mval H.hv H.hm, one_mul]; exact hE2_lt
    · rw [map_mul, mval H.hv H.hm, one_mul]; exact hE1_lt
  -- Combine via force u z F l₀ = -force u z l₀ F: V(z F + m l₀ * z l₀) < a!
  have hcomb : V.valuation (z F + m (1 / 4) l₀ * z l₀) < a := by
    have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
    have hrew : z F + m (1 / 4) l₀ * z l₀ =
        -(m (1 / 4) l₀ * force u z F l₀ - z F) - m (1 / 4) l₀ * (force u z l₀ F - z l₀) := by
      rw [L.flip l₀ F]; ring
    rw [hrew]
    apply V.valuation.map_sub_lt (by rwa [V.valuation.map_neg])
    rw [map_mul, mval H.hv H.hm, one_mul]; exact hl0_row
  -- Yet z F ≈ -(17/4) z 5 and z l₀ ≈ z 5, so (m l₀ - 17/4) * z 5 < a, impossible since m l₀ ∈ {1, 1/4}!
  have hz5 : V.valuation (z 5) = a := B5.hz_in 5 B5.hF5.symm
  have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hz5.symm)
  have hLead : Lead V (z F / z 5) (-(mass (1 / 4) l₀ : ℂ)) := by
    change V.valuation (z F / z 5 - constC (-(mass (1 / 4) l₀ : ℂ))) < 1
    have hrew : z F / z 5 - constC (-(mass (1 / 4) l₀ : ℂ)) =
        ((z F + m (1 / 4) l₀ * z l₀) - m (1 / 4) l₀ * (z l₀ - z 5)) / z 5 := by
      have hm : constC (-(mass (1 / 4) l₀ : ℂ)) = -m (1 / 4) l₀ := by
        rw [← real_mass]; change constC (-((mass (1 / 4) l₀ : ℝ) : ℂ)) = -constC ((mass (1 / 4) l₀ : ℝ) : ℂ)
        rw [map_neg]
      rw [hm]; field_simp [hz5_ne]; ring
    rw [hrew, V.valuation.map_div, hz5, div_lt_one₀ H.ap]
    exact V.valuation.map_sub_lt hcomb (by rw [map_mul, mval H.hv H.hm, one_mul]; exact B5.hz_class l₀ hl₀F)
  have heq := B5.hlead_zF.unique hLead H.hv
  have hreal : (17 / 4 : ℝ) = mass (1 / 4) l₀ := by
    apply Complex.ofReal_injective; push_cast; linear_combination -heq
  unfold mass at hreal; split_ifs at hreal <;> norm_num at hreal

/-- Closure of `k = 5, n ∈ {1, 2}` when `U = {p₁, p₂, 5}` is a `w`-separated vertical midpoint triangle. -/
theorem k5_n12_vertical_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    {i₁ j₁ F p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    (hN0_le2 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card ≤ 2)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U) (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b) : False := by
  set δ := delta d b
  have hd1 : 1 < d := H.large.trans_le M.large
  have hdp : 0 < d := zero_lt_one.trans hd1
  have hδ_lt_binv : δ < b⁻¹ := by
    have h1 : δ * b < 1 := by
      dsimp only [δ, delta]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hd1 (by decide))
    exact lt_of_mul_lt_mul_right (by rwa [inv_mul_cancel₀ H.bp.ne']) H.bp.le
  have h5U : 5 ∈ U := by rw [hU_eq]; simp
  have hp1U : p₁ ∈ U := by rw [hU_eq]; simp
  have hp2U : p₂ ∈ U := by rw [hU_eq]; simp
  have hU_sub_C : U ⊆ ({F}ᶜ : Finset I) := fun x hx => by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro hxe; rw [hxe] at hx
    exact ((hU.close hx h5U).trans_lt (delta_lt_a H M.large)).ne (B5.hz_gap 5 B5.hF5.symm)
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
  have hS_card : (({F}ᶜ : Finset I) \ U).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hU_sub_C
    have hFc : ({F}ᶜ : Finset I).card = 5 := by rw [Finset.card_compl, Finset.card_singleton]; decide
    omega
  obtain ⟨E₁, E₂, hE12, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hE1_in : E₁ ∈ ({F}ᶜ : Finset I) \ U := by rw [hS_eq]; simp
  have hE2_in : E₂ ∈ ({F}ᶜ : Finset I) \ U := by rw [hS_eq]; simp
  have hE1F : E₁ ≠ F := by simpa using (Finset.mem_sdiff.mp hE1_in).1
  have hE2F : E₂ ≠ F := by simpa using (Finset.mem_sdiff.mp hE2_in).1
  have hE1U : E₁ ∉ U := (Finset.mem_sdiff.mp hE1_in).2
  have hE2U : E₂ ∉ U := (Finset.mem_sdiff.mp hE2_in).2
  have hC_eq : ({F}ᶜ : Finset I) = {p₁, p₂, 5, E₁, E₂} := by
    ext l; constructor
    · intro hl
      by_cases hlU : l ∈ U
      · rw [hU_eq] at hlU; simp only [Finset.mem_insert, Finset.mem_singleton] at hlU ⊢
        rcases hlU with rfl | rfl | rfl <;> simp
      · have hlS : l ∈ ({E₁, E₂} : Finset I) := hS_eq ▸ Finset.mem_sdiff.mpr ⟨hl, hlU⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlS ⊢
        rcases hlS with rfl | rfl <;> simp
    · intro hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact hU_sub_C hp1U
      · exact hU_sub_C hp2U
      · exact hU_sub_C h5U
      · simpa using hE1F
      · simpa using hE2F
  -- 1. Obtain the unique F-link l₀ with V(u F l₀) = 1 (all other l ∈ C_z have V(u F l) < 1),
  --    AND if both E₁, E₂ are far then N0.card = 1!
  set N0 := ({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b
  have hlink_info : (∃ l₀ : I, l₀ ≠ F ∧ V.valuation (u F l₀) = 1 ∧
      ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1) ∧
      (b⁻¹ ≤ V.valuation (z E₁ - z 5) → b⁻¹ ≤ V.valuation (z E₂ - z 5) → N0.card = 1) := by
    have hN0_ge := B5.hN0_ge
    by_cases h1 : N0.card = 1
    · obtain ⟨l₀, hl₀_eq⟩ := Finset.card_eq_one.mp h1
      have hl₀N : l₀ ∈ N0 := by rw [hl₀_eq]; simp
      have hl₀F : l₀ ≠ F := by simpa using (Finset.mem_filter.mp hl₀N).1
      have hoth : ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1 := fun l hlF hll₀ => by
        have hnot : l ∉ N0 := by rw [hl₀_eq]; simp [hll₀]
        exact B5.hu_out l hlF ((gw l).antisymm (not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨by simpa using hlF, hlt⟩)))
      have hu0 : V.valuation (u F l₀) = 1 := by
        have hrem : V.valuation (z F - m (1 / 4) l₀ * force u z F l₀) < a := by
          have hsplit : z F - m (1 / 4) l₀ * force u z F l₀ =
              ∑ l ∈ Finset.univ.erase l₀, m (1 / 4) l * force u z F l := by
            have hsum : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
              rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at hsum; linear_combination -hsum
          rw [hsplit]; apply smallSum H.ap; intro l hl
          have hll₀ : l ≠ l₀ := (Finset.mem_erase.mp hl).1
          by_cases hlF : l = F
          · rw [hlF]; simp [force, H.ap]
          · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlF]
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hoth l hlF hll₀) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
        have hval : V.valuation (m (1 / 4) l₀ * force u z F l₀) = a := by
          rw [show m (1 / 4) l₀ * force u z F l₀ = z F - (z F - m (1 / 4) l₀ * force u z F l₀) by ring]
          exact (V.valuation.map_sub_eq_of_lt_left (hrem.trans_eq B5.hzF.symm)).trans B5.hzF
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l₀ hl₀F] at hval
        exact (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp
          (by rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (hval.trans (one_mul a).symm))
      exact ⟨⟨l₀, hl₀F, hu0, hoth⟩, fun _ _ => h1⟩
    · have h2 : N0.card = 2 := by have hge : 1 ≤ N0.card := B5.hN0_ge; omega
      obtain ⟨hlink, E, hE_in, hE_lt⟩ := k5_n2_vertical_single_F_link H gw M B5 h2 hU hU_eq hmid hw_sep hC_eq hE12 hE1U hE2U
      refine ⟨hlink, fun hf1 hf2 => ?_⟩
      exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hE_in
      rcases hE_in with rfl | rfl
      · exact hE_lt.not_ge hf1
      · exact hE_lt.not_ge hf2
  obtain ⟨⟨l₀, hl₀F, hul₀, huF_oth⟩, h2far_n1⟩ := hlink_info
  -- 2. Helper for 1-far case: A close (< b⁻¹), B far (≥ b⁻¹), {A, B} = {E₁, E₂}!
  have hkill_1far : ∀ (A B : I), ({E₁, E₂} : Finset I) = {A, B} →
      V.valuation (z A - z 5) < b⁻¹ → b⁻¹ ≤ V.valuation (z B - z 5) → False := by
    intro A B hAB_eq hA_lt hB_ge
    have hAB : A ≠ B := fun e => by
      have : ({E₁, E₂} : Finset I).card = 1 := by rw [hAB_eq, e, Finset.pair_eq_singleton, Finset.card_singleton]
      rw [Finset.card_pair hE12] at this; omega
    have hA_in : A ∈ ({E₁, E₂} : Finset I) := by rw [hAB_eq]; simp
    have hB_in : B ∈ ({E₁, E₂} : Finset I) := by rw [hAB_eq]; simp
    have hAU : A ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hA_in; rcases hA_in with rfl | rfl <;> assumption
    have hBU : B ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; rcases hB_in with rfl | rfl <;> assumption
    have hAF : A ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hA_in; rcases hA_in with rfl | rfl <;> assumption
    have hBF : B ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; rcases hB_in with rfl | rfl <;> assumption
    let C₄ : Finset I := insert A U
    have hB_not4 : B ∉ C₄ := by simp only [C₄, Finset.mem_insert, not_or]; exact ⟨hAB.symm, hBU⟩
    have hC4_eq : ({F}ᶜ : Finset I) = insert B C₄ := by
      ext l; constructor
      · intro hl
        by_cases hlU : l ∈ U
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hlU)
        · have hlS : l ∈ ({A, B} : Finset I) := (hS_eq.trans hAB_eq) ▸ Finset.mem_sdiff.mpr ⟨hl, hlU⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlS
          rcases hlS with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_self _ _
      · intro hl
        rcases Finset.mem_insert.mp hl with rfl | hl4
        · simpa using hBF
        · rcases Finset.mem_insert.mp hl4 with rfl | hlU
          · simpa using hAF
          · exact hU_sub_C hlU
    have hspan4 : ∀ x ∈ C₄, V.valuation (z x - z 5) < b⁻¹ := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact hA_lt
      · exact (hU.close hxU h5U).trans_lt hδ_lt_binv
    by_cases hdup : ∃ x ∈ C₄, V.valuation (w B - w x) < b
    · obtain ⟨x, hx4, hwBx⟩ := hdup
      -- x is the UNIQUE duplicate of B in C₄ (by hw_sep on U and k5_extras_no_common_dup)!
      have huniq : ∀ y ∈ C₄, y ≠ x → V.valuation (w B - w y) = b := fun y hy4 hyx => by
        by_contra hne
        have hwBy : V.valuation (w B - w y) < b := (V.valuation.map_sub_le (gw B) (gw y)).lt_of_ne hne
        have hwxy : V.valuation (w x - w y) < b := by
          rw [show w x - w y = (w B - w y) - (w B - w x) by ring]; exact V.valuation.map_sub_lt hwBy hwBx
        rcases Finset.mem_insert.mp hx4 with hxA | hxU
        · rcases Finset.mem_insert.mp hy4 with hyA | hyU
          · exact hyx (hyA.trans hxA.symm)
          · rw [hxA] at hwxy
            have h1 : V.valuation (w E₁ - w y) < b ∧ V.valuation (w E₂ - w y) < b := by
              have h1_in : E₁ ∈ ({A, B} : Finset I) := hAB_eq ▸ by simp
              have h2_in : E₂ ∈ ({A, B} : Finset I) := hAB_eq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
              exact ⟨by rcases h1_in with h | h <;> rw [h] <;> assumption, by rcases h2_in with h | h <;> rw [h] <;> assumption⟩
            exact k5_extras_no_common_dup H gw B5 hN0_le2 hmid hC_eq hE12 (hU_eq ▸ hE1U) (hU_eq ▸ hE2U)
              (fun p hp q hq pq => hw_sep p (hU_eq.symm ▸ hp) q (hU_eq.symm ▸ hq) pq) (hU_eq ▸ hyU) h1.1 h1.2
        · rcases Finset.mem_insert.mp hy4 with hyA | hyU
          · rw [hyA] at hwxy
            have hwAx : V.valuation (w A - w x) < b := by rwa [V.valuation.map_sub_swap]
            have h1 : V.valuation (w E₁ - w x) < b ∧ V.valuation (w E₂ - w x) < b := by
              have h1_in : E₁ ∈ ({A, B} : Finset I) := hAB_eq ▸ by simp
              have h2_in : E₂ ∈ ({A, B} : Finset I) := hAB_eq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
              exact ⟨by rcases h1_in with h | h <;> rw [h] <;> assumption, by rcases h2_in with h | h <;> rw [h] <;> assumption⟩
            exact k5_extras_no_common_dup H gw B5 hN0_le2 hmid hC_eq hE12 (hU_eq ▸ hE1U) (hU_eq ▸ hE2U)
              (fun p hp q hq pq => hw_sep p (hU_eq.symm ▸ hp) q (hU_eq.symm ▸ hq) pq) (hU_eq ▸ hxU) h1.1 h1.2
          · exact hwxy.ne (hw_sep x hxU y hyU hyx.symm)
      -- Every y ∈ C₄ \ {x} has V(u B y) ≤ 1 and V(force u z B y) < a!
      have huBy_le : ∀ y ∈ C₄, y ≠ x → V.valuation (u B y) ≤ 1 := fun y hy4 hyx => by
        have hBy : B ≠ y := fun e => hB_not4 (e ▸ hy4)
        have hzBy : b⁻¹ ≤ V.valuation (z B - z y) := by
          rw [show z B - z y = (z B - z 5) - (z y - z 5) by ring,
            V.valuation.map_sub_eq_of_lt_left ((hspan4 y hy4).trans_le hB_ge)]
          exact hB_ge
        have hm := Cancellation.metric H.E V hBy; rw [huniq y hy4 hyx] at hm
        by_contra! hgt1
        have h1 : 1 < V.valuation (u B y) ^ 2 * V.valuation (z B - z y) * b := by
          calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
            _ ≤ V.valuation (z B - z y) * b := mul_le_mul_of_nonneg_right hzBy H.bp.le
            _ < V.valuation (u B y) ^ 2 * (V.valuation (z B - z y) * b) :=
                lt_mul_of_one_lt_left (mul_pos ((inv_pos.mpr H.bp).trans_le hzBy) H.bp) (one_lt_pow₀ hgt1 (by decide))
            _ = V.valuation (u B y) ^ 2 * V.valuation (z B - z y) * b := (mul_assoc _ _ _).symm
        exact h1.ne' hm
      -- From B's z-row (using F-row when B = l₀!): V(m x * force u z B x) = a, hence 1 < V(u B x)!
      have huBx_gt1 : 1 < V.valuation (u B x) := by
        have hBx : B ≠ x := fun e => hB_not4 (e ▸ hx4)
        have hrem_y : ∀ y ∈ C₄.erase x, V.valuation (force u z B y) < a := fun y hy => by
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hy4 : y ∈ C₄ := (Finset.mem_erase.mp hy).2
          have hBy : B ≠ y := fun e => hB_not4 (e ▸ hy4)
          have hmul := force_z_mul_w_eq (V := V) H.E hBy; rw [huniq y hy4 hyx] at hmul
          have hle : V.valuation (force u z B y) ≤ b⁻¹ := by rw [vg_le_inv' H.bp, hmul]; exact huBy_le y hy4 hyx
          exact hle.trans_lt (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
        have hfz_eq_a : V.valuation (m (1 / 4) x * force u z B x) = a := by
          have htot := H.E.left.2 B
          have hsum : ∑ l : I, m (1 / 4) l * force u z B l = z B := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC4_eq,
            Finset.sum_insert hB_not4, B5.hmF, one_mul, ← Finset.add_sum_erase _ _ hx4] at hsum
          simp only [force, sub_self, mul_zero, zero_add] at hsum
          have hrew : m (1 / 4) x * force u z B x =
              (z B - force u z B F) - ∑ y ∈ C₄.erase x, m (1 / 4) y * force u z B y := by
            unfold force; linear_combination hsum
          have hsum_y_lt : V.valuation (∑ y ∈ C₄.erase x, m (1 / 4) y * force u z B y) < a :=
            smallSum H.ap fun y hy => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hrem_y y hy
          have hzBF_val : V.valuation (z B - force u z B F) = a := by
            by_cases hBl0 : B = l₀
            · -- B = l₀: force u z B F = -force u z F B ≈ -z F ≈ (17/4) z 5 ≈ (17/4) z B, so z B - force ≈ -(13/4) z B!
              have hB5 : B ≠ 5 := fun e => hBU (e ▸ h5U)
              have hmB : m (1 / 4) B = 1 := by rw [← real_mass, ordinary (1 / 4) hB5, map_one]
              have hF_row : V.valuation (force u z F B - z F) < a := by
                have hsplit : force u z F B - z F = -(∑ l ∈ Finset.univ.erase B, m (1 / 4) l * force u z F l) := by
                  have hs : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
                    rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B), hmB, one_mul] at hs; linear_combination hs
                rw [hsplit, V.valuation.map_neg]; apply smallSum H.ap; intro l hl
                have hlB : l ≠ B := (Finset.mem_erase.mp hl).1
                by_cases hlF : l = F
                · rw [hlF]; simp [force, H.ap]
                · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlF]
                  exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_oth l hlF (hBl0 ▸ hlB)) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
              have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
              have hflip : force u z B F = -force u z F B := L.flip B F
              have hz5 : V.valuation (z 5) = a := B5.hz_in 5 B5.hF5.symm
              have hzF_ap : V.valuation (z F + realK (17 / 4) * z 5) < a := by
                have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hz5.symm)
                have h1 := B5.hlead_zF
                change V.valuation (z F / z 5 - constC (-(17 / 4 : ℂ))) < 1 at h1
                have hrew' : z F / z 5 - constC (-(17 / 4 : ℂ)) = (z F + realK (17 / 4) * z 5) / z 5 := by
                  have hc17 : constC (-(17 / 4 : ℂ)) = -realK (17 / 4 : ℝ) := by
                    change constC (-(17 / 4 : ℂ)) = -constC ((17 / 4 : ℝ) : ℂ); rw [← map_neg]; congr 1; push_cast; ring
                  rw [hc17]; field_simp [hz5_ne]; ring
                rwa [hrew', V.valuation.map_div, hz5, div_lt_one₀ H.ap] at h1
              have hrew' : z B - force u z B F =
                  ((z B - z 5) + (force u z F B - z F) + (z F + realK (17 / 4) * z 5)) - realK (13 / 4) * z 5 := by
                have h13 : realK (13 / 4 : ℝ) = realK (17 / 4) - 1 := by rw [← map_one realK, ← map_sub]; congr 1; norm_num
                rw [hflip, h13]; ring
              have h13v : V.valuation (realK (13 / 4) * z 5) = a := by
                rw [map_mul, realK_val H.hv (by norm_num), one_mul, hz5]
              have hlt' : V.valuation ((z B - z 5) + (force u z F B - z F) + (z F + realK (17 / 4) * z 5)) < a :=
                V.valuation.map_add_lt (V.valuation.map_add_lt (B5.hz_class B hBF) hF_row) hzF_ap
              rw [hrew']; exact (V.valuation.map_sub_eq_of_lt_right (hlt'.trans_eq h13v.symm)).trans h13v
            · have hF_lt : V.valuation (force u z B F) < a := by
                rw [force, map_mul, map_pow, H.E.symm B F, V.valuation.map_sub_swap, B5.hz_gap B hBF]
                exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_oth B hBF hBl0) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
              exact (V.valuation.map_sub_eq_of_lt_left (hF_lt.trans_eq (B5.hz_in B hBF).symm)).trans (B5.hz_in B hBF)
          rw [hrew]; exact (V.valuation.map_sub_eq_of_lt_left (hsum_y_lt.trans_eq hzBF_val.symm)).trans hzBF_val
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow] at hfz_eq_a
        have hzBx_lt : V.valuation (z B - z x) < a := by
          rw [show z B - z x = (z B - z 5) - (z x - z 5) by ring]
          exact V.valuation.map_sub_lt (B5.hz_class B hBF) (B5.hz_class x (by
            have : x ∈ ({F}ᶜ : Finset I) := hC4_eq ▸ Finset.mem_insert_of_mem hx4; simpa using this))
        by_contra! hle1
        have hlt_a : V.valuation (u B x) ^ 3 * V.valuation (z B - z x) < a :=
          (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hle1) zero_le).trans_lt (by simpa using hzBx_lt)
        exact hlt_a.ne hfz_eq_a
      -- Translate C₄ to z x: V(sectionEnergy C₄ C₄) < 1 < V(u B x)!
      have hE4_lt : V.valuation (sectionEnergy (1 / 4) u C₄ C₄) < 1 := by
        rw [work_sum H.E C₄ (z x), map_mul, val_two H.hv, one_mul]
        apply smallSum one_pos; intro p hp
        by_cases hpx : p = x
        · rw [hpx, sub_self, mul_zero, zero_mul, map_zero]; exact one_pos
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        have hpF : p ≠ F := by have : p ∈ ({F}ᶜ : Finset I) := hC4_eq ▸ Finset.mem_insert_of_mem hp; simpa using this
        have hzp_lt : V.valuation (z p - z x) < b⁻¹ := by
          rw [show z p - z x = (z p - z 5) - (z x - z 5) by ring]
          exact V.valuation.map_sub_lt (hspan4 p hp) (hspan4 x hx4)
        have hnet_le : V.valuation (∑ q ∈ C₄, m (1 / 4) q * force u w p q) ≤ b := by
          have htot := H.E.right.2 p
          have hsum : ∑ q : I, m (1 / 4) q * force u w p q = w p := by
            rw [← htot]; exact Finset.sum_congr rfl fun q _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC4_eq,
            Finset.sum_insert hB_not4, B5.hmF, one_mul] at hsum
          have hrew : ∑ q ∈ C₄, m (1 / 4) q * force u w p q =
              w p - force u w p F - m (1 / 4) B * force u w p B := by linear_combination hsum
          rw [hrew]; apply V.valuation.map_sub_le (V.valuation.map_sub_le (gw p) _)
          · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm p B,
              V.valuation.map_sub_swap, huniq p hp hpx]
            exact (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le (huBy_le p hp hpx)) H.bp.le).trans_eq (one_mul b)
          · have hmul := force_w_mul_z_eq (V := V) H.E hpF
            rw [V.valuation.map_sub_swap, B5.hz_gap p hpF, H.E.symm p F] at hmul
            have huFp_le : V.valuation (u F p) ≤ 1 := by
              by_cases hpl0 : p = l₀
              · exact (hpl0 ▸ hul₀).le
              · exact (huF_oth p hpF hpl0).le
            have hle_ainv : V.valuation (force u w p F) ≤ a⁻¹ := by rw [vg_le_inv' H.ap, hmul]; exact huFp_le
            exact hle_ainv.trans (lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le).le
        exact (vg_lt_le' hzp_lt hnet_le H.bp).trans_eq (inv_mul_cancel₀ H.bp.ne')
      -- Contradict total energy: 2 * m B * m x * u B x is the UNIQUE term with valuation > 1!
      have hE_split : 2 * constC c =
          sectionEnergy (1 / 4) u C₄ C₄ +
          2 * ∑ y ∈ C₄, m (1 / 4) B * m (1 / 4) y * u B y +
          2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
        have htot := H.E.energy
        have h1 : ∑ i : I, ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
            sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
            2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
          unfold sectionEnergy Cut.pair
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton]
          have hrowF : ∑ j : I, m (1 / 4) F * m (1 / 4) j * u F j = ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
            rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, H.E.diag, mul_zero, zero_add]
            exact Finset.sum_congr rfl fun l _ => by rw [B5.hmF, one_mul]
          have hcol : ∑ i ∈ ({F}ᶜ : Finset I), ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
              (∑ i ∈ ({F}ᶜ : Finset I), ∑ j ∈ ({F}ᶜ : Finset I), m (1 / 4) i * m (1 / 4) j * u i j) +
              ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, B5.hmF, H.E.symm i F]; ring
          rw [hrowF, hcol]; ring
        have h2 := sectionEnergy_insert_eq H.E hB_not4
        rw [← hC4_eq] at h2
        linear_combination h1 + h2 - htot
      have hbig : V.valuation (2 * (m (1 / 4) B * m (1 / 4) x * u B x)) = V.valuation (u B x) := by
        rw [map_mul, val_two H.hv, one_mul, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      have hsmall : V.valuation (2 * (m (1 / 4) B * m (1 / 4) x * u B x)) < V.valuation (u B x) := by
        have hrew : 2 * (m (1 / 4) B * m (1 / 4) x * u B x) =
            2 * constC c - sectionEnergy (1 / 4) u C₄ C₄ -
            2 * ∑ y ∈ C₄.erase x, m (1 / 4) B * m (1 / 4) y * u B y -
            2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
          have hs := Finset.add_sum_erase C₄ (fun y => m (1 / 4) B * m (1 / 4) y * u B y) hx4
          linear_combination -hE_split + 2 * hs
        rw [hrew]
        have hu_pos : 0 < V.valuation (u B x) := zero_lt_one.trans huBx_gt1
        refine V.valuation.map_sub_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt ?_ (hE4_lt.trans huBx_gt1)) ?_) ?_
        · rw [map_mul, val_two H.hv, one_mul]
          exact ((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt huBx_gt1
        · rw [map_mul, val_two H.hv, one_mul]
          exact smallSum hu_pos fun y hy => by
            rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
            exact (huBy_le y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1).trans_lt huBx_gt1
        · rw [map_mul, val_two H.hv, one_mul]
          exact smallSum hu_pos fun l hl => by
            have hlF : l ≠ F := by simpa using hl
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hll0 : l = l₀
            · exact (hll0 ▸ hul₀).trans_lt huBx_gt1
            · exact (huF_oth l hlF hll0).trans huBx_gt1
      exact hsmall.ne hbig
    · -- No duplicate in C₄: ∀ x ∈ C₄, V(w B - w x) = b!
      push Not at hdup
      have hwBx : ∀ x ∈ C₄, V.valuation (w B - w x) = b := fun x hx =>
        (V.valuation.map_sub_le (gw B) (gw x)).antisymm (hdup x hx)
      have hBl0 : B = l₀ := by
        by_contra hne
        have hzB_lt : V.valuation (z B) < a := by
          rw [← H.E.left.2 B]; apply smallSum H.ap; intro x _
          by_cases hxB : x = B
          · rw [hxB]; simp [H.ap]
          rw [show m (1 / 4) x * u B x ^ 3 * (z B - z x) = m (1 / 4) x * force u z B x by unfold force; ring]
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hxF : x = F
          · rw [hxF, force, map_mul, map_pow, H.E.symm B F, V.valuation.map_sub_swap, B5.hz_gap B hBF]
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_oth B hBF hne) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
          · have hx4 : x ∈ C₄ := by
              have hmem : x ∈ insert B C₄ := hC4_eq ▸ (by simpa using hxF)
              exact (Finset.mem_insert.mp hmem).resolve_left hxB
            have hzBx : b⁻¹ ≤ V.valuation (z B - z x) := by
              rw [show z B - z x = (z B - z 5) - (z x - z 5) by ring,
                V.valuation.map_sub_eq_of_lt_left ((hspan4 x hx4).trans_le hB_ge)]
              exact hB_ge
            have huBx_le : V.valuation (u B x) ≤ 1 := by
              have hm := Cancellation.metric H.E V (Ne.symm hxB); rw [hwBx x hx4] at hm
              by_contra! hgt1
              have h1 : 1 < V.valuation (u B x) ^ 2 * V.valuation (z B - z x) * b := by
                calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
                  _ ≤ V.valuation (z B - z x) * b := mul_le_mul_of_nonneg_right hzBx H.bp.le
                  _ < V.valuation (u B x) ^ 2 * (V.valuation (z B - z x) * b) :=
                      lt_mul_of_one_lt_left (mul_pos ((inv_pos.mpr H.bp).trans_le hzBx) H.bp) (one_lt_pow₀ hgt1 (by decide))
                  _ = V.valuation (u B x) ^ 2 * V.valuation (z B - z x) * b := (mul_assoc _ _ _).symm
              exact h1.ne' hm
            have hmul := force_z_mul_w_eq (V := V) H.E (Ne.symm hxB); rw [hwBx x hx4] at hmul
            have hle : V.valuation (force u z B x) ≤ b⁻¹ := by rw [vg_le_inv' H.bp, hmul]; exact huBx_le
            exact hle.trans_lt (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
        exact hzB_lt.ne (B5.hz_in B hBF)
      subst hBl0
      have hE_lt := k5_far_single_link_energy_lt H gw B5 hBF hB_not4 hC4_eq hspan4 hB_ge hwBx hul₀
        (fun x hx => huF_oth x (by have : x ∈ ({F}ᶜ : Finset I) := hC4_eq ▸ Finset.mem_insert_of_mem hx; simpa using this)
          (fun e => hB_not4 (e ▸ hx)))
      exact k5_single_link_kill H hc strict B5 hBF hE_lt huF_oth
  -- 3. Dispatch on how many of E₁, E₂ are far (0, 1, or 2)!
  by_cases hf1 : b⁻¹ ≤ V.valuation (z E₁ - z 5)
  · by_cases hf2 : b⁻¹ ≤ V.valuation (z E₂ - z 5)
    · -- 2-far case: N0.card = 1!
      have hN0_1 : N0.card = 1 := h2far_n1 hf1 hf2
      have hN0_eq : N0 = {l₀} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hN0_1
        have hxN : x ∈ N0 := by rw [hx]; simp
        have hxF : x ≠ F := by simpa using (Finset.mem_filter.mp hxN).1
        have hxl0 : x = l₀ := by
          by_contra hne
          have hnot : l₀ ∉ N0 := by rw [hx]; simp [Ne.symm hne]
          exact (B5.hu_out l₀ hl₀F ((gw l₀).antisymm (not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨by simpa using hl₀F, hlt⟩)))).ne hul₀
        rwa [← hxl0]
      have hu_U : V.valuation (u p₁ p₂) = d ∧ V.valuation (u p₁ 5) = d ∧ V.valuation (u p₂ 5) = d :=
        ⟨(M.w_force_eq_peak_of_z_le_delta H (hw_sep p₁ hp1U p₂ hp2U hmid.1) (hU.close hp1U hp2U)).1,
         (M.w_force_eq_peak_of_z_le_delta H (hw_sep p₁ hp1U 5 h5U hmid.2.1) (hU.close hp1U h5U)).1,
         (M.w_force_eq_peak_of_z_le_delta H (hw_sep p₂ hp2U 5 h5U hmid.2.2.1) (hU.close hp2U h5U)).1⟩
      -- Helper: if all w-forces from {E₁, E₂} to U are ≤ G (with G < d^3 * b and G ≤ (a^2 * b^3 * d) / something -> V(zNet_z U) < a),
      -- then any x ∈ U with no W-match among {E₁, E₂} must match F, killing x's z-row!
      have hE_z_far : ∀ E ∈ ({E₁, E₂} : Finset I), ∀ x ∈ U, b⁻¹ ≤ V.valuation (z E - z x) := fun E hE x hx => by
        have hE5 : b⁻¹ ≤ V.valuation (z E - z 5) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hE; rcases hE with rfl | rfl <;> assumption
        have hx5 : V.valuation (z x - z 5) < b⁻¹ := (hU.close hx h5U).trans_lt hδ_lt_binv
        rw [show z E - z x = (z E - z 5) - (z x - z 5) by ring, V.valuation.map_sub_eq_of_lt_left (hx5.trans_le hE5)]
        exact hE5
      have hE_w_le_of_sep : ∀ E ∈ ({E₁, E₂} : Finset I), ∀ x ∈ U, V.valuation (w E - w x) = b →
          V.valuation (u E x) ≤ 1 ∧ V.valuation (force u w E x) ≤ b ∧ V.valuation (force u z E x) < a := fun E hE x hx hwx => by
        have hEU : E ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hE; rcases hE with rfl | rfl <;> assumption
        have hEx : E ≠ x := fun e => hEU (e ▸ hx)
        have hzx := hE_z_far E hE x hx
        have hu_le : V.valuation (u E x) ≤ 1 := by
          have hm := Cancellation.metric H.E V hEx; rw [hwx] at hm
          by_contra! hgt1
          have h1 : 1 < V.valuation (u E x) ^ 2 * V.valuation (z E - z x) * b := by
            calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
              _ ≤ V.valuation (z E - z x) * b := mul_le_mul_of_nonneg_right hzx H.bp.le
              _ < V.valuation (u E x) ^ 2 * (V.valuation (z E - z x) * b) :=
                  lt_mul_of_one_lt_left (mul_pos ((inv_pos.mpr H.bp).trans_le hzx) H.bp) (one_lt_pow₀ hgt1 (by decide))
              _ = V.valuation (u E x) ^ 2 * V.valuation (z E - z x) * b := (mul_assoc _ _ _).symm
          exact h1.ne' hm
        have hfw : V.valuation (force u w E x) ≤ b := by
          rw [force, map_mul, map_pow, hwx]
          exact (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hu_le) H.bp.le).trans_eq (one_mul b)
        have hfz : V.valuation (force u z E x) < a := by
          have hmul := force_z_mul_w_eq (V := V) H.E hEx; rw [hwx] at hmul
          have hle : V.valuation (force u z E x) ≤ b⁻¹ := by rw [vg_le_inv' H.bp, hmul]; exact hu_le
          exact hle.trans_lt (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
        exact ⟨hu_le, hfw, hfz⟩
      -- Helper: bound U's zNet_z < a given G with G < d^3 * b and G < a^2 * b^3 * d!
      have hU_zNet_lt_a : ∀ G : V.ValueGroup, b ≤ G → G < d ^ 3 * b → G < a ^ 2 * (b ^ 3 * d) →
          (∀ E ∈ ({E₁, E₂} : Finset I), ∀ x ∈ U, V.valuation (force u w x E) ≤ G) →
          V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) < a ∧
          V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) < a ∧
          V.valuation (CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂) < a := by
        intro G hbG hGd hGa hbd
        have hU_w_le : ∀ (p q : I), U = {p, q, 5} → p ≠ q → p ≠ 5 → q ≠ 5 →
            V.valuation (m (1 / 4) q * force u w p q + m (1 / 4) 5 * force u w p 5) ≤ G := by
          intro p q hU' hpq hp5 hq5
          have hpU : p ∈ U := by rw [hU']; simp
          have hpF : p ≠ F := by simpa using hU_sub_C hpU
          have htot := H.E.right.2 p
          have hsum : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U] at hsum
          have hUs : ∑ l ∈ U, m (1 / 4) l * force u w p l = m (1 / 4) q * force u w p q + m (1 / 4) 5 * force u w p 5 := by
            rw [hU', Finset.sum_insert (by simp [hpq, hp5]), Finset.sum_pair hq5]; simp [force]
          have hrew : m (1 / 4) q * force u w p q + m (1 / 4) 5 * force u w p 5 =
              w p - ∑ l ∈ Uᶜ, m (1 / 4) l * force u w p l := by linear_combination hsum - hUs
          rw [hrew]; apply V.valuation.map_sub_le ((gw p).trans hbG)
          apply V.valuation.map_sum_le; intro l hl
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hlF : l = F
          · rw [hlF]
            have hmul := force_w_mul_z_eq (V := V) H.E hpF
            rw [V.valuation.map_sub_swap, B5.hz_gap p hpF, H.E.symm p F] at hmul
            have hu_le : V.valuation (u F p) ≤ 1 := by
              by_cases hpl0 : p = l₀
              · exact (hpl0 ▸ hul₀).le
              · exact (huF_oth p hpF hpl0).le
            have hle_ainv : V.valuation (force u w p F) ≤ a⁻¹ := by rw [vg_le_inv' H.ap, hmul]; exact hu_le
            exact hle_ainv.trans ((lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le).le.trans hbG)
          · have hlE : l ∈ ({E₁, E₂} : Finset I) := hS_eq ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, Finset.mem_compl.mp hl⟩
            exact hbd l hlE p hpU
        have hmid_bd := Six.Midpoint.midpoint_zNet_bound H.E H.hv hmid.1 hmid.2.1 hmid.2.2.1
          hu_U.1 hu_U.2.1 hu_U.2.2
          (hw_sep p₁ hp1U p₂ hp2U hmid.1) (hw_sep p₁ hp1U 5 h5U hmid.2.1) (hw_sep p₂ hp2U 5 h5U hmid.2.2.1)
          hmid.2.2.2.1 hGd
          (hU_w_le p₁ p₂ hU_eq hmid.1 hmid.2.1 hmid.2.2.1)
          (by
            have h := hU_w_le p₂ p₁ (by rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm) hmid.1.symm hmid.2.2.1 hmid.2.1
            rwa [show CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ = m (1 / 4) p₁ * force u w p₂ p₁ + m (1 / 4) 5 * force u w p₂ 5 by unfold CancellingTriple.zNet; ring])
        have hlt_a : ∀ r : V.ValueGroup, r ^ 2 * (b ^ 3 * d) ≤ G → r < a := fun r hr => by
          have hsq : r ^ 2 < a ^ 2 := lt_of_mul_lt_mul_right (hr.trans_lt hGa) (mul_pos (pow_pos H.bp 3) hdp).le
          exact (pow_lt_pow_iff_left₀ zero_le H.ap.le (by decide : 2 ≠ 0)).mp hsq
        exact ⟨hlt_a _ hmid_bd.1, hlt_a _ hmid_bd.2.1, hlt_a _ hmid_bd.2.2⟩
      -- Helper: if V(zNet_z U) < a at ALL 3 of U, then EVERY x ∈ U needs a W-match in {E₁, E₂, F};
      -- in particular l₀ ∈ U (else all 3 of U match only {E₁, E₂}, pigeonhole!) and l₀ matches ONLY F, killed by k5_F_link_z_row_kill!
      have hkill_of_zNet_lt :
          V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) < a →
          V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) < a →
          V.valuation (CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂) < a → False := by
        intro hz1 hz2 hz5
        have hneed_match : ∀ x ∈ U, V.valuation (w x - w E₁) < b ∨ V.valuation (w x - w E₂) < b ∨ x = l₀ := by
          intro x hxU
          by_contra hnone; push Not at hnone
          obtain ⟨h1, h2, hxl0⟩ := hnone
          have hw1 : V.valuation (w E₁ - w x) = b := by rw [V.valuation.map_sub_swap]; exact (V.valuation.map_sub_le (gw x) (gw E₁)).antisymm h1
          have hw2 : V.valuation (w E₂ - w x) = b := by rw [V.valuation.map_sub_swap]; exact (V.valuation.map_sub_le (gw x) (gw E₂)).antisymm h2
          have hxF : x ≠ F := by simpa using hU_sub_C hxU
          have hzx_lt : V.valuation (z x) < a := by
            have htot := H.E.left.2 x
            have hsum : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← hsum, ← Finset.sum_add_sum_compl U]
            have hU_lt : V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < a := by
              have hxU' : x ∈ ({p₁, p₂, 5} : Finset I) := hU_eq ▸ hxU
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxU'
              rcases hxU' with hx | hx | hx
              · rw [hx]
                have h : ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 := by
                  rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]
                rw [h]; exact hz1
              · rw [hx]
                have h : ∑ l ∈ U, m (1 / 4) l * force u z p₂ l = CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁ := by
                  rw [show U = {p₂, 5, p₁} by
                    rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                    Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
                  simp [CancellingTriple.zNet, force]
                rw [h]; exact hz2
              · rw [hx]
                have h : ∑ l ∈ U, m (1 / 4) l * force u z 5 l = CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂ := by
                  rw [show U = {5, p₁, p₂} by
                    rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                    Finset.sum_insert (by simp [hmid.2.1.symm, hmid.2.2.1.symm]), Finset.sum_pair hmid.1]
                  simp [CancellingTriple.zNet, force]
                rw [h]; exact hz5
            apply V.valuation.map_add_lt hU_lt
            apply smallSum H.ap; intro l hl
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlF : l = F
            · rw [hlF, force, map_mul, map_pow, H.E.symm x F, V.valuation.map_sub_swap, B5.hz_gap x hxF]
              exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (huF_oth x hxF hxl0) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
            · have hlE : l ∈ ({E₁, E₂} : Finset I) := hS_eq ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, Finset.mem_compl.mp hl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlE
              rcases hlE with hlE | hlE
              · rw [hlE, force_flip H.E V E₁ x]; exact (hE_w_le_of_sep E₁ (by simp) x hxU hw1).2.2
              · rw [hlE, force_flip H.E V E₂ x]; exact (hE_w_le_of_sep E₂ (by simp) x hxU hw2).2.2
          exact hzx_lt.ne (B5.hz_in x hxF)
        -- Each of E₁, E₂ can match AT MOST ONE x ∈ U (by hw_sep on U)!
        have huniq_E : ∀ E : I, ∀ x ∈ U, ∀ y ∈ U, V.valuation (w x - w E) < b → V.valuation (w y - w E) < b → x = y := by
          intro E x hx y hy h1 h2; by_contra hne
          have : V.valuation (w x - w y) < b := by
            rw [show w x - w y = (w x - w E) - (w y - w E) by ring]; exact V.valuation.map_sub_lt h1 h2
          exact this.ne (hw_sep x hx y hy hne)
        -- Therefore l₀ ∈ U (3 elements of U need matches among {E₁, E₂, l₀}!), AND l₀ cannot match E₁ or E₂ (else N0.card ≥ 2)!
        have hl0_in_U : l₀ ∈ U := by
          by_contra hnot
          have h1 : V.valuation (w p₁ - w E₁) < b ∨ V.valuation (w p₁ - w E₂) < b :=
            (hneed_match p₁ hp1U).imp_right fun h => h.resolve_right (fun e => hnot (e ▸ hp1U))
          have h2 : V.valuation (w p₂ - w E₁) < b ∨ V.valuation (w p₂ - w E₂) < b :=
            (hneed_match p₂ hp2U).imp_right fun h => h.resolve_right (fun e => hnot (e ▸ hp2U))
          have h5 : V.valuation (w 5 - w E₁) < b ∨ V.valuation (w 5 - w E₂) < b :=
            (hneed_match 5 h5U).imp_right fun h => h.resolve_right (fun e => hnot (e ▸ h5U))
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h5 with h5 | h5
          · exact hmid.1 (huniq_E E₁ p₁ hp1U p₂ hp2U h1 h2)
          · exact hmid.1 (huniq_E E₁ p₁ hp1U p₂ hp2U h1 h2)
          · exact hmid.2.1 (huniq_E E₁ p₁ hp1U 5 h5U h1 h5)
          · exact hmid.2.2.1 (huniq_E E₂ p₂ hp2U 5 h5U h2 h5)
          · exact hmid.2.2.1 (huniq_E E₁ p₂ hp2U 5 h5U h2 h5)
          · exact hmid.2.1 (huniq_E E₂ p₁ hp1U 5 h5U h1 h5)
          · exact hmid.1 (huniq_E E₂ p₁ hp1U p₂ hp2U h1 h2)
          · exact hmid.1 (huniq_E E₂ p₁ hp1U p₂ hp2U h1 h2)
        have hwl0 : V.valuation (w l₀) < b := (Finset.mem_filter.mp (show l₀ ∈ N0 by rw [hN0_eq]; simp)).2
        have hw_l0_E1 : V.valuation (w E₁ - w l₀) = b := by
          have hE1_b : V.valuation (w E₁) = b := (gw E₁).antisymm (not_lt.mp fun hlt => by
            have hmem : E₁ ∈ N0 := Finset.mem_filter.mpr ⟨by simpa using hE1F, hlt⟩
            rw [hN0_eq, Finset.mem_singleton] at hmem; exact hE1U (hmem ▸ hl0_in_U))
          exact (V.valuation.map_sub_eq_of_lt_left (hwl0.trans_eq hE1_b.symm)).trans hE1_b
        have hw_l0_E2 : V.valuation (w E₂ - w l₀) = b := by
          have hE2_b : V.valuation (w E₂) = b := (gw E₂).antisymm (not_lt.mp fun hlt => by
            have hmem : E₂ ∈ N0 := Finset.mem_filter.mpr ⟨by simpa using hE2F, hlt⟩
            rw [hN0_eq, Finset.mem_singleton] at hmem; exact hE2U (hmem ▸ hl0_in_U))
          exact (V.valuation.map_sub_eq_of_lt_left (hwl0.trans_eq hE2_b.symm)).trans hE2_b
        have hfE1 : V.valuation (force u z l₀ E₁) < a := by
          rw [force_flip H.E V E₁ l₀]; exact (hE_w_le_of_sep E₁ (by simp) l₀ hl0_in_U hw_l0_E1).2.2
        have hfE2 : V.valuation (force u z l₀ E₂) < a := by
          rw [force_flip H.E V E₂ l₀]; exact (hE_w_le_of_sep E₂ (by simp) l₀ hl0_in_U hw_l0_E2).2.2
        have hE1p1 : E₁ ≠ p₁ := fun e => hE1U (e ▸ hp1U)
        have hE1p2 : E₁ ≠ p₂ := fun e => hE1U (e ▸ hp2U)
        have hE15 : E₁ ≠ 5 := fun e => hE1U (e ▸ h5U)
        have hE2p1 : E₂ ≠ p₁ := fun e => hE2U (e ▸ hp1U)
        have hE2p2 : E₂ ≠ p₂ := fun e => hE2U (e ▸ hp2U)
        have hE25 : E₂ ≠ 5 := fun e => hE2U (e ▸ h5U)
        rw [hU_eq] at hl0_in_U; simp only [Finset.mem_insert, Finset.mem_singleton] at hl0_in_U
        rcases hl0_in_U with hl0 | hl0 | hl0
        · rw [hl0] at hl₀F hfE1 hfE2 huF_oth
          exact k5_F_link_z_row_kill H B5 hl₀F hC_eq hmid.1 hmid.2.1 hE1p1.symm hE2p1.symm
            hmid.2.2.1 hE1p2.symm hE2p2.symm hE15.symm hE25.symm hE12 huF_oth hz1 hfE1 hfE2
        · rw [hl0] at hl₀F hfE1 hfE2 huF_oth
          exact k5_F_link_z_row_kill H B5 hl₀F (by
            rw [hC_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
            hmid.2.2.1 hmid.1.symm hE1p2.symm hE2p2.symm hmid.2.1.symm hE15.symm hE25.symm hE1p1.symm hE2p1.symm hE12
            huF_oth hz2 hfE1 hfE2
        · rw [hl0] at hl₀F hfE1 hfE2 huF_oth
          exact k5_F_link_z_row_kill H B5 hl₀F (by
            rw [hC_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
            hmid.2.1.symm hmid.2.2.1.symm hE15.symm hE25.symm hmid.1 hE1p1.symm hE2p1.symm hE1p2.symm hE2p2.symm hE12
            huF_oth hz5 hfE1 hfE2
      -- Now prove ALL w-forces from {E₁, E₂} to U are ≤ G (with G = b, OR if exception, G = L^3 * b with L^9 ≤ a * b)!
      by_cases hall_b : ∀ E ∈ ({E₁, E₂} : Finset I), ∀ x ∈ U, V.valuation (force u w x E) ≤ b
      · have hGa : b < a ^ 2 * (b ^ 3 * d) := by
          have h1 : 1 < (a * b) ^ 2 * d := (one_lt_pow₀ H.large (by decide : 2 ≠ 0)).trans_le (le_mul_of_one_le_right zero_le hd1.le)
          calc b < ((a * b) ^ 2 * d) * b := lt_mul_of_one_lt_left H.bp h1
            _ = a ^ 2 * (b ^ 3 * d) := by rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm]
        have ⟨hz1, hz2, hz5⟩ := hU_zNet_lt_a b le_rfl (lt_mul_of_one_lt_left H.bp (one_lt_pow₀ hd1 (by decide : 3 ≠ 0))) hGa hall_b
        exact hkill_of_zNet_lt hz1 hz2 hz5
      · -- Some E ∈ {E₁, E₂} has V(force u w E x) > b for some x ∈ U!
        push Not at hall_b
        obtain ⟨Ea, hEa_in, xa, hxaU, hbig_w⟩ := hall_b
        rw [force_flip H.E.swap V Ea xa] at hbig_w
        -- So Ea duplicates xa in w!
        have hwa : V.valuation (w Ea - w xa) < b := by
          by_contra hne
          have heq : V.valuation (w Ea - w xa) = b := (V.valuation.map_sub_le (gw Ea) (gw xa)).antisymm (not_lt.mp hne)
          exact hbig_w.not_ge (hE_w_le_of_sep Ea hEa_in xa hxaU heq).2.1
        -- Let Eb be the other extra; from Ea's w-row, V(force u w Ea Eb) = V(force u w Ea xa) > b,
        -- AND Eb must duplicate some xb ∈ U with xb ≠ xa (by k5_extras_no_common_dup)!
        obtain ⟨Eb, hEb_in, hEaEb, hE_pair⟩ : ∃ Eb ∈ ({E₁, E₂} : Finset I), Ea ≠ Eb ∧ ({E₁, E₂} : Finset I) = {Ea, Eb} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hEa_in
          rcases hEa_in with rfl | rfl
          · exact ⟨E₂, by simp, hE12, rfl⟩
          · exact ⟨E₁, by simp, hE12.symm, by rw [Finset.pair_comm]⟩
        have hEaF : Ea ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEa_in; rcases hEa_in with rfl | rfl <;> assumption
        have hEbF : Eb ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEb_in; rcases hEb_in with rfl | rfl <;> assumption
        have hEaU : Ea ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEa_in; rcases hEa_in with rfl | rfl <;> assumption
        have hEbU : Eb ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hEb_in; rcases hEb_in with rfl | rfl <;> assumption
        have hfw_ab_eq : V.valuation (force u w Ea Eb) = V.valuation (force u w Ea xa) := by
          set M1 := V.valuation (force u w Ea xa)
          have hrem : V.valuation (m (1 / 4) xa * force u w Ea xa + m (1 / 4) Eb * force u w Ea Eb) < M1 := by
            have htot := H.E.right.2 Ea
            have hsum : ∑ l : I, m (1 / 4) l * force u w Ea l = w Ea := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            have hsplit : m (1 / 4) xa * force u w Ea xa + m (1 / 4) Eb * force u w Ea Eb =
                w Ea - ∑ l ∈ Finset.univ \ {xa, Eb}, m (1 / 4) l * force u w Ea l := by
              have hsub : ({xa, Eb} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_sdiff hsub, Finset.sum_pair (show xa ≠ Eb from fun e => hEbU (e ▸ hxaU))] at hsum
              linear_combination hsum
            rw [hsplit]; apply V.valuation.map_sub_lt ((gw Ea).trans_lt hbig_w)
            apply smallSum (H.bp.trans hbig_w); intro l hl
            have hl_not : l ≠ xa ∧ l ≠ Eb := by simpa [not_or] using (Finset.mem_sdiff.mp hl).2
            by_cases hlEa : l = Ea
            · rw [hlEa]; simp [force, H.bp.trans hbig_w]
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlF : l = F
            · rw [hlF]
              have hmul := force_w_mul_z_eq (V := V) H.E hEaF
              rw [V.valuation.map_sub_swap, B5.hz_gap Ea hEaF, H.E.symm Ea F] at hmul
              have hu_le : V.valuation (u F Ea) ≤ 1 := by
                by_cases he : Ea = l₀
                · exact (he ▸ hul₀).le
                · exact (huF_oth Ea hEaF he).le
              have hle : V.valuation (force u w Ea F) ≤ a⁻¹ := by rw [vg_le_inv' H.ap, hmul]; exact hu_le
              exact hle.trans_lt ((lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le).trans hbig_w)
            · have hlU : l ∈ U := by
                by_contra hnot
                have hlS : l ∈ ({Ea, Eb} : Finset I) := (hS_eq.trans hE_pair) ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, hnot⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hlS
                exact hlS.elim hlEa hl_not.2
              have hw_l : V.valuation (w Ea - w l) = b := by
                rw [show w Ea - w l = (w Ea - w xa) + (w xa - w l) by ring]
                have hgap := hw_sep xa hxaU l hlU hl_not.1.symm
                exact (V.valuation.map_add_eq_of_lt_right (hwa.trans_eq hgap.symm)).trans hgap
              exact (hE_w_le_of_sep Ea hEa_in l hlU hw_l).2.1.trans_lt hbig_w
          by_contra hne
          rcases lt_or_gt_of_ne hne with lt | gt
          · have heq := V.valuation.map_add_eq_of_lt_left
              (x := m (1 / 4) xa * force u w Ea xa) (y := m (1 / 4) Eb * force u w Ea Eb)
              (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact lt)
            rw [heq, map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
          · have heq := V.valuation.map_add_eq_of_lt_right
              (x := m (1 / 4) xa * force u w Ea xa) (y := m (1 / 4) Eb * force u w Ea Eb)
              (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact gt)
            rw [heq, map_mul, mval H.hv H.hm, one_mul] at hrem; exact gt.not_gt hrem
        -- From Eb's w-row: Eb MUST duplicate some xb ∈ U (with xb ≠ xa), so V(w Ea - w Eb) = b and L := V(u Ea Eb) > 1!
        have hex_xb : ∃ xb ∈ U, V.valuation (w Eb - w xb) < b := by
          by_contra! hall
          have hbig_b : b < V.valuation (force u w Eb Ea) := by rwa [force_flip H.E.swap V Ea Eb, hfw_ab_eq]
          have hrem : V.valuation (m (1 / 4) Ea * force u w Eb Ea) < V.valuation (force u w Eb Ea) := by
            have hsplit : m (1 / 4) Ea * force u w Eb Ea =
                w Eb - ∑ l ∈ Finset.univ.erase Ea, m (1 / 4) l * force u w Eb l := by
              have hsum : ∑ l : I, m (1 / 4) l * force u w Eb l = w Eb := by
                rw [← H.E.right.2 Eb]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Ea)] at hsum; linear_combination hsum
            rw [hsplit]; apply V.valuation.map_sub_lt ((gw Eb).trans_lt hbig_b)
            apply smallSum (H.bp.trans hbig_b); intro l hl
            have hlEa : l ≠ Ea := (Finset.mem_erase.mp hl).1
            by_cases hlEb : l = Eb
            · rw [hlEb, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hbig_b
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlF : l = F
            · rw [hlF]
              have hmul := force_w_mul_z_eq (V := V) H.E hEbF
              rw [V.valuation.map_sub_swap, B5.hz_gap Eb hEbF, H.E.symm Eb F] at hmul
              have hu_le : V.valuation (u F Eb) ≤ 1 := by
                by_cases he : Eb = l₀
                · exact (he ▸ hul₀).le
                · exact (huF_oth Eb hEbF he).le
              have hle : V.valuation (force u w Eb F) ≤ a⁻¹ := by rw [vg_le_inv' H.ap, hmul]; exact hu_le
              exact hle.trans_lt ((lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le).trans hbig_b)
            · have hlU : l ∈ U := by
                by_contra hnot
                have hlS : l ∈ ({Ea, Eb} : Finset I) := (hS_eq.trans hE_pair) ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, hnot⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hlS; exact hlS.elim hlEa hlEb
              have hw_l : V.valuation (w Eb - w l) = b := (V.valuation.map_sub_le (gw Eb) (gw l)).antisymm (hall l hlU)
              exact (hE_w_le_of_sep Eb hEb_in l hlU hw_l).2.1.trans_lt hbig_b
          rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
        obtain ⟨xb, hxbU, hwb⟩ := hex_xb
        have hxab : xa ≠ xb := fun e => by
          subst e
          have h1 : V.valuation (w E₁ - w xa) < b ∧ V.valuation (w E₂ - w xa) < b := by
            have h1_in : E₁ ∈ ({Ea, Eb} : Finset I) := hE_pair ▸ by simp
            have h2_in : E₂ ∈ ({Ea, Eb} : Finset I) := hE_pair ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
            exact ⟨by rcases h1_in with rfl | rfl <;> assumption, by rcases h2_in with rfl | rfl <;> assumption⟩
          exact k5_extras_no_common_dup H gw B5 hN0_le2 hmid hC_eq hE12 (hU_eq ▸ hE1U) (hU_eq ▸ hE2U)
            (fun p hp q hq pq => hw_sep p (hU_eq.symm ▸ hp) q (hU_eq.symm ▸ hq) pq) (hU_eq ▸ hxaU) h1.1 h1.2
        have hwab : V.valuation (w Ea - w Eb) = b := by
          have hgap := hw_sep xa hxaU xb hxbU hxab
          rw [show w Ea - w Eb = ((w Ea - w xa) - (w Eb - w xb)) + (w xa - w xb) by ring]
          exact (V.valuation.map_add_eq_of_lt_right ((V.valuation.map_sub_lt hwa hwb).trans_eq hgap.symm)).trans hgap
        set L := V.valuation (u Ea Eb)
        have hL3b : V.valuation (force u w Ea xa) = L ^ 3 * b := by
          rw [← hfw_ab_eq, force, map_mul, map_pow, hwab]
        have hL_gt1 : 1 < L := by
          have hlt : 1 ^ 3 * b < L ^ 3 * b := by rw [one_pow, one_mul, ← hL3b]; exact hbig_w
          exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (lt_of_mul_lt_mul_right hlt H.bp.le)
        -- From Ea's z-row: L^9 / b ≤ V(force u z Ea xa) ≤ a => L^9 ≤ a * b!
        have hL9_le : L ^ 9 ≤ a * b := by
          have hEa_xa : Ea ≠ xa := fun e => hEaU (e ▸ hxaU)
          have hj := hE_z_far Ea hEa_in xa hxaU
          have hfw_mul := force_w_mul_z_eq (V := V) H.E hEa_xa
          have hu_eq : V.valuation (u Ea xa) = L ^ 3 * b * V.valuation (z Ea - z xa) := by
            rw [← hfw_mul, hL3b]
          have hfz_ge : L ^ 9 / b ≤ V.valuation (force u z Ea xa) := by
            rw [force, map_mul, map_pow, hu_eq, mul_pow, mul_pow, ← pow_mul, div_le_iff₀ H.bp]
            calc L ^ 9 = L ^ 9 * (b⁻¹ * b) ^ 4 := by rw [inv_mul_cancel₀ H.bp.ne', one_pow, mul_one]
              _ = L ^ 9 * b ^ 3 * (b⁻¹) ^ 4 * b := by
                    rw [mul_pow, pow_succ b 3]; simp only [mul_comm, mul_left_comm, mul_assoc]
              _ ≤ L ^ 9 * b ^ 3 * V.valuation (z Ea - z xa) ^ 4 * b :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr H.bp).le hj 4) zero_le) H.bp.le
              _ = L ^ 9 * b ^ 3 * V.valuation (z Ea - z xa) ^ 3 * V.valuation (z Ea - z xa) * b := by
                    rw [pow_succ (V.valuation (z Ea - z xa)) 3]; simp only [mul_assoc]
          by_contra! hgt_ab
          have hgt_a : a < L ^ 9 / b := (lt_div_iff₀ H.bp).mpr hgt_ab
          have hfz_big : a < V.valuation (force u z Ea xa) := hgt_a.trans_le hfz_ge
          have hrem : V.valuation (m (1 / 4) xa * force u z Ea xa) < V.valuation (force u z Ea xa) := by
            have hsplit : m (1 / 4) xa * force u z Ea xa =
                z Ea - ∑ l ∈ Finset.univ.erase xa, m (1 / 4) l * force u z Ea l := by
              have hsum : ∑ l : I, m (1 / 4) l * force u z Ea l = z Ea := by
                rw [← H.E.left.2 Ea]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xa)] at hsum; linear_combination hsum
            rw [hsplit]; apply V.valuation.map_sub_lt ((B5.hz_in Ea hEaF).trans_lt hfz_big)
            apply smallSum (H.ap.trans hfz_big); intro l hl
            have hlxa : l ≠ xa := (Finset.mem_erase.mp hl).1
            by_cases hlEa : l = Ea
            · rw [hlEa, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.ap.trans hfz_big
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlF : l = F
            · rw [hlF, force, map_mul, map_pow, H.E.symm Ea F, V.valuation.map_sub_swap, B5.hz_gap Ea hEaF]
              have hu_le : V.valuation (u F Ea) ≤ 1 := by
                by_cases he : Ea = l₀
                · exact (he ▸ hul₀).le
                · exact (huF_oth Ea hEaF he).le
              exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hu_le) H.ap.le).trans_eq (one_mul a)).trans_lt hfz_big
            by_cases hlEb : l = Eb
            · rw [hlEb]
              have hmul := force_z_mul_w_eq (V := V) H.E hEaEb; rw [hwab] at hmul
              have hfz_Eb : V.valuation (force u z Ea Eb) = L / b := by rw [eq_div_iff H.bp.ne', hmul]
              rw [hfz_Eb]
              have hL_lt9 : L < L ^ 9 := by
                calc L = L ^ 1 := (pow_one L).symm
                  _ < L ^ 9 := pow_lt_pow_right₀ hL_gt1 (by decide : 1 < 9)
              exact (div_lt_div_of_pos_right hL_lt9 H.bp).trans_le hfz_ge
            · have hlU : l ∈ U := by
                by_contra hnot
                have hlS : l ∈ ({Ea, Eb} : Finset I) := (hS_eq.trans hE_pair) ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, hnot⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hlS; exact hlS.elim hlEa hlEb
              have hw_l : V.valuation (w Ea - w l) = b := by
                rw [show w Ea - w l = (w Ea - w xa) + (w xa - w l) by ring]
                have hgap := hw_sep xa hxaU l hlU hlxa.symm
                exact (V.valuation.map_add_eq_of_lt_right (hwa.trans_eq hgap.symm)).trans hgap
              exact (hE_w_le_of_sep Ea hEa_in l hlU hw_l).2.2.trans hfz_big
          rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
        -- Therefore G := L^3 * b bounds ALL w-forces from {Ea, Eb} to U, with G < d^3 * b and G < a^2 * b^3 * d!
        have hL_lt_d : L < d := by
          have h1 : L ^ 9 < d ^ 9 := by
            calc L ^ 9 ≤ a * b := hL9_le
              _ ≤ d := M.large
              _ = d ^ 1 := (pow_one d).symm
              _ < d ^ 9 := pow_lt_pow_right₀ hd1 (by decide : 1 < 9)
          exact (pow_lt_pow_iff_left₀ zero_le hdp.le (by decide : 9 ≠ 0)).mp h1
        have hG_lt_d : L ^ 3 * b < d ^ 3 * b :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hL_lt_d zero_le (by decide : 3 ≠ 0)) H.bp
        have hG_lt_a : L ^ 3 * b < a ^ 2 * (b ^ 3 * d) := by
          have h1 : L ^ 3 < (a * b) ^ 2 * d := by
            calc L ^ 3 < L ^ 9 := pow_lt_pow_right₀ hL_gt1 (by decide : 3 < 9)
              _ ≤ a * b := hL9_le
              _ ≤ (a * b) ^ 2 := le_self_pow₀ H.large.le (by decide : 2 ≠ 0)
              _ ≤ (a * b) ^ 2 * d := le_mul_of_one_le_right zero_le hd1.le
          calc L ^ 3 * b < ((a * b) ^ 2 * d) * b := mul_lt_mul_of_pos_right h1 H.bp
            _ = a ^ 2 * (b ^ 3 * d) := by rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm]
        have hbd_all : ∀ E ∈ ({E₁, E₂} : Finset I), ∀ x ∈ U, V.valuation (force u w x E) ≤ L ^ 3 * b := by
          intro E hE x hx
          rw [force_flip H.E.swap V E x]
          have hE' : E ∈ ({Ea, Eb} : Finset I) := hE_pair ▸ hE
          simp only [Finset.mem_insert, Finset.mem_singleton] at hE'
          rcases hE' with hE_eq | hE_eq
          · rw [hE_eq]
            by_cases hxx : x = xa
            · rw [hxx, hL3b]
            · have hw_x : V.valuation (w Ea - w x) = b := by
                rw [show w Ea - w x = (w Ea - w xa) + (w xa - w x) by ring]
                have hgap := hw_sep xa hxaU x hx (Ne.symm hxx)
                exact (V.valuation.map_add_eq_of_lt_right (hwa.trans_eq hgap.symm)).trans hgap
              exact (hE_w_le_of_sep Ea hEa_in x hx hw_x).2.1.trans hbig_w.le |>.trans_eq hL3b
          · rw [hE_eq]
            by_cases hxx : x = xb
            · rw [hxx]
              -- From Eb's w-row: V(force u w Eb xb) = V(force u w Eb Ea) = L^3 * b!
              by_contra! hgt
              have hrem : V.valuation (m (1 / 4) xb * force u w Eb xb) < V.valuation (force u w Eb xb) := by
                have hsplit : m (1 / 4) xb * force u w Eb xb =
                    w Eb - ∑ l ∈ Finset.univ.erase xb, m (1 / 4) l * force u w Eb l := by
                  have hsum : ∑ l : I, m (1 / 4) l * force u w Eb l = w Eb := by
                    rw [← H.E.right.2 Eb]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xb)] at hsum; linear_combination hsum
                rw [hsplit]
                have hgt_b : b < V.valuation (force u w Eb xb) := (hL3b ▸ hbig_w).trans hgt
                apply V.valuation.map_sub_lt ((gw Eb).trans_lt hgt_b)
                apply smallSum (H.bp.trans hgt_b); intro l hl
                have hlxb : l ≠ xb := (Finset.mem_erase.mp hl).1
                by_cases hlEb : l = Eb
                · rw [hlEb, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hgt_b
                rw [map_mul, mval H.hv H.hm, one_mul]
                by_cases hlF : l = F
                · rw [hlF]
                  have hmul := force_w_mul_z_eq (V := V) H.E hEbF
                  rw [V.valuation.map_sub_swap, B5.hz_gap Eb hEbF, H.E.symm Eb F] at hmul
                  have hu_le : V.valuation (u F Eb) ≤ 1 := by
                    by_cases he : Eb = l₀
                    · exact (he ▸ hul₀).le
                    · exact (huF_oth Eb hEbF he).le
                  have hle : V.valuation (force u w Eb F) ≤ a⁻¹ := by rw [vg_le_inv' H.ap, hmul]; exact hu_le
                  exact hle.trans_lt ((lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le).trans hgt_b)
                by_cases hlEa : l = Ea
                · rw [hlEa, force_flip H.E.swap V Ea Eb, hfw_ab_eq, hL3b]; exact hgt
                · have hlU : l ∈ U := by
                    by_contra hnot
                    have hlS : l ∈ ({Ea, Eb} : Finset I) := (hS_eq.trans hE_pair) ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, hnot⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hlS; exact hlS.elim hlEa hlEb
                  have hw_l : V.valuation (w Eb - w l) = b := by
                    rw [show w Eb - w l = (w Eb - w xb) + (w xb - w l) by ring]
                    have hgap := hw_sep xb hxbU l hlU hlxb.symm
                    exact (V.valuation.map_add_eq_of_lt_right (hwb.trans_eq hgap.symm)).trans hgap
                  exact (hE_w_le_of_sep Eb hEb_in l hlU hw_l).2.1.trans_lt hgt_b
              rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
            · have hw_x : V.valuation (w Eb - w x) = b := by
                rw [show w Eb - w x = (w Eb - w xb) + (w xb - w x) by ring]
                have hgap := hw_sep xb hxbU x hx (Ne.symm hxx)
                exact (V.valuation.map_add_eq_of_lt_right (hwb.trans_eq hgap.symm)).trans hgap
              exact (hE_w_le_of_sep Eb hEb_in x hx hw_x).2.1.trans hbig_w.le |>.trans_eq hL3b
        have ⟨hz1, hz2, hz5⟩ := hU_zNet_lt_a (L ^ 3 * b) (hL3b ▸ hbig_w.le) hG_lt_d hG_lt_a hbd_all
        exact hkill_of_zNet_lt hz1 hz2 hz5
    · -- 1-far case: E₁ far, E₂ close!
      push Not at hf2
      exact hkill_1far E₂ E₁ (by rw [Finset.pair_comm]) hf2 hf1
  · push Not at hf1
    by_cases hf2 : b⁻¹ ≤ V.valuation (z E₂ - z 5)
    · -- 1-far case: E₂ far, E₁ close!
      exact hkill_1far E₁ E₂ rfl hf1 hf2
    · -- 0-far case: both E₁, E₂ close (< b⁻¹)!
      push Not at hf2
      have hE_lt : V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < 1 := by
        apply k5_main_potential_small H gw B5 le_rfl
        · intro l hlF
          by_cases hlU : l ∈ U
          · exact (hU.close hlU h5U).trans_lt hδ_lt_binv
          · have hlS : l ∈ ({E₁, E₂} : Finset I) := hS_eq ▸ Finset.mem_sdiff.mpr ⟨by simpa using hlF, hlU⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hlS
            rcases hlS with rfl | rfl <;> assumption
        · intro l hlF
          by_cases hll0 : l = l₀
          · exact (hll0 ▸ hul₀).le
          · exact (huF_oth l hlF hll0).le
      exact k5_single_link_kill H hc strict B5 hl₀F hE_lt huF_oth

/-! ### Part 3: Combined `k = 5` closure theorems -/

/-- Complete closure of `k = 5` in the main `z`-class at `μ = 1/4` (duplicate active cell). -/
theorem midpoint_k5_cell_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {i₁ j₁ F p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U) (hU4 : 4 ≤ U.card)
    (hT_sub_U : ({p₁, p₂, 5} : Finset I) ⊆ U)
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (he₀ : V.valuation (w p₁ - w 5) = V.valuation (w p₁ - w p₂) ∧
           V.valuation (w p₂ - w 5) = V.valuation (w p₁ - w p₂) ∧
           V.valuation (w p₁ - w p₂) < b) : False := by
  by_cases h3 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card = 3
  · exact k5_n3_cell_impossible H hc strict gw h5_real M B5 h3 hU hU4 hT_sub_U hmid he₀
  · have hle2 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card ≤ 2 := by
      have := B5.hN0_le; omega
    exact k5_n12_cell_impossible H hc strict gw M B5 hle2 hU hU4 hT_sub_U hmid he₀

/-- Complete closure of `k = 5` in the main `z`-class at `μ = 1/4` (vertical midpoint triangle). -/
theorem midpoint_k5_vertical_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {i₁ j₁ F p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U) (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b) : False := by
  by_cases h3 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card = 3
  · exact k5_n3_vertical_impossible H hc strict gw h5_real M B5 h3 hU hU_eq hmid hw_sep
  · have hle2 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card ≤ 2 := by
      have := B5.hN0_le; omega
    exact k5_n12_vertical_impossible H hc strict gw M B5 hle2 hU hU_eq hmid hw_sep

end
end Six.Radial
#print axioms Six.Radial.midpoint_k5_cell_impossible
#print axioms Six.Radial.midpoint_k5_vertical_impossible

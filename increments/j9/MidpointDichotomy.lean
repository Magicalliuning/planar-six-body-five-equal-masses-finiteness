import MidpointActive
import LightGtQuarterTriples
import GlobalBoth
import UnequalCrossing
/-! Close the entire exceptional midpoint-mass branch `μ = 1/4` (Jandhyala Part IV, §§20–26):
combining `MidpointActive` (§22 active-group classification), `MidpointSection23B` (§23 `k = 5`
+ §26 real-point closure), `MidpointSection24` (§24 `k = 4`), `MidpointSection25` (§25 `k = 3`),
`LightLargeActive` + `MidpointTriples.zero_large_active_quarter_impossible` (`|U| ≥ 4`), and
`LightGtQuarterTriples.noncollinear_no_all_size_three_active_groups` (all size-3 non-midpoint
active triples).

Main export:
* `Six.Radial.quarter_finite : (distanceSet (1 / 4)).Finite`. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b d : V.ValueGroup}

private lemma fintype_card_ID : Fintype.card I = 6 := by decide

/-- No active vertical midpoint triangle `U = {p₁, p₂, 5}` can exist at `μ = 1/4`
(dispatched by main `z`-class size `k ∈ {3, 4, 5}` to §§23, 24, 25). -/
private lemma quarter_active_midpoint_triple_impossible {i₁ j₁ p₁ p₂ : I} {U : Finset I}
    (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (hU : ActiveGroup V z w b (delta d b) U) (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂) : False := by
  have hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b :=
    fun _ hx _ hy hxy => midpoint_no_duplicate_in_active M H hc strict gz gw h5_real hU hx hy hxy
  have h5U : (5 : I) ∈ U := by rw [hU_eq]; simp
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
  have hδa : delta d b < a := delta_lt_a H M.large
  set C_z : Finset I := Finset.univ.filter fun l => V.valuation (z l - z 5) < a
  have hU_sub_Cz : U ⊆ C_z := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU.close hx h5U).trans_lt hδa⟩
  have hCz_ge3 : 3 ≤ C_z.card := hU_card ▸ Finset.card_le_card hU_sub_Cz
  have hCz_le5 : C_z.card ≤ 5 := by
    -- Reuse the standard 5-body bound: if C_z = univ, centering contradicts H.attains!
    by_contra! hgt
    have hCz_univ : C_z = Finset.univ := Finset.eq_univ_of_card C_z (by
      have hle : C_z.card ≤ 6 := (Finset.card_le_univ C_z).trans_eq fintype_card_ID
      rw [fintype_card_ID]; omega)
    obtain ⟨c₀, hc₀⟩ := H.attains
    have hall : ∀ t : I, V.valuation (z t - z c₀) < a := fun t => by
      have ht := (Finset.mem_filter.mp (hCz_univ.symm ▸ Finset.mem_univ t)).2
      have hc0 := (Finset.mem_filter.mp (hCz_univ.symm ▸ Finset.mem_univ c₀)).2
      rw [V.valuation.map_sub_swap] at hc0
      simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt ht hc0
    have hM_pos : 0 < ∑ t : I, mass (1 / 4) t :=
      Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) Finset.univ_nonempty
    have hM_val : V.valuation (∑ t : I, m (1 / 4) t) = 1 := by
      rw [show ∑ t : I, m (1 / 4) t = realK (∑ t : I, mass (1 / 4) t) by
        rw [map_sum]; exact Finset.sum_congr rfl fun t _ => real_mass (1 / 4) t]
      exact const_unit H.hv _ (Complex.ofReal_ne_zero.mpr hM_pos.ne')
    have heq : (∑ t : I, m (1 / 4) t) * z c₀ = -(∑ t : I, m (1 / 4) t * (z t - z c₀)) := by
      have : ∑ t : I, m (1 / 4) t * (z t - z c₀) = (∑ t : I, m (1 / 4) t * z t) - (∑ t : I, m (1 / 4) t) * z c₀ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [this, H.E.left.1, zero_sub, neg_neg]
    have hval := congrArg V.valuation heq
    rw [map_mul, hM_val, one_mul, hc₀.1, V.valuation.map_neg] at hval
    have hsm : V.valuation (∑ t : I, m (1 / 4) t * (z t - z c₀)) < a :=
      smallSum H.ap fun t _ => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hall t
    exact hsm.ne hval.symm
  have hcases : C_z.card = 3 ∨ C_z.card = 4 ∨ C_z.card = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · -- k = 3 (§25): U = C_z → midpoint_k3_vertical_impossible!
    have hU_eq_Cz : U = C_z := Finset.eq_of_subset_of_card_le hU_sub_Cz (by omega)
    have hU_full : ∀ O : I, O ∉ U → V.valuation (z O - z 5) = a := fun O hO =>
      (V.valuation.map_sub_le (gz O) (gz 5)).antisymm (le_of_not_gt fun hlt =>
        hO (hU_eq_Cz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    exact midpoint_k3_vertical_impossible H hc strict gz gw M hU_eq hmid hw_sep hU hU_full
  · -- k = 4 (§24): C_z = insert B U → midpoint_k4_vertical_impossible!
    have hdiff1 : (C_z \ U).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hU_sub_Cz; omega
    obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hB_mem : B ∈ C_z \ U := by rw [hB_eq]; simp
    have hBC : B ∈ C_z := (Finset.mem_sdiff.mp hB_mem).1
    have hBU : B ∉ U := (Finset.mem_sdiff.mp hB_mem).2
    have hC_eq : C_z = insert B U := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hBC, hU_sub_Cz⟩)
      rw [Finset.card_insert_of_notMem hBU, hU_card, h4]
    have hCzc2 : C_zᶜ.card = 2 := by
      have := Finset.card_add_card_compl C_z; rw [fintype_card_ID, h4] at this; omega
    obtain ⟨J, K_o, hJK, hCzc⟩ := Finset.card_eq_two.mp hCzc2
    have hB4 : K4Basic c u z w V a b C_z J K_o :=
      ⟨hU_sub_Cz h5U, hJK, hCzc, fun x hx => (Finset.mem_filter.mp hx).2,
       (V.valuation.map_sub_le (gz J) (gz 5)).antisymm (le_of_not_gt fun hlt =>
         (Finset.mem_compl.mp (hCzc ▸ by simp : J ∈ C_zᶜ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)),
       (V.valuation.map_sub_le (gz K_o) (gz 5)).antisymm (le_of_not_gt fun hlt =>
         (Finset.mem_compl.mp (hCzc ▸ by simp : K_o ∈ C_zᶜ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))⟩
    exact midpoint_k4_vertical_impossible H hc strict gz gw M hB4 hU hU_eq hmid hw_sep hBU hC_eq
  · -- k = 5 (§23 + §26): C_z = {F}ᶜ → midpoint_k5_vertical_impossible!
    have hCzc1 : C_zᶜ.card = 1 := by
      have := Finset.card_add_card_compl C_z; rw [fintype_card_ID, h5] at this; omega
    obtain ⟨F, hF_eq⟩ := Finset.card_eq_one.mp hCzc1
    have hF_notC : F ∉ C_z := Finset.mem_compl.mp (hF_eq ▸ by simp)
    have hF5 : F ≠ 5 := fun e => hF_notC (e ▸ hU_sub_Cz h5U)
    have hclass : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < a := fun l hlF => by
      have hlC : l ∈ C_z := by
        by_contra hnot
        have : l ∈ C_zᶜ := Finset.mem_compl.mpr hnot
        rw [hF_eq, Finset.mem_singleton] at this; exact hlF this
      exact (Finset.mem_filter.mp hlC).2
    have hB5 := mkK5Basic H gz gw hF5 hclass
    exact midpoint_k5_vertical_impossible H hc strict gw h5_real M hB5 hU hU_eq hmid hw_sep

/-- No large active group (`|U| ≥ 4`) can exist at `μ = 1/4`. -/
private lemma quarter_large_active_impossible {i₁ j₁ : I} {U : Finset I}
    (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (M : Major V u z w a b d Finset.univ i₁ j₁)
    (hU : ActiveGroup V z w b (delta d b) U) (hU4 : 4 ≤ U.card) : False := by
  have hneU : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀⟩ := hneU
  have hδa : delta d b < a := delta_lt_a H M.large
  have hw_sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b :=
    fun _ hp _ hq pq => midpoint_no_duplicate_in_active M H hc strict gz gw h5_real hU hp hq pq
  rcases lt_or_eq_of_le (gz r₀) with hlt_r | heq
  · have hU_low : ∀ p ∈ U, V.valuation (z p) < a := fun p hp => by
      have h1 : V.valuation (z p - z r₀) < a := (hU.close hp hr₀).trans_lt hδa
      rw [show z p = (z p - z r₀) + z r₀ by ring]
      exact V.valuation.map_add_lt h1 hlt_r
    exact zero_large_active_quarter_impossible H gw hU4 hw_sep hU_low
  · have hU_top : ∀ p ∈ U, V.valuation (z p) = a := fun p hp => by
      have h1 : V.valuation (z p - z r₀) < V.valuation (z r₀) :=
        ((hU.close hp hr₀).trans_lt hδa).trans_eq heq.symm
      rw [show z p = (z p - z r₀) + z r₀ by ring]
      exact (V.valuation.map_add_eq_of_lt_right h1).trans heq
    exact light_large_active_group_impossible (by norm_num) (by norm_num) hc strict H gz gw M.large
      hU4 hr₀ (fun _ hp _ hq => hU.close hp hq) hw_sep hU_top
      (fun _ hq _ => (hU.out_gt hr₀ hq).trans_eq (V.valuation.map_sub_swap ..))

/-- Given a `Major` crossing in a global window at `μ = 1/4`, derive `False`. -/
private lemma quarter_major_impossible {i₁ j₁ : I}
    (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (M : Major V u z w a b d Finset.univ i₁ j₁) : False := by
  have h5_swap : w 5 * z 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ w 5 * z 5 = constC (h : ℂ) := fun hm => by
    rw [mul_comm] at hm ⊢; exact h5_real hm
  have hM'_of : ∀ {U : Finset I}, ActiveGroup V w z a (delta d a) U →
      ∃ p q, Major V u w z b a d Finset.univ p q := fun hU => by
    obtain ⟨p, hp, q, hq, hz⟩ := hU.2
    exact ⟨p, q, M.swap_of_cross H hz (hU.close hp hq)⟩
  rcases midpoint_active_size_split M H hc strict gz gw h5_real with
      ⟨U, hU, hU4⟩ | ⟨U, hU, hU4⟩ | ⟨hsz, hsw⟩
  · exact quarter_large_active_impossible H hc strict gz gw h5_real M hU hU4
  · obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
    exact quarter_large_active_impossible H.swap hc strict gw gz h5_swap M' hU hU4
  · -- All active groups in both orientations have size 3; none can be a midpoint triple!
    have hno_mid_z : ∀ {U : Finset I}, ActiveGroup V z w b (delta d b) U →
        ∀ {i j k : I}, U = {i, j, k} →
        ¬∃ x y : I, ({i, j, k} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V z w x y := by
      intro U hU i j k hcard ⟨x, y, hxy, hmid⟩
      exact quarter_active_midpoint_triple_impossible H hc strict gz gw h5_real M hU (hcard.trans hxy) hmid
    have hno_mid_w : ∀ {U : Finset I}, ActiveGroup V w z a (delta d a) U →
        ∀ {i j k : I}, U = {i, j, k} →
        ¬∃ x y : I, ({i, j, k} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V w z x y := by
      intro U hU i j k hcard ⟨x, y, hxy, hmid⟩
      obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
      exact quarter_active_midpoint_triple_impossible H.swap hc strict gw gz h5_swap M' hU (hcard.trans hxy) hmid
    -- Build NoncollinearActiveCtx (1/4) and dispatch directly to LightGtQuarterTriples!
    have ctx : NoncollinearActiveCtx (1 / 4) c u z w V a b d :=
      ⟨fun hU hp hq pq => midpoint_no_duplicate_in_active M H hc strict gz gw h5_real hU hp hq pq,
       fun hU hp hq pq => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
         exact midpoint_no_duplicate_in_active M' H.swap hc strict gw gz h5_swap hU hp hq pq,
       fun hU => midpoint_active_card_ge_three M H hc strict gz gw h5_real hU,
       fun hU => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
         exact midpoint_active_card_ge_three M' H.swap hc strict gw gz h5_swap hU,
       fun hU₁ hU₂ hp₁ hp₂ hlt => midpoint_single_active_per_z_fibre M H hc strict gz gw h5_real hU₁ hU₂ hp₁ hp₂ hlt,
       fun hU₁ hU₂ hp₁ hp₂ hlt => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU₁
         exact midpoint_single_active_per_z_fibre M' H.swap hc strict gw gz h5_swap hU₁ hU₂ hp₁ hp₂ hlt,
       fun hU hcard hij hik hjk => midpoint_active_cancelling_triple M H hc strict gz gw h5_real hU hcard hij hik hjk,
       fun hU hcard hij hik hjk => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
         exact midpoint_active_cancelling_triple M' H.swap hc strict gw gz h5_swap hU hcard hij hik hjk,
       fun hU hcard hij hik hjk =>
         (midpoint_active_cancelling_triple M H hc strict gz gw h5_real hU hcard hij hik hjk).quarter_noncancel_of_not_midpoint
           (hno_mid_z hU hcard),
       fun hU hcard hij hik hjk => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
         exact (midpoint_active_cancelling_triple M' H.swap hc strict gw gz h5_swap hU hcard hij hik hjk).quarter_noncancel_of_not_midpoint
           (hno_mid_w hU hcard),
       fun hU hcard hij hik hjk =>
         (midpoint_active_cancelling_triple M H hc strict gz gw h5_real hU hcard hij hik hjk).quarter_noncollinear_of_not_midpoint
           (hno_mid_z hU hcard),
       fun hU hcard hij hik hjk => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
         exact (midpoint_active_cancelling_triple M' H.swap hc strict gw gz h5_swap hU hcard hij hik hjk).quarter_noncollinear_of_not_midpoint
           (hno_mid_w hU hcard),
       fun hU hcard hij hik hjk =>
         (midpoint_active_cancelling_triple M H hc strict gz gw h5_real hU hcard hij hik hjk).quarter_triple_z_forces_prop_of_not_midpoint
           (hno_mid_z hU hcard),
       fun hU hcard hij hik hjk => by
         obtain ⟨p₀, q₀, M'⟩ := hM'_of hU
         exact (midpoint_active_cancelling_triple M' H.swap hc strict gw gz h5_swap hU hcard hij hik hjk).quarter_triple_z_forces_prop_of_not_midpoint
           (hno_mid_w hU hcard)⟩
    exact noncollinear_no_all_size_three_active_groups H strict (by norm_num) gz gw M ctx hsz hsw

/-- Main theorem for the exceptional midpoint mass `μ = 1/4`:
the set `distanceSet (1 / 4)` of labelled squared-distance vectors of normalised planar
6-body central configurations with masses `(1, 1, 1, 1, 1, 1/4)` is finite. -/
theorem quarter_finite : (distanceSet (1 / 4)).Finite := by
  by_contra hi
  have hinf : (distanceSet (1 / 4)).Infinite := hi
  obtain ⟨q, z, w, u, V, a, b, F, _, H, h5, _, _, D⟩ :=
    unequal_crossing (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≠ 1) hinf
  obtain ⟨gz, gw⟩ := window_global_both F H h5
  have h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ) := fun hm =>
    ⟨‖q 5‖ ^ 2, sq_nonneg _, h5.resolve_left (fun hn => hn hm)⟩
  have h5_swap : w 5 * z 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ w 5 * z 5 = constC (h : ℂ) := fun hm => by
    rw [mul_comm] at hm ⊢; exact h5_real hm
  obtain ⟨i₁, j₁, d, hM⟩ := global_major_exists H gz gw D
  rcases hM with M | M
  · exact quarter_major_impossible H F.positive F.lower gz gw h5_real M
  · exact quarter_major_impossible H.swap F.positive F.lower gw gz h5_swap M

end
end Six.Radial
#print axioms Six.Radial.quarter_finite

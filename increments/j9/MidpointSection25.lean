import MidpointSection23A
/-! Part IV (§25) at `μ = 1/4`: closing the three-element main `z`-class (`k = 3`),
where the vertical active midpoint triangle `U = {p₁, p₂, 5}` IS the entire main `z`-class
`C_z = U`, and its complement `Uᶜ = {J₁, J₂, J₃}` consists of three ordinary outsiders.

Main export:
* `midpoint_k3_vertical_impossible` : full closure of §25 (`k = 3`). -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b d : V.ValueGroup}

private lemma realK_val5 (hv : underC V) {r : ℝ} (hr : r ≠ 0) :
    V.valuation (realK r) = 1 :=
  const_unit hv (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)

private lemma vg_le_inv5 {x y : V.ValueGroup} (hy : 0 < y) : x ≤ y⁻¹ ↔ x * y ≤ 1 :=
  ⟨fun h => (mul_le_mul_of_nonneg_right h hy.le).trans_eq (inv_mul_cancel₀ hy.ne'),
   fun h => le_of_mul_le_mul_right (h.trans_eq (inv_mul_cancel₀ hy.ne').symm) hy⟩

private lemma vg_lt_inv5 {x y : V.ValueGroup} (hy : 0 < y) : x < y⁻¹ ↔ x * y < 1 :=
  ⟨fun h => (mul_lt_mul_of_pos_right h hy).trans_eq (inv_mul_cancel₀ hy.ne'),
   fun h => lt_of_mul_lt_mul_right (h.trans_eq (inv_mul_cancel₀ hy.ne').symm) hy.le⟩

private lemma sum_force_antisymm (E : Equations (1 / 4) c u z w) (hv : underC V) (S : Finset I)
    (hord : ∀ x ∈ S, m (1 / 4) x = 1) :
    ∑ x ∈ S, ∑ y ∈ S, m (1 / 4) y * force u w x y = 0 := by
  have h1 : ∑ x ∈ S, ∑ y ∈ S, m (1 / 4) y * force u w x y =
      ∑ x ∈ S, ∑ y ∈ S, force u w x y :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => by rw [hord y hy, one_mul]
  rw [h1]
  have hflip : ∀ x y : I, force u w y x = -force u w x y := fun x y => by
    unfold force; rw [E.symm y x]; ring
  have hneg : (∑ x ∈ S, ∑ y ∈ S, force u w x y) = -(∑ x ∈ S, ∑ y ∈ S, force u w x y) := by
    calc ∑ x ∈ S, ∑ y ∈ S, force u w x y
        = ∑ y ∈ S, ∑ x ∈ S, force u w x y := Finset.sum_comm
      _ = ∑ y ∈ S, ∑ x ∈ S, (-force u w y x) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hflip x y, neg_neg]
      _ = -(∑ y ∈ S, ∑ x ∈ S, force u w y x) := by simp only [Finset.sum_neg_distrib]
  have h2 : (2 : K) * (∑ x ∈ S, ∑ y ∈ S, force u w x y) = 0 := by linear_combination hneg
  have h2ne : (2 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_two hv).symm)
  exact (mul_eq_zero.mp h2).resolve_left h2ne

private lemma mass_one_of_ne5 {x : I} (hx : x ≠ 5) : m (1 / 4) x = 1 := by
  rw [← real_mass (1 / 4) x]; unfold mass
  have : x.val < 5 := by have := x.isLt; have hne : x.val ≠ 5 := fun h => hx (Fin.ext h); omega
  simp [this]

private lemma mass_five_quarter : m (1 / 4) 5 = realK (1 / 4) := by
  rw [← real_mass (1 / 4) 5]; simp [mass]

private lemma norm_le_one_of_cube_le_one {r : ℂ} (h : ‖r ^ 3‖ ≤ 1) : ‖r‖ ≤ 1 := by
  rw [norm_pow] at h
  by_contra hgt
  push Not at hgt
  have h1 : (1 : ℝ) < ‖r‖ ^ 3 := one_lt_pow₀ hgt (by decide : 3 ≠ 0)
  linarith

private lemma force_w_val_of_z_eq (E : Equations (1 / 4) c u z w) {x y : I} (hxy : x ≠ y)
    (hz : V.valuation (z x - z y) = a) (ha : 0 < a) :
    V.valuation (force u w x y) = V.valuation (u x y) / a := by
  have h : V.valuation (force u w x y) * V.valuation (z x - z y) = V.valuation (u x y) :=
    force_w_mul_z_eq E hxy
  rw [hz] at h
  exact eq_div_of_mul_eq ha.ne' h

private lemma force_z_val_of_w_eq (E : Equations (1 / 4) c u z w) {x y : I} (hxy : x ≠ y)
    (hw : V.valuation (w x - w y) = b) (hb : 0 < b) :
    V.valuation (force u z x y) = V.valuation (u x y) / b := by
  have h : V.valuation (force u z x y) * V.valuation (w x - w y) = V.valuation (u x y) :=
    force_z_mul_w_eq E hxy
  rw [hw] at h
  exact eq_div_of_mul_eq hb.ne' h

/-! ### Main Theorem: §25 (`k = 3`, vertical midpoint triangle as whole main `z`-class) -/

set_option maxHeartbeats 2400000 in
/-- Full closure of §25 (`k = 3` at `μ = 1/4`):
a vertical active midpoint triangle `U = {p₁, p₂, 5}` cannot be the entire main `z`-class. -/
theorem midpoint_k3_vertical_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + 1 / 4)) ^ 3 < (5 + 1 / 4) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    {i₁ j₁ p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    {U : Finset I} (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b)
    (hU : ActiveGroup V z w b (delta d b) U)
    (hU_full : ∀ O : I, O ∉ U → V.valuation (z O - z 5) = a) : False := by
  -- 0. Basic scales and cardinalities
  have hd1 : 1 < d := H.large.trans_le M.large
  have hdp : 0 < d := zero_lt_one.trans hd1
  have hδp : 0 < delta d b := delta_pos hdp H.bp
  have hδa : delta d b < a := delta_lt_a H M.large
  have h5U : (5 : I) ∈ U := by rw [hU_eq]; simp
  have hp1U : p₁ ∈ U := by rw [hU_eq]; simp
  have hp2U : p₂ ∈ U := by rw [hU_eq]; simp
  have hmp1 : m (1 / 4) p₁ = 1 := mass_one_of_ne5 hmid.2.1
  have hmp2 : m (1 / 4) p₂ = 1 := mass_one_of_ne5 hmid.2.2.1
  have hm5 : m (1 / 4) 5 = realK (1 / 4) := mass_five_quarter
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
  have hUc_card : Uᶜ.card = 3 := by
    have h6 : (Finset.univ : Finset I).card = 6 := by decide
    have := Finset.card_compl U; rw [hU_card] at this
    have hc6 : Fintype.card I = 6 := by decide
    omega
  have hO_ne5 : ∀ O ∈ Uᶜ, O ≠ 5 := fun O hO e => Finset.mem_compl.mp hO (e ▸ h5U)
  have hO_m : ∀ O ∈ Uᶜ, m (1 / 4) O = 1 := fun O hO => mass_one_of_ne5 (hO_ne5 O hO)
  have hz_Ox : ∀ O ∈ Uᶜ, ∀ x ∈ U, V.valuation (z O - z x) = a := fun O hO x hx => by
    have hO5 : V.valuation (z O - z 5) = a := hU_full O (Finset.mem_compl.mp hO)
    have hx5 : V.valuation (z x - z 5) < a := (hU.close hx h5U).trans_lt hδa
    rw [show z O - z x = (z O - z 5) - (z x - z 5) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left (hx5.trans_eq hO5.symm)).trans hO5
  have hz_xO : ∀ x ∈ U, ∀ O ∈ Uᶜ, V.valuation (z x - z O) = a := fun x hx O hO => by
    rw [V.valuation.map_sub_swap]; exact hz_Ox O hO x hx
  have hOx_ne : ∀ O ∈ Uᶜ, ∀ x ∈ U, O ≠ x := fun O hO x hx e => Finset.mem_compl.mp hO (e ▸ hx)
  -- Internal inverse distances in U all equal d
  have hu_U : V.valuation (u p₁ p₂) = d ∧ V.valuation (u p₁ 5) = d ∧ V.valuation (u p₂ 5) = d := by
    have h1 : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (u x y) = d := fun x hx y hy hxy => by
      have hle := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inr (hw_sep x hx y hy hxy))
      have hm := Cancellation.metric H.E V hxy
      rw [hw_sep x hx y hy hxy] at hm
      have hge : d ≤ V.valuation (u x y) := by
        have h1 : 1 ≤ V.valuation (u x y) ^ 2 * delta d b * b := by
          rw [← hm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU.close hx hy) zero_le) H.bp.le
        have h2 : d ^ 2 * (delta d b * b) = 1 := by
          dsimp only [delta]; rw [mul_inv, mul_assoc (d ^ 2)⁻¹, inv_mul_cancel₀ H.bp.ne',
            mul_one, mul_inv_cancel₀ (pow_pos hdp 2).ne']
        have h1' : d ^ 2 * (delta d b * b) ≤ V.valuation (u x y) ^ 2 * (delta d b * b) := by
          rw [h2, ← mul_assoc]; exact h1
        exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
          (le_of_mul_le_mul_right h1' (mul_pos hδp H.bp))
      exact le_antisymm hle hge
    exact ⟨h1 p₁ hp1U p₂ hp2U hmid.1, h1 p₁ hp1U 5 h5U hmid.2.1, h1 p₂ hp2U 5 h5U hmid.2.2.1⟩

  -- 1. Step 1: Bound V(zNet_w(U, p)) ≤ G := max b (d / a), giving V(zNet_z(U, x)) < b⁻¹ (and < a)!
  set G : V.ValueGroup := max b (d / a)
  have hGp : 0 < G := lt_of_lt_of_le H.bp (le_max_left _ _)
  have hG_lt_d3b : G < d ^ 3 * b := by
    apply max_lt
    · exact lt_mul_of_one_lt_left H.bp (one_lt_pow₀ hd1 (by decide : 3 ≠ 0))
    · rw [div_lt_iff₀ H.ap]
      have h1 : 1 < d ^ 2 * (a * b) :=
        (one_lt_pow₀ hd1 (by decide : 2 ≠ 0)).trans (lt_mul_of_one_lt_right (pow_pos hdp 2) H.large)
      have h2 := mul_lt_mul_of_pos_left h1 hdp
      simpa only [mul_one, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h2
  have hG_lt_bd : G < b * d := by
    apply max_lt
    · exact lt_mul_of_one_lt_right H.bp hd1
    · rw [div_lt_iff₀ H.ap]
      have h1 := mul_lt_mul_of_pos_right H.large hdp
      rw [one_mul] at h1
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h1
  -- Key outsider z-row bound: if J ∈ Uᶜ matches q ∈ U in w and every other O ∈ Uᶜ \ {J} has V(w J - w O) = b,
  -- then V(u J q) ≤ d and hence V(force u w J q) ≤ d / a ≤ G!
  have hsingle_match_u_le_d : ∀ J ∈ Uᶜ, ∀ q ∈ U,
      (∀ O ∈ Uᶜ, O ≠ J → V.valuation (w J - w O) = b) →
      V.valuation (w J - w q) < b →
      V.valuation (u J q) ≤ d := by
    intro J hJ q hq hJO hwJq
    by_contra hgt
    push Not at hgt
    have hJq : J ≠ q := hOx_ne J hJ q hq
    have hfq : V.valuation (m (1 / 4) q * force u z J q) = V.valuation (u J q) ^ 3 * a := by
      rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_Ox J hJ q hq]
    have hd3a_lt : d ^ 3 * a < V.valuation (u J q) ^ 3 * a :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hgt zero_le (by decide : 3 ≠ 0)) H.ap
    have ha_lt : a < V.valuation (u J q) ^ 3 * a :=
      (lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hd1 (by decide : 3 ≠ 0))).trans hd3a_lt
    have hdb_lt : d / b < V.valuation (u J q) ^ 3 * a := by
      refine lt_trans ?_ hd3a_lt
      rw [div_lt_iff₀ H.bp]
      have h1 : 1 < d ^ 2 * (a * b) := (one_lt_pow₀ hd1 (by decide : 2 ≠ 0)).trans (lt_mul_of_one_lt_right (pow_pos hdp 2) H.large)
      have h2 := mul_lt_mul_of_pos_left h1 hdp
      simpa only [mul_one, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h2
    have htot := H.E.left.2 J
    have hsum : ∑ l : I, m (1 / 4) l * force u z J l = z J := by
      rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    have hsplit : m (1 / 4) q * force u z J q =
        z J - ∑ l ∈ (Finset.univ.erase q : Finset I), m (1 / 4) l * force u z J l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hsum
      linear_combination hsum
    have hlt : V.valuation (m (1 / 4) q * force u z J q) < V.valuation (u J q) ^ 3 * a := by
      rw [hsplit]
      apply V.valuation.map_sub_lt ((gz J).trans_lt ha_lt)
      apply smallSum (H.ap.trans ha_lt); intro l hl
      have hlq : l ≠ q := (Finset.mem_erase.mp hl).1
      by_cases hlJ : l = J
      · subst hlJ; simp only [force, sub_self, mul_zero, map_zero]; exact H.ap.trans ha_lt
      rw [map_mul, mval H.hv H.hm, one_mul]
      by_cases hlU : l ∈ U
      · have hwl : V.valuation (w J - w l) = b := by
          have hql : V.valuation (w q - w l) = b := hw_sep q hq l hlU hlq.symm
          rw [show w J - w l = (w J - w q) + (w q - w l) by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hwJq.trans_eq hql.symm)).trans hql
        have hu1 : V.valuation (u J l) < 1 := u_lt_one_of_ab_q H (hz_Ox J hJ l hlU) hwl
        rw [force, map_mul, map_pow, hz_Ox J hJ l hlU]
        exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))).trans ha_lt
      · have hlUc : l ∈ Uᶜ := Finset.mem_compl.mpr hlU
        have hwl : V.valuation (w J - w l) = b := hJO l hlUc hlJ
        have hu_le : V.valuation (u J l) ≤ d :=
          M.best J (Finset.mem_univ _) l (Finset.mem_univ _) (.inr hwl)
        rw [force_z_val_of_w_eq H.E (Ne.symm hlJ) hwl H.bp]
        exact (div_le_div_of_nonneg_right hu_le H.bp.le).trans_lt hdb_lt
    exact hlt.ne hfq
  -- Prove V(zNet_w(U, p)) ≤ G for all p ∈ {p₁, p₂} (in fact for any p ∈ U)!
  have hU_ext_w_le : ∀ p ∈ U, V.valuation (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O) ≤ G := by
    intro p hp
    set S_p : Finset I := Uᶜ.filter fun O => V.valuation (w O - w p) < b
    have hSp_sub : S_p ⊆ Uᶜ := Finset.filter_subset _ _
    have hSp_card : S_p.card ≤ 3 := (Finset.card_le_card hSp_sub).trans_eq hUc_card
    have hnon : ∀ O ∈ Uᶜ, O ∉ S_p → V.valuation (force u w p O) < b := fun O hO hnot => by
      have hwO : V.valuation (w p - w O) = b := by
        rw [V.valuation.map_sub_swap]
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hO, (V.valuation.map_sub_le (gw O) (gw p)).lt_of_ne hne⟩)
      have hu1 := u_lt_one_of_ab_q H (hz_xO p hp O hO) hwO
      rw [force, map_mul, map_pow, hwO]
      exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))
    have hcard_cases : S_p.card = 0 ∨ S_p.card = 1 ∨ S_p.card = 2 ∨ S_p.card = 3 := by omega
    rcases hcard_cases with hc0 | hc1 | hc2 | hc3
    · have hS0 : S_p = ∅ := Finset.card_eq_zero.mp hc0
      apply V.valuation.map_sum_le; intro O hO
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact (hnon O hO (by rw [hS0]; simp)).le.trans (le_max_left _ _)
    · obtain ⟨J, hSJ⟩ := Finset.card_eq_one.mp hc1
      have hJ_in : J ∈ S_p := by rw [hSJ]; simp
      have hJ_Uc : J ∈ Uᶜ := (Finset.mem_filter.mp hJ_in).1
      have hwJp : V.valuation (w J - w p) < b := (Finset.mem_filter.mp hJ_in).2
      have hJO : ∀ O ∈ Uᶜ, O ≠ J → V.valuation (w J - w O) = b := fun O hO hOJ => by
        have hOn : O ∉ S_p := by rw [hSJ]; simp [hOJ]
        have hwOp : V.valuation (w O - w p) = b := by
          by_contra hne; exact hOn (Finset.mem_filter.mpr ⟨hO, (V.valuation.map_sub_le (gw O) (gw p)).lt_of_ne hne⟩)
        rw [show w J - w O = (w J - w p) - (w O - w p) by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hwJp.trans_eq hwOp.symm)).trans hwOp
      have hu_le : V.valuation (u J p) ≤ d := hsingle_match_u_le_d J hJ_Uc p hp hJO hwJp
      apply V.valuation.map_sum_le; intro O hO
      rw [map_mul, mval H.hv H.hm, one_mul]
      by_cases hOJ : O = J
      · rw [hOJ, force_w_val_of_z_eq H.E (hOx_ne J hJ_Uc p hp).symm (hz_xO p hp J hJ_Uc) H.ap, H.E.symm p J]
        exact (div_le_div_of_nonneg_right hu_le H.ap.le).trans (le_max_right _ _)
      · exact (hnon O hO (by rw [hSJ]; simp [hOJ])).le.trans (le_max_left _ _)
    · -- S_p.card = 2: sum all O ∈ Uᶜ w-rows!
      have hdiff_card : (Uᶜ \ S_p).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hSp_sub; omega
      obtain ⟨J₃, hJ₃_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hJ₃_mem : J₃ ∈ Uᶜ \ S_p := by rw [hJ₃_eq]; simp
      have hJ₃_Uc : J₃ ∈ Uᶜ := (Finset.mem_sdiff.mp hJ₃_mem).1
      have hJ₃_not : J₃ ∉ S_p := (Finset.mem_sdiff.mp hJ₃_mem).2
      have hwJ₃p : V.valuation (w J₃ - w p) = b := by
        by_contra hne; exact hJ₃_not (Finset.mem_filter.mpr ⟨hJ₃_Uc, (V.valuation.map_sub_le (gw J₃) (gw p)).lt_of_ne hne⟩)
      have hJ₃O : ∀ O ∈ Uᶜ, O ≠ J₃ → V.valuation (w J₃ - w O) = b := fun O hO hOJ₃ => by
        have hOS : O ∈ S_p := by
          by_contra hnot
          have : O ∈ Uᶜ \ S_p := Finset.mem_sdiff.mpr ⟨hO, hnot⟩
          rw [hJ₃_eq, Finset.mem_singleton] at this; exact hOJ₃ this
        have hwOp : V.valuation (w O - w p) < b := (Finset.mem_filter.mp hOS).2
        rw [show w J₃ - w O = (w J₃ - w p) - (w O - w p) by ring]
        exact (V.valuation.map_sub_eq_of_lt_left (hwOp.trans_eq hwJ₃p.symm)).trans hwJ₃p
      -- Sum w-rows over O ∈ Uᶜ: internal Uᶜ×Uᶜ cancels!
      have hsum_w : ∑ O ∈ Uᶜ, w O =
          ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
        have h1 : ∀ O ∈ Uᶜ, w O = (∑ x ∈ U, m (1 / 4) x * force u w O x) +
            (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := fun O _ => by
          have hrow := H.E.right.2 O
          have hs : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
            rw [← hrow]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U] at hs; exact hs.symm
        calc ∑ O ∈ Uᶜ, w O
            = ∑ O ∈ Uᶜ, ((∑ x ∈ U, m (1 / 4) x * force u w O x) +
                (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y)) := Finset.sum_congr rfl h1
          _ = (∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x) +
                (∑ O ∈ Uᶜ, ∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := Finset.sum_add_distrib
          _ = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
              rw [sum_force_antisymm H.E H.hv Uᶜ hO_m, add_zero]
      have hsplit_p : m (1 / 4) p * (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O) =
          -(∑ O ∈ Uᶜ, w O) + ∑ O ∈ Uᶜ, ∑ x ∈ U.erase p, m (1 / 4) x * force u w O x := by
        have hrew : ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x =
            -(m (1 / 4) p * (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O)) +
            ∑ O ∈ Uᶜ, ∑ x ∈ U.erase p, m (1 / 4) x * force u w O x := by
          have hstep : ∀ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x =
              -(m (1 / 4) p * (m (1 / 4) O * force u w p O)) +
              ∑ x ∈ U.erase p, m (1 / 4) x * force u w O x := fun O hO => by
            rw [← Finset.add_sum_erase _ _ hp, hO_m O hO, one_mul]
            congr 1; unfold force; rw [H.E.symm O p]; ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        linear_combination hsum_w + hrew
      have hbd : V.valuation (m (1 / 4) p * (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O)) ≤ G := by
        rw [hsplit_p]
        apply V.valuation.map_add_le
        · rw [V.valuation.map_neg]
          exact (V.valuation.map_sum_le fun O _ => gw O).trans (le_max_left _ _)
        · apply V.valuation.map_sum_le; intro O hO
          apply V.valuation.map_sum_le; intro x hx
          have ⟨hxp, hxU⟩ := Finset.mem_erase.mp hx
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hOJ₃ : O = J₃
          · rw [hOJ₃]
            by_cases hwJ₃x : V.valuation (w J₃ - w x) < b
            · have hu_le := hsingle_match_u_le_d J₃ hJ₃_Uc x hxU hJ₃O hwJ₃x
              rw [force_w_val_of_z_eq H.E (hOx_ne J₃ hJ₃_Uc x hxU) (hz_Ox J₃ hJ₃_Uc x hxU) H.ap]
              exact (div_le_div_of_nonneg_right hu_le H.ap.le).trans (le_max_right _ _)
            · have hweq : V.valuation (w J₃ - w x) = b :=
                (V.valuation.map_sub_le (gw J₃) (gw x)).eq_of_not_lt hwJ₃x
              have hu1 := u_lt_one_of_ab_q H (hz_Ox J₃ hJ₃_Uc x hxU) hweq
              rw [force, map_mul, map_pow, hweq]
              exact (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))).le.trans (le_max_left _ _)
          · have hOS : O ∈ S_p := by
              by_contra hnot
              have : O ∈ Uᶜ \ S_p := Finset.mem_sdiff.mpr ⟨hO, hnot⟩
              rw [hJ₃_eq, Finset.mem_singleton] at this; exact hOJ₃ this
            have hwOp : V.valuation (w O - w p) < b := (Finset.mem_filter.mp hOS).2
            have hwpx : V.valuation (w p - w x) = b := hw_sep p hp x hxU hxp.symm
            have hwOx : V.valuation (w O - w x) = b := by
              rw [show w O - w x = (w O - w p) + (w p - w x) by ring]
              exact (V.valuation.map_add_eq_of_lt_right (hwOp.trans_eq hwpx.symm)).trans hwpx
            have hu1 := u_lt_one_of_ab_q H (hz_Ox O hO x hxU) hwOx
            rw [force, map_mul, map_pow, hwOx]
            exact (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))).le.trans (le_max_left _ _)
      rwa [map_mul, mval H.hv H.hm, one_mul] at hbd
    · -- S_p.card = 3: S_p = Uᶜ, sum all O ∈ Uᶜ w-rows!
      have hS_eq : S_p = Uᶜ := Finset.eq_of_subset_of_card_le hSp_sub (by rw [hc3, hUc_card])
      have hsum_w : ∑ O ∈ Uᶜ, w O =
          ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
        have h1 : ∀ O ∈ Uᶜ, w O = (∑ x ∈ U, m (1 / 4) x * force u w O x) +
            (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := fun O _ => by
          have hrow := H.E.right.2 O
          have hs : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
            rw [← hrow]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U] at hs; exact hs.symm
        calc ∑ O ∈ Uᶜ, w O
            = ∑ O ∈ Uᶜ, ((∑ x ∈ U, m (1 / 4) x * force u w O x) +
                (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y)) := Finset.sum_congr rfl h1
          _ = (∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x) +
                (∑ O ∈ Uᶜ, ∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := Finset.sum_add_distrib
          _ = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
              rw [sum_force_antisymm H.E H.hv Uᶜ hO_m, add_zero]
      have hsplit_p : m (1 / 4) p * (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O) =
          -(∑ O ∈ Uᶜ, w O) + ∑ O ∈ Uᶜ, ∑ x ∈ U.erase p, m (1 / 4) x * force u w O x := by
        have hrew : ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x =
            -(m (1 / 4) p * (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O)) +
            ∑ O ∈ Uᶜ, ∑ x ∈ U.erase p, m (1 / 4) x * force u w O x := by
          have hstep : ∀ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x =
              -(m (1 / 4) p * (m (1 / 4) O * force u w p O)) +
              ∑ x ∈ U.erase p, m (1 / 4) x * force u w O x := fun O hO => by
            rw [← Finset.add_sum_erase _ _ hp, hO_m O hO, one_mul]
            congr 1; unfold force; rw [H.E.symm O p]; ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        linear_combination hsum_w + hrew
      have hbd : V.valuation (m (1 / 4) p * (∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O)) ≤ G := by
        rw [hsplit_p]
        apply V.valuation.map_add_le
        · rw [V.valuation.map_neg]
          exact (V.valuation.map_sum_le fun O _ => gw O).trans (le_max_left _ _)
        · apply V.valuation.map_sum_le; intro O hO
          apply V.valuation.map_sum_le; intro x hx
          have ⟨hxp, hxU⟩ := Finset.mem_erase.mp hx
          rw [map_mul, mval H.hv H.hm, one_mul]
          have hO_Sp : O ∈ S_p := by rwa [hS_eq]
          have hwOp : V.valuation (w O - w p) < b := (Finset.mem_filter.mp hO_Sp).2
          have hwpx : V.valuation (w p - w x) = b := hw_sep p hp x hxU hxp.symm
          have hwOx : V.valuation (w O - w x) = b := by
            rw [show w O - w x = (w O - w p) + (w p - w x) by ring]
            exact (V.valuation.map_add_eq_of_lt_right (hwOp.trans_eq hwpx.symm)).trans hwpx
          have hu1 := u_lt_one_of_ab_q H (hz_Ox O hO x hxU) hwOx
          rw [force, map_mul, map_pow, hwOx]
          exact (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))).le.trans (le_max_left _ _)
      rwa [map_mul, mval H.hv H.hm, one_mul] at hbd
  -- Hence V(zNet_w(U, p₁)) ≤ G and V(zNet_w(U, p₂)) ≤ G, giving V(zNet_z(U, x)) < b⁻¹ (and < a) for all x ∈ U!
  have hzNet_w_le : V.valuation (CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5) ≤ G ∧
      V.valuation (CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ G := by
    have hfor : ∀ p ∈ U, V.valuation (∑ q ∈ U, m (1 / 4) q * force u w p q) ≤ G := fun p hp => by
      have htot := H.E.right.2 p
      have hs : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl U] at hs
      have hrew : ∑ q ∈ U, m (1 / 4) q * force u w p q = w p - ∑ O ∈ Uᶜ, m (1 / 4) O * force u w p O := by
        linear_combination hs
      rw [hrew]; exact V.valuation.map_sub_le ((gw p).trans (le_max_left _ _)) (hU_ext_w_le p hp)
    have h1 : CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5 = ∑ q ∈ U, m (1 / 4) q * force u w p₁ q := by
      rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]
      unfold CancellingTriple.zNet force; simp
    have h2 : CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ = ∑ q ∈ U, m (1 / 4) q * force u w p₂ q := by
      rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]
      unfold CancellingTriple.zNet force; simp; ring
    exact ⟨h1 ▸ hfor p₁ hp1U, h2 ▸ hfor p₂ hp2U⟩
  have hmid_bd := midpoint_zNet_bound H.E H.hv hmid.1 hmid.2.1 hmid.2.2.1
    hu_U.1 hu_U.2.1 hu_U.2.2
    (hw_sep p₁ hp1U p₂ hp2U hmid.1) (hw_sep p₁ hp1U 5 h5U hmid.2.1) (hw_sep p₂ hp2U 5 h5U hmid.2.2.1)
    hmid.2.2.2.1 hG_lt_d3b hzNet_w_le.1 hzNet_w_le.2
  have hU_zNet_lt_binv : ∀ x ∈ U, V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < b⁻¹ := by
    have hfrom : ∀ {t : K}, V.valuation t ^ 2 * (b ^ 3 * d) ≤ G → V.valuation t < b⁻¹ := fun {t} ht => by
      have hsq : V.valuation t ^ 2 * (b ^ 3 * d) < (b⁻¹) ^ 2 * (b ^ 3 * d) := by
        refine (ht.trans_lt hG_lt_bd).trans_eq ?_
        rw [inv_pow, pow_succ b 2, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ (pow_pos H.bp 2).ne', one_mul]
      have hsq2 : V.valuation t ^ 2 < (b⁻¹) ^ 2 :=
        lt_of_mul_lt_mul_right hsq (mul_pos (pow_pos H.bp 3) hdp).le
      exact (pow_lt_pow_iff_left₀ zero_le (inv_pos.mpr H.bp).le (by decide : 2 ≠ 0)).mp hsq2
    intro x hx
    rw [hU_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hx2 | hx5
    · rw [hx1]
      have heq : ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 := by
        rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]
        unfold CancellingTriple.zNet force; simp
      rw [heq]; exact hfrom hmid_bd.1
    · rw [hx2]
      have heq : ∑ l ∈ U, m (1 / 4) l * force u z p₂ l = CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁ := by
        rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]
        unfold CancellingTriple.zNet force; simp; ring
      rw [heq]; exact hfrom hmid_bd.2.1
    · rw [hx5]
      have heq : ∑ l ∈ U, m (1 / 4) l * force u z 5 l = CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂ := by
        rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]
        unfold CancellingTriple.zNet force; simp
      rw [heq]; exact hfrom hmid_bd.2.2
  have hbinv_lt_a : b⁻¹ < a := by
    rw [inv_lt_iff_one_lt_mul₀ H.bp]; exact H.large
  have hU_zNet_lt_a : ∀ x ∈ U, V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < a :=
    fun x hx => (hU_zNet_lt_binv x hx).trans hbinv_lt_a
  -- Section energy on U is < 1 by translated w-work at w 5!
  have hE_UU_lt : V.valuation (sectionEnergy (1 / 4) u U U) < 1 := by
    have hwork := work_sum H.E.swap U (w 5)
    rw [hwork, map_mul, val_two H.hv, one_mul]
    apply smallSum zero_lt_one; intro x hx
    rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
    by_cases hx5 : x = 5
    · subst hx5; simp [sub_self]
    · have hwx : V.valuation (w x - w 5) = b := hw_sep x hx 5 h5U hx5
      rw [hwx]
      exact (mul_lt_mul_of_pos_left (hU_zNet_lt_binv x hx) H.bp).trans_eq (mul_inv_cancel₀ H.bp.ne')
  -- Midpoint identity for U in w: V(w p₁ + w p₂ - 2 * w 5) < b
  have hmid_w_sum : V.valuation (w p₁ + w p₂ - 2 * w 5) < b := by
    have hw12 : V.valuation (w p₁ - w p₂) = b := hw_sep p₁ hp1U p₂ hp2U hmid.1
    have hw12_ne : w p₁ - w p₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12.symm)
    have hL : V.valuation ((w p₁ - w 5) / (w p₁ - w p₂) - constC (1 / 2 : ℂ)) < 1 := hmid.2.2.2.1
    have hc2 : (constC (1 / 2 : ℂ) : K) * 2 = 1 := by
      rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
    have hrew : w p₁ + w p₂ - 2 * w 5 =
        2 * (w p₁ - w p₂) * ((w p₁ - w 5) / (w p₁ - w p₂) - constC (1 / 2 : ℂ)) := by
      have h1 : 2 * (w p₁ - w p₂) * ((w p₁ - w 5) / (w p₁ - w p₂)) = 2 * (w p₁ - w 5) := by
        field_simp [hw12_ne]
      have h2' : 2 * (w p₁ - w p₂) * constC (1 / 2 : ℂ) = w p₁ - w p₂ := by
        calc 2 * (w p₁ - w p₂) * constC (1 / 2 : ℂ)
            = (w p₁ - w p₂) * (constC (1 / 2 : ℂ) * 2) := by ring
          _ = w p₁ - w p₂ := by rw [hc2, mul_one]
      linear_combination -h1 + h2'
    rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hw12]
    exact mul_lt_of_lt_one_right H.bp hL

  -- 2. Main split on C ≠ 0 (V(z 5) = a) vs C = 0 (V(z 5) < a)!
  by_cases hC0 : V.valuation (z 5) < a
  · -- Case 2: C = 0 (V(z 5) < a), body.tex L2522-2552
    have hzU_lt : ∀ x ∈ U, V.valuation (z x) < a := fun x hx => by
      rw [show z x = (z x - z 5) + z 5 by ring]
      exact V.valuation.map_add_lt ((hU.close hx h5U).trans_lt hδa) hC0
    have hzO_eq : ∀ O ∈ Uᶜ, V.valuation (z O) = a := fun O hO => by
      have hO5 := hU_full O (Finset.mem_compl.mp hO)
      rw [show z O = (z O - z 5) + z 5 by ring]
      exact (V.valuation.map_add_eq_of_lt_left (hC0.trans_eq hO5.symm)).trans hO5
    have hz_Uc_sum : V.valuation (∑ O ∈ Uᶜ, z O) < a := by
      have htot := H.E.left.1
      rw [← Finset.sum_add_sum_compl U] at htot
      have hrew : ∑ O ∈ Uᶜ, z O = -(∑ x ∈ U, m (1 / 4) x * z x) := by
        have h1 : ∑ O ∈ Uᶜ, m (1 / 4) O * z O = ∑ O ∈ Uᶜ, z O :=
          Finset.sum_congr rfl fun O hO => by rw [hO_m O hO, one_mul]
        linear_combination htot - h1
      rw [hrew, V.valuation.map_neg]
      apply smallSum H.ap; intro x hx
      rw [map_mul, mval H.hv H.hm, one_mul]; exact hzU_lt x hx
    -- Enumerate Uᶜ = {J₁, J₂, J₃}
    obtain ⟨J₁, J₂, J₃, h12, h13, h23, hUc_eq⟩ := Finset.card_eq_three.mp hUc_card
    have hJ1 : J₁ ∈ Uᶜ := by rw [hUc_eq]; simp
    have hJ2 : J₂ ∈ Uᶜ := by rw [hUc_eq]; simp
    have hJ3 : J₃ ∈ Uᶜ := by rw [hUc_eq]; simp
    have hz_sum3 : V.valuation (z J₁ + z J₂ + z J₃) < a := by
      have hs : ∑ O ∈ Uᶜ, z O = z J₁ + z J₂ + z J₃ := by
        rw [hUc_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
      rwa [hs] at hz_Uc_sum
    -- Moment trace (8): V(z J₁ * w J₁ + z J₂ * w J₂ + z J₃ * w J₃) < a * b
    have h8_sum : V.valuation (z J₁ * w J₁ + z J₂ * w J₂ + z J₃ * w J₃) < a * b := by
      have htot := sum_m_z_w_eq_c H.E
      rw [← Finset.sum_add_sum_compl U] at htot
      have hrew : z J₁ * w J₁ + z J₂ * w J₂ + z J₃ * w J₃ =
          constC (c : ℂ) - ∑ x ∈ U, m (1 / 4) x * z x * w x := by
        have h1 : ∑ O ∈ Uᶜ, m (1 / 4) O * z O * w O = z J₁ * w J₁ + z J₂ * w J₂ + z J₃ * w J₃ := by
          rw [hUc_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
            hO_m J₁ hJ1, hO_m J₂ hJ2, hO_m J₃ hJ3, one_mul, one_mul, one_mul]; ring
        linear_combination htot - h1
      rw [hrew]
      apply V.valuation.map_sub_lt
      · rw [const_unit H.hv (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')]; exact H.large
      · apply smallSum (mul_pos H.ap H.bp); intro x hx
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (mul_le_mul_of_nonneg_left (gw x) zero_le).trans_lt (mul_lt_mul_of_pos_right (hzU_lt x hx) H.bp)
    -- By (8): if two outsider W's coincide, all three coincide!
    have hw_all_or_none :
        (∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, O ≠ O' → V.valuation (w O - w O') = b) ∨
        (∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, V.valuation (w O - w O') < b) := by
      have h2to3 : ∀ A B C : I, Uᶜ = {A, B, C} → A ≠ B → A ≠ C → B ≠ C →
          V.valuation (w A - w B) < b → V.valuation (w C - w A) < b := by
        intro A B C hABC hAB hAC hBC hwAB
        have hA : A ∈ Uᶜ := by rw [hABC]; simp
        have hB : B ∈ Uᶜ := by rw [hABC]; simp
        have hC : C ∈ Uᶜ := by rw [hABC]; simp
        have hzs : V.valuation (z A + z B + z C) < a := by
          have hs : ∑ O ∈ Uᶜ, z O = z A + z B + z C := by
            rw [hABC, Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC]; ring
          rwa [hs] at hz_Uc_sum
        have h8s : V.valuation (z A * w A + z B * w B + z C * w C) < a * b := by
          have h1 : ∑ O ∈ Uᶜ, z O * w O = z J₁ * w J₁ + z J₂ * w J₂ + z J₃ * w J₃ := by
            rw [hUc_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
          have h2 : ∑ O ∈ Uᶜ, z O * w O = z A * w A + z B * w B + z C * w C := by
            rw [hABC, Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC]; ring
          rwa [h1.symm.trans h2] at h8_sum
        have hrew : z C * (w C - w A) =
            (z A * w A + z B * w B + z C * w C) - (z A + z B + z C) * w A - z B * (w B - w A) := by ring
        have hlt : V.valuation (z C * (w C - w A)) < a * b := by
          rw [hrew]
          apply V.valuation.map_sub_lt (V.valuation.map_sub_lt h8s _) _
          · rw [map_mul]
            exact (mul_le_mul_of_nonneg_left (gw A) zero_le).trans_lt (mul_lt_mul_of_pos_right hzs H.bp)
          · rw [map_mul, hzO_eq B hB, V.valuation.map_sub_swap]
            exact mul_lt_mul_of_pos_left hwAB H.ap
        rw [map_mul, hzO_eq C hC] at hlt
        exact lt_of_mul_lt_mul_left hlt H.ap.le
      by_cases hall : ∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, O ≠ O' → V.valuation (w O - w O') = b
      · exact .inl hall
      · right
        push Not at hall
        obtain ⟨A, hA, B, hB, hAB, hne⟩ := hall
        have hwAB : V.valuation (w A - w B) < b := (V.valuation.map_sub_le (gw A) (gw B)).lt_of_ne hne
        have hC_card : ((Uᶜ.erase A).erase B).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩),
            Finset.card_erase_of_mem hA, hUc_card]
        obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp hC_card
        have hC_mem : C ∈ (Uᶜ.erase A).erase B := by rw [hC_eq]; simp
        have hCB : C ≠ B := (Finset.mem_erase.mp hC_mem).1
        have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hC_mem).2).1
        have hC : C ∈ Uᶜ := (Finset.mem_erase.mp (Finset.mem_erase.mp hC_mem).2).2
        have hABC : Uᶜ = {A, B, C} := by
          ext x; constructor
          · intro hx
            by_cases hxA : x = A
            · simp [hxA]
            · by_cases hxB : x = B
              · simp [hxB]
              · have : x ∈ (Uᶜ.erase A).erase B := Finset.mem_erase.mpr ⟨hxB, Finset.mem_erase.mpr ⟨hxA, hx⟩⟩
                rw [hC_eq, Finset.mem_singleton] at this; simp [this]
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        have hwCA : V.valuation (w C - w A) < b := h2to3 A B C hABC hAB hCA.symm hCB.symm hwAB
        have hfromA : ∀ O ∈ Uᶜ, V.valuation (w O - w A) < b := fun O hO => by
          rw [hABC] at hO; simp only [Finset.mem_insert, Finset.mem_singleton] at hO
          rcases hO with rfl | rfl | rfl
          · simp [sub_self, H.bp]
          · rw [V.valuation.map_sub_swap]; exact hwAB
          · exact hwCA
        intro O hO O' hO'
        rw [show w O - w O' = (w O - w A) - (w O' - w A) by ring]
        exact V.valuation.map_sub_lt (hfromA O hO) (hfromA O' hO')
    -- Split Subcase 2a (all 3 W's distinct) vs Subcase 2b (all 3 W's coincide)!
    rcases hw_all_or_none with hw_dist | hw_same
    · -- Subcase 2a: All 3 outsider W's pairwise distinct (body.tex L2523-2527)
      -- Every cross link (x, O) ∈ U × Uᶜ has V(u x O) < 1!
      have hu_cross_lt1 : ∀ x ∈ U, ∀ O ∈ Uᶜ, V.valuation (u x O) < 1 := by
        intro x hx O hO
        by_cases hwxO : V.valuation (w x - w O) = b
        · exact u_lt_one_of_ab_q H (hz_xO x hx O hO) hwxO
        · have hwxO_lt : V.valuation (w x - w O) < b := (V.valuation.map_sub_le (gw x) (gw O)).lt_of_ne hwxO
          have htot := H.E.left.2 x
          have hsum : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U, ← Finset.add_sum_erase _ _ hO, hO_m O hO, one_mul] at hsum
          have hrew : force u z x O = z x - (∑ l ∈ U, m (1 / 4) l * force u z x l) -
              ∑ O' ∈ Uᶜ.erase O, m (1 / 4) O' * force u z x O' := by linear_combination hsum
          have hf_lt : V.valuation (force u z x O) < a := by
            rw [hrew]
            apply V.valuation.map_sub_lt (V.valuation.map_sub_lt (hzU_lt x hx) (hU_zNet_lt_a x hx))
            apply smallSum H.ap; intro O' hO'
            have ⟨hO'O, hO'Uc⟩ := Finset.mem_erase.mp hO'
            rw [map_mul, mval H.hv H.hm, one_mul]
            have hwOO' : V.valuation (w O - w O') = b := hw_dist O hO O' hO'Uc hO'O.symm
            have hwxO' : V.valuation (w x - w O') = b := by
              rw [show w x - w O' = (w x - w O) + (w O - w O') by ring]
              exact (V.valuation.map_add_eq_of_lt_right (hwxO_lt.trans_eq hwOO'.symm)).trans hwOO'
            have hu1 := u_lt_one_of_ab_q H (hz_xO x hx O' hO'Uc) hwxO'
            rw [force, map_mul, map_pow, hz_xO x hx O' hO'Uc]
            exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))
          rw [force, map_mul, map_pow, hz_xO x hx O hO] at hf_lt
          have h3 : V.valuation (u x O) ^ 3 < 1 := lt_of_mul_lt_mul_right (hf_lt.trans_eq (one_mul a).symm) H.ap.le
          exact (pow_lt_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp h3
      -- Cannot have all 3 outsider Z's equal (else V(3 * z J₁) < a)!
      have hnot_all_z : ¬(V.valuation (z J₁ - z J₂) < a ∧ V.valuation (z J₁ - z J₃) < a) := by
        rintro ⟨h1, h2⟩
        have h3 : V.valuation ((3 : K) * z J₁) < a := by
          rw [show (3 : K) * z J₁ = (z J₁ + z J₂ + z J₃) + (z J₁ - z J₂) + (z J₁ - z J₃) by ring]
          exact V.valuation.map_add_lt (V.valuation.map_add_lt hz_sum3 h1) h2
        have hv3 : V.valuation (3 : K) = 1 := by
          rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
        rw [map_mul, hv3, one_mul] at h3
        exact h3.ne (hzO_eq J₁ hJ1)
      -- Therefore every outsider pair (O, O') satisfies V(force u z O O') < a!
      have hfz_OO'_lt : ∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, O ≠ O' → V.valuation (force u z O O') < a := by
        intro O hO O' hO' hOO'
        by_cases hzOO' : V.valuation (z O - z O') = a
        · have hu1 := u_lt_one_of_ab_q H hzOO' (hw_dist O hO O' hO' hOO')
          rw [force, map_mul, map_pow, hzOO']
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0))
        · have hzOO'_lt : V.valuation (z O - z O') < a := (V.valuation.map_sub_le (gz O) (gz O')).lt_of_ne hzOO'
          -- Find the third outsider O'' ∈ Uᶜ \ {O, O'}; it MUST have V(z O - z O'') = a!
          have hcard1 : ((Uᶜ.erase O).erase O').card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hOO'.symm, hO'⟩),
              Finset.card_erase_of_mem hO, hUc_card]
          obtain ⟨O'', hO''_eq⟩ := Finset.card_eq_one.mp hcard1
          have hO''_mem : O'' ∈ (Uᶜ.erase O).erase O' := by rw [hO''_eq]; simp
          have hO''O' : O'' ≠ O' := (Finset.mem_erase.mp hO''_mem).1
          have hO''O : O'' ≠ O := (Finset.mem_erase.mp (Finset.mem_erase.mp hO''_mem).2).1
          have hO'' : O'' ∈ Uᶜ := (Finset.mem_erase.mp (Finset.mem_erase.mp hO''_mem).2).2
          have hUc3 : Uᶜ = {O, O', O''} := by
            ext x; constructor
            · intro hx
              by_cases hx1 : x = O
              · simp [hx1]
              · by_cases hx2 : x = O'
                · simp [hx2]
                · have : x ∈ (Uᶜ.erase O).erase O' := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
                  rw [hO''_eq, Finset.mem_singleton] at this; simp [this]
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          have hzOO'' : V.valuation (z O - z O'') = a := by
            by_contra hne
            have hlt2 : V.valuation (z O - z O'') < a := (V.valuation.map_sub_le (gz O) (gz O'')).lt_of_ne hne
            have h3 : V.valuation ((3 : K) * z O) < a := by
              have hzs : V.valuation (z O + z O' + z O'') < a := by
                have hs : ∑ l ∈ Uᶜ, z l = z O + z O' + z O'' := by
                  rw [hUc3, Finset.sum_insert (by simp [hOO', hO''O.symm]), Finset.sum_pair hO''O'.symm]; ring
                rwa [hs] at hz_Uc_sum
              rw [show (3 : K) * z O = (z O + z O' + z O'') + (z O - z O') + (z O - z O'') by ring]
              exact V.valuation.map_add_lt (V.valuation.map_add_lt hzs hzOO'_lt) hlt2
            have hv3 : V.valuation (3 : K) = 1 := by
              rw [← map_ofNat constC 3]; exact const_unit H.hv 3 (by norm_num)
            rw [map_mul, hv3, one_mul] at h3
            exact h3.ne (hzO_eq O hO)
          -- From O's w-row, V(force u w O O') ≤ b ⇒ V(u O O') ≤ 1!
          have hu_OO''_lt1 : V.valuation (u O O'') < 1 :=
            u_lt_one_of_ab_q H hzOO'' (hw_dist O hO O'' hO'' hO''O.symm)
          have htot := H.E.right.2 O
          have hsum : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U, hUc3, Finset.sum_insert (by simp [hOO', hO''O.symm]),
            Finset.sum_pair hO''O'.symm, hO_m O' hO', hO_m O'' hO'', one_mul, one_mul] at hsum
          have hrew : force u w O O' = w O - (∑ x ∈ U, m (1 / 4) x * force u w O x) - force u w O O'' := by
            simp only [force, sub_self, mul_zero, zero_add] at hsum
            unfold force; linear_combination hsum
          have hfw_le : V.valuation (force u w O O') ≤ b := by
            rw [hrew]
            apply V.valuation.map_sub_le (V.valuation.map_sub_le (gw O) _) _
            · apply V.valuation.map_sum_le; intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm O x]
              exact (mul_le_mul_of_nonneg_left (V.valuation.map_sub_le (gw O) (gw x)) zero_le).trans
                ((mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le (hu_cross_lt1 x hx O hO) (by decide : 3 ≠ 0))).le)
            · rw [force, map_mul, map_pow, hw_dist O hO O'' hO'' hO''O.symm]
              exact (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu_OO''_lt1 (by decide : 3 ≠ 0))).le
          rw [force, map_mul, map_pow, hw_dist O hO O' hO' hOO'] at hfw_le
          have hu_le1 : V.valuation (u O O') ≤ 1 := by
            have h3 : V.valuation (u O O') ^ 3 ≤ 1 := le_of_mul_le_mul_right (hfw_le.trans_eq (one_mul b).symm) H.bp
            exact (pow_le_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp h3
          rw [force_z_val_of_w_eq H.E hOO' (hw_dist O hO O' hO' hOO') H.bp]
          exact (div_le_div_of_nonneg_right hu_le1 H.bp.le).trans_lt (by simpa [one_div] using hbinv_lt_a)
      -- Contradiction at J₁'s z-row!
      have htot := H.E.left.2 J₁
      have hsum : ∑ l : I, m (1 / 4) l * force u z J₁ l = z J₁ := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      have hzJ1_lt : V.valuation (z J₁) < a := by
        rw [← hsum]; apply smallSum H.ap; intro l _
        by_cases hlJ1 : l = J₁
        · subst hlJ1; simp [force, sub_self, H.ap]
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hlU : l ∈ U
        · rw [force, map_mul, map_pow, H.E.symm J₁ l, hz_Ox J₁ hJ1 l hlU]
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hu_cross_lt1 l hlU J₁ hJ1) (by decide : 3 ≠ 0))
        · exact hfz_OO'_lt J₁ hJ1 l (Finset.mem_compl.mpr hlU) (Ne.symm hlJ1)
      exact hzJ1_lt.ne (hzO_eq J₁ hJ1)
    · -- Subcase 2b: All 3 outsider W's coincide (body.tex L2529-2552)
      -- First: V(w O) = b for all O ∈ Uᶜ, by H.attains!
      have hwO_eq : ∀ O ∈ Uᶜ, V.valuation (w O) = b := by
        obtain ⟨c₀, hc₀z, hc₀w⟩ := H.attains
        have hc₀Uc : c₀ ∈ Uᶜ := Finset.mem_compl.mpr (fun h => (hzU_lt c₀ h).ne hc₀z)
        intro O hO
        rw [show w O = (w O - w c₀) + w c₀ by ring]
        exact (V.valuation.map_add_eq_of_lt_right ((hw_same O hO c₀ hc₀Uc).trans_eq hc₀w.symm)).trans hc₀w
      -- Sum of outsider w's has valuation b (V(3 * w J₁) = b)!
      have hw_Uc_sum_eq : V.valuation (∑ O ∈ Uᶜ, w O) = b := by
        have hs : ∑ O ∈ Uᶜ, w O = (3 : K) * w J₁ + (w J₂ - w J₁) + (w J₃ - w J₁) := by
          rw [hUc_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
        have hv3 : V.valuation ((3 : K) * w J₁) = b := by
          rw [map_mul, ← map_ofNat constC 3, const_unit H.hv 3 (by norm_num), one_mul, hwO_eq J₁ hJ1]
        rw [hs, add_assoc]
        exact (V.valuation.map_add_eq_of_lt_left ((V.valuation.map_add_lt (hw_same J₂ hJ2 J₁ hJ1)
          (hw_same J₃ hJ3 J₁ hJ1)).trans_eq hv3.symm)).trans hv3
      -- All 3 outsiders must match some E ∈ U in w!
      have hexE : ∃ E ∈ U, ∀ O ∈ Uᶜ, V.valuation (w O - w E) < b := by
        by_contra hno
        push Not at hno
        have hgap : ∀ O ∈ Uᶜ, ∀ x ∈ U, V.valuation (w O - w x) = b := fun O hO x hx => by
          obtain ⟨O₀, hO₀, hge⟩ := hno x hx
          have hO₀x : V.valuation (w O₀ - w x) = b :=
            le_antisymm (V.valuation.map_sub_le (gw O₀) (gw x)) hge
          rw [show w O - w x = (w O - w O₀) + (w O₀ - w x) by ring]
          exact (V.valuation.map_add_eq_of_lt_right ((hw_same O hO O₀ hO₀).trans_eq hO₀x.symm)).trans hO₀x
        -- Sum outsider w-rows: internal cancels, cross terms all < b!
        have hsum_w : ∑ O ∈ Uᶜ, w O = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
          have h1 : ∀ O ∈ Uᶜ, w O = (∑ x ∈ U, m (1 / 4) x * force u w O x) +
              (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := fun O _ => by
            have hrow := H.E.right.2 O
            have hs : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
              rw [← hrow]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl U] at hs; exact hs.symm
          calc ∑ O ∈ Uᶜ, w O
              = ∑ O ∈ Uᶜ, ((∑ x ∈ U, m (1 / 4) x * force u w O x) +
                  (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y)) := Finset.sum_congr rfl h1
            _ = (∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x) +
                  (∑ O ∈ Uᶜ, ∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := Finset.sum_add_distrib
            _ = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
                rw [sum_force_antisymm H.E H.hv Uᶜ hO_m, add_zero]
        have hlt : V.valuation (∑ O ∈ Uᶜ, w O) < b := by
          rw [hsum_w]; apply smallSum H.bp; intro O hO; apply smallSum H.bp; intro x hx
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hgap O hO x hx]
          exact mul_lt_of_lt_one_left H.bp
            (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (hz_Ox O hO x hx) (hgap O hO x hx)) (by decide : 3 ≠ 0))
        exact hlt.ne hw_Uc_sum_eq
      obtain ⟨E, hEU, hwOE_lt⟩ := hexE
      set S : Finset I := insert E Uᶜ
      have hES : E ∈ S := Finset.mem_insert_self E Uᶜ
      have hE_notUc : E ∉ Uᶜ := fun h => (Finset.mem_compl.mp h) hEU
      have hS_compl : Sᶜ = U.erase E := by
        ext x; simp [S, Finset.mem_erase]
      -- Cross links from U.erase E to Uᶜ have V(u) < 1!
      have hu_er_lt1 : ∀ O ∈ Uᶜ, ∀ x ∈ U.erase E, V.valuation (u O x) < 1 := by
        intro O hO x hx
        have ⟨hxE, hxU⟩ := Finset.mem_erase.mp hx
        have hwEx : V.valuation (w E - w x) = b := hw_sep E hEU x hxU hxE.symm
        have hwOx : V.valuation (w O - w x) = b := by
          rw [show w O - w x = (w O - w E) + (w E - w x) by ring]
          exact (V.valuation.map_add_eq_of_lt_right ((hwOE_lt O hO).trans_eq hwEx.symm)).trans hwEx
        exact u_lt_one_of_ab_q H (hz_Ox O hO x hxU) hwOx
      -- Split on whether all 3 outsider Z's are pairwise distinct, or two coincide!
      by_cases hz_dist : ∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, O ≠ O' → V.valuation (z O - z O') = a
      · -- Subcase 2b-i: All 4 Z's in S = insert E Uᶜ pairwise distinct (body.tex L2531-2539)
        have hz_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → V.valuation (z x - z y) = a := by
          intro x hx y hy hxy
          simp only [S, Finset.mem_insert] at hx hy
          rcases hx with hxE | hxUc <;> rcases hy with hyE | hyUc
          · exact (hxy (hxE.trans hyE.symm)).elim
          · rw [hxE]; exact hz_xO E hEU y hyUc
          · rw [hyE]; exact hz_Ox x hxUc E hEU
          · exact hz_dist x hxUc y hyUc hxy
        -- For every O ∈ Uᶜ, let M_O := max_{y ∈ S.erase O} V(u O y); show 1 < M_O AND ≥ 2 neighbors achieve M_O!
        have hdeg2 : ∀ O ∈ Uᶜ, ∃ y₁ ∈ S.erase O, ∃ y₂ ∈ S.erase O,
            y₁ ≠ y₂ ∧ V.valuation (w O - w y₁) < a⁻¹ ∧ V.valuation (w O - w y₂) < a⁻¹ := by
          intro O hO
          have hOS : O ∈ S := Finset.mem_insert_of_mem hO
          have hne : (S.erase O).Nonempty := ⟨E, Finset.mem_erase.mpr ⟨(hOx_ne O hO E hEU).symm, hES⟩⟩
          obtain ⟨y₁, hy₁_mem, hy₁_max⟩ := Finset.exists_max_image (S.erase O) (fun y => V.valuation (u O y)) hne
          set M₀ : V.ValueGroup := V.valuation (u O y₁)
          -- Step A: a * b ≤ M₀ (hence 1 < M₀) from O's w-row!
          have hM0_gt1 : 1 < M₀ := by
            by_contra hle1
            push Not at hle1
            have htot := H.E.right.2 O
            have hsum : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            have hwO_lt : V.valuation (w O) < b := by
              rw [← hsum]; apply smallSum H.bp; intro l _
              by_cases hlO : l = O
              · subst hlO; simp [force, sub_self, H.bp]
              rw [map_mul, mval H.hv H.hm, one_mul]
              by_cases hlS : l ∈ S
              · have hl_er : l ∈ S.erase O := Finset.mem_erase.mpr ⟨hlO, hlS⟩
                rw [force_w_val_of_z_eq H.E (Ne.symm hlO) (hz_S O hOS l hlS (Ne.symm hlO)) H.ap]
                have h1 : V.valuation (u O l) / a ≤ 1 / a :=
                  div_le_div_of_nonneg_right ((hy₁_max l hl_er).trans hle1) H.ap.le
                have h2 : 1 / a < b := by rw [div_lt_iff₀ H.ap, mul_comm]; exact H.large
                exact h1.trans_lt h2
              · have hl_er : l ∈ U.erase E := by rw [← hS_compl]; exact Finset.mem_compl.mpr hlS
                have hlU := (Finset.mem_erase.mp hl_er).2
                have hu1 := hu_er_lt1 O hO l hl_er
                rw [force, map_mul, map_pow]
                exact (mul_le_mul_of_nonneg_left (V.valuation.map_sub_le (gw O) (gw l)) zero_le).trans_lt
                  (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0)))
            exact hwO_lt.ne (hwO_eq O hO)
          -- Step B: ∃ y₂ ∈ (S.erase O).erase y₁ with V(u O y₂) = M₀, by O's z-row!
          have hM03a_gt : a < M₀ ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hM0_gt1 (by decide : 3 ≠ 0))
          have hex_y2 : ∃ y₂ ∈ (S.erase O).erase y₁, V.valuation (u O y₂) = M₀ := by
            by_contra hno
            push Not at hno
            have hlt_oth : ∀ y ∈ (S.erase O).erase y₁, V.valuation (u O y) < M₀ := fun y hy =>
              (hy₁_max y (Finset.mem_erase.mp hy).2).lt_of_ne (hno y hy)
            have htot := H.E.left.2 O
            have hsum : ∑ l : I, m (1 / 4) l * force u z O l = z O := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁)] at hsum
            have hrew : m (1 / 4) y₁ * force u z O y₁ =
                z O - ∑ l ∈ Finset.univ.erase y₁, m (1 / 4) l * force u z O l := by linear_combination hsum
            have hy1O : O ≠ y₁ := (Finset.mem_erase.mp hy₁_mem).1.symm
            have hval1 : V.valuation (m (1 / 4) y₁ * force u z O y₁) = M₀ ^ 3 * a := by
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow,
                hz_S O hOS y₁ (Finset.mem_erase.mp hy₁_mem).2 hy1O]
            have hlt1 : V.valuation (m (1 / 4) y₁ * force u z O y₁) < M₀ ^ 3 * a := by
              rw [hrew]
              apply V.valuation.map_sub_lt ((gz O).trans_lt hM03a_gt)
              apply smallSum (H.ap.trans hM03a_gt); intro l hl
              have hly1 : l ≠ y₁ := (Finset.mem_erase.mp hl).1
              by_cases hlO : l = O
              · subst hlO; simp [force, sub_self, H.ap.trans hM03a_gt]
              rw [map_mul, mval H.hv H.hm, one_mul]
              by_cases hlS : l ∈ S
              · have hl_er2 : l ∈ (S.erase O).erase y₁ := Finset.mem_erase.mpr ⟨hly1, Finset.mem_erase.mpr ⟨hlO, hlS⟩⟩
                rw [force, map_mul, map_pow, hz_S O hOS l hlS (Ne.symm hlO)]
                exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hlt_oth l hl_er2) zero_le (by decide : 3 ≠ 0)) H.ap
              · have hl_er : l ∈ U.erase E := by rw [← hS_compl]; exact Finset.mem_compl.mpr hlS
                have hlU := (Finset.mem_erase.mp hl_er).2
                rw [force, map_mul, map_pow, hz_Ox O hO l hlU]
                exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hu_er_lt1 O hO l hl_er) (by decide : 3 ≠ 0))).trans hM03a_gt
            exact hlt1.ne hval1
          obtain ⟨y₂, hy₂_mem2, hy₂_eq⟩ := hex_y2
          have hy₂_mem : y₂ ∈ S.erase O := (Finset.mem_erase.mp hy₂_mem2).2
          have hy12 : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₂_mem2).1.symm
          have hw_lt_ainv : ∀ y ∈ S.erase O, V.valuation (u O y) = M₀ → V.valuation (w O - w y) < a⁻¹ := fun y hy huM => by
            have hyO : O ≠ y := (Finset.mem_erase.mp hy).1.symm
            have hm := Cancellation.metric H.E V hyO
            rw [huM, hz_S O hOS y (Finset.mem_erase.mp hy).2 hyO] at hm
            rw [vg_lt_inv5 H.ap]
            have h1 : 1 < M₀ ^ 2 := one_lt_pow₀ hM0_gt1 (by decide : 2 ≠ 0)
            have h2 : a * V.valuation (w O - w y) < M₀ ^ 2 * (a * V.valuation (w O - w y)) :=
              lt_mul_of_one_lt_left (mul_pos H.ap (Cancellation.gap_pos H.E.swap V hyO)) h1
            rw [← mul_assoc, hm] at h2
            rwa [mul_comm]
          exact ⟨y₁, hy₁_mem, y₂, hy₂_mem, hy12, hw_lt_ainv y₁ hy₁_mem rfl, hw_lt_ainv y₂ hy₂_mem hy₂_eq⟩
        -- Since |S| = 4 and every O ∈ Uᶜ has ≥ 2 neighbors in S at w-gap < a⁻¹, all of Uᶜ lies in one w-ball;
        -- and E cannot be outside that ball (else summing Uᶜ w-rows gives V(∑_{O∈Uᶜ} w O) < b)!
        have hw_OE_lt_ainv : ∀ O ∈ Uᶜ, V.valuation (w O - w E) < a⁻¹ := by
          -- First: all O, O' ∈ Uᶜ have V(w O - w O') < a⁻¹!
          have hw_Uc_close : ∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, V.valuation (w O - w O') < a⁻¹ := by
            -- For any O ∈ Uᶜ, its ball B_O = {y ∈ S | V(w O - w y) < a⁻¹} has card ≥ 3!
            have hball3 : ∀ O ∈ Uᶜ, 3 ≤ (S.filter fun y => V.valuation (w O - w y) < a⁻¹).card := by
              intro O hO
              obtain ⟨y₁, hy₁, y₂, hy₂, h12', hw1, hw2⟩ := hdeg2 O hO
              have hsub : ({O, y₁, y₂} : Finset I) ⊆ S.filter fun y => V.valuation (w O - w y) < a⁻¹ := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hO, by simp [sub_self, inv_pos.mpr H.ap]⟩
                · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hy₁).2, hw1⟩
                · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hy₂).2, hw2⟩
              have hc3 : ({O, y₁, y₂} : Finset I).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [(Finset.mem_erase.mp hy₁).1.symm, (Finset.mem_erase.mp hy₂).1.symm]),
                  Finset.card_pair h12']
              exact hc3 ▸ Finset.card_le_card hsub
            intro O hO O' hO'
            set B1 := S.filter fun y => V.valuation (w O - w y) < a⁻¹
            set B2 := S.filter fun y => V.valuation (w O' - w y) < a⁻¹
            have hScard : S.card = 4 := by rw [Finset.card_insert_of_notMem hE_notUc, hUc_card]
            have hinter : (B1 ∩ B2).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hun : (B1 ∪ B2).card ≤ 4 := (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans_eq hScard
              rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)] at hun
              have h1 := hball3 O hO; have h2 := hball3 O' hO'
              change 3 ≤ B1.card at h1; change 3 ≤ B2.card at h2; omega
            obtain ⟨y, hy⟩ := hinter
            have hy1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
            have hy2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
            rw [show w O - w O' = (w O - w y) - (w O' - w y) by ring]
            exact V.valuation.map_sub_lt hy1 hy2
          -- Now show ∃ O₀ ∈ Uᶜ with V(w O₀ - w E) < a⁻¹, else summing Uᶜ w-rows contradicts V(∑ w O) = b!
          have hex : ∃ O₀ ∈ Uᶜ, V.valuation (w O₀ - w E) < a⁻¹ := by
            by_contra hno; push Not at hno
            have hu_OE_le1 : ∀ O ∈ Uᶜ, V.valuation (u O E) ≤ 1 := fun O hO => by
              have hm := Cancellation.metric H.E V (hOx_ne O hO E hEU)
              rw [hz_Ox O hO E hEU] at hm
              have h1 : 1 ≤ a * V.valuation (w O - w E) :=
                (mul_inv_cancel₀ H.ap.ne').symm.trans_le (mul_le_mul_of_nonneg_left (hno O hO) H.ap.le)
              have h2 : V.valuation (u O E) ^ 2 * 1 ≤ V.valuation (u O E) ^ 2 * (a * V.valuation (w O - w E)) :=
                mul_le_mul_of_nonneg_left h1 zero_le
              rw [mul_one, ← mul_assoc, hm] at h2
              exact (pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp h2
            have hsum_w : ∑ O ∈ Uᶜ, w O = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
              have h1 : ∀ O ∈ Uᶜ, w O = (∑ x ∈ U, m (1 / 4) x * force u w O x) +
                  (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := fun O _ => by
                have hrow := H.E.right.2 O
                have hs : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
                  rw [← hrow]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                rw [← Finset.sum_add_sum_compl U] at hs; exact hs.symm
              calc ∑ O ∈ Uᶜ, w O
                  = ∑ O ∈ Uᶜ, ((∑ x ∈ U, m (1 / 4) x * force u w O x) +
                      (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y)) := Finset.sum_congr rfl h1
                _ = (∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x) +
                      (∑ O ∈ Uᶜ, ∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := Finset.sum_add_distrib
                _ = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
                    rw [sum_force_antisymm H.E H.hv Uᶜ hO_m, add_zero]
            have hlt : V.valuation (∑ O ∈ Uᶜ, w O) < b := by
              rw [hsum_w]; apply smallSum H.bp; intro O hO; apply smallSum H.bp; intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul]
              by_cases hxE : x = E
              · rw [hxE, force_w_val_of_z_eq H.E (hOx_ne O hO E hEU) (hz_Ox O hO E hEU) H.ap]
                exact (div_le_div_of_nonneg_right (hu_OE_le1 O hO) H.ap.le).trans_lt
                  (by rw [div_lt_iff₀ H.ap, mul_comm]; exact H.large)
              · have hx_er : x ∈ U.erase E := Finset.mem_erase.mpr ⟨hxE, hx⟩
                rw [force, map_mul, map_pow]
                exact (mul_le_mul_of_nonneg_left (V.valuation.map_sub_le (gw O) (gw x)) zero_le).trans_lt
                  (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le (hu_er_lt1 O hO x hx_er) (by decide : 3 ≠ 0)))
            exact hlt.ne hw_Uc_sum_eq
          obtain ⟨O₀, hO₀, hlt0⟩ := hex
          intro O hO
          rw [show w O - w E = (w O - w O₀) + (w O₀ - w E) by ring]
          exact V.valuation.map_add_lt (hw_Uc_close O hO O₀ hO₀) hlt0
        -- Section energy on S is < 1 by translated w-work at w E!
        have hE_SS_lt : V.valuation (sectionEnergy (1 / 4) u S S) < 1 := by
          have hwork := work_sum H.E.swap S (w E)
          rw [hwork, map_mul, val_two H.hv, one_mul]
          apply smallSum zero_lt_one; intro l hl
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
          simp only [S, Finset.mem_insert] at hl
          rcases hl with rfl | hlUc
          · simp [sub_self]
          · have hrow_le : V.valuation (∑ q ∈ S, m (1 / 4) q * force u z l q) ≤ a := by
              have htot := H.E.left.2 l
              have hs : ∑ q : I, m (1 / 4) q * force u z l q = z l := by
                rw [← htot]; exact Finset.sum_congr rfl fun q _ => by unfold force; ring
              rw [← Finset.sum_add_sum_compl S, hS_compl] at hs
              have hrew : ∑ q ∈ S, m (1 / 4) q * force u z l q =
                  z l - ∑ x ∈ U.erase E, m (1 / 4) x * force u z l x := by linear_combination hs
              rw [hrew]
              apply V.valuation.map_sub_le (gz l)
              apply V.valuation.map_sum_le; intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_Ox l hlUc x (Finset.mem_erase.mp hx).2]
              exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hu_er_lt1 l hlUc x hx) (by decide : 3 ≠ 0))).le
            exact (mul_le_mul_of_nonneg_left hrow_le zero_le).trans_lt
              ((mul_lt_mul_of_pos_right (hw_OE_lt_ainv l hlUc) H.ap).trans_eq (inv_mul_cancel₀ H.ap.ne'))
        -- Total energy 2 * c = sectionEnergy U U + sectionEnergy S S + cross terms (all < 1): contradiction!
        have htot_eq : 2 * constC (c : ℂ) = sectionEnergy (1 / 4) u U U + sectionEnergy (1 / 4) u S S +
            sectionEnergy (1 / 4) u (U.erase E) Uᶜ + sectionEnergy (1 / 4) u Uᶜ (U.erase E) := by
          have hE2 : ∑ x : I, ∑ y : I, m (1 / 4) x * m (1 / 4) y * u x y = 2 * constC (c : ℂ) := H.E.energy
          rw [← hE2]
          unfold sectionEnergy pair
          have hdisj : Disjoint (U.erase E) S := by
            rw [Finset.disjoint_left]; intro x hx hxS
            have ⟨hxE, hxU⟩ := Finset.mem_erase.mp hx
            simp only [S, Finset.mem_insert] at hxS
            rcases hxS with rfl | hxUc
            · exact hxE rfl
            · exact (Finset.mem_compl.mp hxUc) hxU
          have hunion : (Finset.univ : Finset I) = (U.erase E) ∪ S := by
            ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_erase, S, Finset.mem_insert,
              Finset.mem_compl, true_iff]
            by_cases hxE : x = E
            · exact .inr (.inl hxE)
            · by_cases hxU : x ∈ U
              · exact .inl ⟨hxE, hxU⟩
              · exact .inr (.inr hxU)
          have hsplit_inner : ∀ x : I, (∑ y : I, m (1 / 4) x * m (1 / 4) y * u x y) =
              (∑ y ∈ U.erase E, m (1 / 4) x * m (1 / 4) y * u x y) +
              (∑ y ∈ S, m (1 / 4) x * m (1 / 4) y * u x y) := fun x => by
            rw [hunion, Finset.sum_union hdisj]
          have hsplit_U : ∀ x : I, (∑ y ∈ U, m (1 / 4) x * m (1 / 4) y * u x y) =
              m (1 / 4) x * m (1 / 4) E * u x E + ∑ y ∈ U.erase E, m (1 / 4) x * m (1 / 4) y * u x y :=
            fun x => (Finset.add_sum_erase _ _ hEU).symm
          have hsplit_S : ∀ x : I, (∑ y ∈ S, m (1 / 4) x * m (1 / 4) y * u x y) =
              m (1 / 4) x * m (1 / 4) E * u x E + ∑ y ∈ Uᶜ, m (1 / 4) x * m (1 / 4) y * u x y :=
            fun x => Finset.sum_insert hE_notUc
          calc ∑ x : I, ∑ y : I, m (1 / 4) x * m (1 / 4) y * u x y
              = (∑ x ∈ U.erase E, ∑ y : I, m (1 / 4) x * m (1 / 4) y * u x y) +
                (∑ x ∈ S, ∑ y : I, m (1 / 4) x * m (1 / 4) y * u x y) := by
                  rw [hunion, Finset.sum_union hdisj]
            _ = (∑ x ∈ U.erase E, ((∑ y ∈ U.erase E, m (1 / 4) x * m (1 / 4) y * u x y) +
                  (m (1 / 4) x * m (1 / 4) E * u x E + ∑ y ∈ Uᶜ, m (1 / 4) x * m (1 / 4) y * u x y))) +
                ((m (1 / 4) E * m (1 / 4) E * u E E + ∑ y ∈ U.erase E, m (1 / 4) E * m (1 / 4) y * u E y +
                  ∑ y ∈ Uᶜ, m (1 / 4) E * m (1 / 4) y * u E y) +
                 ∑ x ∈ Uᶜ, ((∑ y ∈ U.erase E, m (1 / 4) x * m (1 / 4) y * u x y) +
                  ∑ y ∈ S, m (1 / 4) x * m (1 / 4) y * u x y)) := by
                  congr 1
                  · exact Finset.sum_congr rfl fun x _ => by rw [hsplit_inner x, hsplit_S x]
                  · rw [Finset.sum_insert hE_notUc]
                    congr 1
                    · rw [hsplit_inner E, hsplit_S E]; ring
                    · exact Finset.sum_congr rfl fun x _ => hsplit_inner x
            _ = (∑ x ∈ U, ∑ y ∈ U, m (1 / 4) x * m (1 / 4) y * u x y) +
                (∑ x ∈ S, ∑ y ∈ S, m (1 / 4) x * m (1 / 4) y * u x y) +
                (∑ x ∈ U.erase E, ∑ y ∈ Uᶜ, m (1 / 4) x * m (1 / 4) y * u x y) +
                (∑ x ∈ Uᶜ, ∑ y ∈ U.erase E, m (1 / 4) x * m (1 / 4) y * u x y) := by
                  rw [← Finset.add_sum_erase _ _ hEU, Finset.sum_insert hE_notUc]
                  simp only [hsplit_U, hsplit_S, Finset.sum_add_distrib, H.E.diag E, mul_zero, zero_add]
                  ring
        have hlt_2c : V.valuation (2 * constC (c : ℂ)) < 1 := by
          rw [htot_eq]
          apply V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt hE_UU_lt hE_SS_lt) _) _
          · unfold sectionEnergy pair; apply smallSum zero_lt_one; intro x hx; apply smallSum zero_lt_one; intro O hO
            rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm x O]
            exact hu_er_lt1 O hO x hx
          · unfold sectionEnergy pair; apply smallSum zero_lt_one; intro O hO; apply smallSum zero_lt_one; intro x hx
            rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
            exact hu_er_lt1 O hO x hx
        have hv2c : V.valuation (2 * constC (c : ℂ)) = 1 := by
          rw [map_mul, val_two H.hv, one_mul, const_unit H.hv (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')]
        exact hlt_2c.ne hv2c
      · -- Subcase 2b-ii: Two outsider Z's coincide (body.tex L2541-2552)
        push Not at hz_dist
        obtain ⟨O₁, hO₁, O₂, hO₂, hO12, hne_z⟩ := hz_dist
        have hz12_lt : V.valuation (z O₁ - z O₂) < a := (V.valuation.map_sub_le (gz O₁) (gz O₂)).lt_of_ne hne_z
        have hO3_card : ((Uᶜ.erase O₁).erase O₂).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hO12.symm, hO₂⟩),
            Finset.card_erase_of_mem hO₁, hUc_card]
        obtain ⟨O₃, hO₃_eq⟩ := Finset.card_eq_one.mp hO3_card
        have hO3_mem : O₃ ∈ (Uᶜ.erase O₁).erase O₂ := by rw [hO₃_eq]; simp
        have hO32 : O₃ ≠ O₂ := (Finset.mem_erase.mp hO3_mem).1
        have hO31 : O₃ ≠ O₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hO3_mem).2).1
        have hO₃ : O₃ ∈ Uᶜ := (Finset.mem_erase.mp (Finset.mem_erase.mp hO3_mem).2).2
        have hUc_123 : Uᶜ = {O₁, O₂, O₃} := by
          ext x; constructor
          · intro hx
            by_cases h1 : x = O₁
            · simp [h1]
            · by_cases h2 : x = O₂
              · simp [h2]
              · have : x ∈ (Uᶜ.erase O₁).erase O₂ := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
                rw [hO₃_eq, Finset.mem_singleton] at this; simp [this]
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        have hO1E : O₁ ≠ E := hOx_ne O₁ hO₁ E hEU
        have hO2E : O₂ ≠ E := hOx_ne O₂ hO₂ E hEU
        have hO3E : O₃ ≠ E := hOx_ne O₃ hO₃ E hEU
        have hz_123_sum : V.valuation (z O₁ + z O₂ + z O₃) < a := by
          have hs : ∑ O ∈ Uᶜ, z O = z O₁ + z O₂ + z O₃ := by
            rw [hUc_123, Finset.sum_insert (by simp [hO12, hO31.symm]), Finset.sum_pair hO32.symm]; ring
          rwa [hs] at hz_Uc_sum
        -- V(z O₃ + 2 * z O₁) < a and V(z O₃ + 2 * z O₂) < a!
        have hz3_21 : V.valuation (z O₃ + 2 * z O₁) < a := by
          rw [show z O₃ + 2 * z O₁ = (z O₁ + z O₂ + z O₃) + (z O₁ - z O₂) by ring]
          exact V.valuation.map_add_lt hz_123_sum hz12_lt
        have hz3_22 : V.valuation (z O₃ + 2 * z O₂) < a := by
          rw [show z O₃ + 2 * z O₂ = (z O₁ + z O₂ + z O₃) - (z O₁ - z O₂) by ring]
          exact V.valuation.map_sub_lt hz_123_sum hz12_lt
        have hz31_eq : V.valuation (z O₃ - z O₁) = a := by
          have hv3 : V.valuation ((-3 : K) * z O₁) = a := by
            rw [map_mul, V.valuation.map_neg, ← map_ofNat constC 3, const_unit H.hv 3 (by norm_num),
              one_mul, hzO_eq O₁ hO₁]
          rw [show z O₃ - z O₁ = (z O₃ + 2 * z O₁) + (-3 : K) * z O₁ by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hz3_21.trans_eq hv3.symm)).trans hv3
        have hz32_eq : V.valuation (z O₃ - z O₂) = a := by
          have hv3 : V.valuation ((-3 : K) * z O₂) = a := by
            rw [map_mul, V.valuation.map_neg, ← map_ofNat constC 3, const_unit H.hv 3 (by norm_num),
              one_mul, hzO_eq O₂ hO₂]
          rw [show z O₃ - z O₂ = (z O₃ + 2 * z O₂) + (-3 : K) * z O₂ by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hz3_22.trans_eq hv3.symm)).trans hv3
        -- Let L := max inverse over the 5 distinct-Z pairs in S!
        set L : V.ValueGroup :=
          max (V.valuation (u O₁ O₃)) (max (V.valuation (u O₂ O₃))
            (max (V.valuation (u O₁ E)) (max (V.valuation (u O₂ E)) (V.valuation (u O₃ E)))))
        have hu13_le : V.valuation (u O₁ O₃) ≤ L := le_max_left _ _
        have hu23_le : V.valuation (u O₂ O₃) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
        have hu1E_le : V.valuation (u O₁ E) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hu2E_le : V.valuation (u O₂ E) ≤ L :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hu3E_le : V.valuation (u O₃ E) ≤ L :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        -- 1. Show a * b ≤ L (hence 1 < L) by summing the 3 outsider w-rows!
        have hL_gt1 : 1 < L := by
          have hab_le : a * b ≤ L := by
            by_contra hltL
            push Not at hltL
            have hLa_lt : L / a < b := by rw [div_lt_iff₀ H.ap, mul_comm]; exact hltL
            have hsum_w : ∑ O ∈ Uᶜ, w O = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
              have h1 : ∀ O ∈ Uᶜ, w O = (∑ x ∈ U, m (1 / 4) x * force u w O x) +
                  (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := fun O _ => by
                have hrow := H.E.right.2 O
                have hs : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
                  rw [← hrow]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                rw [← Finset.sum_add_sum_compl U] at hs; exact hs.symm
              calc ∑ O ∈ Uᶜ, w O
                  = ∑ O ∈ Uᶜ, ((∑ x ∈ U, m (1 / 4) x * force u w O x) +
                      (∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y)) := Finset.sum_congr rfl h1
                _ = (∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x) +
                      (∑ O ∈ Uᶜ, ∑ y ∈ Uᶜ, m (1 / 4) y * force u w O y) := Finset.sum_add_distrib
                _ = ∑ O ∈ Uᶜ, ∑ x ∈ U, m (1 / 4) x * force u w O x := by
                    rw [sum_force_antisymm H.E H.hv Uᶜ hO_m, add_zero]
            have hlt_b : V.valuation (∑ O ∈ Uᶜ, w O) < b := by
              rw [hsum_w]; apply smallSum H.bp; intro O hO; apply smallSum H.bp; intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul]
              by_cases hxE : x = E
              · rw [hxE, force_w_val_of_z_eq H.E (hOx_ne O hO E hEU) (hz_Ox O hO E hEU) H.ap]
                have huOE_le : V.valuation (u O E) ≤ L := by
                  rw [hUc_123] at hO; simp only [Finset.mem_insert, Finset.mem_singleton] at hO
                  rcases hO with rfl | rfl | rfl
                  · exact hu1E_le
                  · exact hu2E_le
                  · exact hu3E_le
                exact (div_le_div_of_nonneg_right huOE_le H.ap.le).trans_lt hLa_lt
              · have hx_er : x ∈ U.erase E := Finset.mem_erase.mpr ⟨hxE, hx⟩
                rw [force, map_mul, map_pow]
                exact (mul_le_mul_of_nonneg_left (V.valuation.map_sub_le (gw O) (gw x)) zero_le).trans_lt
                  (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le (hu_er_lt1 O hO x hx_er) (by decide : 3 ≠ 0)))
            exact hlt_b.ne hw_Uc_sum_eq
          exact H.large.trans_le hab_le
        have hLp : 0 < L := zero_lt_one.trans hL_gt1
        have hL3a_gt : a < L ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0))
        have hL2a_pos : 0 < L ^ 2 * a := mul_pos (pow_pos hLp 2) H.ap
        -- 2. Prove (L^2 * a)⁻¹ < V(w O₁ - w O₂) (else force u z O₁ O₂ > L^3 * a dominates O₁'s z-row)!
        have hw12_gt : (L ^ 2 * a)⁻¹ < V.valuation (w O₁ - w O₂) := by
          by_contra hle
          push Not at hle
          have hm := Cancellation.metric H.E V hO12
          have hzw_lt : V.valuation (z O₁ - z O₂) * V.valuation (w O₁ - w O₂) < (L ^ 2)⁻¹ := by
            have h1 : V.valuation (z O₁ - z O₂) * V.valuation (w O₁ - w O₂) < a * (L ^ 2 * a)⁻¹ :=
              (mul_le_mul_of_nonneg_left hle zero_le).trans_lt
                (mul_lt_mul_of_pos_right hz12_lt (inv_pos.mpr hL2a_pos))
            refine h1.trans_eq ?_
            rw [mul_inv, mul_left_comm, mul_inv_cancel₀ H.ap.ne', mul_one]
          have hu12_gt : L < V.valuation (u O₁ O₂) := by
            have hsq : L ^ 2 < V.valuation (u O₁ O₂) ^ 2 := by
              have h1 : V.valuation (u O₁ O₂) ^ 2 * (L ^ 2)⁻¹ > 1 := by
                rw [← hm, mul_assoc]
                exact mul_lt_mul_of_pos_left hzw_lt (pow_pos (Cancellation.inverse_pos H.E V hO12) 2)
              have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hLp 2)
              rwa [one_mul, mul_assoc, inv_mul_cancel₀ (pow_pos hLp 2).ne', mul_one] at h2
            exact (pow_lt_pow_iff_left₀ hLp.le zero_le (by decide : 2 ≠ 0)).mp hsq
          have hf12_gt : L ^ 3 * a < V.valuation (force u z O₁ O₂) := by
            have hf_eq : V.valuation (force u z O₁ O₂) * V.valuation (w O₁ - w O₂) = V.valuation (u O₁ O₂) :=
              force_z_mul_w_eq H.E hO12
            have h1 : L ^ 3 * a * V.valuation (w O₁ - w O₂) ≤ L ^ 3 * a * (L ^ 2 * a)⁻¹ :=
              mul_le_mul_of_nonneg_left hle zero_le
            have h2 : L ^ 3 * a * (L ^ 2 * a)⁻¹ = L := by
              rw [pow_succ' L 2, mul_assoc L, mul_assoc L,
                mul_inv_cancel₀ (mul_pos (pow_pos hLp 2) H.ap).ne', mul_one]
            rw [h2] at h1
            have h3 : L ^ 3 * a * V.valuation (w O₁ - w O₂) < V.valuation (force u z O₁ O₂) * V.valuation (w O₁ - w O₂) :=
              h1.trans_lt (hu12_gt.trans_eq hf_eq.symm)
            exact lt_of_mul_lt_mul_right h3 (Cancellation.gap_pos H.E.swap V hO12).le
          -- Contradiction in O₁'s z-row: every other term is ≤ L^3 * a < V(force u z O₁ O₂)!
          have htot := H.E.left.2 O₁
          have hsum : ∑ l : I, m (1 / 4) l * force u z O₁ l = z O₁ := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ O₂), hO_m O₂ hO₂, one_mul] at hsum
          have hrew : force u z O₁ O₂ = z O₁ - ∑ l ∈ Finset.univ.erase O₂, m (1 / 4) l * force u z O₁ l := by
            linear_combination hsum
          have hle_row : V.valuation (force u z O₁ O₂) ≤ L ^ 3 * a := by
            rw [hrew]
            apply V.valuation.map_sub_le ((gz O₁).trans hL3a_gt.le)
            apply V.valuation.map_sum_le; intro l hl
            have hl2 : l ≠ O₂ := (Finset.mem_erase.mp hl).1
            by_cases hl1 : l = O₁
            · subst hl1; simp [force, sub_self]
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hl3 : l = O₃
            · subst hl3; rw [force, map_mul, map_pow, V.valuation.map_sub_swap, hz31_eq]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hu13_le 3) H.ap.le
            · by_cases hlE : l = E
              · rw [hlE, force, map_mul, map_pow, hz_Ox O₁ hO₁ E hEU]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hu1E_le 3) H.ap.le
              · have hl_er : l ∈ U.erase E := by
                  rw [← hS_compl, Finset.mem_compl]; intro hS
                  simp only [S, Finset.mem_insert, hUc_123, Finset.mem_singleton] at hS
                  rcases hS with rfl | rfl | rfl | rfl <;> contradiction
                rw [force, map_mul, map_pow, hz_Ox O₁ hO₁ l (Finset.mem_erase.mp hl_er).2]
                exact ((mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hu_er_lt1 O₁ hO₁ l hl_er) (by decide : 3 ≠ 0))).trans hL3a_gt).le
          exact hf12_gt.not_ge hle_row
        -- 3. Characterization of the L-links among the 5 distinct-Z pairs via w-gap ≤ (L^2 * a)⁻¹!
        have hu_eq_L_iff : ∀ x y : I, x ≠ y → V.valuation (z x - z y) = a → V.valuation (u x y) ≤ L →
            (V.valuation (u x y) = L ↔ V.valuation (w x - w y) ≤ (L ^ 2 * a)⁻¹) := by
          intro x y hxy hza hle
          have hm := Cancellation.metric H.E V hxy; rw [hza] at hm
          constructor
          · intro heq; rw [heq] at hm
            exact (vg_le_inv5 hL2a_pos).mpr (by rw [mul_comm]; exact hm.le)
          · intro hwle
            have h1 : V.valuation (u x y) ^ 2 * (L ^ 2 * a)⁻¹ * a ≥ 1 := by
              rw [← hm]; rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hwle zero_le
            have h2 : L ^ 2 ≤ V.valuation (u x y) ^ 2 := by
              have h3 : V.valuation (u x y) ^ 2 * (L ^ 2)⁻¹ ≥ 1 := by
                refine h1.trans_eq ?_
                rw [mul_inv, mul_assoc (V.valuation (u x y) ^ 2), mul_assoc (L ^ 2)⁻¹,
                  inv_mul_cancel₀ H.ap.ne', mul_one]
              have h4 := mul_le_mul_of_nonneg_right h3 (pow_pos hLp 2).le
              rwa [one_mul, mul_assoc, inv_mul_cancel₀ (pow_pos hLp 2).ne', mul_one] at h4
            exact le_antisymm hle ((pow_le_pow_iff_left₀ hLp.le zero_le (by decide : 2 ≠ 0)).mp h2)
        -- 4. Helper: kill any cancelling triple {O_in, O₃, E} where O_in ∈ {O₁, O₂}, O_out is the other,
        --    with all 3 pairs in {O_in, O₃, E} having V(u) = L and O_out having w-gap > (L^2 * a)⁻¹ from them!
        have hkill_triple : ∀ (O_in O_out : I),
            ({O₁, O₂} : Finset I) = {O_in, O_out} →
            V.valuation (u O_in O₃) = L → V.valuation (u O_in E) = L → V.valuation (u O₃ E) = L →
            V.valuation (u O_out O₃) < L → V.valuation (u O_out E) < L → False := by
          intro O_in O_out hpair hu_in3 hu_inE hu_3E hu_out3 hu_outE
          have hOin_mem : O_in ∈ ({O₁, O₂} : Finset I) := by rw [hpair]; simp
          have hOout_mem : O_out ∈ ({O₁, O₂} : Finset I) := by rw [hpair]; simp
          have hOin_ne_out : O_in ≠ O_out := by
            intro e; have : ({O₁, O₂} : Finset I).card = 1 := by rw [hpair, e, Finset.pair_eq_singleton, Finset.card_singleton]
            rw [Finset.card_pair hO12] at this; omega
          have hOin_Uc : O_in ∈ Uᶜ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOin_mem
            rcases hOin_mem with rfl | rfl <;> assumption
          have hOout_Uc : O_out ∈ Uᶜ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOout_mem
            rcases hOout_mem with rfl | rfl <;> assumption
          have hOin3 : O_in ≠ O₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOin_mem
            rcases hOin_mem with rfl | rfl <;> [exact hO31.symm; exact hO32.symm]
          have hOout3 : O_out ≠ O₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOout_mem
            rcases hOout_mem with rfl | rfl <;> [exact hO31.symm; exact hO32.symm]
          have hOinE : O_in ≠ E := hOx_ne O_in hOin_Uc E hEU
          have hOoutE : O_out ≠ E := hOx_ne O_out hOout_Uc E hEU
          have hUc_re : Uᶜ = {O_in, O_out, O₃} := by
            rw [hUc_123]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            have hp : x ∈ ({O₁, O₂} : Finset I) ↔ x ∈ ({O_in, O_out} : Finset I) := by rw [hpair]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp; tauto
          have hz_3in : V.valuation (z O₃ - z O_in) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOin_mem
            rcases hOin_mem with rfl | rfl <;> [exact hz31_eq; exact hz32_eq]
          have hz_3out : V.valuation (z O₃ - z O_out) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOout_mem
            rcases hOout_mem with rfl | rfl <;> [exact hz31_eq; exact hz32_eq]
          have hz3_2in : V.valuation (z O₃ + 2 * z O_in) < a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hOin_mem
            rcases hOin_mem with rfl | rfl <;> [exact hz3_21; exact hz3_22]
          -- Cancellation at O₃ (from O₃'s z-row) and at E (from E's z-row using hU_zNet_lt_a)!
          have hc_O3 : V.valuation (m (1 / 4) O_in * force u z O₃ O_in + m (1 / 4) E * force u z O₃ E) < L ^ 3 * a := by
            have htot := H.E.left.2 O₃
            have hsum : ∑ l : I, m (1 / 4) l * force u z O₃ l = z O₃ := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl U, hUc_re, Finset.sum_insert (by simp [hOin_ne_out, hOin3]),
              Finset.sum_pair hOout3, ← Finset.add_sum_erase _ _ hEU] at hsum
            have hrew : m (1 / 4) O_in * force u z O₃ O_in + m (1 / 4) E * force u z O₃ E =
                z O₃ - m (1 / 4) O_out * force u z O₃ O_out -
                ∑ x ∈ U.erase E, m (1 / 4) x * force u z O₃ x := by
              simp only [force, sub_self, mul_zero, add_zero] at hsum
              unfold force; linear_combination hsum
            rw [hrew]
            apply V.valuation.map_sub_lt (V.valuation.map_sub_lt ((gz O₃).trans_lt hL3a_gt) _) _
            · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm O₃ O_out, hz_3out]
              exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hu_out3 zero_le (by decide : 3 ≠ 0)) H.ap
            · apply smallSum (H.ap.trans hL3a_gt); intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_Ox O₃ hO₃ x (Finset.mem_erase.mp hx).2]
              exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hu_er_lt1 O₃ hO₃ x hx) (by decide : 3 ≠ 0))).trans hL3a_gt
          have hc_E : V.valuation (m (1 / 4) O_in * force u z E O_in + m (1 / 4) O₃ * force u z E O₃) < L ^ 3 * a := by
            have htot := H.E.left.2 E
            have hsum : ∑ l : I, m (1 / 4) l * force u z E l = z E := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl U, hUc_re, Finset.sum_insert (by simp [hOin_ne_out, hOin3]),
              Finset.sum_pair hOout3] at hsum
            have hrew : m (1 / 4) O_in * force u z E O_in + m (1 / 4) O₃ * force u z E O₃ =
                z E - (∑ l ∈ U, m (1 / 4) l * force u z E l) - m (1 / 4) O_out * force u z E O_out := by
              linear_combination hsum
            rw [hrew]
            apply V.valuation.map_sub_lt (V.valuation.map_sub_lt ((gz E).trans_lt hL3a_gt)
              ((hU_zNet_lt_a E hEU).trans hL3a_gt))
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm E O_out, hz_xO E hEU O_out hOout_Uc]
            exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hu_outE zero_le (by decide : 3 ≠ 0)) H.ap
          -- Build CancellingTriple (1/4) c V u w z O₃ E O_in (note: cancellation required at first two args O₃ and E!)
          have hT : CancellingTriple (1 / 4) c V u w z O₃ E O_in :=
            ⟨H.hm, H.hv, H.E.swap, hO3E, hOin3.symm, hOinE.symm,
             by have hf1 : V.valuation (force u z O₃ E) = L ^ 3 * a := by
                  rw [force, map_mul, map_pow, hu_3E, hz_Ox O₃ hO₃ E hEU]
                have hf2 : V.valuation (force u z O₃ O_in) = L ^ 3 * a := by
                  rw [force, map_mul, map_pow, H.E.symm O₃ O_in, hu_in3, hz_3in]
                rw [hf1, hf2, max_self, add_comm]; exact hc_O3,
             by have hf1 : V.valuation (force u z E O_in) = L ^ 3 * a := by
                  rw [force, map_mul, map_pow, H.E.symm E O_in, hu_inE, hz_xO E hEU O_in hOin_Uc]
                have hf2 : V.valuation (force u z E O₃) = L ^ 3 * a := by
                  rw [force, map_mul, map_pow, H.E.symm E O₃, hu_3E, hz_xO E hEU O₃ hO₃]
                rw [hf1, hf2, max_self]; exact hc_E⟩
          -- Apply quarter_noncancel_or_midpoint!
          rcases hT.quarter_noncancel_or_midpoint with ⟨_, v₀, hLv₀, hv₀_im, _⟩ | ⟨x₁, x₂, hTeq, hx_mid⟩
          · -- Noncollinear contradicts Lead V ((z E - z O_in) / (z O_in - z O₃)) (-(1 / 3)) ∈ ℝ!
            have hL_real : Lead V ((z E - z O_in) / (z O_in - z O₃)) (-(1 / 3 : ℂ)) := by
              have hz_in3 : V.valuation (z O_in - z O₃) = a := by rw [V.valuation.map_sub_swap]; exact hz_3in
              have hden_ne : z O_in - z O₃ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hz_in3.symm)
              have h3c : (3 : K) * constC (1 / 3 : ℂ) = 1 := by
                rw [show (3 : K) = constC (3 : ℂ) from rfl, ← map_mul]; norm_num
              change V.valuation ((z E - z O_in) / (z O_in - z O₃) - constC (-(1 / 3 : ℂ))) < 1
              have hnum2 : (z E - z O_in) - constC (-(1 / 3 : ℂ)) * (z O_in - z O₃) =
                  z E - constC (1 / 3 : ℂ) * (z O₃ + 2 * z O_in) := by
                rw [map_neg]
                have hzero : z O_in * (3 * constC (1 / 3 : ℂ)) = z O_in := by rw [h3c, mul_one]
                linear_combination hzero
              rw [show (z E - z O_in) / (z O_in - z O₃) - constC (-(1 / 3 : ℂ)) =
                  ((z E - z O_in) - constC (-(1 / 3 : ℂ)) * (z O_in - z O₃)) / (z O_in - z O₃) by
                    field_simp [hden_ne], hnum2, V.valuation.map_div, hz_in3, div_lt_one₀ H.ap]
              apply V.valuation.map_sub_lt (hzU_lt E hEU)
              rw [map_mul, const_unit H.hv (1 / 3 : ℂ) (by norm_num), one_mul]
              exact hz3_2in
            have hv_eq : v₀ = -(1 / 3) := Lead.unique hLv₀ hL_real H.hv
            exact hv₀_im (by rw [hv_eq]; norm_num)
          · -- Midpoint triple forces E = 5 and V(z O_in + z O₃ - 2 * z 5) < a, contradicting V(z O₃ + 2 * z O_in) < a!
            have h5_in : (5 : I) ∈ ({O₃, E, O_in} : Finset I) := hTeq.symm ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h5_in
            have hE5 : E = 5 := by
              rcases h5_in with h | h | h
              · exact (hO_ne5 O₃ hO₃ h.symm).elim
              · exact h.symm
              · exact (hO_ne5 O_in hOin_Uc h.symm).elim
            -- {x₁, x₂} = {O₃, O_in}, so V(z x₁ + z x₂ - 2 * z 5) < a ⇒ V(z O₃ + z O_in - 2 * z 5) < a!
            have hmid_z : V.valuation (z x₁ + z x₂ - 2 * z 5) < a := by
              have hx1_in : x₁ ∈ ({O₃, E, O_in} : Finset I) := hTeq.symm ▸ by simp
              have hx2_in : x₂ ∈ ({O₃, E, O_in} : Finset I) := hTeq.symm ▸ by simp
              have hx12_z : V.valuation (z x₁ - z x₂) = a := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in hx2_in
                rcases hx1_in with rfl | rfl | rfl
                · rcases hx2_in with h | h | rfl
                  · exact (hx_mid.1 h.symm).elim
                  · exact (hx_mid.2.2.1 (h.trans hE5)).elim
                  · exact hz_3in
                · exact (hx_mid.2.1 hE5).elim
                · rcases hx2_in with rfl | h | h
                  · rw [V.valuation.map_sub_swap]; exact hz_3in
                  · exact (hx_mid.2.2.1 (h.trans hE5)).elim
                  · exact (hx_mid.1 h.symm).elim
              have hx12_ne : z x₁ - z x₂ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hx12_z.symm)
              have hL : V.valuation ((z x₁ - z 5) / (z x₁ - z x₂) - constC (1 / 2 : ℂ)) < 1 := hx_mid.2.2.2.1
              have hc2 : (constC (1 / 2 : ℂ) : K) * 2 = 1 := by
                rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
              have hrew : z x₁ + z x₂ - 2 * z 5 =
                  2 * (z x₁ - z x₂) * ((z x₁ - z 5) / (z x₁ - z x₂) - constC (1 / 2 : ℂ)) := by
                have h1 : 2 * (z x₁ - z x₂) * ((z x₁ - z 5) / (z x₁ - z x₂)) = 2 * (z x₁ - z 5) := by
                  field_simp [hx12_ne]
                have h2 : 2 * (z x₁ - z x₂) * constC (1 / 2 : ℂ) = z x₁ - z x₂ := by
                  calc 2 * (z x₁ - z x₂) * constC (1 / 2 : ℂ)
                      = (z x₁ - z x₂) * (constC (1 / 2 : ℂ) * 2) := by ring
                    _ = z x₁ - z x₂ := by rw [hc2, mul_one]
                linear_combination -h1 + h2
              rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hx12_z]
              exact mul_lt_of_lt_one_right H.ap hL
            have hsum_3in : V.valuation (z O₃ + z O_in - 2 * z 5) < a := by
              have hx1_in : x₁ ∈ ({O₃, E, O_in} : Finset I) := hTeq.symm ▸ by simp
              have hx2_in : x₂ ∈ ({O₃, E, O_in} : Finset I) := hTeq.symm ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in hx2_in
              rcases hx1_in with rfl | rfl | rfl
              · rcases hx2_in with h | h | rfl
                · exact (hx_mid.1 h.symm).elim
                · exact (hx_mid.2.2.1 (h.trans hE5)).elim
                · exact hmid_z
              · exact (hx_mid.2.1 hE5).elim
              · rcases hx2_in with rfl | h | h
                · simpa only [add_comm] using hmid_z
                · exact (hx_mid.2.2.1 (h.trans hE5)).elim
                · exact (hx_mid.1 h.symm).elim
            have hzOin_lt : V.valuation (z O_in) < a := by
              rw [show z O_in = (z O₃ + 2 * z O_in) - (z O₃ + z O_in - 2 * z 5) - 2 * z 5 by ring]
              exact V.valuation.map_sub_lt (V.valuation.map_sub_lt hz3_2in hsum_3in)
                (by rw [map_mul, val_two H.hv, one_mul]; exact hC0)
            exact hzOin_lt.ne (hzO_eq O_in hOin_Uc)
        -- 5. Show one of the two triples {O₁, O₃, E} or {O₂, O₃, E} is a full L-cluster!
        -- First: neither E nor O₃ can have exactly ONE L-neighbor in S!
        have hE_not_one : ∀ y ∈ Uᶜ, V.valuation (u y E) = L →
            ∃ y' ∈ Uᶜ, y' ≠ y ∧ V.valuation (u y' E) = L := by
          intro y hy hu_y
          by_contra hno; push Not at hno
          have htot := H.E.left.2 E
          have hsum : ∑ l : I, m (1 / 4) l * force u z E l = z E := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U, ← Finset.add_sum_erase _ _ hy, hO_m y hy, one_mul] at hsum
          have hrew : force u z E y = z E - (∑ l ∈ U, m (1 / 4) l * force u z E l) -
              ∑ y' ∈ Uᶜ.erase y, m (1 / 4) y' * force u z E y' := by linear_combination hsum
          have hval : V.valuation (force u z E y) = L ^ 3 * a := by
            rw [force, map_mul, map_pow, H.E.symm E y, hu_y, hz_xO E hEU y hy]
          have hlt : V.valuation (force u z E y) < L ^ 3 * a := by
            rw [hrew]
            apply V.valuation.map_sub_lt (V.valuation.map_sub_lt ((gz E).trans_lt hL3a_gt)
              ((hU_zNet_lt_a E hEU).trans hL3a_gt))
            apply smallSum (H.ap.trans hL3a_gt); intro y' hy'
            have ⟨hy'y, hy'Uc⟩ := Finset.mem_erase.mp hy'
            have hu_le : V.valuation (u y' E) ≤ L := by
              rw [hUc_123] at hy'Uc; simp only [Finset.mem_insert, Finset.mem_singleton] at hy'Uc
              rcases hy'Uc with rfl | rfl | rfl <;> assumption
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm E y', hz_xO E hEU y' hy'Uc]
            exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hu_le.lt_of_ne (hno y' hy'Uc hy'y)) zero_le (by decide : 3 ≠ 0)) H.ap
          exact hlt.ne hval
        have hO3_not_one : ∀ y ∈ ({O₁, O₂, E} : Finset I), V.valuation (u y O₃) = L →
            ∃ y' ∈ ({O₁, O₂, E} : Finset I), y' ≠ y ∧ V.valuation (u y' O₃) = L := by
          intro y hy hu_y
          by_contra hno; push Not at hno
          have htot := H.E.left.2 O₃
          have hsum : ∑ l : I, m (1 / 4) l * force u z O₃ l = z O₃ := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          have hS3 : ({O₁, O₂, E} : Finset I) = S.erase O₃ := by
            ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, hUc_123, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨hO31.symm, .inr (.inl rfl)⟩
              · exact ⟨hO32.symm, .inr (.inr (.inl rfl))⟩
              · exact ⟨hO3E.symm, .inl rfl⟩
            · rintro ⟨hx3, rfl | rfl | rfl | rfl⟩
              · exact .inr (.inr rfl)
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact (hx3 rfl).elim
          rw [← Finset.sum_add_sum_compl S, hS_compl, ← Finset.add_sum_erase _ _ (Finset.mem_insert_of_mem hO₃),
            ← hS3, ← Finset.add_sum_erase _ _ hy] at hsum
          simp only [force, sub_self, mul_zero, zero_add] at hsum
          have hrew : m (1 / 4) y * force u z O₃ y = z O₃ -
              (∑ y' ∈ ({O₁, O₂, E} : Finset I).erase y, m (1 / 4) y' * force u z O₃ y') -
              ∑ x ∈ U.erase E, m (1 / 4) x * force u z O₃ x := by
            unfold force; linear_combination hsum
          have hz_3y : V.valuation (z O₃ - z y) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with hy1 | hy2 | hyE
            · rw [hy1]; exact hz31_eq
            · rw [hy2]; exact hz32_eq
            · rw [hyE]; exact hz_Ox O₃ hO₃ E hEU
          have hval : V.valuation (m (1 / 4) y * force u z O₃ y) = L ^ 3 * a := by
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm O₃ y, hu_y, hz_3y]
          have hlt : V.valuation (m (1 / 4) y * force u z O₃ y) < L ^ 3 * a := by
            rw [hrew]
            apply V.valuation.map_sub_lt (V.valuation.map_sub_lt ((gz O₃).trans_lt hL3a_gt) _) _
            · apply smallSum (H.ap.trans hL3a_gt); intro y' hy'
              have ⟨hy'y, hy'in⟩ := Finset.mem_erase.mp hy'
              have hu_le : V.valuation (u y' O₃) ≤ L := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy'in
                rcases hy'in with rfl | rfl | rfl
                · exact hu13_le
                · exact hu23_le
                · rw [H.E.symm]; exact hu3E_le
              have hz_3y' : V.valuation (z O₃ - z y') = a := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy'in
                rcases hy'in with hy1 | hy2 | hyE
                · rw [hy1]; exact hz31_eq
                · rw [hy2]; exact hz32_eq
                · rw [hyE]; exact hz_Ox O₃ hO₃ E hEU
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm O₃ y', hz_3y']
              exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hu_le.lt_of_ne (hno y' hy'in hy'y)) zero_le (by decide : 3 ≠ 0)) H.ap
            · apply smallSum (H.ap.trans hL3a_gt); intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_Ox O₃ hO₃ x (Finset.mem_erase.mp hx).2]
              exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hu_er_lt1 O₃ hO₃ x hx) (by decide : 3 ≠ 0))).trans hL3a_gt
          exact hlt.ne hval
        -- Helper: cannot have both O₁ and O₂ connected to the same X ∈ {O₃, E} at scale L!
        have hnot_both_E : ¬(V.valuation (u O₁ E) = L ∧ V.valuation (u O₂ E) = L) := by
          rintro ⟨h1, h2⟩
          have hw1 := (hu_eq_L_iff O₁ E hO1E (hz_Ox O₁ hO₁ E hEU) hu1E_le).mp h1
          have hw2 := (hu_eq_L_iff O₂ E hO2E (hz_Ox O₂ hO₂ E hEU) hu2E_le).mp h2
          have h12' : V.valuation (w O₁ - w O₂) ≤ (L ^ 2 * a)⁻¹ := by
            rw [show w O₁ - w O₂ = (w O₁ - w E) - (w O₂ - w E) by ring]; exact V.valuation.map_sub_le hw1 hw2
          exact hw12_gt.not_ge h12'
        have hnot_both_3 : ¬(V.valuation (u O₁ O₃) = L ∧ V.valuation (u O₂ O₃) = L) := by
          rintro ⟨h1, h2⟩
          have hw1 := (hu_eq_L_iff O₁ O₃ hO31.symm (by rw [V.valuation.map_sub_swap]; exact hz31_eq) hu13_le).mp h1
          have hw2 := (hu_eq_L_iff O₂ O₃ hO32.symm (by rw [V.valuation.map_sub_swap]; exact hz32_eq) hu23_le).mp h2
          have h12' : V.valuation (w O₁ - w O₂) ≤ (L ^ 2 * a)⁻¹ := by
            rw [show w O₁ - w O₂ = (w O₁ - w O₃) - (w O₂ - w O₃) by ring]; exact V.valuation.map_sub_le hw1 hw2
          exact hw12_gt.not_ge h12'
        -- Transitivity of w-gap ≤ (L^2 * a)⁻¹: any two of {13, 1E, 3E} implies the third, and same for O₂!
        have htrans1 : (V.valuation (u O₁ E) = L ∧ V.valuation (u O₃ E) = L → V.valuation (u O₁ O₃) = L) ∧
            (V.valuation (u O₁ O₃) = L ∧ V.valuation (u O₃ E) = L → V.valuation (u O₁ E) = L) ∧
            (V.valuation (u O₁ O₃) = L ∧ V.valuation (u O₁ E) = L → V.valuation (u O₃ E) = L) := by
          refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
          · have hw1 := (hu_eq_L_iff O₁ E hO1E (hz_Ox O₁ hO₁ E hEU) hu1E_le).mp h1
            have hw2 := (hu_eq_L_iff O₃ E hO3E (hz_Ox O₃ hO₃ E hEU) hu3E_le).mp h2
            exact (hu_eq_L_iff O₁ O₃ hO31.symm (by rw [V.valuation.map_sub_swap]; exact hz31_eq) hu13_le).mpr
              (by rw [show w O₁ - w O₃ = (w O₁ - w E) - (w O₃ - w E) by ring]; exact V.valuation.map_sub_le hw1 hw2)
          · have hw1 := (hu_eq_L_iff O₁ O₃ hO31.symm (by rw [V.valuation.map_sub_swap]; exact hz31_eq) hu13_le).mp h1
            have hw2 := (hu_eq_L_iff O₃ E hO3E (hz_Ox O₃ hO₃ E hEU) hu3E_le).mp h2
            exact (hu_eq_L_iff O₁ E hO1E (hz_Ox O₁ hO₁ E hEU) hu1E_le).mpr
              (by rw [show w O₁ - w E = (w O₁ - w O₃) + (w O₃ - w E) by ring]; exact V.valuation.map_add_le hw1 hw2)
          · have hw1 := (hu_eq_L_iff O₁ O₃ hO31.symm (by rw [V.valuation.map_sub_swap]; exact hz31_eq) hu13_le).mp h1
            have hw2 := (hu_eq_L_iff O₁ E hO1E (hz_Ox O₁ hO₁ E hEU) hu1E_le).mp h2
            exact (hu_eq_L_iff O₃ E hO3E (hz_Ox O₃ hO₃ E hEU) hu3E_le).mpr
              (by rw [show w O₃ - w E = (w O₁ - w E) - (w O₁ - w O₃) by ring]; exact V.valuation.map_sub_le hw2 hw1)
        have htrans2 : (V.valuation (u O₂ E) = L ∧ V.valuation (u O₃ E) = L → V.valuation (u O₂ O₃) = L) ∧
            (V.valuation (u O₂ O₃) = L ∧ V.valuation (u O₃ E) = L → V.valuation (u O₂ E) = L) ∧
            (V.valuation (u O₂ O₃) = L ∧ V.valuation (u O₂ E) = L → V.valuation (u O₃ E) = L) := by
          refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
          · have hw1 := (hu_eq_L_iff O₂ E hO2E (hz_Ox O₂ hO₂ E hEU) hu2E_le).mp h1
            have hw2 := (hu_eq_L_iff O₃ E hO3E (hz_Ox O₃ hO₃ E hEU) hu3E_le).mp h2
            exact (hu_eq_L_iff O₂ O₃ hO32.symm (by rw [V.valuation.map_sub_swap]; exact hz32_eq) hu23_le).mpr
              (by rw [show w O₂ - w O₃ = (w O₂ - w E) - (w O₃ - w E) by ring]; exact V.valuation.map_sub_le hw1 hw2)
          · have hw1 := (hu_eq_L_iff O₂ O₃ hO32.symm (by rw [V.valuation.map_sub_swap]; exact hz32_eq) hu23_le).mp h1
            have hw2 := (hu_eq_L_iff O₃ E hO3E (hz_Ox O₃ hO₃ E hEU) hu3E_le).mp h2
            exact (hu_eq_L_iff O₂ E hO2E (hz_Ox O₂ hO₂ E hEU) hu2E_le).mpr
              (by rw [show w O₂ - w E = (w O₂ - w O₃) + (w O₃ - w E) by ring]; exact V.valuation.map_add_le hw1 hw2)
          · have hw1 := (hu_eq_L_iff O₂ O₃ hO32.symm (by rw [V.valuation.map_sub_swap]; exact hz32_eq) hu23_le).mp h1
            have hw2 := (hu_eq_L_iff O₂ E hO2E (hz_Ox O₂ hO₂ E hEU) hu2E_le).mp h2
            exact (hu_eq_L_iff O₃ E hO3E (hz_Ox O₃ hO₃ E hEU) hu3E_le).mpr
              (by rw [show w O₃ - w E = (w O₂ - w E) - (w O₂ - w O₃) by ring]; exact V.valuation.map_sub_le hw2 hw1)
        -- Finish by checking which of the 5 links achieves the max L!
        have hL_ach : V.valuation (u O₁ O₃) = L ∨ V.valuation (u O₂ O₃) = L ∨
            V.valuation (u O₁ E) = L ∨ V.valuation (u O₂ E) = L ∨ V.valuation (u O₃ E) = L := by
          dsimp only [L]
          rcases max_choice (V.valuation (u O₁ O₃)) (max (V.valuation (u O₂ O₃))
              (max (V.valuation (u O₁ E)) (max (V.valuation (u O₂ E)) (V.valuation (u O₃ E))))) with h | h
          · exact .inl h.symm
          · rw [h]
            rcases max_choice (V.valuation (u O₂ O₃))
                (max (V.valuation (u O₁ E)) (max (V.valuation (u O₂ E)) (V.valuation (u O₃ E)))) with h2 | h2
            · exact .inr (.inl h2.symm)
            · rw [h2]
              rcases max_choice (V.valuation (u O₁ E)) (max (V.valuation (u O₂ E)) (V.valuation (u O₃ E))) with h3 | h3
              · exact .inr (.inr (.inl h3.symm))
              · rw [h3]
                rcases max_choice (V.valuation (u O₂ E)) (V.valuation (u O₃ E)) with h4 | h4
                · exact .inr (.inr (.inr (.inl h4.symm)))
                · exact .inr (.inr (.inr (.inr h4.symm)))
        have hclose1 : V.valuation (u O₁ O₃) = L → V.valuation (u O₁ E) = L → V.valuation (u O₃ E) = L → False :=
          fun h13' h1E' h3E' => hkill_triple O₁ O₂ rfl h13' h1E' h3E'
            (hu23_le.lt_of_ne fun e => hnot_both_3 ⟨h13', e⟩)
            (hu2E_le.lt_of_ne fun e => hnot_both_E ⟨h1E', e⟩)
        have hclose2 : V.valuation (u O₂ O₃) = L → V.valuation (u O₂ E) = L → V.valuation (u O₃ E) = L → False :=
          fun h23' h2E' h3E' => hkill_triple O₂ O₁ (by rw [Finset.pair_comm]) h23' h2E' h3E'
            (hu13_le.lt_of_ne fun e => hnot_both_3 ⟨e, h23'⟩)
            (hu1E_le.lt_of_ne fun e => hnot_both_E ⟨e, h2E'⟩)
        rcases hL_ach with h13' | h23' | h1E' | h2E' | h3E'
        · obtain ⟨y', hy', hy'1, huy'⟩ := hO3_not_one O₁ (by simp) h13'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact (hy'1 rfl).elim
          · exact hnot_both_3 ⟨h13', huy'⟩
          · rw [H.E.symm] at huy'
            exact hclose1 h13' (htrans1.2.1 ⟨h13', huy'⟩) huy'
        · obtain ⟨y', hy', hy'2, huy'⟩ := hO3_not_one O₂ (by simp) h23'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact hnot_both_3 ⟨huy', h23'⟩
          · exact (hy'2 rfl).elim
          · rw [H.E.symm] at huy'
            exact hclose2 h23' (htrans2.2.1 ⟨h23', huy'⟩) huy'
        · obtain ⟨y', hy', hy'1, huy'⟩ := hE_not_one O₁ hO₁ h1E'
          rw [hUc_123] at hy'; simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact (hy'1 rfl).elim
          · exact hnot_both_E ⟨h1E', huy'⟩
          · exact hclose1 (htrans1.1 ⟨h1E', huy'⟩) h1E' huy'
        · obtain ⟨y', hy', hy'2, huy'⟩ := hE_not_one O₂ hO₂ h2E'
          rw [hUc_123] at hy'; simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact hnot_both_E ⟨huy', h2E'⟩
          · exact (hy'2 rfl).elim
          · exact hclose2 (htrans2.1 ⟨h2E', huy'⟩) h2E' huy'
        · obtain ⟨y', hy', hy'3, huy'⟩ := hE_not_one O₃ hO₃ h3E'
          rw [hUc_123] at hy'; simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact hclose1 (htrans1.1 ⟨huy', h3E'⟩) huy' h3E'
          · exact hclose2 (htrans2.1 ⟨huy', h3E'⟩) huy' h3E'
          · exact (hy'3 rfl).elim

  · -- Case 1: C ≠ 0 (V(z 5) = a), body.tex L2507-2520
    have hz5 : V.valuation (z 5) = a := (gz 5).eq_of_not_lt hC0
    have hzU : ∀ x ∈ U, V.valuation (z x) = a := fun x hx => by
      rw [show z x = (z x - z 5) + z 5 by ring]
      exact (V.valuation.map_add_eq_of_lt_right (((hU.close hx h5U).trans_lt hδa).trans_eq hz5.symm)).trans hz5
    -- Every x ∈ U must have a unique matching outsider O ∈ Uᶜ with V(w x - w O) < b!
    have hmatch : ∀ x ∈ U, ∃ O ∈ Uᶜ, V.valuation (w x - w O) < b := by
      intro x hx
      by_contra hno; push Not at hno
      have htot := H.E.left.2 x
      have hsum : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl U] at hsum
      have hlt : V.valuation (z x) < a := by
        rw [← hsum]
        apply V.valuation.map_add_lt (hU_zNet_lt_a x hx)
        apply smallSum H.ap; intro O hO
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_xO x hx O hO]
        have hwxO : V.valuation (w x - w O) = b := le_antisymm (V.valuation.map_sub_le (gw x) (gw O)) (hno O hO)
        exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (hz_xO x hx O hO) hwxO) (by decide : 3 ≠ 0))
      exact hlt.ne (hzU x hx)
    obtain ⟨O₁, hO₁, hw1⟩ := hmatch p₁ hp1U
    obtain ⟨O₂, hO₂, hw2⟩ := hmatch p₂ hp2U
    obtain ⟨O₅, hO₅, hw5⟩ := hmatch 5 h5U
    have huniq : ∀ x ∈ U, ∀ y ∈ U, ∀ O : I, V.valuation (w x - w O) < b → V.valuation (w y - w O) < b → x = y := by
      intro x hx y hy O h1 h2; by_contra hne
      have hlt : V.valuation (w x - w y) < b := by
        rw [show w x - w y = (w x - w O) - (w y - w O) by ring]; exact V.valuation.map_sub_lt h1 h2
      exact hlt.ne (hw_sep x hx y hy hne)
    have hO12 : O₁ ≠ O₂ := fun e => hmid.1 (huniq p₁ hp1U p₂ hp2U O₁ hw1 (e ▸ hw2))
    have hO15 : O₁ ≠ O₅ := fun e => hmid.2.1 (huniq p₁ hp1U 5 h5U O₁ hw1 (e ▸ hw5))
    have hO25 : O₂ ≠ O₅ := fun e => hmid.2.2.1 (huniq p₂ hp2U 5 h5U O₂ hw2 (e ▸ hw5))
    have hUc_125 : Uᶜ = {O₁, O₂, O₅} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hO12, hO15]), Finset.card_pair hO25, hUc_card]
    -- Outsiders have pairwise w-gap b!
    have hw_O12 : V.valuation (w O₁ - w O₂) = b := by
      have h12 := hw_sep p₁ hp1U p₂ hp2U hmid.1
      rw [show w O₁ - w O₂ = (w p₁ - w p₂) - (w p₁ - w O₁) + (w p₂ - w O₂) by ring]
      exact (V.valuation.map_add_eq_of_lt_left (hw2.trans_eq
        ((V.valuation.map_sub_eq_of_lt_left (hw1.trans_eq h12.symm)).trans h12).symm)).trans
        ((V.valuation.map_sub_eq_of_lt_left (hw1.trans_eq h12.symm)).trans h12)
    have hw_O15 : V.valuation (w O₁ - w O₅) = b := by
      have h15 := hw_sep p₁ hp1U 5 h5U hmid.2.1
      rw [show w O₁ - w O₅ = (w p₁ - w 5) - (w p₁ - w O₁) + (w 5 - w O₅) by ring]
      exact (V.valuation.map_add_eq_of_lt_left (hw5.trans_eq
        ((V.valuation.map_sub_eq_of_lt_left (hw1.trans_eq h15.symm)).trans h15).symm)).trans
        ((V.valuation.map_sub_eq_of_lt_left (hw1.trans_eq h15.symm)).trans h15)
    have hw_O25 : V.valuation (w O₂ - w O₅) = b := by
      have h25 := hw_sep p₂ hp2U 5 h5U hmid.2.2.1
      rw [show w O₂ - w O₅ = (w p₂ - w 5) - (w p₂ - w O₂) + (w 5 - w O₅) by ring]
      exact (V.valuation.map_add_eq_of_lt_left (hw5.trans_eq
        ((V.valuation.map_sub_eq_of_lt_left (hw2.trans_eq h25.symm)).trans h25).symm)).trans
        ((V.valuation.map_sub_eq_of_lt_left (hw2.trans_eq h25.symm)).trans h25)
    -- Non-matched cross pairs (x, O) have V(w x - w O) = b and V(u x O) < 1!
    have hnonmatch : ∀ x ∈ U, ∀ O ∈ Uᶜ,
        ((x = p₁ ∧ O ≠ O₁) ∨ (x = p₂ ∧ O ≠ O₂) ∨ (x = 5 ∧ O ≠ O₅)) →
        V.valuation (w x - w O) = b ∧ V.valuation (u x O) < 1 := by
      intro x hx O hO hcond
      have hwxO : V.valuation (w x - w O) = b := by
        rcases hcond with ⟨hx1, hne⟩ | ⟨hx2, hne⟩ | ⟨hx5, hne⟩
        · rw [hx1]
          have hwOO : V.valuation (w O₁ - w O) = b := by
            rw [hUc_125] at hO; simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h1' | h2' | h5'
            · exact (hne h1').elim
            · rw [h2']; exact hw_O12
            · rw [h5']; exact hw_O15
          rw [show w p₁ - w O = (w p₁ - w O₁) + (w O₁ - w O) by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hw1.trans_eq hwOO.symm)).trans hwOO
        · rw [hx2]
          have hwOO : V.valuation (w O₂ - w O) = b := by
            rw [hUc_125] at hO; simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h1' | h2' | h5'
            · rw [h1', V.valuation.map_sub_swap]; exact hw_O12
            · exact (hne h2').elim
            · rw [h5']; exact hw_O25
          rw [show w p₂ - w O = (w p₂ - w O₂) + (w O₂ - w O) by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hw2.trans_eq hwOO.symm)).trans hwOO
        · rw [hx5]
          have hwOO : V.valuation (w O₅ - w O) = b := by
            rw [hUc_125] at hO; simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h1' | h2' | h5'
            · rw [h1', V.valuation.map_sub_swap]; exact hw_O15
            · rw [h2', V.valuation.map_sub_swap]; exact hw_O25
            · exact (hne h5').elim
          rw [show w 5 - w O = (w 5 - w O₅) + (w O₅ - w O) by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hw5.trans_eq hwOO.symm)).trans hwOO
      exact ⟨hwxO, u_lt_one_of_ab_q H (hz_xO x hx O hO) hwxO⟩
    -- Each matched pair (x, O_x) satisfies V(z x - force u z x O_x) < a and V(u x O_x) = 1!
    have hmatch_z : ∀ (x O_x : I), (x = p₁ ∧ O_x = O₁) ∨ (x = p₂ ∧ O_x = O₂) ∨ (x = 5 ∧ O_x = O₅) →
        V.valuation (z x - force u z x O_x) < a ∧ V.valuation (u x O_x) = 1 := by
      intro x O_x hpair
      have hxU : x ∈ U := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hOxUc : O_x ∈ Uᶜ := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have htot := H.E.left.2 x
      have hsum : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl U, ← Finset.add_sum_erase _ _ hOxUc, hO_m O_x hOxUc, one_mul] at hsum
      have hrew : z x - force u z x O_x =
          (∑ l ∈ U, m (1 / 4) l * force u z x l) + ∑ O ∈ Uᶜ.erase O_x, m (1 / 4) O * force u z x O := by
        linear_combination -hsum
      have hdiff : V.valuation (z x - force u z x O_x) < a := by
        rw [hrew]
        apply V.valuation.map_add_lt (hU_zNet_lt_a x hxU)
        apply smallSum H.ap; intro O hO
        have ⟨hOne, hOUc⟩ := Finset.mem_erase.mp hO
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_xO x hxU O hOUc]
        have hcond : (x = p₁ ∧ O ≠ O₁) ∨ (x = p₂ ∧ O ≠ O₂) ∨ (x = 5 ∧ O ≠ O₅) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨rfl, hOne⟩
          · exact .inr (.inl ⟨rfl, hOne⟩)
          · exact .inr (.inr ⟨rfl, hOne⟩)
        exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hnonmatch x hxU O hOUc hcond).2 (by decide : 3 ≠ 0))
      have hfv : V.valuation (force u z x O_x) = a := by
        rw [show force u z x O_x = z x - (z x - force u z x O_x) by ring]
        exact (V.valuation.map_sub_eq_of_lt_left (hdiff.trans_eq (hzU x hxU).symm)).trans (hzU x hxU)
      rw [force, map_mul, map_pow, hz_xO x hxU O_x hOxUc] at hfv
      have hu3 : V.valuation (u x O_x) ^ 3 = 1 :=
        mul_right_cancel₀ H.ap.ne' (hfv.trans (one_mul a).symm)
      have hu1 : V.valuation (u x O_x) = 1 := by
        have := (pow_eq_one_iff_of_nonneg (zero_le : (0 : V.ValueGroup) ≤ V.valuation (u x O_x)) (by decide : 3 ≠ 0)).mp hu3
        exact this
      exact ⟨hdiff, hu1⟩
    have ⟨hmz1, hu11⟩ := hmatch_z p₁ O₁ (.inl ⟨rfl, rfl⟩)
    have ⟨hmz2, hu22⟩ := hmatch_z p₂ O₂ (.inr (.inl ⟨rfl, rfl⟩))
    have ⟨hmz5, hu55⟩ := hmatch_z 5 O₅ (.inr (.inr ⟨rfl, rfl⟩))
    -- 3. No outsider pair has V(u O_i O_j) > 1 (else {O₁, O₂, O₅} is a collinear ordinary CancellingTriple)!
    have hu_OO_le1 : V.valuation (u O₁ O₂) ≤ 1 ∧ V.valuation (u O₁ O₅) ≤ 1 ∧ V.valuation (u O₂ O₅) ≤ 1 := by
      set L := max (V.valuation (u O₁ O₂)) (max (V.valuation (u O₁ O₅)) (V.valuation (u O₂ O₅)))
      have hL_le1 : L ≤ 1 := by
        by_contra hL_gt1; push Not at hL_gt1
        have hL3b_gt : b < L ^ 3 * b := lt_mul_of_one_lt_left H.bp (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0))
        -- For every O ∈ {O₁, O₂, O₅}, all terms from U in O's w-row have val < b < L^3 * b!
        have hO_row_lt : ∀ (O O' O'' : I), Uᶜ = {O, O', O''} → O ≠ O' → O ≠ O'' → O' ≠ O'' →
            V.valuation (force u w O O' + force u w O O'') < L ^ 3 * b := by
          intro O O' O'' hre h1 h2 h3
          have hO : O ∈ Uᶜ := by rw [hre]; simp
          have hO' : O' ∈ Uᶜ := by rw [hre]; simp
          have hO'' : O'' ∈ Uᶜ := by rw [hre]; simp
          have htot := H.E.right.2 O
          have hsum : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl U, hre, Finset.sum_insert (by simp [h1, h2]),
            Finset.sum_pair h3, hO_m O' hO', hO_m O'' hO'', one_mul, one_mul] at hsum
          simp only [force, sub_self, mul_zero, zero_add] at hsum
          have hrew : force u w O O' + force u w O O'' =
              w O - ∑ x ∈ U, m (1 / 4) x * force u w O x := by unfold force; linear_combination hsum
          rw [hrew]
          apply V.valuation.map_sub_lt ((gw O).trans_lt hL3b_gt)
          apply smallSum (H.bp.trans hL3b_gt); intro x hx
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hpair : (x = p₁ ∧ O = O₁) ∨ (x = p₂ ∧ O = O₂) ∨ (x = 5 ∧ O = O₅)
          · rw [force_w_val_of_z_eq H.E (hOx_ne O hO x hx) (hz_Ox O hO x hx) H.ap, H.E.symm O x]
            have hu1 : V.valuation (u x O) = 1 := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            rw [hu1]
            exact ((by rw [div_lt_iff₀ H.ap, mul_comm]; exact H.large : 1 / a < b)).trans hL3b_gt
          · have hcond : (x = p₁ ∧ O ≠ O₁) ∨ (x = p₂ ∧ O ≠ O₂) ∨ (x = 5 ∧ O ≠ O₅) := by
              rw [hU_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact .inl ⟨rfl, fun e => hpair (.inl ⟨rfl, e⟩)⟩
              · exact .inr (.inl ⟨rfl, fun e => hpair (.inr (.inl ⟨rfl, e⟩))⟩)
              · exact .inr (.inr ⟨rfl, fun e => hpair (.inr (.inr ⟨rfl, e⟩))⟩)
            have ⟨hwxO, huxO⟩ := hnonmatch x hx O hO hcond
            rw [force, map_mul, map_pow, H.E.symm O x, V.valuation.map_sub_swap, hwxO]
            exact (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le huxO (by decide : 3 ≠ 0))).trans hL3b_gt
        have hc1 := hO_row_lt O₁ O₂ O₅ hUc_125 hO12 hO15 hO25
        have hc2 := hO_row_lt O₂ O₁ O₅ (by rw [hUc_125]; ext x; simp; tauto) hO12.symm hO25 hO15
        have hc5 := hO_row_lt O₅ O₁ O₂ (by rw [hUc_125]; ext x; simp; tauto) hO15.symm hO25.symm hO12
        -- All 3 outsider links must equal L!
        have heq_of_lt : ∀ {x y : K}, V.valuation (x + y) < L ^ 3 * b →
            V.valuation x = L ^ 3 * b → V.valuation y = L ^ 3 * b := fun {x y} hsum hx => by
          rw [show y = (x + y) - x by ring]
          exact (V.valuation.map_sub_eq_of_lt_right (hsum.trans_eq hx.symm)).trans hx
        have hstep : ∀ {A B C : I}, V.valuation (force u w A B + force u w A C) < L ^ 3 * b →
            V.valuation (w A - w B) = b → V.valuation (w A - w C) = b →
            V.valuation (u A B) = L → V.valuation (u A C) = L := fun {A B C} hsum hwAB hwAC huAB => by
          have hfB : V.valuation (force u w A B) = L ^ 3 * b := by rw [force, map_mul, map_pow, huAB, hwAB]
          have hfC := heq_of_lt hsum hfB
          rw [force, map_mul, map_pow, hwAC] at hfC
          have h3 : V.valuation (u A C) ^ 3 = L ^ 3 := mul_right_cancel₀ H.bp.ne' hfC
          exact (pow_left_inj₀ zero_le (zero_lt_one.trans hL_gt1).le (by decide : 3 ≠ 0)).mp h3
        have hall_L : V.valuation (u O₁ O₂) = L ∧ V.valuation (u O₁ O₅) = L ∧ V.valuation (u O₂ O₅) = L := by
          dsimp only [L]
          rcases max_choice (V.valuation (u O₁ O₂)) (max (V.valuation (u O₁ O₅)) (V.valuation (u O₂ O₅))) with h | h
          · have h12' : V.valuation (u O₁ O₂) = L := h.symm
            have h15' := hstep hc1 hw_O12 hw_O15 h12'
            have h25' := hstep hc2 (by rw [V.valuation.map_sub_swap]; exact hw_O12) hw_O25 (by rw [H.E.symm]; exact h12')
            exact ⟨h12', h15', h25'⟩
          · rcases max_choice (V.valuation (u O₁ O₅)) (V.valuation (u O₂ O₅)) with h2 | h2
            · have h15' : V.valuation (u O₁ O₅) = L := (h.trans h2).symm
              have h12' := hstep (by rwa [add_comm] at hc1) hw_O15 hw_O12 h15'
              have h25' := hstep hc2 (by rw [V.valuation.map_sub_swap]; exact hw_O12) hw_O25 (by rw [H.E.symm]; exact h12')
              exact ⟨h12', h15', h25'⟩
            · have h25' : V.valuation (u O₂ O₅) = L := (h.trans h2).symm
              have h12' : V.valuation (u O₁ O₂) = L := by
                rw [H.E.symm]
                exact hstep (by rwa [add_comm] at hc2) hw_O25 (by rw [V.valuation.map_sub_swap]; exact hw_O12) h25'
              have h15' := hstep hc1 hw_O12 hw_O15 h12'
              exact ⟨h12', h15', h25'⟩
        -- Build CancellingTriple (1/4) c V u z w O₁ O₂ O₅!
        have hT : CancellingTriple (1 / 4) c V u z w O₁ O₂ O₅ :=
          ⟨H.hm, H.hv, H.E, hO12, hO15, hO25,
           by rw [hO_m O₂ hO₂, hO_m O₅ hO₅, one_mul, one_mul]
              have hf1 : V.valuation (force u w O₁ O₂) = L ^ 3 * b := by rw [force, map_mul, map_pow, hall_L.1, hw_O12]
              have hf2 : V.valuation (force u w O₁ O₅) = L ^ 3 * b := by rw [force, map_mul, map_pow, hall_L.2.1, hw_O15]
              rw [hf1, hf2, max_self]; exact hc1,
           by rw [hO_m O₅ hO₅, hO_m O₁ hO₁, one_mul, one_mul]
              have hf1 : V.valuation (force u w O₂ O₅) = L ^ 3 * b := by rw [force, map_mul, map_pow, hall_L.2.2, hw_O25]
              have hf2 : V.valuation (force u w O₂ O₁) = L ^ 3 * b := by
                rw [force, map_mul, map_pow, H.E.symm O₂ O₁, hall_L.1, V.valuation.map_sub_swap, hw_O12]
              rw [hf1, hf2, max_self, add_comm]; exact hc2⟩
        rcases hT.quarter_noncancel_or_midpoint with ⟨_, v₀, hLv₀, hv₀_im, _⟩ | ⟨_, _, hTeq, _⟩
        · -- Collinear w-ratio: (w O₂ - w O₅) / (w O₅ - w O₁) has Lead = 1 ∈ ℝ!
          have hL_one : Lead V ((w O₂ - w O₅) / (w O₅ - w O₁)) 1 := by
            have hden : V.valuation (w O₅ - w O₁) = b := by rw [V.valuation.map_sub_swap]; exact hw_O15
            have hden_ne : w O₅ - w O₁ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hden.symm)
            change V.valuation ((w O₂ - w O₅) / (w O₅ - w O₁) - constC 1) < 1
            rw [map_one, show (w O₂ - w O₅) / (w O₅ - w O₁) - 1 =
                ((w p₁ + w p₂ - 2 * w 5) - (w p₁ - w O₁) - (w p₂ - w O₂) + 2 * (w 5 - w O₅)) / (w O₅ - w O₁) by
                  field_simp [hden_ne]; ring, V.valuation.map_div, hden, div_lt_one₀ H.bp]
            exact V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt hmid_w_sum hw1) hw2)
              (by rw [map_mul, val_two H.hv, one_mul]; exact hw5)
          have hv_eq := Lead.unique hLv₀ hL_one H.hv
          exact hv₀_im (by rw [hv_eq]; norm_num)
        · have h5_in : (5 : I) ∈ ({O₁, O₂, O₅} : Finset I) := hTeq.symm ▸ by simp
          rw [← hUc_125] at h5_in; exact hO_ne5 5 h5_in rfl
      exact ⟨(le_max_left _ _).trans hL_le1,
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_le1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans hL_le1⟩
    -- Vertical z-forces among outsiders are ≤ 1 / b < a!
    have hfz_OO_lt : ∀ O ∈ Uᶜ, ∀ O' ∈ Uᶜ, O ≠ O' → V.valuation (force u z O O') < a := by
      intro O hO O' hO' hOO'
      have hpair_bd : V.valuation (w O - w O') = b ∧ V.valuation (u O O') ≤ 1 := by
        rw [hUc_125] at hO hO'; simp only [Finset.mem_insert, Finset.mem_singleton] at hO hO'
        rcases hO with rfl | rfl | rfl <;> rcases hO' with rfl | rfl | rfl
        · exact (hOO' rfl).elim
        · exact ⟨hw_O12, hu_OO_le1.1⟩
        · exact ⟨hw_O15, hu_OO_le1.2.1⟩
        · exact ⟨by rw [V.valuation.map_sub_swap]; exact hw_O12, by rw [H.E.symm]; exact hu_OO_le1.1⟩
        · exact (hOO' rfl).elim
        · exact ⟨hw_O25, hu_OO_le1.2.2⟩
        · exact ⟨by rw [V.valuation.map_sub_swap]; exact hw_O15, by rw [H.E.symm]; exact hu_OO_le1.2.1⟩
        · exact ⟨by rw [V.valuation.map_sub_swap]; exact hw_O25, by rw [H.E.symm]; exact hu_OO_le1.2.2⟩
        · exact (hOO' rfl).elim
      rw [force_z_val_of_w_eq H.E hOO' hpair_bd.1 H.bp]
      exact (div_le_div_of_nonneg_right hpair_bd.2 H.bp.le).trans_lt (by simpa [one_div] using hbinv_lt_a)
    -- 4. Adding matched z-rows: V(z O_x + m x * z 5) < a!
    have hz_Ox_rel : ∀ (x O_x : I), (x = p₁ ∧ O_x = O₁) ∨ (x = p₂ ∧ O_x = O₂) ∨ (x = 5 ∧ O_x = O₅) →
        V.valuation (z O_x + m (1 / 4) x * z 5) < a := by
      intro x O_x hpair
      have hxU : x ∈ U := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hOxUc : O_x ∈ Uᶜ := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have htot := H.E.left.2 O_x
      have hsum : ∑ l : I, m (1 / 4) l * force u z O_x l = z O_x := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl U, ← Finset.add_sum_erase _ _ hxU] at hsum
      have hdiff_O : V.valuation (z O_x - m (1 / 4) x * force u z O_x x) < a := by
        have hrew : z O_x - m (1 / 4) x * force u z O_x x =
            (∑ y ∈ U.erase x, m (1 / 4) y * force u z O_x y) +
            ∑ O ∈ Uᶜ, m (1 / 4) O * force u z O_x O := by linear_combination -hsum
        rw [hrew]
        apply V.valuation.map_add_lt
        · apply smallSum H.ap; intro y hy
          have ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm O_x y, hz_Ox O_x hOxUc y hyU]
          have hcond : (y = p₁ ∧ O_x ≠ O₁) ∨ (y = p₂ ∧ O_x ≠ O₂) ∨ (y = 5 ∧ O_x ≠ O₅) := by
            rw [hU_eq] at hyU; simp only [Finset.mem_insert, Finset.mem_singleton] at hyU
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hyU with rfl | rfl | rfl
            · exact (hyx rfl).elim
            · exact .inr (.inl ⟨rfl, hO12⟩)
            · exact .inr (.inr ⟨rfl, hO15⟩)
            · exact .inl ⟨rfl, hO12.symm⟩
            · exact (hyx rfl).elim
            · exact .inr (.inr ⟨rfl, hO25⟩)
            · exact .inl ⟨rfl, hO15.symm⟩
            · exact .inr (.inl ⟨rfl, hO25.symm⟩)
            · exact (hyx rfl).elim
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (hnonmatch y hyU O_x hOxUc hcond).2 (by decide : 3 ≠ 0))
        · apply smallSum H.ap; intro O hO
          by_cases hOO : O = O_x
          · subst hOO; simp [force, sub_self, H.ap]
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact hfz_OO_lt O_x hOxUc O hO (Ne.symm hOO)
      have hmz_x : V.valuation (z x - force u z x O_x) < a := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hrew : z O_x + m (1 / 4) x * z 5 =
          (z O_x - m (1 / 4) x * force u z O_x x) + m (1 / 4) x * (z x - force u z x O_x) -
          m (1 / 4) x * (z x - z 5) := by
        have hfl : force u z O_x x = -force u z x O_x := by unfold force; rw [H.E.symm O_x x]; ring
        rw [hfl]; ring
      rw [hrew]
      apply V.valuation.map_sub_lt (V.valuation.map_add_lt hdiff_O _) _
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hmz_x
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact (hU.close hxU h5U).trans_lt hδa
    have hzO1_rel : V.valuation (z O₁ + z 5) < a := by
      have h := hz_Ox_rel p₁ O₁ (.inl ⟨rfl, rfl⟩); rwa [hmp1, one_mul] at h
    have hzO2_rel : V.valuation (z O₂ + z 5) < a := by
      have h := hz_Ox_rel p₂ O₂ (.inr (.inl ⟨rfl, rfl⟩)); rwa [hmp2, one_mul] at h
    have hzO5_rel : V.valuation (z O₅ + realK (1 / 4) * z 5) < a := by
      have h := hz_Ox_rel 5 O₅ (.inr (.inr ⟨rfl, rfl⟩)); rwa [hm5] at h
    -- 5. V(z O₅ - z O₁) = a and V(z O₅ - z O₂) = a ⇒ V(u O₅ O₁) < 1 and V(u O₅ O₂) < 1 ⇒ V(w O₅) < b ⇒ V(w O₁ + w O₂) < b!
    have hz51_eq : V.valuation (z O₅ - z O₁) = a := by
      have h34 : V.valuation (realK (3 / 4) * z 5) = a := by
        rw [map_mul, realK_val5 H.hv (by norm_num), one_mul, hz5]
      have hrew : z O₅ - z O₁ = (z O₅ + realK (1 / 4) * z 5) - (z O₁ + z 5) + realK (3 / 4) * z 5 := by
        have h1 : realK (3 / 4) + realK (1 / 4) = (1 : K) := by
          rw [← map_add]; norm_num
        linear_combination -h1 * z 5
      rw [hrew]
      exact (V.valuation.map_add_eq_of_lt_right ((V.valuation.map_sub_lt hzO5_rel hzO1_rel).trans_eq h34.symm)).trans h34
    have hz52_eq : V.valuation (z O₅ - z O₂) = a := by
      have h34 : V.valuation (realK (3 / 4) * z 5) = a := by
        rw [map_mul, realK_val5 H.hv (by norm_num), one_mul, hz5]
      have hrew : z O₅ - z O₂ = (z O₅ + realK (1 / 4) * z 5) - (z O₂ + z 5) + realK (3 / 4) * z 5 := by
        have h1 : realK (3 / 4) + realK (1 / 4) = (1 : K) := by
          rw [← map_add]; norm_num
        linear_combination -h1 * z 5
      rw [hrew]
      exact (V.valuation.map_add_eq_of_lt_right ((V.valuation.map_sub_lt hzO5_rel hzO2_rel).trans_eq h34.symm)).trans h34
    have hu51_lt1 : V.valuation (u O₅ O₁) < 1 :=
      u_lt_one_of_ab_q H hz51_eq (by rw [V.valuation.map_sub_swap]; exact hw_O15)
    have hu52_lt1 : V.valuation (u O₅ O₂) < 1 :=
      u_lt_one_of_ab_q H hz52_eq (by rw [V.valuation.map_sub_swap]; exact hw_O25)
    have hwO5_lt : V.valuation (w O₅) < b := by
      have htot := H.E.right.2 O₅
      have hsum : ∑ l : I, m (1 / 4) l * force u w O₅ l = w O₅ := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← hsum]; apply smallSum H.bp; intro l _
      by_cases hl : l = O₅
      · subst hl; simp [force, sub_self, H.bp]
      rw [map_mul, mval H.hv H.hm, one_mul]
      by_cases hl5 : l = 5
      · subst hl5
        rw [force_w_val_of_z_eq H.E (hOx_ne O₅ hO₅ 5 h5U) (hz_Ox O₅ hO₅ 5 h5U) H.ap, H.E.symm O₅ 5, hu55]
        rw [div_lt_iff₀ H.ap, mul_comm]; exact H.large
      · by_cases hlU : l ∈ U
        · have hcond : (l = p₁ ∧ O₅ ≠ O₁) ∨ (l = p₂ ∧ O₅ ≠ O₂) ∨ (l = 5 ∧ O₅ ≠ O₅) := by
            rw [hU_eq] at hlU; simp only [Finset.mem_insert, Finset.mem_singleton] at hlU
            rcases hlU with rfl | rfl | rfl
            · exact .inl ⟨rfl, hO15.symm⟩
            · exact .inr (.inl ⟨rfl, hO25.symm⟩)
            · exact (hl5 rfl).elim
          have ⟨hwl, hul⟩ := hnonmatch l hlU O₅ hO₅ hcond
          rw [force, map_mul, map_pow, H.E.symm O₅ l, V.valuation.map_sub_swap, hwl]
          exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hul (by decide : 3 ≠ 0))
        · have hlUc : l ∈ Uᶜ := Finset.mem_compl.mpr hlU
          rw [hUc_125] at hlUc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlUc
          rcases hlUc with rfl | rfl | rfl
          · rw [force, map_mul, map_pow, V.valuation.map_sub_swap, hw_O15]
            exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu51_lt1 (by decide : 3 ≠ 0))
          · rw [force, map_mul, map_pow, V.valuation.map_sub_swap, hw_O25]
            exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu52_lt1 (by decide : 3 ≠ 0))
          · exact (hl rfl).elim
    have hw5_lt : V.valuation (w 5) < b := by
      rw [show w 5 = (w 5 - w O₅) + w O₅ by ring]; exact V.valuation.map_add_lt hw5 hwO5_lt
    have hwO12_sum : V.valuation (w O₁ + w O₂) < b := by
      rw [show w O₁ + w O₂ = (w p₁ + w p₂ - 2 * w 5) - (w p₁ - w O₁) - (w p₂ - w O₂) + 2 * w 5 by ring]
      exact V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_sub_lt hmid_w_sum hw1) hw2)
        (by rw [map_mul, val_two H.hv, one_mul]; exact hw5_lt)
    have hwO1_eq : V.valuation (w O₁) = b := by
      have h2 : V.valuation ((2 : K) * w O₁) = b := by
        rw [show (2 : K) * w O₁ = (w O₁ - w O₂) + (w O₁ + w O₂) by ring]
        exact (V.valuation.map_add_eq_of_lt_left (hwO12_sum.trans_eq hw_O12.symm)).trans hw_O12
      rwa [map_mul, val_two H.hv, one_mul] at h2
    -- 6. Exact leading cubes for the 4 O(1) pairs: (O₁, O₂), (p₁, O₁), (p₂, O₂), (5, O₅)!
    have hL_uO12_3 : Lead V (u O₁ O₂ ^ 3) (1 / 2 : ℂ) := by
      have htot := H.E.right.2 O₁
      have hsum : ∑ l : I, m (1 / 4) l * force u w O₁ l = w O₁ := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ O₂), hO_m O₂ hO₂, one_mul] at hsum
      have hdiff : V.valuation (w O₁ - force u w O₁ O₂) < b := by
        have hrew : w O₁ - force u w O₁ O₂ = ∑ l ∈ Finset.univ.erase O₂, m (1 / 4) l * force u w O₁ l := by
          linear_combination -hsum
        rw [hrew]; apply smallSum H.bp; intro l hl
        have hl2 : l ≠ O₂ := (Finset.mem_erase.mp hl).1
        by_cases hl1 : l = O₁
        · subst hl1; simp [force, sub_self, H.bp]
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hlp1 : l = p₁
        · rw [hlp1, force_w_val_of_z_eq H.E (hOx_ne O₁ hO₁ p₁ hp1U) (hz_Ox O₁ hO₁ p₁ hp1U) H.ap, H.E.symm O₁ p₁, hu11]
          rw [div_lt_iff₀ H.ap, mul_comm]; exact H.large
        · by_cases hlU : l ∈ U
          · have hcond : (l = p₁ ∧ O₁ ≠ O₁) ∨ (l = p₂ ∧ O₁ ≠ O₂) ∨ (l = 5 ∧ O₁ ≠ O₅) := by
              rw [hU_eq] at hlU; simp only [Finset.mem_insert, Finset.mem_singleton] at hlU
              rcases hlU with rfl | rfl | rfl
              · exact (hlp1 rfl).elim
              · exact .inr (.inl ⟨rfl, hO12⟩)
              · exact .inr (.inr ⟨rfl, hO15⟩)
            have ⟨hwl, hul⟩ := hnonmatch l hlU O₁ hO₁ hcond
            rw [force, map_mul, map_pow, H.E.symm O₁ l, V.valuation.map_sub_swap, hwl]
            exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hul (by decide : 3 ≠ 0))
          · have hlUc : l ∈ Uᶜ := Finset.mem_compl.mpr hlU
            rw [hUc_125] at hlUc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlUc
            rcases hlUc with hl1' | hl2' | hl5'
            · exact (hl1 hl1').elim
            · exact (hl2 hl2').elim
            · rw [hl5', force, map_mul, map_pow, H.E.symm O₁ O₅, hw_O15]
              exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu51_lt1 (by decide : 3 ≠ 0))
      have hwO1_ne : w O₁ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hwO1_eq.symm)
      have hc2 : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
        rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
      have hnum : (2 : K) * w O₁ * (u O₁ O₂ ^ 3 - constC (1 / 2 : ℂ)) =
          -(w O₁ - force u w O₁ O₂) + u O₁ O₂ ^ 3 * (w O₁ + w O₂) := by
        unfold force
        have h1 : (2 : K) * w O₁ * constC (1 / 2 : ℂ) = w O₁ := by
          calc (2 : K) * w O₁ * constC (1 / 2 : ℂ) = w O₁ * ((2 : K) * constC (1 / 2 : ℂ)) := by ring
            _ = w O₁ := by rw [hc2, mul_one]
        linear_combination -h1
      change V.valuation (u O₁ O₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
      have hlt : V.valuation ((2 : K) * w O₁ * (u O₁ O₂ ^ 3 - constC (1 / 2 : ℂ))) < b := by
        rw [hnum]
        apply V.valuation.map_add_lt (by rw [V.valuation.map_neg]; exact hdiff)
        rw [map_mul, map_pow]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hu_OO_le1.1) zero_le).trans_lt
          (by rw [one_mul]; exact hwO12_sum)
      rw [map_mul, map_mul, val_two H.hv, one_mul, hwO1_eq] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans_eq (mul_one b).symm) H.bp.le
    have hL_u11_3 : Lead V (u p₁ O₁ ^ 3) (1 / 2 : ℂ) := by
      have hc2 : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
        rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
      have hnum : (2 : K) * z 5 * (u p₁ O₁ ^ 3 - constC (1 / 2 : ℂ)) =
          -(z p₁ - force u z p₁ O₁) + (z p₁ - z 5) + u p₁ O₁ ^ 3 * ((z O₁ + z 5) - (z p₁ - z 5)) := by
        unfold force
        have h1 : (2 : K) * z 5 * constC (1 / 2 : ℂ) = z 5 := by
          calc (2 : K) * z 5 * constC (1 / 2 : ℂ) = z 5 * ((2 : K) * constC (1 / 2 : ℂ)) := by ring
            _ = z 5 := by rw [hc2, mul_one]
        linear_combination -h1
      change V.valuation (u p₁ O₁ ^ 3 - constC (1 / 2 : ℂ)) < 1
      have hlt : V.valuation ((2 : K) * z 5 * (u p₁ O₁ ^ 3 - constC (1 / 2 : ℂ))) < a := by
        rw [hnum]
        apply V.valuation.map_add_lt (V.valuation.map_add_lt (by rw [V.valuation.map_neg]; exact hmz1)
          ((hU.close hp1U h5U).trans_lt hδa))
        rw [map_mul, map_pow, hu11, one_pow, one_mul]
        exact V.valuation.map_sub_lt hzO1_rel ((hU.close hp1U h5U).trans_lt hδa)
      rw [map_mul, map_mul, val_two H.hv, one_mul, hz5] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans_eq (mul_one a).symm) H.ap.le
    have hL_u22_3 : Lead V (u p₂ O₂ ^ 3) (1 / 2 : ℂ) := by
      have hc2 : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
        rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
      have hnum : (2 : K) * z 5 * (u p₂ O₂ ^ 3 - constC (1 / 2 : ℂ)) =
          -(z p₂ - force u z p₂ O₂) + (z p₂ - z 5) + u p₂ O₂ ^ 3 * ((z O₂ + z 5) - (z p₂ - z 5)) := by
        unfold force
        have h1 : (2 : K) * z 5 * constC (1 / 2 : ℂ) = z 5 := by
          calc (2 : K) * z 5 * constC (1 / 2 : ℂ) = z 5 * ((2 : K) * constC (1 / 2 : ℂ)) := by ring
            _ = z 5 := by rw [hc2, mul_one]
        linear_combination -h1
      change V.valuation (u p₂ O₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
      have hlt : V.valuation ((2 : K) * z 5 * (u p₂ O₂ ^ 3 - constC (1 / 2 : ℂ))) < a := by
        rw [hnum]
        apply V.valuation.map_add_lt (V.valuation.map_add_lt (by rw [V.valuation.map_neg]; exact hmz2)
          ((hU.close hp2U h5U).trans_lt hδa))
        rw [map_mul, map_pow, hu22, one_pow, one_mul]
        exact V.valuation.map_sub_lt hzO2_rel ((hU.close hp2U h5U).trans_lt hδa)
      rw [map_mul, map_mul, val_two H.hv, one_mul, hz5] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans_eq (mul_one a).symm) H.ap.le
    have hL_u55_3 : Lead V (u 5 O₅ ^ 3) (4 / 5 : ℂ) := by
      have hc54 : realK (5 / 4) * constC (4 / 5 : ℂ) = 1 := by
        change constC ((5 / 4 : ℝ) : ℂ) * constC (4 / 5 : ℂ) = 1
        rw [← map_mul]; norm_num
      have h54 : realK (5 / 4) = 1 + realK (1 / 4) := by
        have : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
        rw [this, map_add, map_one]
      have hnum : realK (5 / 4) * z 5 * (u 5 O₅ ^ 3 - constC (4 / 5 : ℂ)) =
          -(z 5 - force u z 5 O₅) + u 5 O₅ ^ 3 * (z O₅ + realK (1 / 4) * z 5) := by
        unfold force
        have h1 : realK (5 / 4) * z 5 * constC (4 / 5 : ℂ) = z 5 := by
          calc realK (5 / 4) * z 5 * constC (4 / 5 : ℂ) = z 5 * (realK (5 / 4) * constC (4 / 5 : ℂ)) := by ring
            _ = z 5 := by rw [hc54, mul_one]
        have h2 : realK (5 / 4) * z 5 * u 5 O₅ ^ 3 = (1 + realK (1 / 4)) * z 5 * u 5 O₅ ^ 3 := by
          rw [h54]
        linear_combination h2 - h1
      change V.valuation (u 5 O₅ ^ 3 - constC (4 / 5 : ℂ)) < 1
      have hlt : V.valuation (realK (5 / 4) * z 5 * (u 5 O₅ ^ 3 - constC (4 / 5 : ℂ))) < a := by
        rw [hnum]
        apply V.valuation.map_add_lt (by rw [V.valuation.map_neg]; exact hmz5)
        rw [map_mul, map_pow, hu55, one_pow, one_mul]; exact hzO5_rel
      rw [map_mul, map_mul, realK_val5 H.hv (by norm_num), one_mul, hz5] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans_eq (mul_one a).symm) H.ap.le
    -- 7. Extract leading complex values via Lead.root3 and contradict 12 < 2 * c!
    obtain ⟨r₀, hr₀3, hLr₀⟩ := hL_uO12_3.root3
    obtain ⟨r₁, hr₁3, hLr₁⟩ := hL_u11_3.root3
    obtain ⟨r₂, hr₂3, hLr₂⟩ := hL_u22_3.root3
    obtain ⟨r₅, hr₅3, hLr₅⟩ := hL_u55_3.root3
    have hnr₀ : ‖r₀‖ ≤ 1 := norm_le_one_of_cube_le_one (by rw [hr₀3]; norm_num)
    have hnr₁ : ‖r₁‖ ≤ 1 := norm_le_one_of_cube_le_one (by rw [hr₁3]; norm_num)
    have hnr₂ : ‖r₂‖ ≤ 1 := norm_le_one_of_cube_le_one (by rw [hr₂3]; norm_num)
    have hnr₅ : ‖r₅‖ ≤ 1 := norm_le_one_of_cube_le_one (by rw [hr₅3]; norm_num)
    -- Compute Lead of total energy 2 * constC c!
    have hL_tot : Lead V (2 * constC (c : ℂ)) (2 * r₀ + 2 * r₁ + 2 * r₂ + (1 / 2 : ℂ) * r₅) := by
      have hE2 := H.E.energy
      have hdiff : 2 * constC (c : ℂ) -
          (2 * u O₁ O₂ + 2 * u p₁ O₁ + 2 * u p₂ O₂ + realK (1 / 2) * u 5 O₅) =
          sectionEnergy (1 / 4) u U U +
          (2 * u O₅ O₁ + 2 * u O₅ O₂ +
           2 * u p₁ O₂ + 2 * u p₁ O₅ + 2 * u p₂ O₁ + 2 * u p₂ O₅ +
           realK (1 / 2) * u 5 O₁ + realK (1 / 2) * u 5 O₂) := by
        rw [← hE2]
        unfold sectionEnergy pair
        have h1 : ∀ f : I → K, ∑ x : I, f x = (∑ x ∈ U, f x) + ∑ x ∈ Uᶜ, f x :=
          fun f => (Finset.sum_add_sum_compl U f).symm
        rw [h1]
        have hU_sum : ∀ f : I → K, ∑ x ∈ U, f x = f p₁ + f p₂ + f 5 := fun f => by
          rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; ring
        have hUc_sum : ∀ f : I → K, ∑ x ∈ Uᶜ, f x = f O₁ + f O₂ + f O₅ := fun f => by
          rw [hUc_125, Finset.sum_insert (by simp [hO12, hO15]), Finset.sum_pair hO25]; ring
        have hinner : ∀ x : I, ∑ y : I, m (1 / 4) x * m (1 / 4) y * u x y =
            (∑ y ∈ U, m (1 / 4) x * m (1 / 4) y * u x y) + ∑ y ∈ Uᶜ, m (1 / 4) x * m (1 / 4) y * u x y :=
          fun x => (Finset.sum_add_sum_compl U _).symm
        simp_rw [hinner, Finset.sum_add_distrib]
        have hcross1 : ∑ x ∈ U, ∑ y ∈ Uᶜ, m (1 / 4) x * m (1 / 4) y * u x y =
            u p₁ O₁ + u p₁ O₂ + u p₁ O₅ + u p₂ O₁ + u p₂ O₂ + u p₂ O₅ +
            realK (1 / 4) * u 5 O₁ + realK (1 / 4) * u 5 O₂ + realK (1 / 4) * u 5 O₅ := by
          rw [hU_sum]; simp_rw [hUc_sum, hmp1, hmp2, hm5, hO_m O₁ hO₁, hO_m O₂ hO₂, hO_m O₅ hO₅]
          ring
        have hcross2 : ∑ x ∈ Uᶜ, ∑ y ∈ U, m (1 / 4) x * m (1 / 4) y * u x y =
            u p₁ O₁ + u p₁ O₂ + u p₁ O₅ + u p₂ O₁ + u p₂ O₂ + u p₂ O₅ +
            realK (1 / 4) * u 5 O₁ + realK (1 / 4) * u 5 O₂ + realK (1 / 4) * u 5 O₅ := by
          rw [hUc_sum]; simp_rw [hU_sum, hmp1, hmp2, hm5, hO_m O₁ hO₁, hO_m O₂ hO₂, hO_m O₅ hO₅,
            H.E.symm O₁ p₁, H.E.symm O₂ p₁, H.E.symm O₅ p₁,
            H.E.symm O₁ p₂, H.E.symm O₂ p₂, H.E.symm O₅ p₂,
            H.E.symm O₁ 5, H.E.symm O₂ 5, H.E.symm O₅ 5]
          ring
        have hOO : ∑ x ∈ Uᶜ, ∑ y ∈ Uᶜ, m (1 / 4) x * m (1 / 4) y * u x y =
            2 * u O₁ O₂ + 2 * u O₅ O₁ + 2 * u O₅ O₂ := by
          rw [hUc_sum]; simp_rw [hUc_sum, hO_m O₁ hO₁, hO_m O₂ hO₂, hO_m O₅ hO₅,
            H.E.diag O₁, H.E.diag O₂, H.E.diag O₅,
            H.E.symm O₂ O₁, H.E.symm O₁ O₅, H.E.symm O₂ O₅]
          ring
        have h12 : realK (1 / 2) = 2 * realK (1 / 4) := by
          have : (1 / 2 : ℝ) = 2 * (1 / 4) := by norm_num
          rw [this, map_mul, map_ofNat]
        rw [hcross1, hcross2, hOO, h12]; ring
      have hsmall : V.valuation (2 * constC (c : ℂ) -
          (2 * u O₁ O₂ + 2 * u p₁ O₁ + 2 * u p₂ O₂ + realK (1 / 2) * u 5 O₅)) < 1 := by
        rw [hdiff]
        apply V.valuation.map_add_lt hE_UU_lt
        have h2v : ∀ t : K, V.valuation t < 1 → V.valuation (2 * t) < 1 := fun t ht => by
          rwa [map_mul, val_two H.hv, one_mul]
        have hhv : ∀ t : K, V.valuation t < 1 → V.valuation (realK (1 / 2) * t) < 1 := fun t ht => by
          rwa [map_mul, realK_val5 H.hv (by norm_num), one_mul]
        refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
          (V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
            (h2v _ hu51_lt1) (h2v _ hu52_lt1))
            (h2v _ (hnonmatch p₁ hp1U O₂ hO₂ (.inl ⟨rfl, hO12.symm⟩)).2))
            (h2v _ (hnonmatch p₁ hp1U O₅ hO₅ (.inl ⟨rfl, hO15.symm⟩)).2))
            (h2v _ (hnonmatch p₂ hp2U O₁ hO₁ (.inr (.inl ⟨rfl, hO12⟩))).2))
            (h2v _ (hnonmatch p₂ hp2U O₅ hO₅ (.inr (.inl ⟨rfl, hO25.symm⟩))).2))
            (hhv _ (hnonmatch 5 h5U O₁ hO₁ (.inr (.inr ⟨rfl, hO15⟩))).2))
            (hhv _ (hnonmatch 5 h5U O₂ hO₂ (.inr (.inr ⟨rfl, hO25⟩))).2)
      have hL_main : Lead V (2 * u O₁ O₂ + 2 * u p₁ O₁ + 2 * u p₂ O₂ + realK (1 / 2) * u 5 O₅)
          (2 * r₀ + 2 * r₁ + 2 * r₂ + (1 / 2 : ℂ) * r₅) := by
        have hL2 : Lead V (2 : K) (2 : ℂ) := Lead.exact_value V 2
        have hLh : Lead V (realK (1 / 2)) (1 / 2 : ℂ) := by
          change Lead V (constC ((1 / 2 : ℝ) : ℂ)) (1 / 2 : ℂ)
          simpa using Lead.exact_value V (1 / 2 : ℂ)
        exact (((hL2.mul hLr₀ H.hv).add (hL2.mul hLr₁ H.hv)).add (hL2.mul hLr₂ H.hv)).add (hLh.mul hLr₅ H.hv)
      exact hL_main.transfer hsmall
    have hL_2c : Lead V (2 * constC (c : ℂ)) (2 * (c : ℂ)) := by
      have hrew : (2 : K) * constC (c : ℂ) = constC (2 * (c : ℂ)) := by
        rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]
      rw [hrew]; exact Lead.exact_value V _
    have heq_c : (2 * (c : ℂ)) = 2 * r₀ + 2 * r₁ + 2 * r₂ + (1 / 2 : ℂ) * r₅ :=
      Lead.unique hL_2c hL_tot H.hv
    have hnorm_le : ‖(2 * (c : ℂ))‖ ≤ 13 / 2 := by
      rw [heq_c]
      calc ‖2 * r₀ + 2 * r₁ + 2 * r₂ + (1 / 2 : ℂ) * r₅‖
          ≤ ‖2 * r₀ + 2 * r₁ + 2 * r₂‖ + ‖(1 / 2 : ℂ) * r₅‖ := norm_add_le _ _
        _ ≤ (‖2 * r₀ + 2 * r₁‖ + ‖2 * r₂‖) + ‖(1 / 2 : ℂ) * r₅‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖2 * r₀‖ + ‖2 * r₁‖) + ‖2 * r₂‖) + ‖(1 / 2 : ℂ) * r₅‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ = 2 * ‖r₀‖ + 2 * ‖r₁‖ + 2 * ‖r₂‖ + (1 / 2 : ℝ) * ‖r₅‖ := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_div, norm_one,
              Complex.norm_ofNat]
        _ ≤ 13 / 2 := by linarith only [hnr₀, hnr₁, hnr₂, hnr₅]
    have hnorm_2c : ‖(2 * (c : ℂ))‖ = 2 * c := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hc6 : (6 : ℝ) < c := quarter_c_gt_six hc strict
    linarith only [hnorm_le, hnorm_2c, hc6]

end
end Six.Radial
#print axioms Six.Radial.midpoint_k3_vertical_impossible

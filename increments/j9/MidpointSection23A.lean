import MidpointTriples
import FanPotential
import LightActiveGroups
/-! Part IV (§23.1, §23 "Three at W = 0", and §26 real-point closure) at `μ = 1/4`
for a 5-member main `z`-class `C_z = {F}ᶜ` containing body `5`.

Exports:
* `sum_m_z_w_eq_c` : `∑ i, m μ i * z i * w i = constC c`.
* `k5_class_basic` : leading `z`-ratios, `V(w F) < b`, `1 ≤ N_0.card ≤ 3`, and weak links outside `N_0`.
* `k5_main_potential_small` : translated `w`-work bound `V(sectionEnergy C_z C_z) < K_F`.
* `k5_single_link_kill` : kills any single-link `F` configuration with `V(sectionEnergy C_z C_z) < 1`.
* `k5_singular_triple_kill` : §23.1 algebraic contradiction (`x + y = -1/4`, `x^3 + y^3 = -1/4`, `x⁻² + y⁻² = 2`).
* `k5_bounded_triple_kill` : §26 real-point contradiction (`z 5 * w 5 = constC h`, `h ≥ 0`, `c > 6.4` vs `c < 1.5`).
* `k5_n3_cell_impossible` and `k5_n3_vertical_impossible` : full closure of `k = 5, n = 3`. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b d : V.ValueGroup}

private lemma vg_lt_le {x y s t : V.ValueGroup} (h1 : x < y) (h2 : s ≤ t) (ht : 0 < t) :
    x * s < y * t :=
  (mul_le_mul_of_nonneg_left h2 zero_le).trans_lt (mul_lt_mul_of_pos_right h1 ht)

private lemma vg_le_lt {x y s t : V.ValueGroup} (h1 : x ≤ y) (h2 : s < t) (hy : 0 < y) :
    x * s < y * t :=
  (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt (mul_lt_mul_of_pos_left h2 hy)

private lemma vg_le_inv {x y : V.ValueGroup} (hy : 0 < y) : x ≤ y⁻¹ ↔ x * y ≤ 1 :=
  ⟨fun h => (mul_le_mul_of_nonneg_right h hy.le).trans_eq (inv_mul_cancel₀ hy.ne'),
   fun h => le_of_mul_le_mul_right (h.trans_eq (inv_mul_cancel₀ hy.ne').symm) hy⟩

private lemma vg_cube_sq (u s e : V.ValueGroup) :
    (u ^ 3 * e) ^ 2 * (s ^ 3 * e) = (u ^ 2 * e * s) ^ 3 := by
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    show (3 : ℕ) * 2 = 6 by decide, pow_succ e 2]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-! ### Part 1: General `k = 5` utilities -/

lemma sum_m_z_w_eq_c {μ : ℝ} (E : Equations μ c u z w) :
    ∑ i : I, m μ i * z i * w i = constC c := by
  have h1 : sectionEnergy μ u Finset.univ Finset.univ = 2 * constC c := by
    simpa [sectionEnergy, Cut.pair] using E.energy
  have h2 := work_sum E Finset.univ 0
  have h3 : ∑ i : I, m μ i * (z i - 0) * (∑ j : I, m μ j * force u w i j) =
      ∑ i : I, m μ i * z i * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : ∑ j : I, m μ j * force u w i j = w i := by
      rw [← E.right.2 i]; exact Finset.sum_congr rfl fun j _ => by unfold force; ring
    rw [sub_zero, hr]
  rw [h3] at h2
  have h2c : (2 : K) * (∑ i : I, m μ i * z i * w i) = (2 : K) * constC c := by
    linear_combination h1 - h2
  have h2ne : (2 : K) ≠ 0 := fun h0 =>
    (by norm_num : (2 : ℂ) ≠ 0) (constC.injective (by simpa only [map_ofNat, map_zero] using h0))
  exact mul_left_cancel₀ h2ne h2c

lemma quarter_c_gt_six {c : ℝ} (hc : 0 < c)
    (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3) :
    (6 : ℝ) < c := by
  by_contra hle
  push Not at hle
  have hc2 : c ^ 2 ≤ 36 := by nlinarith only [hc, hle]
  have hc3 : c ^ 3 ≤ 216 := by nlinarith only [hc, hle, hc2]
  have h1 : (5 + (1 / 4 : ℝ)) * c ^ 3 ≤ 1134 := by nlinarith only [hc3]
  norm_num at strict
  linarith only [strict, h1]

lemma force_w_mul_z_eq (E : Equations (1 / 4) c u z w) {p q : I} (pq : p ≠ q) :
    V.valuation (force u w p q) * V.valuation (z p - z q) = V.valuation (u p q) := by
  have h : force u w p q * (z p - z q) = u p q := by
    unfold force; linear_combination u p q * E.dist p q pq
  simpa only [map_mul] using congrArg V.valuation h

lemma force_z_mul_w_eq (E : Equations (1 / 4) c u z w) {p q : I} (pq : p ≠ q) :
    V.valuation (force u z p q) * V.valuation (w p - w q) = V.valuation (u p q) := by
  have h : force u z p q * (w p - w q) = u p q := by
    unfold force; linear_combination u p q * E.dist p q pq
  simpa only [map_mul] using congrArg V.valuation h

lemma u_lt_one_of_ab_q (H : Window (1 / 4) c u z w V a b) {p q : I}
    (hz : V.valuation (z p - z q) = a) (hw : V.valuation (w p - w q) = b) :
    V.valuation (u p q) < 1 := by
  have ne : p ≠ q := by
    intro h; subst h; rw [sub_self, map_zero] at hz
    exact H.ap.ne' hz.symm
  have met := Cancellation.metric H.E V ne
  rw [hz, hw] at met
  by_contra! hge
  have h1 : a * b ≤ V.valuation (u p q) ^ 2 * a * b := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (zero_lt_one.trans H.large).le (one_le_pow₀ hge)
  rw [met] at h1
  exact H.large.not_ge h1

lemma k5_mass_sum {F : I} (hF5 : F ≠ 5) :
    ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l = realK (17 / 4) := by
  have htot : ∑ l : I, m (1 / 4) l = realK (21 / 4) := by
    have : ∑ l : I, mass (1 / 4) l = 21 / 4 := by
      rw [Fin.sum_univ_six]; norm_num [mass]
    rw [← this, map_sum]; exact Finset.sum_congr rfl fun l _ => (real_mass (1 / 4) l).symm
  have hsplit := Finset.sum_add_sum_compl ({F} : Finset I) (fun l => m (1 / 4) l)
  rw [Finset.sum_singleton, htot] at hsplit
  have hmF : m (1 / 4) F = realK 1 := by rw [← real_mass, ordinary (1 / 4) hF5]
  rw [hmF] at hsplit
  have h17 : realK (17 / 4 : ℝ) = realK (21 / 4) - realK 1 := by
    rw [← map_sub]; congr 1; norm_num
  linear_combination hsplit - h17

/-- Basic consequences of a 5-member `z`-class `C_z = {F}ᶜ` containing body `5`. -/
structure K5Basic (c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K)
    (a b : V.ValueGroup) (F : I) : Prop where
  hF5 : F ≠ 5
  hmF : m (1 / 4) F = 1
  hz_class : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < a
  hzF : V.valuation (z F) = a
  hz_in : ∀ l : I, l ≠ F → V.valuation (z l) = a
  hz_gap : ∀ l : I, l ≠ F → V.valuation (z F - z l) = a
  hlead_zF : Lead V (z F / z 5) (-(17 / 4))
  hwF : V.valuation (w F) < b
  hN0_ge : 1 ≤ (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card
  hN0_le : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card ≤ 3
  hu_out : ∀ l : I, l ≠ F → V.valuation (w l) = b → V.valuation (u F l) < 1

lemma mkK5Basic (H : Window (1 / 4) c u z w V a b) (gz : Global V z a) (gw : Global V w b)
    {F : I} (hF5 : F ≠ 5) (hclass : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < a) :
    K5Basic c u z w V a b F := by
  have hmF : m (1 / 4) F = 1 := by rw [← real_mass, ordinary (1 / 4) hF5, map_one]
  have h17_val : V.valuation (realK (17 / 4 : ℝ)) = 1 :=
    const_unit H.hv ((17 / 4 : ℝ) : ℂ) (by norm_num)
  have hcen : z F + realK (17 / 4) * z 5 =
      -(∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * (z l - z 5)) := by
    have hsum := Finset.sum_add_sum_compl ({F} : Finset I) (fun l => m (1 / 4) l * z l)
    rw [Finset.sum_singleton, hmF, one_mul, H.E.left.1] at hsum
    have hrew : ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * (z l - z 5) =
        (∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * z l) - realK (17 / 4) * z 5 := by
      rw [← k5_mass_sum hF5, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination hsum + hrew
  have hcen_lt : V.valuation (z F + realK (17 / 4) * z 5) < a := by
    rw [hcen, V.valuation.map_neg]
    exact smallSum H.ap fun l hl => by
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact hclass l (by simpa using hl)
  have hz5 : V.valuation (z 5) = a := by
    by_contra hne
    have hlt5 : V.valuation (z 5) < a := (gz 5).lt_of_ne hne
    have hltF : V.valuation (z F) < a := by
      have heq : z F = (z F + realK (17 / 4) * z 5) - realK (17 / 4) * z 5 := by ring
      rw [heq]
      exact V.valuation.map_sub_lt hcen_lt (by rw [map_mul, h17_val, one_mul]; exact hlt5)
    obtain ⟨B, hzB, _⟩ := H.attains
    by_cases hBF : B = F
    · exact hltF.ne (hBF ▸ hzB)
    · have : V.valuation (z B) < a := by
        rw [show z B = (z B - z 5) + z 5 by ring]
        exact V.valuation.map_add_lt (hclass B hBF) hlt5
      exact this.ne hzB
  have hzF : V.valuation (z F) = a := by
    have heq : z F = (z F + realK (17 / 4) * z 5) - realK (17 / 4) * z 5 := by ring
    have h17z : V.valuation (realK (17 / 4) * z 5) = a := by rw [map_mul, h17_val, one_mul, hz5]
    rw [heq]
    exact (V.valuation.map_sub_eq_of_lt_right (hcen_lt.trans_eq h17z.symm)).trans h17z
  have hz_in : ∀ l : I, l ≠ F → V.valuation (z l) = a := fun l hl => by
    rw [show z l = (z l - z 5) + z 5 by ring]
    exact (V.valuation.map_add_eq_of_lt_right ((hclass l hl).trans_eq hz5.symm)).trans hz5
  have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hz5.symm)
  have hlead_zF : Lead V (z F / z 5) (-(17 / 4)) := by
    change V.valuation (z F / z 5 - constC (-(17 / 4 : ℂ))) < 1
    have hrew : z F / z 5 - constC (-(17 / 4 : ℂ)) = (z F + realK (17 / 4) * z 5) / z 5 := by
      have hc17 : constC (-(17 / 4 : ℂ)) = -realK (17 / 4 : ℝ) := by
        change constC (-(17 / 4 : ℂ)) = -constC ((17 / 4 : ℝ) : ℂ)
        rw [← map_neg]; congr 1; push_cast; ring
      rw [hc17]; field_simp [hz5_ne]; ring
    rw [hrew, V.valuation.map_div, hz5, div_lt_one₀ H.ap]
    exact hcen_lt
  have hz_gap : ∀ l : I, l ≠ F → V.valuation (z F - z l) = a := fun l hl => by
    have hF5g : V.valuation (z F - z 5) = a := by
      have h21_val : V.valuation (realK (21 / 4 : ℝ)) = 1 :=
        const_unit H.hv ((21 / 4 : ℝ) : ℂ) (by norm_num)
      have hrew : z F - z 5 = (z F + realK (17 / 4) * z 5) - realK (21 / 4) * z 5 := by
        have h1 : realK (17 / 4 : ℝ) - realK (21 / 4 : ℝ) = -1 := by
          rw [← map_sub]; norm_num
        linear_combination -z 5 * h1
      have h21z : V.valuation (realK (21 / 4) * z 5) = a := by rw [map_mul, h21_val, one_mul, hz5]
      rw [hrew]
      exact (V.valuation.map_sub_eq_of_lt_right (hcen_lt.trans_eq h21z.symm)).trans h21z
    rw [show z F - z l = (z F - z 5) - (z l - z 5) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left ((hclass l hl).trans_eq hF5g.symm)).trans hF5g
  have hwF : V.valuation (w F) < b := by
    have hzw := sum_m_z_w_eq_c H.E
    have hwc := H.E.right.1
    have hdiff : (z F - z 5) * w F =
        constC c - ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * (z l - z 5) * w l := by
      have h1 := Finset.sum_add_sum_compl ({F} : Finset I) (fun l => m (1 / 4) l * (z l - z 5) * w l)
      rw [Finset.sum_singleton, hmF, one_mul] at h1
      have h2 : ∑ l : I, m (1 / 4) l * (z l - z 5) * w l = constC c := by
        calc ∑ l : I, m (1 / 4) l * (z l - z 5) * w l
            = (∑ l : I, m (1 / 4) l * z l * w l) - z 5 * (∑ l : I, m (1 / 4) l * w l) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = constC c := by rw [hzw, hwc, mul_zero, sub_zero]
      linear_combination h1 + h2
    have hlt_ab : V.valuation ((z F - z 5) * w F) < a * b := by
      rw [hdiff]
      apply V.valuation.map_sub_lt
      · exact ((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt H.large
      · exact smallSum (mul_pos H.ap H.bp) fun l hl => by
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
          exact vg_lt_le (hclass l (by simpa using hl)) (gw l) H.bp
    rw [map_mul, hz_gap 5 hF5.symm] at hlt_ab
    exact lt_of_mul_lt_mul_left hlt_ab H.ap.le
  have hu_out : ∀ l : I, l ≠ F → V.valuation (w l) = b → V.valuation (u F l) < 1 := fun l hl hwl => by
    have hwf : V.valuation (w F - w l) = b :=
      (V.valuation.map_sub_eq_of_lt_right (hwF.trans_eq hwl.symm)).trans hwl
    exact u_lt_one_of_ab_q H (hz_gap l hl) hwf
  set N0 := ({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b
  have hN0_ge : 1 ≤ N0.card := by
    by_contra h0
    have hemp : N0 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall : ∀ l : I, l ≠ F → V.valuation (w l) = b := fun l hl => by
      by_contra hne
      have hlt : V.valuation (w l) < b := (gw l).lt_of_ne hne
      have hmem : l ∈ N0 := Finset.mem_filter.mpr ⟨by simpa using hl, hlt⟩
      rw [hemp] at hmem; exact Finset.notMem_empty l hmem
    have hzF_lt : V.valuation (z F) < a := by
      rw [← H.E.left.2 F]
      exact smallSum H.ap fun l _ => by
        by_cases hlf : l = F
        · subst hlf; simp [H.ap]
        · rw [show m (1 / 4) l * u F l ^ 3 * (z F - z l) = m (1 / 4) l * force u z F l by unfold force; ring]
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_gap l hlf]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hu_out l hlf (hall l hlf)) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
    exact hzF_lt.ne hzF
  have hN0_le : N0.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ N0.card := by omega
    have hFc : ({F}ᶜ : Finset I).card = 5 := by
      rw [Finset.card_compl, Finset.card_singleton]; decide
    have hdiff_le : (({F}ᶜ : Finset I) \ N0).card ≤ 1 := by
      have hsub : N0 ⊆ ({F}ᶜ : Finset I) := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨B, _, hwB⟩ := H.attains
    have hBF : B ≠ F := fun e => hwF.ne (e ▸ hwB)
    have hB_in : B ∈ ({F}ᶜ : Finset I) \ N0 := by
      simp [N0, hBF, hwB.not_lt]
    have hS_eq : ({F}ᶜ : Finset I) \ N0 = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB_in, fun x hx => by
      by_contra hxB
      have h2 : 2 ≤ (({F}ᶜ : Finset I) \ N0).card := by
        have hsub : ({B, x} : Finset I) ⊆ ({F}ᶜ : Finset I) \ N0 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        exact (Finset.card_pair (Ne.symm hxB)).symm.trans_le (Finset.card_le_card hsub)
      omega⟩
    have hsplit : m (1 / 4) B * w B = -(m (1 / 4) F * w F + ∑ l ∈ N0, m (1 / 4) l * w l) := by
      have htot := H.E.right.1
      rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton] at htot
      have hsub : N0 ⊆ ({F}ᶜ : Finset I) := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hsub, hS_eq, Finset.sum_singleton] at htot
      linear_combination htot
    have hlt_b : V.valuation (m (1 / 4) B * w B) < b := by
      rw [hsplit, V.valuation.map_neg]
      apply V.valuation.map_add_lt
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hwF
      · exact smallSum H.bp fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
    rw [map_mul, mval H.hv H.hm, one_mul] at hlt_b
    exact hlt_b.ne hwB
  exact ⟨hF5, hmF, hclass, hzF, hz_in, hz_gap, hlead_zF, hwF, hN0_ge, hN0_le, hu_out⟩

/-- Translated `w`-work lemma for `k = 5`: if the main class `C_z = {F}ᶜ` has `z`-span `< b⁻¹`
and all `F`-links satisfy `V(u F l) ≤ K_F` (`1 ≤ K_F`), then `V(sectionEnergy C_z C_z) < K_F`. -/
lemma k5_main_potential_small (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {F : I} (B5 : K5Basic c u z w V a b F) {K_F : V.ValueGroup} (hKF : 1 ≤ K_F)
    (hspan : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < b⁻¹)
    (hlink : ∀ l : I, l ≠ F → V.valuation (u F l) ≤ K_F) :
    V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < K_F := by
  have hKFp : 0 < K_F := zero_lt_one.trans_le hKF
  rw [work_sum H.E ({F}ᶜ : Finset I) (z 5), map_mul, val_two H.hv, one_mul]
  apply smallSum hKFp
  intro p hp
  have hpF : p ≠ F := by simpa using hp
  have hnet : ∑ q ∈ ({F}ᶜ : Finset I), m (1 / 4) q * force u w p q =
      w p - force u w p F := by
    have htot := H.E.right.2 p
    have hsum : ∑ q : I, m (1 / 4) q * force u w p q = w p := by
      rw [← htot]; exact Finset.sum_congr rfl fun q _ => by unfold force; ring
    rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, B5.hmF, one_mul] at hsum
    linear_combination hsum
  rw [hnet, mul_assoc, mul_sub, map_mul, mval H.hv H.hm, one_mul]
  apply V.valuation.map_sub_lt
  · rw [map_mul]
    have h1 : V.valuation (z p - z 5) * V.valuation (w p) < b⁻¹ * b :=
      vg_lt_le (hspan p hpF) (gw p) H.bp
    rw [inv_mul_cancel₀ H.bp.ne'] at h1
    exact h1.trans_le hKF
  · rw [map_mul]
    have hfw : V.valuation (force u w p F) * a = V.valuation (u F p) := by
      have h := force_w_mul_z_eq (V := V) H.E hpF
      rwa [V.valuation.map_sub_swap, B5.hz_gap p hpF, H.E.symm p F] at h
    have hfw_le : V.valuation (force u w p F) ≤ K_F / a := by
      rw [le_div_iff₀ H.ap, hfw]; exact hlink p hpF
    have hlt : V.valuation (z p - z 5) * V.valuation (force u w p F) < a * (K_F / a) :=
      vg_lt_le (B5.hz_class p hpF) hfw_le (div_pos hKFp H.ap)
    rwa [mul_div_cancel₀ _ H.ap.ne'] at hlt

/-- If `V(sectionEnergy C_z C_z) < 1` and AT MOST ONE link `(F, l₀)` has `V(u F l₀) ≥ 1`,
then `c ≤ 1`, contradicting `(5*(2+1/4))^3 < (5+1/4)*c^3`. -/
lemma k5_single_link_kill (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    {F l₀ : I} (B5 : K5Basic c u z w V a b F) (hl₀F : l₀ ≠ F)
    (hE_lt : V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < 1)
    (hother : ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1) : False := by
  have hc6 : (6 : ℝ) < c := quarter_c_gt_six hc strict
  -- First, from F's z-row, V(m l₀ * u F l₀^3 * (z F - z l₀) - z F) < a.
  have hzF_row : V.valuation (z F - m (1 / 4) l₀ * force u z F l₀) < a := by
    have hsplit : z F - m (1 / 4) l₀ * force u z F l₀ =
        ∑ l ∈ Finset.univ.erase l₀, m (1 / 4) l * force u z F l := by
      have hsum : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
        rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at hsum
      linear_combination -hsum
    rw [hsplit]
    apply smallSum H.ap; intro l hl
    have hll₀ : l ≠ l₀ := (Finset.mem_erase.mp hl).1
    by_cases hlf : l = F
    · subst hlf; simp [force, H.ap]
    · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlf]
      exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hother l hlf hll₀) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
  -- Therefore V(u F l₀) = 1.
  have hu0_eq : V.valuation (u F l₀) = 1 := by
    have hval : V.valuation (m (1 / 4) l₀ * force u z F l₀) = a := by
      rw [show m (1 / 4) l₀ * force u z F l₀ = z F - (z F - m (1 / 4) l₀ * force u z F l₀) by ring]
      exact (V.valuation.map_sub_eq_of_lt_left (hzF_row.trans_eq B5.hzF.symm)).trans B5.hzF
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l₀ hl₀F] at hval
    exact (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp
      (by rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (hval.trans (one_mul a).symm))
  -- From energy: 2 c = sectionEnergy C_z C_z + 2 * ∑_{l ∈ C_z} m l * u F l, so V(m l₀ * u F l₀ - constC c) < 1!
  have hE_split : 2 * constC c =
      sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
      2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
    have htot := H.E.energy
    have hrew : ∑ i : I, ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
        sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
        2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
      unfold sectionEnergy Cut.pair
      rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton]
      have hrowF : ∑ j : I, m (1 / 4) F * m (1 / 4) j * u F j =
          ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
        rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, H.E.diag, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun l _ => by rw [B5.hmF, one_mul]
      have hcol : ∑ i ∈ ({F}ᶜ : Finset I), ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
          (∑ i ∈ ({F}ᶜ : Finset I), ∑ j ∈ ({F}ᶜ : Finset I), m (1 / 4) i * m (1 / 4) j * u i j) +
          ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, B5.hmF, H.E.symm i F]
        ring
      rw [hrowF, hcol]; ring
    linear_combination hrew - htot
  have hlead_u : Lead V (m (1 / 4) l₀ * u F l₀) c := by
    change V.valuation (m (1 / 4) l₀ * u F l₀ - constC c) < 1
    have hmul2 : 2 * (m (1 / 4) l₀ * u F l₀ - constC c) =
        -sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) -
        2 * ∑ l ∈ ({F}ᶜ : Finset I).erase l₀, m (1 / 4) l * u F l := by
      have hl₀_mem : l₀ ∈ ({F}ᶜ : Finset I) := by simpa using hl₀F
      have hs := Finset.add_sum_erase ({F}ᶜ : Finset I) (fun l => m (1 / 4) l * u F l) hl₀_mem
      linear_combination -hE_split + 2 * hs
    have hlt2 : V.valuation (2 * (m (1 / 4) l₀ * u F l₀ - constC c)) < 1 := by
      rw [hmul2]
      apply V.valuation.map_sub_lt
      · rwa [V.valuation.map_neg]
      · rw [map_mul, val_two H.hv, one_mul]
        exact smallSum one_pos fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact hother l (by simpa using (Finset.mem_erase.mp hl).2) (Finset.mem_erase.mp hl).1
    rwa [map_mul, val_two H.hv, one_mul] at hlt2
  -- From hzF_row: m l₀ * u F l₀^3 ≈ z F / (z F - z l₀) → 17 / 21!
  have hz_rat : Lead V (z F / (z F - z l₀)) (17 / 21) := by
    have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_in 5 B5.hF5.symm).symm)
    have hzFl_ne : z F - z l₀ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_gap l₀ hl₀F).symm)
    have hden_lead : Lead V ((z F - z l₀) / z 5) (-(21 / 4)) := by
      change V.valuation ((z F - z l₀) / z 5 - constC (-(21 / 4 : ℂ))) < 1
      have hrew : (z F - z l₀) / z 5 - constC (-(21 / 4 : ℂ)) =
          (z F / z 5 - constC (-(17 / 4 : ℂ))) - (z l₀ - z 5) / z 5 := by
        have h1 : constC (-(21 / 4 : ℂ)) = constC (-(17 / 4 : ℂ)) - 1 := by
          rw [← map_one constC, ← map_sub]; congr 1; norm_num
        rw [h1]; field_simp [hz5_ne]; ring
      rw [hrew]
      refine V.valuation.map_sub_lt B5.hlead_zF ?_
      rw [V.valuation.map_div, B5.hz_in 5 B5.hF5.symm, div_lt_one₀ H.ap]
      exact B5.hz_class l₀ hl₀F
    change V.valuation (z F / (z F - z l₀) - constC (17 / 21 : ℂ)) < 1
    have hrew : z F / (z F - z l₀) - constC (17 / 21 : ℂ) =
        ((z F / z 5 - constC (-(17 / 4 : ℂ))) -
         constC (17 / 21 : ℂ) * ((z F - z l₀) / z 5 - constC (-(21 / 4 : ℂ)))) /
        ((z F - z l₀) / z 5) := by
      have hm : constC (17 / 21 : ℂ) * constC (-(21 / 4 : ℂ)) = constC (-(17 / 4 : ℂ)) := by
        rw [← map_mul]; congr 1; norm_num
      have hq : z F / (z F - z l₀) = (z F / z 5) / ((z F - z l₀) / z 5) :=
        (div_div_div_cancel_right₀ hz5_ne (z F) (z F - z l₀)).symm
      have hdne : (z F - z l₀) / z 5 ≠ 0 := div_ne_zero hzFl_ne hz5_ne
      rw [hq, eq_div_iff hdne, sub_mul, div_mul_cancel₀ _ hdne]; linear_combination -hm
    rw [hrew, V.valuation.map_div, V.valuation.map_div, B5.hz_gap l₀ hl₀F, B5.hz_in 5 B5.hF5.symm,
      div_self H.ap.ne', div_one]
    exact V.valuation.map_sub_lt B5.hlead_zF (by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt hden_lead)
  have hlead_u3 : Lead V (m (1 / 4) l₀ * u F l₀ ^ 3) (17 / 21) := by
    have hzFl_ne : z F - z l₀ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_gap l₀ hl₀F).symm)
    change V.valuation (m (1 / 4) l₀ * u F l₀ ^ 3 - constC (17 / 21 : ℂ)) < 1
    have hrew : m (1 / 4) l₀ * u F l₀ ^ 3 - constC (17 / 21 : ℂ) =
        (z F / (z F - z l₀) - constC (17 / 21 : ℂ)) -
        (z F - m (1 / 4) l₀ * force u z F l₀) / (z F - z l₀) := by
      unfold force; field_simp [hzFl_ne]; ring
    rw [hrew]
    refine V.valuation.map_sub_lt hz_rat ?_
    rw [V.valuation.map_div, B5.hz_gap l₀ hl₀F, div_lt_one₀ H.ap]
    exact hzF_row
  -- Compare (m l₀ * u F l₀)^3 → c^3 vs m l₀^2 * (m l₀ * u F l₀^3) → m l₀^2 * 17/21!
  have hcube_eq : ((c : ℂ) ^ 3) = ((mass (1 / 4) l₀ : ℂ) ^ 2 * (17 / 21 : ℂ)) := by
    have hL1 : Lead V ((m (1 / 4) l₀ * u F l₀) ^ 3) ((c : ℂ) ^ 3) := by
      have h1 := hlead_u.mul hlead_u H.hv
      have h2 := h1.mul hlead_u H.hv
      simpa only [pow_succ, pow_zero, one_mul] using h2
    have hL2 : Lead V ((m (1 / 4) l₀ * u F l₀) ^ 3) ((mass (1 / 4) l₀ : ℂ) ^ 2 * (17 / 21 : ℂ)) := by
      have hm2 : Lead V (m (1 / 4) l₀ ^ 2) ((mass (1 / 4) l₀ : ℂ) ^ 2) := by
        rw [← real_mass]; change V.valuation (constC ((mass (1 / 4) l₀ : ℝ) : ℂ) ^ 2 - constC _) < 1
        rw [← map_pow, sub_self, map_zero]; exact zero_lt_one
      have hmul := hm2.mul hlead_u3 H.hv
      rwa [show m (1 / 4) l₀ ^ 2 * (m (1 / 4) l₀ * u F l₀ ^ 3) = (m (1 / 4) l₀ * u F l₀) ^ 3 by ring] at hmul
    exact hL1.unique hL2 H.hv
  have hreal : c ^ 3 = mass (1 / 4) l₀ ^ 2 * (17 / 21) := by
    apply Complex.ofReal_injective; push_cast; exact hcube_eq
  have hm_le : mass (1 / 4) l₀ ≤ 1 := by unfold mass; split_ifs <;> norm_num
  have hm_pos : 0 < mass (1 / 4) l₀ := mass_pos (by norm_num) l₀
  have hmsq : mass (1 / 4) l₀ ^ 2 ≤ 1 := by nlinarith only [hm_le, hm_pos]
  have hc2 : 36 < c ^ 2 := by nlinarith only [hc6]
  have hc3 : 216 < c ^ 3 := by nlinarith only [hc6, hc2]
  nlinarith only [hc3, hreal, hmsq]

/-! ### Part 2: §23.1 Singular midpoint triple from `F` -/

/-- §23.1 preliminary contradiction: when `K_F > 1`, `V(sectionEnergy C_z C_z) < K_F`, and
`T = {t₁, t₂, 5} ⊆ C_z` is a midpoint triple with all three links from `F` attaining `K_F`
(and the other two `< K_F`), the ratios `x = u_{F t₁}/u_{F 5}, y = u_{F t₂}/u_{F 5}` satisfy
`x + y = -1/4`, `x^3 + y^3 = -1/4`, and `x⁻² + y⁻² = 2`, which is impossible (`88 = 25`). -/
theorem k5_singular_triple_kill (H : Window (1 / 4) c u z w V a b)
    {F t₁ t₂ : I} (B5 : K5Basic c u z w V a b F)
    (hmid : IsMidpointTriple V z w t₁ t₂) (ht1F : t₁ ≠ F) (ht2F : t₂ ≠ F)
    {K_F : V.ValueGroup} (hKF1 : 1 < K_F)
    (hu1 : V.valuation (u F t₁) = K_F) (hu2 : V.valuation (u F t₂) = K_F)
    (hu5 : V.valuation (u F 5) = K_F)
    (hother : ∀ l : I, l ≠ F → l ≠ t₁ → l ≠ t₂ → l ≠ 5 → V.valuation (u F l) < K_F)
    (hE_lt : V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < K_F) :
    False := by
  have hKFp : 0 < K_F := zero_lt_one.trans hKF1
  have hu5_ne : u F 5 ≠ 0 := V.valuation.pos_iff.mp (hKFp.trans_eq hu5.symm)
  have hu1_ne : u F t₁ ≠ 0 := V.valuation.pos_iff.mp (hKFp.trans_eq hu1.symm)
  have hu2_ne : u F t₂ ≠ 0 := V.valuation.pos_iff.mp (hKFp.trans_eq hu2.symm)
  have hmt1 : m (1 / 4) t₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
  have hmt2 : m (1 / 4) t₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
  have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
  set x : K := u F t₁ / u F 5
  set y : K := u F t₂ / u F 5
  have hx_val : V.valuation x = 1 := by rw [V.valuation.map_div, hu1, hu5, div_self hKFp.ne']
  have hy_val : V.valuation y = 1 := by rw [V.valuation.map_div, hu2, hu5, div_self hKFp.ne']
  have hT_sub : ({t₁, t₂, 5} : Finset I) ⊆ ({F}ᶜ : Finset I) := by
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rcases hl with rfl | rfl | rfl
    · exact ht1F
    · exact ht2F
    · exact B5.hF5.symm
  -- 1. Energy divided by u F 5: V(x + y + 1/4) < 1.
  have hsum_xy : V.valuation (x + y + realK (1 / 4)) < 1 := by
    have hE_split : 2 * constC c =
        sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
        2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
      have htot := H.E.energy
      have hrew : ∑ i : I, ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
          sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
          2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
        unfold sectionEnergy Cut.pair
        rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton]
        have hrowF : ∑ j : I, m (1 / 4) F * m (1 / 4) j * u F j =
            ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, H.E.diag, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun l _ => by rw [B5.hmF, one_mul]
        have hcol : ∑ i ∈ ({F}ᶜ : Finset I), ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
            (∑ i ∈ ({F}ᶜ : Finset I), ∑ j ∈ ({F}ᶜ : Finset I), m (1 / 4) i * m (1 / 4) j * u i j) +
            ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, B5.hmF, H.E.symm i F]; ring
        rw [hrowF, hcol]; ring
      linear_combination hrew - htot
    have hT_sum : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * u F l =
        u F t₁ + u F t₂ + realK (1 / 4) * u F 5 := by
      rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
        hmt1, hmt2, hm5, one_mul, one_mul]; ring
    have hsplit_C := Finset.sum_sdiff hT_sub (f := fun l => m (1 / 4) l * u F l)
    have h2num : 2 * (u F t₁ + u F t₂ + realK (1 / 4) * u F 5) =
        2 * constC c - sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) -
        2 * ∑ l ∈ ({F}ᶜ : Finset I) \ {t₁, t₂, 5}, m (1 / 4) l * u F l := by
      linear_combination -hE_split + 2 * hsplit_C - 2 * hT_sum
    have hlt_KF : V.valuation (u F t₁ + u F t₂ + realK (1 / 4) * u F 5) < K_F := by
      have h2lt : V.valuation (2 * (u F t₁ + u F t₂ + realK (1 / 4) * u F 5)) < K_F := by
        rw [h2num]
        apply V.valuation.map_sub_lt
        · apply V.valuation.map_sub_lt
          · rw [map_mul, val_two H.hv, one_mul]
            exact ((V.valuation_le_one_iff _).mpr (H.hv _)).trans_lt hKF1
          · exact hE_lt
        · rw [map_mul, val_two H.hv, one_mul]
          exact smallSum hKFp fun l hl => by
            obtain ⟨hlC, hlT⟩ := Finset.mem_sdiff.mp hl
            rw [map_mul, mval H.hv H.hm, one_mul]
            simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or] at hlC hlT
            exact hother l hlC hlT.1 hlT.2.1 hlT.2.2
      rwa [map_mul, val_two H.hv, one_mul] at h2lt
    have hrew : x + y + realK (1 / 4) = (u F t₁ + u F t₂ + realK (1 / 4) * u F 5) / u F 5 := by
      dsimp only [x, y]; field_simp [hu5_ne]
    rw [hrew, V.valuation.map_div, hu5, div_lt_one₀ hKFp]
    exact hlt_KF
  -- 2. F's z-row divided by u F 5^3 * (z F - z 5): V(x^3 + y^3 + 1/4) < 1.
  have hsum_x3y3 : V.valuation (x ^ 3 + y ^ 3 + realK (1 / 4)) < 1 := by
    have hK3a : a < K_F ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hKF1 (by decide : 3 ≠ 0))
    have hK3a_pos : 0 < K_F ^ 3 * a := H.ap.trans hK3a
    have hT_z : V.valuation (u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) +
        realK (1 / 4) * u F 5 ^ 3 * (z F - z 5)) < K_F ^ 3 * a := by
      have htot := H.E.left.2 F
      rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, sub_self, mul_zero, zero_add] at htot
      rw [← Finset.sum_sdiff hT_sub] at htot
      have hT_eq : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * u F l ^ 3 * (z F - z l) =
          u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) + realK (1 / 4) * u F 5 ^ 3 * (z F - z 5) := by
        rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
          hmt1, hmt2, hm5, one_mul, one_mul]; ring
      have hrew : u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) +
          realK (1 / 4) * u F 5 ^ 3 * (z F - z 5) =
          z F - ∑ l ∈ ({F}ᶜ : Finset I) \ {t₁, t₂, 5}, m (1 / 4) l * u F l ^ 3 * (z F - z l) := by
        linear_combination htot - hT_eq
      rw [hrew]
      apply V.valuation.map_sub_lt (B5.hzF.trans_lt hK3a)
      exact smallSum hK3a_pos fun l hl => by
        obtain ⟨hlC, hlT⟩ := Finset.mem_sdiff.mp hl
        simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or] at hlC hlT
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul, map_pow, B5.hz_gap l hlC]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hother l hlC hlT.1 hlT.2.1 hlT.2.2) zero_le (by decide : 3 ≠ 0)) H.ap
    have hpert : ∀ t : I, t ≠ F → V.valuation (u F t) = K_F →
        V.valuation (u F t ^ 3 * (z t - z 5)) < K_F ^ 3 * a := fun t htF hut => by
      rw [map_mul, map_pow, hut]
      exact mul_lt_mul_of_pos_left (B5.hz_class t htF) (pow_pos hKFp 3)
    have hmain : V.valuation ((u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3) * (z F - z 5)) < K_F ^ 3 * a := by
      have hrew : (u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3) * (z F - z 5) =
          (u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) + realK (1 / 4) * u F 5 ^ 3 * (z F - z 5)) +
          u F t₁ ^ 3 * (z t₁ - z 5) + u F t₂ ^ 3 * (z t₂ - z 5) := by ring
      rw [hrew]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt hT_z (hpert t₁ ht1F hu1)) (hpert t₂ ht2F hu2)
    have hzF5_ne : z F - z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_gap 5 B5.hF5.symm).symm)
    have hrew : x ^ 3 + y ^ 3 + realK (1 / 4) =
        ((u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3) * (z F - z 5)) / (u F 5 ^ 3 * (z F - z 5)) := by
      dsimp only [x, y]; field_simp [hu5_ne, hzF5_ne]
    have hden : V.valuation (u F 5 ^ 3 * (z F - z 5)) = K_F ^ 3 * a := by
      rw [map_mul, map_pow, hu5, B5.hz_gap 5 B5.hF5.symm]
    rw [hrew, V.valuation.map_div, hden, div_lt_one₀ hK3a_pos]
    exact hmain
  -- 3. Midpoint relation in w divided by (w F - w 5): V(x⁻² + y⁻² - 2) < 1.
  have hsum_inv2 : V.valuation (x⁻¹ ^ 2 + y⁻¹ ^ 2 - 2) < 1 := by
    have hwf5 : V.valuation (w F - w 5) = (K_F ^ 2 * a)⁻¹ := by
      have hm := Cancellation.metric H.E V B5.hF5
      rw [hu5, B5.hz_gap 5 B5.hF5.symm] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hwf1 : V.valuation (w F - w t₁) = (K_F ^ 2 * a)⁻¹ := by
      have hm := Cancellation.metric H.E V ht1F.symm
      rw [hu1, B5.hz_gap t₁ ht1F] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hwf2 : V.valuation (w F - w t₂) = (K_F ^ 2 * a)⁻¹ := by
      have hm := Cancellation.metric H.E V ht2F.symm
      rw [hu2, B5.hz_gap t₂ ht2F] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hwf5_pos : 0 < V.valuation (w F - w 5) := hwf5 ▸ inv_pos.mpr (mul_pos (pow_pos hKFp 2) H.ap)
    have hwf5_ne : w F - w 5 ≠ 0 := V.valuation.pos_iff.mp hwf5_pos
    have hw12_le : V.valuation (w t₁ - w t₂) ≤ V.valuation (w F - w 5) := by
      rw [show w t₁ - w t₂ = (w F - w t₂) - (w F - w t₁) by ring]
      exact V.valuation.map_sub_le (hwf2.trans hwf5.symm).le (hwf1.trans hwf5.symm).le
    have hmid_w : V.valuation (w t₁ + w t₂ - 2 * w 5) < V.valuation (w F - w 5) := by
      have hw12_ne : w t₁ - w t₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V hmid.1)
      have hrew : w t₁ + w t₂ - 2 * w 5 = 2 * ((w t₁ - w 5) / (w t₁ - w t₂) - constC (1 / 2 : ℂ)) * (w t₁ - w t₂) := by
        have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
          rw [← map_ofNat constC 2, ← map_mul]; norm_num
        field_simp [hw12_ne]; linear_combination (w t₁ - w t₂) * hhalf
      rw [hrew, map_mul, map_mul, val_two H.hv, one_mul]
      exact (vg_lt_le hmid.2.2.2.1 hw12_le hwf5_pos).trans_eq (one_mul _)
    have hrat_w : ∀ t : I, t ≠ F → V.valuation (u F t) = K_F →
        V.valuation ((w F - w t) / (w F - w 5) - (u F 5 / u F t) ^ 2) < 1 := fun t htF hut => by
      have hzF5_ne : z F - z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_gap 5 B5.hF5.symm).symm)
      have hzFt_ne : z F - z t ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_gap t htF).symm)
      have hut_ne : u F t ≠ 0 := V.valuation.pos_iff.mp (hKFp.trans_eq hut.symm)
      have h1 := H.E.dist F t htF.symm
      have h2 := H.E.dist F 5 B5.hF5
      have hq : (w F - w t) / (w F - w 5) = (u F 5 / u F t) ^ 2 * ((z F - z 5) / (z F - z t)) := by
        field_simp [hwf5_ne, hut_ne, hzFt_ne]
        linear_combination h1 - h2
      have hrew : (w F - w t) / (w F - w 5) - (u F 5 / u F t) ^ 2 =
          (u F 5 / u F t) ^ 2 * ((z t - z 5) / (z F - z t)) := by
        rw [hq]; field_simp [hzFt_ne]; ring
      rw [hrew, map_mul, map_pow, V.valuation.map_div, hu5, hut, div_self hKFp.ne', one_pow, one_mul,
        V.valuation.map_div, B5.hz_gap t htF, div_lt_one₀ H.ap]
      exact B5.hz_class t htF
    have hdiff_sum : V.valuation ((w F - w t₁) / (w F - w 5) + (w F - w t₂) / (w F - w 5) - 2) < 1 := by
      have hrew : (w F - w t₁) / (w F - w 5) + (w F - w t₂) / (w F - w 5) - 2 =
          -(w t₁ + w t₂ - 2 * w 5) / (w F - w 5) := by field_simp [hwf5_ne]; ring
      rw [hrew, V.valuation.map_div, V.valuation.map_neg, div_lt_one₀ hwf5_pos]
      exact hmid_w
    have hxinv : x⁻¹ = u F 5 / u F t₁ := inv_div _ _
    have hyinv : y⁻¹ = u F 5 / u F t₂ := inv_div _ _
    have hrew : x⁻¹ ^ 2 + y⁻¹ ^ 2 - 2 =
        ((w F - w t₁) / (w F - w 5) + (w F - w t₂) / (w F - w 5) - 2) -
        ((w F - w t₁) / (w F - w 5) - (u F 5 / u F t₁) ^ 2) -
        ((w F - w t₂) / (w F - w 5) - (u F 5 / u F t₂) ^ 2) := by
      rw [hxinv, hyinv]; ring
    rw [hrew]
    exact V.valuation.map_sub_lt (V.valuation.map_sub_lt hdiff_sum (hrat_w t₁ ht1F hu1)) (hrat_w t₂ ht2F hu2)
  -- 4. Combine in residue field: s = x + y = -1/4, p = x*y = -5/16, s^2 - 2p = 2p^2 => 88 = 25!
  let xV : V := ⟨x, (V.valuation_le_one_iff _).mp hx_val.le⟩
  let yV : V := ⟨y, (V.valuation_le_one_iff _).mp hy_val.le⟩
  let qV : V := ⟨realK (1 / 4), H.hv _⟩
  have hq_res : residue V qV = baseMap H.hv (1 / 4 : ℂ) := by
    change baseMap H.hv ((1 / 4 : ℝ) : ℂ) = baseMap H.hv (1 / 4 : ℂ); push_cast; rfl
  have hs_res : residue V xV + residue V yV + baseMap H.hv (1 / 4 : ℂ) = 0 := by
    have h0 : residue V (xV + yV + qV) = 0 := (res_zero _).mpr hsum_xy
    simpa only [map_add, hq_res] using h0
  have h3_res : residue V xV ^ 3 + residue V yV ^ 3 + baseMap H.hv (1 / 4 : ℂ) = 0 := by
    have h0 : residue V (xV ^ 3 + yV ^ 3 + qV) = 0 := (res_zero _).mpr hsum_x3y3
    simpa only [map_add, map_pow, hq_res] using h0
  have hx_ne : residue V xV ≠ 0 := fun h0 => ((res_zero xV).mp h0).ne hx_val
  have hy_ne : residue V yV ≠ 0 := fun h0 => ((res_zero yV).mp h0).ne hy_val
  have hinv_res : residue V xV ^ 2 + residue V yV ^ 2 = 2 * (residue V xV * residue V yV) ^ 2 := by
    have hmul : V.valuation ((x * y) ^ 2 * (x⁻¹ ^ 2 + y⁻¹ ^ 2 - 2)) < 1 := by
      rw [map_mul, map_pow, map_mul, hx_val, hy_val, one_mul, one_pow, one_mul]
      exact hsum_inv2
    have hx_neK : x ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hx_val.symm)
    have hy_neK : y ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hy_val.symm)
    have hrew : (x * y) ^ 2 * (x⁻¹ ^ 2 + y⁻¹ ^ 2 - 2) = x ^ 2 + y ^ 2 - 2 * (x * y) ^ 2 := by
      field_simp [hx_neK, hy_neK]; ring
    rw [hrew] at hmul
    have h0 : residue V (xV ^ 2 + yV ^ 2 - 2 * (xV * yV) ^ 2) = 0 := (res_zero _).mpr hmul
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  set rx := residue V xV
  set ry := residue V yV
  set f := baseMap H.hv
  have h4 : f (1 / 4 : ℂ) * 4 = 1 := by
    rw [show (4 : ResidueField V) = f 4 by exact (map_ofNat f 4).symm, ← map_mul]; norm_num
  have hsum_eq : rx + ry = -f (1 / 4 : ℂ) := by linear_combination hs_res
  have hprod_eq : 16 * (rx * ry) = -5 := by
    have h1 : (rx + ry) ^ 3 - 3 * (rx * ry) * (rx + ry) = -f (1 / 4 : ℂ) := by
      linear_combination h3_res
    rw [hsum_eq] at h1
    have h64 : 64 * (f (1 / 4 : ℂ) ^ 3) = 1 := by
      calc 64 * f (1 / 4 : ℂ) ^ 3 = (f (1 / 4 : ℂ) * 4) ^ 3 := by ring
        _ = 1 := by rw [h4, one_pow]
    have h16 : 64 * f (1 / 4 : ℂ) = 16 := by
      calc 64 * f (1 / 4 : ℂ) = 16 * (f (1 / 4 : ℂ) * 4) := by ring
        _ = 16 := by rw [h4, mul_one]
    have h3 : 3 * (16 * (rx * ry) + 5) = 0 := by
      linear_combination 64 * h1 + h64 - h16 - 48 * (rx * ry) * h4
    have h3ne : (3 : ResidueField V) ≠ 0 := by
      rw [show (3 : ResidueField V) = f 3 by exact (map_ofNat f 3).symm]
      exact (map_ne_zero f).mpr (by norm_num)
    linear_combination (mul_eq_zero.mp h3).resolve_left h3ne
  have hsq : (rx + ry) ^ 2 - 2 * (rx * ry) = 2 * (rx * ry) ^ 2 := by linear_combination hinv_res
  rw [hsum_eq] at hsq
  have h16sq : 16 * (f (1 / 4 : ℂ) ^ 2) = 1 := by
    calc 16 * f (1 / 4 : ℂ) ^ 2 = (f (1 / 4 : ℂ) * 4) ^ 2 := by ring
      _ = 1 := by rw [h4, one_pow]
  have hbad : (63 : ResidueField V) = 0 := by
    linear_combination 128 * hsq - 8 * h16sq + 16 * hprod_eq + (16 * (rx * ry) - 5) * hprod_eq
  have h63ne : (63 : ResidueField V) ≠ 0 := by
    rw [show (63 : ResidueField V) = f 63 by exact (map_ofNat f 63).symm]
    exact (map_ne_zero f).mpr (by norm_num)
  exact h63ne hbad

/-! ### Part 3: §26 Real-point closure of the sole surviving `k = 5, n = 3` case -/

/-- §26 real-point contradiction: in the sole surviving `k = 5, n = 3` midpoint case with all
three `F`-links of valuation `1` and `V(sectionEnergy C_z C_z) < 1`, the extra hypothesis
`z 5 * w 5 ∈ V → ∃ h ≥ 0, z 5 * w 5 = constC h` gives `c < 1.5`, contradicting `c > 6`. -/
theorem k5_bounded_triple_kill (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {F t₁ t₂ : I} (B5 : K5Basic c u z w V a b F)
    (hmid : IsMidpointTriple V z w t₁ t₂) (ht1F : t₁ ≠ F) (ht2F : t₂ ≠ F)
    (hu1 : V.valuation (u F t₁) = 1) (hu2 : V.valuation (u F t₂) = 1)
    (hu5 : V.valuation (u F 5) = 1)
    (hother : ∀ l : I, l ≠ F → l ≠ t₁ → l ≠ t₂ → l ≠ 5 → V.valuation (u F l) < 1)
    (hE_lt : V.valuation (sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I)) < 1) :
    False := by
  have hc6 : (6 : ℝ) < c := quarter_c_gt_six hc strict
  have hmt1 : m (1 / 4) t₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
  have hmt2 : m (1 / 4) t₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
  have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
  have hT_sub : ({t₁, t₂, 5} : Finset I) ⊆ ({F}ᶜ : Finset I) := by
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rcases hl with rfl | rfl | rfl
    · exact ht1F
    · exact ht2F
    · exact B5.hF5.symm
  -- 1. V(w F) ≤ a⁻¹ (from F's w-row) and V(w F - w 5) = a⁻¹, so z 5 * w 5 ∈ V!
  have hu_le1 : ∀ l : I, l ≠ F → V.valuation (u F l) ≤ 1 := fun l hl => by
    by_cases h1 : l = t₁
    · exact (h1 ▸ hu1).le
    by_cases h2 : l = t₂
    · exact (h2 ▸ hu2).le
    by_cases h3 : l = 5
    · exact (h3 ▸ hu5).le
    exact (hother l hl h1 h2 h3).le
  have hwF_le : V.valuation (w F) ≤ a⁻¹ := by
    have hsum : ∑ l : I, m (1 / 4) l * force u w F l = w F := by
      rw [← H.E.right.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← hsum]
    apply V.valuation.map_sum_le; intro l _
    by_cases hlF : l = F
    · subst hlF; simp [force]
    · rw [map_mul, mval H.hv H.hm, one_mul]
      have hmul := force_w_mul_z_eq (V := V) H.E (Ne.symm hlF)
      rw [B5.hz_gap l hlF] at hmul
      rw [vg_le_inv H.ap, hmul]; exact hu_le1 l hlF
  have hwf5_eq : V.valuation (w F - w 5) = a⁻¹ := by
    have hm := Cancellation.metric H.E V B5.hF5
    rw [hu5, one_pow, one_mul, B5.hz_gap 5 B5.hF5.symm] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hw5_le : V.valuation (w 5) ≤ a⁻¹ := by
    rw [show w 5 = w F - (w F - w 5) by ring]
    exact V.valuation.map_sub_le hwF_le hwf5_eq.le
  have hz5w5_mem : z 5 * w 5 ∈ V := (V.valuation_le_one_iff _).mp (by
    rw [map_mul, B5.hz_in 5 B5.hF5.symm]
    exact (mul_le_mul_of_nonneg_left hw5_le H.ap.le).trans_eq (mul_inv_cancel₀ H.ap.ne'))
  obtain ⟨h, hh_nn, hh_eq⟩ := h5_real hz5w5_mem
  -- 2. Lead V ((z F - z 5) * w F) c!
  have hE_sum : V.valuation (u F t₁ + u F t₂ + realK (1 / 4) * u F 5 - constC c) < 1 := by
    have hE_split : 2 * constC c =
        sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
        2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
      have htot := H.E.energy
      have hrew : ∑ i : I, ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
          sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) +
          2 * ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
        unfold sectionEnergy Cut.pair
        rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton]
        have hrowF : ∑ j : I, m (1 / 4) F * m (1 / 4) j * u F j =
            ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, H.E.diag, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun l _ => by rw [B5.hmF, one_mul]
        have hcol : ∑ i ∈ ({F}ᶜ : Finset I), ∑ j : I, m (1 / 4) i * m (1 / 4) j * u i j =
            (∑ i ∈ ({F}ᶜ : Finset I), ∑ j ∈ ({F}ᶜ : Finset I), m (1 / 4) i * m (1 / 4) j * u i j) +
            ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, B5.hmF, H.E.symm i F]; ring
        rw [hrowF, hcol]; ring
      linear_combination hrew - htot
    have hT_sum : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * u F l =
        u F t₁ + u F t₂ + realK (1 / 4) * u F 5 := by
      rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
        hmt1, hmt2, hm5, one_mul, one_mul]; ring
    have hsplit_C := Finset.sum_sdiff hT_sub (f := fun l => m (1 / 4) l * u F l)
    have h2 : 2 * (u F t₁ + u F t₂ + realK (1 / 4) * u F 5 - constC c) =
        -sectionEnergy (1 / 4) u ({F}ᶜ : Finset I) ({F}ᶜ : Finset I) -
        2 * ∑ l ∈ ({F}ᶜ : Finset I) \ {t₁, t₂, 5}, m (1 / 4) l * u F l := by
      linear_combination -hE_split + 2 * hsplit_C - 2 * hT_sum
    have hlt2 : V.valuation (2 * (u F t₁ + u F t₂ + realK (1 / 4) * u F 5 - constC c)) < 1 := by
      rw [h2]
      apply V.valuation.map_sub_lt (by rwa [V.valuation.map_neg])
      rw [map_mul, val_two H.hv, one_mul]
      exact smallSum one_pos fun l hl => by
        obtain ⟨hlC, hlT⟩ := Finset.mem_sdiff.mp hl
        simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or] at hlC hlT
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact hother l hlC hlT.1 hlT.2.1 hlT.2.2
    rwa [map_mul, val_two H.hv, one_mul] at hlt2
  have hlead_zFwF : Lead V ((z F - z 5) * w F) c := by
    change V.valuation ((z F - z 5) * w F - constC c) < 1
    have hrow : (z F - z 5) * w F - ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l =
        ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * force u w F l * (z l - z 5) := by
      have htot := congrArg ((z F - z 5) * ·) (H.E.right.2 F)
      rw [Finset.mul_sum, ← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, sub_self, mul_zero, mul_zero, zero_add] at htot
      have heach : ∀ l ∈ ({F}ᶜ : Finset I),
          (z F - z 5) * (m (1 / 4) l * u F l ^ 3 * (w F - w l)) - m (1 / 4) l * u F l =
          m (1 / 4) l * force u w F l * (z l - z 5) := fun l hl => by
        have hlF : l ≠ F := by simpa using hl
        unfold force
        have hd := H.E.dist F l hlF.symm
        linear_combination m (1 / 4) l * u F l * hd
      rw [← htot, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl heach
    have hpert_lt : V.valuation ((z F - z 5) * w F - ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l) < 1 := by
      rw [hrow]
      exact smallSum one_pos fun l hl => by
        have hlF : l ≠ F := by simpa using hl
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        have hmul := force_w_mul_z_eq (V := V) H.E (Ne.symm hlF)
        rw [B5.hz_gap l hlF] at hmul
        have hfw_le : V.valuation (force u w F l) ≤ a⁻¹ := by
          rw [vg_le_inv H.ap, hmul]; exact hu_le1 l hlF
        exact (vg_le_lt hfw_le (B5.hz_class l hlF) (inv_pos.mpr H.ap)).trans_eq
          (inv_mul_cancel₀ H.ap.ne')
    have hsplit_C := Finset.sum_sdiff hT_sub (f := fun l => m (1 / 4) l * u F l)
    have hT_sum : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * u F l =
        u F t₁ + u F t₂ + realK (1 / 4) * u F 5 := by
      rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
        hmt1, hmt2, hm5, one_mul, one_mul]; ring
    have hrew : (z F - z 5) * w F - constC c =
        ((z F - z 5) * w F - ∑ l ∈ ({F}ᶜ : Finset I), m (1 / 4) l * u F l) +
        (u F t₁ + u F t₂ + realK (1 / 4) * u F 5 - constC c) +
        ∑ l ∈ ({F}ᶜ : Finset I) \ {t₁, t₂, 5}, m (1 / 4) l * u F l := by
      linear_combination hT_sum - hsplit_C
    rw [hrew]
    refine V.valuation.map_add_lt (V.valuation.map_add_lt hpert_lt hE_sum) ?_
    exact smallSum one_pos fun l hl => by
      obtain ⟨hlC, hlT⟩ := Finset.mem_sdiff.mp hl
      simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or] at hlC hlT
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact hother l hlC hlT.1 hlT.2.1 hlT.2.2
  -- 3. Lead V ((u F 5)⁻²) (c + (21/4) * h)!
  set r0_sq : ℝ := c + (21 / 4 : ℝ) * h
  have hr0_gt : (6 : ℝ) < r0_sq := by dsimp only [r0_sq]; linarith only [hc6, hh_nn]
  have hlead_u5_inv2 : Lead V ((u F 5) ^ 2)⁻¹ (r0_sq : ℂ) := by
    have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_in 5 B5.hF5.symm).symm)
    have hinv_eq : ((u F 5) ^ 2)⁻¹ = (z F - z 5) * (w F - w 5) :=
      (eq_inv_of_mul_eq_one_right (H.E.dist F 5 B5.hF5)).symm
    have hrat : Lead V ((z F - z 5) / z 5) (-(21 / 4)) := by
      change V.valuation ((z F - z 5) / z 5 - constC (-(21 / 4 : ℂ))) < 1
      have hrew : (z F - z 5) / z 5 - constC (-(21 / 4 : ℂ)) =
          z F / z 5 - constC (-(17 / 4 : ℂ)) := by
        have h1 : constC (-(21 / 4 : ℂ)) = constC (-(17 / 4 : ℂ)) - 1 := by
          rw [← map_one constC, ← map_sub]; congr 1; norm_num
        rw [h1]; field_simp [hz5_ne]; ring
      rw [hrew]; exact B5.hlead_zF
    change V.valuation (((u F 5) ^ 2)⁻¹ - constC (r0_sq : ℂ)) < 1
    have hrew : ((u F 5) ^ 2)⁻¹ - constC (r0_sq : ℂ) =
        ((z F - z 5) * w F - constC c) -
        ((z F - z 5) / z 5 - constC (-(21 / 4 : ℂ))) * constC (h : ℂ) := by
      rw [hinv_eq]
      have hzw : (z F - z 5) * w 5 = ((z F - z 5) / z 5) * constC (h : ℂ) := by
        rw [← hh_eq]; field_simp [hz5_ne]
      have hconst : constC (r0_sq : ℂ) = constC c - constC (-(21 / 4 : ℂ)) * constC (h : ℂ) := by
        dsimp only [r0_sq]; rw [← map_mul, ← map_sub]; congr 1; push_cast; ring
      linear_combination -hzw - hconst
    rw [hrew]
    refine V.valuation.map_sub_lt hlead_zFwF ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt hrat
  -- 4. Lift u F t₁, u F t₂, u F 5 to ℂ!
  -- Wait: u F 5^2 has lead (r0_sq)⁻¹, so u F 5 lifts to u0 ∈ ℂ with u0^2 = r0_sq⁻¹!
  -- And u F t₁, u F t₂ satisfy polynomial equations over baseMap H.hv:
  -- u1 + u2 + (1/4) u0 = c, u1^3 + u2^3 + (1/4) u0^3 = 17/21, u1⁻² + u2⁻² = 2 u0⁻²!
  have hrow_z : V.valuation (u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3 - realK (17 / 21)) < 1 := by
    have hz5_ne : z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_in 5 B5.hF5.symm).symm)
    have hzF5_ne : z F - z 5 ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (B5.hz_gap 5 B5.hF5.symm).symm)
    have hz_rat : Lead V (z F / (z F - z 5)) (17 / 21) := by
      have hden_lead : Lead V ((z F - z 5) / z 5) (-(21 / 4)) := by
        change V.valuation ((z F - z 5) / z 5 - constC (-(21 / 4 : ℂ))) < 1
        have hrew : (z F - z 5) / z 5 - constC (-(21 / 4 : ℂ)) = z F / z 5 - constC (-(17 / 4 : ℂ)) := by
          have h1 : constC (-(21 / 4 : ℂ)) = constC (-(17 / 4 : ℂ)) - 1 := by
            rw [← map_one constC, ← map_sub]; congr 1; norm_num
          rw [h1]; field_simp [hz5_ne]; ring
        rw [hrew]; exact B5.hlead_zF
      change V.valuation (z F / (z F - z 5) - constC (17 / 21 : ℂ)) < 1
      have hrew : z F / (z F - z 5) - constC (17 / 21 : ℂ) =
          ((z F / z 5 - constC (-(17 / 4 : ℂ))) -
           constC (17 / 21 : ℂ) * ((z F - z 5) / z 5 - constC (-(21 / 4 : ℂ)))) /
          ((z F - z 5) / z 5) := by
        have hm : constC (17 / 21 : ℂ) * constC (-(21 / 4 : ℂ)) = constC (-(17 / 4 : ℂ)) := by
          rw [← map_mul]; congr 1; norm_num
        have hq : z F / (z F - z 5) = (z F / z 5) / ((z F - z 5) / z 5) :=
          (div_div_div_cancel_right₀ hz5_ne (z F) (z F - z 5)).symm
        have hdne : (z F - z 5) / z 5 ≠ 0 := div_ne_zero hzF5_ne hz5_ne
        rw [hq, eq_div_iff hdne, sub_mul, div_mul_cancel₀ _ hdne]; linear_combination -hm
      rw [hrew, V.valuation.map_div, V.valuation.map_div, B5.hz_gap 5 B5.hF5.symm, B5.hz_in 5 B5.hF5.symm,
        div_self H.ap.ne', div_one]
      exact V.valuation.map_sub_lt B5.hlead_zF (by
        rw [map_mul]
        exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr (H.hv _))).trans_lt hden_lead)
    have hT_z : V.valuation (u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) +
        realK (1 / 4) * u F 5 ^ 3 * (z F - z 5) - z F) < a := by
      have htot := H.E.left.2 F
      rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, sub_self, mul_zero, zero_add] at htot
      rw [← Finset.sum_sdiff hT_sub] at htot
      have hT_eq : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * u F l ^ 3 * (z F - z l) =
          u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) + realK (1 / 4) * u F 5 ^ 3 * (z F - z 5) := by
        rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
          hmt1, hmt2, hm5, one_mul, one_mul]; ring
      have hrew : u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) +
          realK (1 / 4) * u F 5 ^ 3 * (z F - z 5) - z F =
          -(∑ l ∈ ({F}ᶜ : Finset I) \ {t₁, t₂, 5}, m (1 / 4) l * u F l ^ 3 * (z F - z l)) := by
        linear_combination htot - hT_eq
      rw [hrew, V.valuation.map_neg]
      exact smallSum H.ap fun l hl => by
        obtain ⟨hlC, hlT⟩ := Finset.mem_sdiff.mp hl
        simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or] at hlC hlT
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul, map_pow, B5.hz_gap l hlC]
        exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hother l hlC hlT.1 hlT.2.1 hlT.2.2) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
    have hpert : ∀ t : I, t ≠ F → V.valuation (u F t) = 1 →
        V.valuation (u F t ^ 3 * (z t - z 5)) < a := fun t htF hut => by
      rw [map_mul, map_pow, hut, one_pow, one_mul]; exact B5.hz_class t htF
    have hdiff : V.valuation ((u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3) - z F / (z F - z 5)) < 1 := by
      have hrew : (u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3) - z F / (z F - z 5) =
          ((u F t₁ ^ 3 * (z F - z t₁) + u F t₂ ^ 3 * (z F - z t₂) + realK (1 / 4) * u F 5 ^ 3 * (z F - z 5) - z F) +
           u F t₁ ^ 3 * (z t₁ - z 5) + u F t₂ ^ 3 * (z t₂ - z 5)) / (z F - z 5) := by
        field_simp [hzF5_ne]; ring
      rw [hrew, V.valuation.map_div, B5.hz_gap 5 B5.hF5.symm, div_lt_one₀ H.ap]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt hT_z (hpert t₁ ht1F hu1)) (hpert t₂ ht2F hu2)
    have hrew : u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3 - realK (17 / 21) =
        ((u F t₁ ^ 3 + u F t₂ ^ 3 + realK (1 / 4) * u F 5 ^ 3) - z F / (z F - z 5)) +
        (z F / (z F - z 5) - constC (17 / 21 : ℂ)) := by
      have : realK (17 / 21 : ℝ) = constC (17 / 21 : ℂ) := by
        change constC ((17 / 21 : ℝ) : ℂ) = constC (17 / 21 : ℂ); push_cast; rfl
      rw [this]; ring
    rw [hrew]
    exact V.valuation.map_add_lt hdiff hz_rat
  have hmid_inv2 : V.valuation ((u F t₁)⁻¹ ^ 2 + (u F t₂)⁻¹ ^ 2 - 2 * (u F 5)⁻¹ ^ 2) < 1 := by
    have hwf5_pos : 0 < V.valuation (w F - w 5) := hwf5_eq ▸ inv_pos.mpr H.ap
    have hwf5_ne : w F - w 5 ≠ 0 := V.valuation.pos_iff.mp hwf5_pos
    have hwf1 : V.valuation (w F - w t₁) = a⁻¹ := by
      have hm := Cancellation.metric H.E V ht1F.symm
      rw [hu1, one_pow, one_mul, B5.hz_gap t₁ ht1F] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hwf2 : V.valuation (w F - w t₂) = a⁻¹ := by
      have hm := Cancellation.metric H.E V ht2F.symm
      rw [hu2, one_pow, one_mul, B5.hz_gap t₂ ht2F] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hw12_le : V.valuation (w t₁ - w t₂) ≤ V.valuation (w F - w 5) := by
      rw [show w t₁ - w t₂ = (w F - w t₂) - (w F - w t₁) by ring]
      exact V.valuation.map_sub_le (hwf2.trans hwf5_eq.symm).le (hwf1.trans hwf5_eq.symm).le
    have hmid_w : V.valuation (w t₁ + w t₂ - 2 * w 5) < V.valuation (w F - w 5) := by
      have hw12_ne : w t₁ - w t₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V hmid.1)
      have hrew : w t₁ + w t₂ - 2 * w 5 = 2 * ((w t₁ - w 5) / (w t₁ - w t₂) - constC (1 / 2 : ℂ)) * (w t₁ - w t₂) := by
        have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
          rw [← map_ofNat constC 2, ← map_mul]; norm_num
        field_simp [hw12_ne]; linear_combination (w t₁ - w t₂) * hhalf
      rw [hrew, map_mul, map_mul, val_two H.hv, one_mul]
      exact (vg_lt_le hmid.2.2.2.1 hw12_le hwf5_pos).trans_eq (one_mul _)
    have hinv_diff : ∀ t : I, t ≠ F → V.valuation (u F t) = 1 →
        V.valuation ((u F t)⁻¹ ^ 2 - (z F - z 5) * (w F - w t)) < 1 := fun t htF hut => by
      have hut_ne : u F t ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hut.symm)
      have hd := H.E.dist F t htF.symm
      have heq : (u F t)⁻¹ ^ 2 = (z F - z t) * (w F - w t) := by
        rw [inv_pow]; exact (eq_inv_of_mul_eq_one_right hd).symm
      have hrew : (u F t)⁻¹ ^ 2 - (z F - z 5) * (w F - w t) = -(z t - z 5) * (w F - w t) := by
        rw [heq]; ring
      have hwft : V.valuation (w F - w t) = a⁻¹ := by
        have hm := Cancellation.metric H.E V htF.symm
        rw [hut, one_pow, one_mul, B5.hz_gap t htF] at hm
        exact eq_inv_of_mul_eq_one_right hm
      rw [hrew, map_mul, V.valuation.map_neg, hwft]
      exact (mul_lt_mul_of_pos_right (B5.hz_class t htF) (inv_pos.mpr H.ap)).trans_eq (mul_inv_cancel₀ H.ap.ne')
    have hu5_inv : (u F 5)⁻¹ ^ 2 = (z F - z 5) * (w F - w 5) := by
      rw [inv_pow]; exact (eq_inv_of_mul_eq_one_right (H.E.dist F 5 B5.hF5)).symm
    have hrew : (u F t₁)⁻¹ ^ 2 + (u F t₂)⁻¹ ^ 2 - 2 * (u F 5)⁻¹ ^ 2 =
        ((u F t₁)⁻¹ ^ 2 - (z F - z 5) * (w F - w t₁)) +
        ((u F t₂)⁻¹ ^ 2 - (z F - z 5) * (w F - w t₂)) -
        (z F - z 5) * (w t₁ + w t₂ - 2 * w 5) := by
      rw [hu5_inv]; ring
    rw [hrew]
    refine V.valuation.map_sub_lt (V.valuation.map_add_lt (hinv_diff t₁ ht1F hu1) (hinv_diff t₂ ht2F hu2)) ?_
    rw [map_mul, B5.hz_gap 5 B5.hF5.symm]
    exact (mul_lt_mul_of_pos_left hmid_w H.ap).trans_eq (by rw [hwf5_eq, mul_inv_cancel₀ H.ap.ne'])
  -- 5. Lift residues of u F 5, u F t₁, u F t₂ to ℂ!
  let u1V : V := ⟨u F t₁, (V.valuation_le_one_iff _).mp hu1.le⟩
  let u2V : V := ⟨u F t₂, (V.valuation_le_one_iff _).mp hu2.le⟩
  let u0V : V := ⟨u F 5, (V.valuation_le_one_iff _).mp hu5.le⟩
  set f := baseMap H.hv
  have hr0_ne : (r0_sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hr0_gt])
  have hu0_sq_res : residue V u0V ^ 2 = f ((r0_sq : ℂ)⁻¹) := by
    have h1 : V.valuation (1 - (u F 5) ^ 2 * constC (r0_sq : ℂ)) < 1 := by
      have hu5_ne : u F 5 ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hu5.symm)
      have hrew : 1 - (u F 5) ^ 2 * constC (r0_sq : ℂ) =
          (u F 5) ^ 2 * (((u F 5) ^ 2)⁻¹ - constC (r0_sq : ℂ)) := by
        field_simp [hu5_ne]
      rw [hrew, map_mul, map_pow, hu5, one_pow, one_mul]; exact hlead_u5_inv2
    have h0 : residue V (1 - u0V ^ 2 * ⟨constC (r0_sq : ℂ), H.hv _⟩) = 0 := (res_zero _).mpr h1
    simp only [map_sub, map_one, map_mul, map_pow] at h0
    have hr : residue V ⟨constC (r0_sq : ℂ), H.hv _⟩ = f (r0_sq : ℂ) := rfl
    rw [hr] at h0
    have hmul : residue V u0V ^ 2 * f (r0_sq : ℂ) = 1 := by linear_combination -h0
    apply mul_right_cancel₀ ((map_ne_zero f).mpr hr0_ne)
    rw [hmul, ← map_mul, inv_mul_cancel₀ hr0_ne, map_one]
  -- Lift u0 ∈ ℂ via X^2 - r0_sq⁻¹ = 0!
  obtain ⟨u0, hu0_res, hu0_eq⟩ : ∃ u0 : ℂ, residue V u0V = f u0 ∧ u0 ^ 2 = (r0_sq : ℂ)⁻¹ := by
    let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C ((r0_sq : ℂ)⁻¹)
    have hp : p ≠ 0 := by
      intro h0; have := congrArg (fun q : Polynomial ℂ => q.coeff 2) h0
      simp [p] at this
    have hev : p.eval₂ f (residue V u0V) = 0 := by
      simp [p, hu0_sq_res]
    obtain ⟨u0, hres, hev0⟩ := mem_baseMap_of_eval₂_eq_zero H.hv hp hev
    exact ⟨u0, hres, by simpa [p, sub_eq_zero] using hev0⟩
  have hu0_ne : u0 ≠ 0 := fun e => by rw [e, zero_pow (by decide)] at hu0_eq; exact (inv_ne_zero hr0_ne) hu0_eq.symm
  -- Residue relations for u1V, u2V!
  have hres_sum : residue V u1V + residue V u2V = f (c - (1 / 4 : ℂ) * u0) := by
    have h0 : residue V (u1V + u2V + ⟨realK (1 / 4), H.hv _⟩ * u0V - ⟨constC c, H.hv _⟩) = 0 :=
      (res_zero _).mpr hE_sum
    simp only [map_sub, map_add, map_mul] at h0
    have hq : residue V ⟨realK (1 / 4), H.hv _⟩ = f (1 / 4 : ℂ) := by
      change f ((1 / 4 : ℝ) : ℂ) = f (1 / 4 : ℂ); push_cast; rfl
    have hc_r : residue V ⟨constC c, H.hv _⟩ = f c := rfl
    rw [hq, hc_r, hu0_res] at h0
    rw [map_sub, map_mul]; linear_combination h0
  have hres_cube : residue V u1V ^ 3 + residue V u2V ^ 3 = f ((17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3) := by
    have h0 : residue V (u1V ^ 3 + u2V ^ 3 + ⟨realK (1 / 4), H.hv _⟩ * u0V ^ 3 - ⟨realK (17 / 21), H.hv _⟩) = 0 :=
      (res_zero _).mpr hrow_z
    simp only [map_sub, map_add, map_mul, map_pow] at h0
    have hq : residue V ⟨realK (1 / 4), H.hv _⟩ = f (1 / 4 : ℂ) := by
      change f ((1 / 4 : ℝ) : ℂ) = f (1 / 4 : ℂ); push_cast; rfl
    have h17 : residue V ⟨realK (17 / 21), H.hv _⟩ = f (17 / 21 : ℂ) := by
      change f ((17 / 21 : ℝ) : ℂ) = f (17 / 21 : ℂ); push_cast; rfl
    rw [hq, h17, hu0_res] at h0
    rw [map_sub, map_mul, map_pow]; linear_combination h0
  -- Notice S := c - (1/4) u0 ≠ 0 (since ‖u0‖ < 1/2 and c > 6!), so u1V satisfies a quadratic over f!
  set S : ℂ := c - (1 / 4 : ℂ) * u0
  set R : ℂ := (17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3
  have hu0_norm_sq : ‖u0‖ ^ 2 = r0_sq⁻¹ := by
    have h1 := congrArg norm hu0_eq
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hr0_gt])] at h1
    exact h1
  have hu0_norm : ‖u0‖ < 1 / 2 := by
    have hsq : ‖u0‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hu0_norm_sq, inv_lt_iff_one_lt_mul₀ (by linarith only [hr0_gt])]; nlinarith only [hr0_gt]
    nlinarith only [hsq, norm_nonneg u0]
  have hS_ne : S ≠ 0 := by
    intro h0
    have h1 : (c : ℂ) = (1 / 4 : ℂ) * u0 := sub_eq_zero.mp h0
    have hn := congrArg norm h1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_mul,
      show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at hn
    linarith only [hc6, hu0_norm, hn]
  -- Quadratic for u1V: 3 * S * u1V^2 - 3 * S^2 * u1V + (S^3 - R) = 0!
  obtain ⟨u1, hu1_res, hu1_quad⟩ : ∃ u1 : ℂ, residue V u1V = f u1 ∧
      3 * S * u1 ^ 2 - 3 * S ^ 2 * u1 + (S ^ 3 - R) = 0 := by
    let p : Polynomial ℂ :=
      Polynomial.C (3 * S) * Polynomial.X ^ 2 - Polynomial.C (3 * S ^ 2) * Polynomial.X + Polynomial.C (S ^ 3 - R)
    have hp : p ≠ 0 := by
      intro h0; have := congrArg (fun q : Polynomial ℂ => q.coeff 2) h0
      dsimp only [p] at this
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
      norm_num at this
      exact hS_ne this
    have hev : p.eval₂ f (residue V u1V) = 0 := by
      simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      have hru2 : residue V u2V = f S - residue V u1V := by linear_combination hres_sum
      have hc' : residue V u1V ^ 3 + (f S - residue V u1V) ^ 3 = f R := by rwa [hru2] at hres_cube
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      linear_combination hc'
    obtain ⟨u1, hres, hev0⟩ := mem_baseMap_of_eval₂_eq_zero H.hv hp hev
    exact ⟨u1, hres, by simpa [p] using hev0⟩
  set u2 : ℂ := S - u1
  have hu2_res : residue V u2V = f u2 := by
    dsimp only [u2]; rw [map_sub]; linear_combination hres_sum - hu1_res
  have hu12_sum : u1 + u2 = c - (1 / 4 : ℂ) * u0 := by dsimp only [u2, S]; ring
  have hu12_cube : u1 ^ 3 + u2 ^ 3 = (17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3 := by
    dsimp only [u2]; linear_combination hu1_quad
  have hu1_ne : u1 ≠ 0 := fun e => by
    have h0 : residue V u1V = 0 := by rw [hu1_res, e, map_zero]
    exact ((res_zero u1V).mp h0).ne hu1
  have hu2_ne : u2 ≠ 0 := fun e => by
    have h0 : residue V u2V = 0 := by rw [hu2_res, e, map_zero]
    exact ((res_zero u2V).mp h0).ne hu2
  have hu12_inv2 : u1⁻¹ ^ 2 + u2⁻¹ ^ 2 = 2 * u0⁻¹ ^ 2 := by
    have hmul : V.valuation ((u F t₁ * u F t₂ * u F 5) ^ 2 *
        ((u F t₁)⁻¹ ^ 2 + (u F t₂)⁻¹ ^ 2 - 2 * (u F 5)⁻¹ ^ 2)) < 1 := by
      rw [map_mul, map_pow, map_mul, map_mul, hu1, hu2, hu5, one_mul, one_mul, one_pow, one_mul]
      exact hmid_inv2
    have hne1 : u F t₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hu1.symm)
    have hne2 : u F t₂ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hu2.symm)
    have hne5 : u F 5 ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hu5.symm)
    have hrew : (u F t₁ * u F t₂ * u F 5) ^ 2 *
        ((u F t₁)⁻¹ ^ 2 + (u F t₂)⁻¹ ^ 2 - 2 * (u F 5)⁻¹ ^ 2) =
        (u F t₂ * u F 5) ^ 2 + (u F t₁ * u F 5) ^ 2 - 2 * (u F t₁ * u F t₂) ^ 2 := by
      field_simp [hne1, hne2, hne5]
    rw [hrew] at hmul
    have h0 : residue V ((u2V * u0V) ^ 2 + (u1V * u0V) ^ 2 - 2 * (u1V * u2V) ^ 2) = 0 := (res_zero _).mpr hmul
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hu1_res, hu2_res, hu0_res] at h0
    have hC0 : (u2 * u0) ^ 2 + (u1 * u0) ^ 2 - 2 * (u1 * u2) ^ 2 = 0 := by
      apply f.injective
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero]
      exact h0
    field_simp [hu1_ne, hu2_ne, hu0_ne]
    linear_combination hC0
  -- 6. Numerical contradiction: 2 r0_sq ≤ ‖u1‖⁻² + ‖u2‖⁻², so one has ‖u_i‖ < 1/2, other has ‖u_j‖ < 1, so c < 2 < 6!
  have htri : 2 * r0_sq ≤ ‖u1‖⁻¹ ^ 2 + ‖u2‖⁻¹ ^ 2 := by
    have h1 : ‖2 * u0⁻¹ ^ 2‖ = 2 * r0_sq := by
      rw [norm_mul, norm_pow, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num, inv_pow, hu0_norm_sq, inv_inv]
    rw [← h1, ← hu12_inv2]
    exact (norm_add_le _ _).trans (by rw [norm_pow, norm_pow, norm_inv, norm_inv])
  have hkill : ∀ (a₁ a₂ : ℂ), a₁ + a₂ = c - (1 / 4 : ℂ) * u0 →
      a₁ ^ 3 + a₂ ^ 3 = (17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3 →
      r0_sq ≤ ‖a₁‖⁻¹ ^ 2 → False := fun a₁ a₂ hs hc3 hge => by
    have ha1_lt : ‖a₁‖ < 1 / 2 := by
      have ha1_ne : ‖a₁‖ ≠ 0 := fun e => by rw [e, inv_zero, zero_pow (by decide)] at hge; linarith only [hr0_gt, hge]
      have ha1_pos : 0 < ‖a₁‖ := lt_of_le_of_ne (norm_nonneg a₁) ha1_ne.symm
      have hsq : ‖a₁‖ ^ 2 ≤ r0_sq⁻¹ := by
        rw [inv_pow] at hge
        exact (le_inv_comm₀ (by linarith only [hr0_gt]) (pow_pos ha1_pos 2)).mp hge
      have hlt : ‖a₁‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := hsq.trans_lt (by
        rw [inv_lt_iff_one_lt_mul₀ (by linarith only [hr0_gt])]; nlinarith only [hr0_gt])
      nlinarith only [hlt, ha1_pos]
    have ha2_cube : ‖a₂‖ ^ 3 < 1 := by
      have heq : a₂ ^ 3 = (17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3 - a₁ ^ 3 := by linear_combination hc3
      have hle : ‖a₂‖ ^ 3 ≤ 17 / 21 + (1 / 4) * ‖u0‖ ^ 3 + ‖a₁‖ ^ 3 := by
        rw [← norm_pow, heq]
        calc ‖(17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3 - a₁ ^ 3‖
            ≤ ‖(17 / 21 : ℂ) - (1 / 4 : ℂ) * u0 ^ 3‖ + ‖a₁ ^ 3‖ := norm_sub_le _ _
          _ ≤ ‖(17 / 21 : ℂ)‖ + ‖(1 / 4 : ℂ) * u0 ^ 3‖ + ‖a₁ ^ 3‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = 17 / 21 + (1 / 4) * ‖u0‖ ^ 3 + ‖a₁‖ ^ 3 := by
                rw [norm_mul, norm_pow, norm_pow, show ‖(17 / 21 : ℂ)‖ = 17 / 21 by norm_num,
                  show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      have h1sq : ‖u0‖ ^ 2 < 1 / 4 := by nlinarith only [hu0_norm, norm_nonneg u0]
      have h1 : ‖u0‖ ^ 3 < 1 / 8 := by nlinarith only [hu0_norm, h1sq, norm_nonneg u0]
      have h2sq : ‖a₁‖ ^ 2 < 1 / 4 := by nlinarith only [ha1_lt, norm_nonneg a₁]
      have h2 : ‖a₁‖ ^ 3 < 1 / 8 := by nlinarith only [ha1_lt, h2sq, norm_nonneg a₁]
      linarith only [hle, h1, h2]
    have ha2_lt : ‖a₂‖ < 1 := by
      by_contra hge1; push Not at hge1
      have hsq : 1 ≤ ‖a₂‖ ^ 2 := by nlinarith only [hge1]
      nlinarith only [ha2_cube, hge1, hsq]
    have hc_le : c ≤ ‖a₁‖ + ‖a₂‖ + (1 / 4) * ‖u0‖ := by
      have heq : (c : ℂ) = a₁ + a₂ + (1 / 4 : ℂ) * u0 := by linear_combination -hs
      calc c = ‖(c : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
        _ = ‖a₁ + a₂ + (1 / 4 : ℂ) * u0‖ := by rw [heq]
        _ ≤ ‖a₁ + a₂‖ + ‖(1 / 4 : ℂ) * u0‖ := norm_add_le _ _
        _ ≤ ‖a₁‖ + ‖a₂‖ + (1 / 4) * ‖u0‖ := by
              rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
              exact add_le_add (norm_add_le _ _) le_rfl
    linarith only [hc6, hc_le, ha1_lt, ha2_lt, hu0_norm]
  rcases le_total (‖u1‖⁻¹ ^ 2) (‖u2‖⁻¹ ^ 2) with hle | hle
  · exact hkill u2 u1 (by linear_combination hu12_sum) (by linear_combination hu12_cube) (by linarith only [htri, hle])
  · exact hkill u1 u2 hu12_sum hu12_cube (by linarith only [htri, hle])

/-! ### Part 4: §23 "Three at `W = 0`" (`k = 5, n = 3`) -/

/-- Shared finisher for `k = 5, n = 3` once we know the 3 zero-`W` labels `T = {t₁, t₂, 5}`
have `z`-span `< b⁻¹` across all of `C_z = {F}ᶜ`, and whenever ≥ 2 links from `F` attain `K_F`,
`T` is a midpoint triple with equal `w`-gaps `e₀` (so all 3 links from `F` attain `K_F`). -/
private lemma k5_n3_finish (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {F t₁ t₂ : I} (B5 : K5Basic c u z w V a b F)
    (ht12 : t₁ ≠ t₂) (ht15 : t₁ ≠ 5) (ht25 : t₂ ≠ 5) (ht1F : t₁ ≠ F) (ht2F : t₂ ≠ F)
    (hN0_eq : ({F}ᶜ : Finset I).filter (fun l => V.valuation (w l) < b) = {t₁, t₂, 5})
    (hspan : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < b⁻¹)
    (hpair_mid : ∀ {K_F : V.ValueGroup}, 1 ≤ K_F →
      (∀ l : I, l ≠ F → V.valuation (u F l) ≤ K_F) →
      (∃ x y : I, x ∈ ({t₁, t₂, 5} : Finset I) ∧ y ∈ ({t₁, t₂, 5} : Finset I) ∧ x ≠ y ∧
        V.valuation (u F x) = K_F ∧ V.valuation (u F y) = K_F) →
      IsMidpointTriple V z w t₁ t₂ ∧
        V.valuation (u F t₁) = K_F ∧ V.valuation (u F t₂) = K_F ∧ V.valuation (u F 5) = K_F) :
    False := by
  set K_F : V.ValueGroup := max 1 (max (V.valuation (u F t₁)) (max (V.valuation (u F t₂)) (V.valuation (u F 5))))
  have hKF_ge1 : 1 ≤ K_F := le_max_left _ _
  have hout_lt : ∀ l : I, l ≠ F → l ≠ t₁ → l ≠ t₂ → l ≠ 5 → V.valuation (u F l) < 1 := by
    intro l hlF h1 h2 h5
    have hnot : l ∉ ({F}ᶜ : Finset I).filter (fun l => V.valuation (w l) < b) := by
      rw [hN0_eq]; simp [h1, h2, h5]
    have hwl : V.valuation (w l) = b := (gw l).antisymm (not_lt.mp fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨by simpa using hlF, hlt⟩))
    exact B5.hu_out l hlF hwl
  have hlink_le : ∀ l : I, l ≠ F → V.valuation (u F l) ≤ K_F := fun l hlF => by
    by_cases h1 : l = t₁
    · subst h1; exact (le_max_left _ _).trans (le_max_right _ _)
    by_cases h2 : l = t₂
    · subst h2; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    by_cases h5 : l = 5
    · subst h5; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact (hout_lt l hlF h1 h2 h5).le.trans hKF_ge1
  have hE_lt := k5_main_potential_small H gw B5 hKF_ge1 hspan hlink_le
  by_cases htwo : ∃ x y : I, x ∈ ({t₁, t₂, 5} : Finset I) ∧ y ∈ ({t₁, t₂, 5} : Finset I) ∧ x ≠ y ∧
      V.valuation (u F x) = K_F ∧ V.valuation (u F y) = K_F
  · obtain ⟨hmid, hu1, hu2, hu5⟩ := hpair_mid hKF_ge1 hlink_le htwo
    rcases hKF_ge1.eq_or_lt with h1 | hgt
    · rw [← h1] at hu1 hu2 hu5 hE_lt
      exact k5_bounded_triple_kill H hc strict h5_real B5 hmid ht1F ht2F hu1 hu2 hu5 hout_lt hE_lt
    · exact k5_singular_triple_kill H B5 hmid ht1F ht2F hgt hu1 hu2 hu5
        (fun l hlF h1 h2 h5 => (hout_lt l hlF h1 h2 h5).trans hgt) hE_lt
  · push Not at htwo
    -- At most ONE of {t₁, t₂, 5} attains K_F!
    rcases hKF_ge1.eq_or_lt with h1 | hgt
    · -- K_F = 1: pick the unique (or any) l₀ ∈ {t₁, t₂, 5} with V(u F l₀) = 1 (or if none, t₁ works!).
      have hex : ∃ l₀ ∈ ({t₁, t₂, 5} : Finset I), ∀ l : I, l ≠ F → l ≠ l₀ → V.valuation (u F l) < 1 := by
        by_cases h11 : V.valuation (u F t₁) = 1
        · refine ⟨t₁, by simp, fun l hlF hlt1 => ?_⟩
          by_cases h2 : l = t₂
          · rw [h2]; exact ((hlink_le t₂ ht2F).trans_eq h1.symm).lt_of_ne (by rw [h1]; exact htwo t₁ t₂ (by simp) (by simp) ht12 (h11.trans h1))
          by_cases h5 : l = 5
          · rw [h5]; exact ((hlink_le 5 B5.hF5.symm).trans_eq h1.symm).lt_of_ne (by rw [h1]; exact htwo t₁ 5 (by simp) (by simp) ht15 (h11.trans h1))
          exact hout_lt l hlF hlt1 h2 h5
        by_cases h22 : V.valuation (u F t₂) = 1
        · refine ⟨t₂, by simp, fun l hlF hlt2 => ?_⟩
          by_cases h1' : l = t₁
          · rw [h1']; exact ((hlink_le t₁ ht1F).trans_eq h1.symm).lt_of_ne h11
          by_cases h5 : l = 5
          · rw [h5]; exact ((hlink_le 5 B5.hF5.symm).trans_eq h1.symm).lt_of_ne (by rw [h1]; exact htwo t₂ 5 (by simp) (by simp) ht25 (h22.trans h1))
          exact hout_lt l hlF h1' hlt2 h5
        · refine ⟨5, by simp, fun l hlF hl5 => ?_⟩
          by_cases h1' : l = t₁
          · rw [h1']; exact ((hlink_le t₁ ht1F).trans_eq h1.symm).lt_of_ne h11
          by_cases h2' : l = t₂
          · rw [h2']; exact ((hlink_le t₂ ht2F).trans_eq h1.symm).lt_of_ne h22
          exact hout_lt l hlF h1' h2' hl5
      obtain ⟨l₀, hl₀T, hoth⟩ := hex
      have hl₀F : l₀ ≠ F := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀T
        rcases hl₀T with rfl | rfl | rfl
        · exact ht1F
        · exact ht2F
        · exact B5.hF5.symm
      exact k5_single_link_kill H hc strict B5 hl₀F (h1 ▸ hE_lt) hoth
    · -- K_F > 1: unique l₀ ∈ {t₁, t₂, 5} attains K_F, contradicting F's z-row!
      have hex : ∃ l₀ ∈ ({t₁, t₂, 5} : Finset I), V.valuation (u F l₀) = K_F := by
        have hm : max (V.valuation (u F t₁)) (max (V.valuation (u F t₂)) (V.valuation (u F 5))) = K_F := by
          dsimp only [K_F] at hgt ⊢
          rcases max_choice 1 (max (V.valuation (u F t₁)) (max (V.valuation (u F t₂)) (V.valuation (u F 5)))) with h | h
          · exact (hgt.ne h.symm).elim
          · exact h.symm
        rcases max_choice (V.valuation (u F t₁)) (max (V.valuation (u F t₂)) (V.valuation (u F 5))) with h | h
        · exact ⟨t₁, by simp, h.symm.trans hm⟩
        · rcases max_choice (V.valuation (u F t₂)) (V.valuation (u F 5)) with h' | h'
          · exact ⟨t₂, by simp, h'.symm.trans (h.symm.trans hm)⟩
          · exact ⟨5, by simp, h'.symm.trans (h.symm.trans hm)⟩
      obtain ⟨l₀, hl₀T, hul₀⟩ := hex
      have hl₀F : l₀ ≠ F := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀T
        rcases hl₀T with rfl | rfl | rfl
        · exact ht1F
        · exact ht2F
        · exact B5.hF5.symm
      have hK3a : a < K_F ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hgt (by decide : 3 ≠ 0))
      have hK3a_pos : 0 < K_F ^ 3 * a := H.ap.trans hK3a
      have hbig : V.valuation (m (1 / 4) l₀ * force u z F l₀) = K_F ^ 3 * a := by
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hul₀, B5.hz_gap l₀ hl₀F]
      have hrem : V.valuation (m (1 / 4) l₀ * force u z F l₀) < K_F ^ 3 * a := by
        have hsplit : m (1 / 4) l₀ * force u z F l₀ =
            z F - ∑ l ∈ Finset.univ.erase l₀, m (1 / 4) l * force u z F l := by
          have hsum : ∑ l : I, m (1 / 4) l * force u z F l = z F := by
            rw [← H.E.left.2 F]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at hsum; linear_combination hsum
        rw [hsplit]
        apply V.valuation.map_sub_lt (B5.hzF.trans_lt hK3a)
        apply smallSum hK3a_pos; intro l hl
        have hll₀ : l ≠ l₀ := (Finset.mem_erase.mp hl).1
        by_cases hlf : l = F
        · subst hlf; simp [force, hK3a_pos]
        · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B5.hz_gap l hlf]
          have hult : V.valuation (u F l) < K_F := by
            by_cases hlT : l ∈ ({t₁, t₂, 5} : Finset I)
            · exact (hlink_le l hlf).lt_of_ne (htwo l₀ l hl₀T hlT hll₀.symm hul₀)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlT
              exact (hout_lt l hlf hlT.1 hlT.2.1 hlT.2.2).trans hgt
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hult zero_le (by decide : 3 ≠ 0)) H.ap
      exact hrem.ne hbig

/-- Closure of `k = 5, n = 3` when the active group `U` contains a duplicate midpoint cell `T ⊆ U`
with `4 ≤ U.card`. -/
theorem k5_n3_cell_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {i₁ j₁ F p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    (hN0_3 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card = 3)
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
    have h1 : V.valuation (z F - z 5) ≤ δ := hU.close hx h5U
    have hδa : δ < a := delta_lt_a H M.large
    exact (h1.trans_lt hδa).ne (B5.hz_gap 5 B5.hF5.symm)
  have hp1F : p₁ ≠ F := by simpa using hU_sub_C (hT_sub_U (by simp))
  have hp2F : p₂ ≠ F := by simpa using hU_sub_C (hT_sub_U (by simp))
  -- T = {p₁, p₂, 5} shares one w-value; since |N0| = 3 and |C_z| = 5, T must intersect N0, hence T = N0!
  set N0 := ({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b
  have hT_eq_N0 : N0 = {p₁, p₂, 5} := by
    have hT_card : ({p₁, p₂, 5} : Finset I).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
    have hT_sub_C : ({p₁, p₂, 5} : Finset I) ⊆ ({F}ᶜ : Finset I) := hT_sub_U.trans hU_sub_C
    have hnonempty : (N0 ∩ {p₁, p₂, 5}).Nonempty := by
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hdis : Disjoint N0 {p₁, p₂, 5} := Finset.disjoint_iff_inter_eq_empty.mpr hdisj
      have hcard : (N0 ∪ {p₁, p₂, 5}).card = 6 := by
        rw [Finset.card_union_of_disjoint hdis, hN0_3, hT_card]
      have hle5 : (N0 ∪ {p₁, p₂, 5}).card ≤ 5 := by
        have hsub : N0 ∪ {p₁, p₂, 5} ⊆ ({F}ᶜ : Finset I) := Finset.union_subset (Finset.filter_subset _ _) hT_sub_C
        exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_compl, Finset.card_singleton]; decide)
      omega
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨hxN0, hxT⟩ := Finset.mem_inter.mp hx
    have hwx : V.valuation (w x) < b := (Finset.mem_filter.mp hxN0).2
    have hT_lt : ∀ y ∈ ({p₁, p₂, 5} : Finset I), V.valuation (w y) < b := fun y hy => by
      have hgap : V.valuation (w y - w x) < b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hy
        rcases hxT with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · simp [H.bp]
        · rw [V.valuation.map_sub_swap]; exact he₀.2.2
        · rw [V.valuation.map_sub_swap, he₀.1]; exact he₀.2.2
        · exact he₀.2.2
        · simp [H.bp]
        · rw [V.valuation.map_sub_swap, he₀.2.1]; exact he₀.2.2
        · rw [he₀.1]; exact he₀.2.2
        · rw [he₀.2.1]; exact he₀.2.2
        · simp [H.bp]
      rw [show w y = (w y - w x) + w x by ring]
      exact V.valuation.map_add_lt hgap hwx
    exact (Finset.eq_of_subset_of_card_le
      (fun y hy => Finset.mem_filter.mpr ⟨hT_sub_C hy, hT_lt y hy⟩)
      (by rw [hN0_3, hT_card])).symm
  -- Every l ≠ F has V(z l - z 5) < b⁻¹!
  have hspan : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < b⁻¹ := by
    intro l hlF
    by_cases hlU : l ∈ U
    · exact (hU.close hlU h5U).trans_lt hδ_lt_binv
    · -- l ∈ C_z \ U; since |U| ≥ 4, U = C_z \ {l}, so l ∉ T = N0, hence V(w l) = b!
      have hl_notT : l ∉ ({p₁, p₂, 5} : Finset I) := fun h => hlU (hT_sub_U h)
      have hwl : V.valuation (w l) = b := (gw l).antisymm (not_lt.mp fun hlt =>
        hl_notT (hT_eq_N0 ▸ Finset.mem_filter.mpr ⟨by simpa using hlF, hlt⟩))
      have hU_card4 : U.card = 4 := by
        have hlt5 : U.card < 5 := by
          have hss : U ⊂ ({F}ᶜ : Finset I) := Finset.ssubset_iff_subset_ne.mpr
            ⟨hU_sub_C, fun heq => hlU (heq ▸ (by simpa using hlF))⟩
          exact (Finset.card_lt_card hss).trans_eq (by rw [Finset.card_compl, Finset.card_singleton]; decide)
        omega
      -- The unique P ∈ U \ T has V(w P) = b and m P w P + m l w l ≈ 0 => V(w l - w P) = b!
      have hwl_U : ∀ x ∈ U, V.valuation (w l - w x) = b := by
        intro x hxU
        by_cases hxT : x ∈ ({p₁, p₂, 5} : Finset I)
        · have hxN0 : x ∈ N0 := hT_eq_N0.symm ▸ hxT
          have hwx : V.valuation (w x) < b := (Finset.mem_filter.mp hxN0).2
          exact (V.valuation.map_sub_eq_of_lt_left (hwx.trans_eq hwl.symm)).trans hwl
        · -- x is the unique element of U \ T, so {l, x} = C_z \ N0!
          have hC_eq : ({F}ᶜ : Finset I) = insert l U := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨by simpa using hlF, hU_sub_C⟩)
            (by rw [Finset.card_insert_of_notMem hlU, hU_card4, Finset.card_compl, Finset.card_singleton]; decide)).symm
          have hsum_lx : V.valuation (m (1 / 4) l * w l + m (1 / 4) x * w x) < b := by
            have htot := H.E.right.1
            rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton, hC_eq,
              Finset.sum_insert hlU] at htot
            have hU_split : U = insert x ({p₁, p₂, 5} : Finset I) := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hxU, hT_sub_U⟩)
              (by rw [Finset.card_insert_of_notMem hxT,
                    Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]),
                    Finset.card_pair hmid.2.2.1, hU_card4])).symm
            rw [hU_split, Finset.sum_insert hxT] at htot
            have heq : m (1 / 4) l * w l + m (1 / 4) x * w x =
                -(m (1 / 4) F * w F + ∑ t ∈ ({p₁, p₂, 5} : Finset I), m (1 / 4) t * w t) := by
              linear_combination htot
            rw [heq, V.valuation.map_neg]
            apply V.valuation.map_add_lt
            · rw [map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
            · exact smallSum H.bp fun t ht => by
                rw [map_mul, mval H.hv H.hm, one_mul]
                have htN0 : t ∈ N0 := hT_eq_N0.symm ▸ ht
                exact (Finset.mem_filter.mp htN0).2
          have hlx_mass : V.valuation (m (1 / 4) l + m (1 / 4) x) = 1 := by
            have hpos : 0 < mass (1 / 4) l + mass (1 / 4) x :=
              add_pos (mass_pos (by norm_num) l) (mass_pos (by norm_num) x)
            rw [← real_mass, ← real_mass, ← map_add]
            exact const_unit H.hv ((mass (1 / 4) l + mass (1 / 4) x : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')
          have hident : m (1 / 4) x * (w l - w x) =
              (m (1 / 4) l + m (1 / 4) x) * w l - (m (1 / 4) l * w l + m (1 / 4) x * w x) := by ring
          have hlead : V.valuation ((m (1 / 4) l + m (1 / 4) x) * w l) = b := by
            rw [map_mul, hlx_mass, one_mul, hwl]
          have hval : V.valuation (m (1 / 4) x * (w l - w x)) = b := by
            rw [hident]; exact (V.valuation.map_sub_eq_of_lt_left (hsum_lx.trans_eq hlead.symm)).trans hlead
          rwa [map_mul, mval H.hv H.hm, one_mul] at hval
      by_contra! hge
      -- If b⁻¹ ≤ V(z l - z 5), then every z-force at l is < a, contradicting V(z l) = a!
      have hzl_lt : V.valuation (z l) < a := by
        rw [← H.E.left.2 l]
        apply smallSum H.ap; intro x _
        by_cases hxl : x = l
        · subst hxl; simp [H.ap]
        rw [show m (1 / 4) x * u l x ^ 3 * (z l - z x) = m (1 / 4) x * force u z l x by unfold force; ring]
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases hxF : x = F
        · rw [hxF, force, map_mul, map_pow, H.E.symm l F, V.valuation.map_sub_swap, B5.hz_gap l hlF]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (B5.hu_out l hlF hwl) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
        · have hxU : x ∈ U := by
            have hC_eq : ({F}ᶜ : Finset I) = insert l U := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨by simpa using hlF, hU_sub_C⟩)
              (by rw [Finset.card_insert_of_notMem hlU, hU_card4, Finset.card_compl, Finset.card_singleton]; decide)).symm
            have hmem : x ∈ insert l U := hC_eq ▸ (by simpa using hxF)
            exact (Finset.mem_insert.mp hmem).resolve_left hxl
          have hzlx : b⁻¹ ≤ V.valuation (z l - z x) := by
            have hx5 : V.valuation (z x - z 5) < b⁻¹ := (hU.close hxU h5U).trans_lt hδ_lt_binv
            rw [show z l - z x = (z l - z 5) - (z x - z 5) by ring,
              V.valuation.map_sub_eq_of_lt_left (hx5.trans_le hge)]
            exact hge
          have hwxl : V.valuation (w l - w x) = b := hwl_U x hxU
          have hulx_le : V.valuation (u l x) ≤ 1 := by
            have hm := Cancellation.metric H.E V (Ne.symm hxl)
            rw [hwxl] at hm
            by_contra! hgt1
            have h1 : 1 < V.valuation (u l x) ^ 2 * V.valuation (z l - z x) * b := by
              calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
                _ ≤ V.valuation (z l - z x) * b := mul_le_mul_of_nonneg_right hzlx H.bp.le
                _ < V.valuation (u l x) ^ 2 * (V.valuation (z l - z x) * b) :=
                    lt_mul_of_one_lt_left (mul_pos (inv_pos.mpr H.bp |>.trans_le hzlx) H.bp)
                      (one_lt_pow₀ hgt1 (by decide))
                _ = V.valuation (u l x) ^ 2 * V.valuation (z l - z x) * b := (mul_assoc _ _ _).symm
            exact h1.ne' hm
          have hmul := force_z_mul_w_eq (V := V) H.E (Ne.symm hxl)
          rw [hwxl] at hmul
          have hbinv_lt_a : b⁻¹ < a :=
            lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le
          have hle_binv : V.valuation (force u z l x) ≤ b⁻¹ := by
            rw [vg_le_inv H.bp, hmul]; exact hulx_le
          exact hle_binv.trans_lt hbinv_lt_a
      exact hzl_lt.ne (B5.hz_in l hlF)
  -- Apply k5_n3_finish: T is already a midpoint triple with common w-gap e₀!
  refine k5_n3_finish H hc strict gw h5_real B5 hmid.1 hmid.2.1 hmid.2.2.1 hp1F hp2F hT_eq_N0 hspan ?_
  intro K_F hKF hlink ⟨x, y, hxT, hyT, hxy, hux, huy⟩
  have hKFp : 0 < K_F := zero_lt_one.trans_le hKF
  have hwx : V.valuation (w F - w x) = (K_F ^ 2 * a)⁻¹ := by
    have hxF : x ≠ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl <;> [exact hp1F; exact hp2F; exact B5.hF5.symm]
    have hm := Cancellation.metric H.E V hxF.symm
    rw [hux, B5.hz_gap x hxF] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hwy : V.valuation (w F - w y) = (K_F ^ 2 * a)⁻¹ := by
    have hyF : y ≠ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
      rcases hyT with rfl | rfl | rfl <;> [exact hp1F; exact hp2F; exact B5.hF5.symm]
    have hm := Cancellation.metric H.E V hyF.symm
    rw [huy, B5.hz_gap y hyF] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have he₀_le : V.valuation (w p₁ - w p₂) ≤ (K_F ^ 2 * a)⁻¹ := by
    have hxy_le : V.valuation (w x - w y) ≤ (K_F ^ 2 * a)⁻¹ := by
      rw [show w x - w y = (w F - w y) - (w F - w x) by ring]
      exact V.valuation.map_sub_le hwy.le hwx.le
    have hxy_eq : V.valuation (w x - w y) = V.valuation (w p₁ - w p₂) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
      rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · rfl
      · exact he₀.1
      · rw [V.valuation.map_sub_swap]
      · exact (hxy rfl).elim
      · exact he₀.2.1
      · rw [V.valuation.map_sub_swap]; exact he₀.1
      · rw [V.valuation.map_sub_swap]; exact he₀.2.1
      · exact (hxy rfl).elim
    rwa [← hxy_eq]
  have hall_eq : ∀ t ∈ ({p₁, p₂, 5} : Finset I), V.valuation (u F t) = K_F := fun t ht => by
    have htF : t ≠ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> [exact hp1F; exact hp2F; exact B5.hF5.symm]
    apply le_antisymm (hlink t htF)
    have hwft_le : V.valuation (w F - w t) ≤ (K_F ^ 2 * a)⁻¹ := by
      rw [show w F - w t = (w F - w x) + (w x - w t) by ring]
      apply V.valuation.map_add_le hwx.le
      by_cases hxt : x = t
      · subst hxt; simp
      have hxt_eq : V.valuation (w x - w t) = V.valuation (w p₁ - w p₂) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ht
        rcases hxT with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        · exact (hxt rfl).elim
        · rfl
        · exact he₀.1
        · rw [V.valuation.map_sub_swap]
        · exact (hxt rfl).elim
        · exact he₀.2.1
        · rw [V.valuation.map_sub_swap]; exact he₀.1
        · rw [V.valuation.map_sub_swap]; exact he₀.2.1
        · exact (hxt rfl).elim
      rwa [hxt_eq]
    have hm := Cancellation.metric H.E V htF.symm
    rw [B5.hz_gap t htF] at hm
    have hsq : K_F ^ 2 ≤ V.valuation (u F t) ^ 2 := by
      by_contra! hlt
      have h1 : V.valuation (u F t) ^ 2 * a * V.valuation (w F - w t) <
          K_F ^ 2 * a * (K_F ^ 2 * a)⁻¹ :=
        vg_lt_le (mul_lt_mul_of_pos_right hlt H.ap) hwft_le
          (inv_pos.mpr (mul_pos (pow_pos hKFp 2) H.ap))
      rw [hm, mul_inv_cancel₀ (mul_pos (pow_pos hKFp 2) H.ap).ne'] at h1
      exact lt_irrefl 1 h1
    exact (pow_le_pow_iff_left₀ hKFp.le zero_le (by decide : 2 ≠ 0)).mp hsq
  exact ⟨hmid, hall_eq p₁ (by simp), hall_eq p₂ (by simp), hall_eq 5 (by simp)⟩

/-- Closure of `k = 5, n = 3` when `U = {p₁, p₂, 5}` is a `w`-separated vertical midpoint triangle. -/
theorem k5_n3_vertical_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {i₁ j₁ F p₁ p₂ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (B5 : K5Basic c u z w V a b F)
    (hN0_3 : (({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b).card = 3)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U)
    (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b) : False := by
  set δ := delta d b
  have hd1 : 1 < d := H.large.trans_le M.large
  have hdp : 0 < d := zero_lt_one.trans hd1
  have hδp : 0 < δ := inv_pos.mpr (mul_pos (pow_pos hdp 2) H.bp)
  have h5U : 5 ∈ U := by rw [hU_eq]; simp
  have hp1U : p₁ ∈ U := by rw [hU_eq]; simp
  have hp2U : p₂ ∈ U := by rw [hU_eq]; simp
  have hU_sub_C : U ⊆ ({F}ᶜ : Finset I) := fun x hx => by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro hxe; subst hxe
    exact ((hU.close hx h5U).trans_lt (delta_lt_a H M.large)).ne (B5.hz_gap 5 B5.hF5.symm)
  have hp1F : p₁ ≠ F := by simpa using hU_sub_C hp1U
  have hp2F : p₂ ≠ F := by simpa using hU_sub_C hp2U
  -- 1. Show N0 = {t₁, t₂, 5} (so p₁, p₂ ∉ N0, V(w p₁) = V(w p₂) = b, V(w 5) < b)!
  set N0 := ({F}ᶜ : Finset I).filter fun l => V.valuation (w l) < b
  have h5_in_N0 : 5 ∈ N0 := by
    -- If 5 ∉ N0, then at most one of U is in N0 (since w-separated on U), so |N0| ≤ 3 forces one of p₁,p₂ in N0 and the other two = C_z \ N0!
    have hU_inter_le1 : (U ∩ N0).card ≤ 1 := by
      by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (U ∩ N0).card)
      have hwx : V.valuation (w x) < b := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      have hwy : V.valuation (w y) < b := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      exact (V.valuation.map_sub_lt hwx hwy).ne (hw_sep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy)
    have hU_inter_eq1 : (U ∩ N0).card = 1 := by
      have hU3 : U.card = 3 := by
        rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
      have hle5 : (U ∪ N0).card ≤ 5 :=
        (Finset.card_le_card (Finset.union_subset hU_sub_C (Finset.filter_subset _ _))).trans_eq
          (by rw [Finset.card_compl, Finset.card_singleton]; decide)
      have := Finset.card_union_add_card_inter U N0; omega
    by_contra h5not
    -- Then the unique element of U ∩ N0 is p₁ or p₂; WLOG call it q₁ and the other q₂, so C_z \ N0 = {q₂, 5}!
    have hkill_end : ∀ (q₁ q₂ : I), q₁ ≠ q₂ → q₁ ≠ 5 → q₂ ≠ 5 → q₁ ≠ F → q₂ ≠ F →
        U = {q₁, q₂, 5} → IsMidpointTriple V z w q₁ q₂ → q₁ ∈ N0 → q₂ ∉ N0 → False := by
      intro q₁ q₂ h12 h15 h25 h1F h2F hUq hm' hq1N hq2not
      have hwq1 : V.valuation (w q₁) < b := (Finset.mem_filter.mp hq1N).2
      have hwq2 : V.valuation (w q₂) = b := (gw q₂).antisymm (not_lt.mp fun hlt =>
        hq2not (Finset.mem_filter.mpr ⟨by simpa using h2F, hlt⟩))
      have hw5 : V.valuation (w 5) = b := (gw 5).antisymm (not_lt.mp fun hlt =>
        h5not (Finset.mem_filter.mpr ⟨by simpa using B5.hF5.symm, hlt⟩))
      have hC_sdiff : ({F}ᶜ : Finset I) \ N0 = {q₂, 5} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨by simpa using h2F, hq2not⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨by simpa using B5.hF5.symm, h5not⟩)⟩)
        (by rw [Finset.card_pair h25]
            have hsub : N0 ⊆ ({F}ᶜ : Finset I) := Finset.filter_subset _ _
            have := Finset.card_sdiff_add_card_eq_card hsub
            have hFc : ({F}ᶜ : Finset I).card = 5 := by rw [Finset.card_compl, Finset.card_singleton]; decide
            omega)).symm
      -- w-centering: w q₂ + (1/4) w 5 < b!
      have hcen_w : V.valuation (w q₂ + realK (1 / 4) * w 5) < b := by
        have htot := H.E.right.1
        rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton] at htot
        have hsub : N0 ⊆ ({F}ᶜ : Finset I) := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsub, hC_sdiff, Finset.sum_pair h25] at htot
        have hmq2 : m (1 / 4) q₂ = 1 := by rw [← real_mass, ordinary (1 / 4) h25, map_one]
        have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
        rw [hmq2, one_mul, hm5] at htot
        have heq : w q₂ + realK (1 / 4) * w 5 = -(m (1 / 4) F * w F + ∑ l ∈ N0, m (1 / 4) l * w l) := by
          linear_combination htot
        rw [heq, V.valuation.map_neg]
        apply V.valuation.map_add_lt
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
        · exact smallSum H.bp fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
      -- Midpoint: (w q₁ - w 5) / (w q₁ - w q₂) ≈ 1/2 => w q₂ - 2 w 5 < b!
      have hmid_w : V.valuation (w q₂ - 2 * w 5) < b := by
        have hw12 : V.valuation (w q₁ - w q₂) = b := hw_sep q₁ (by rw [hUq]; simp) q₂ (by rw [hUq]; simp) h12
        have hw12_ne : w q₁ - w q₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12.symm)
        have hrew : w q₁ + w q₂ - 2 * w 5 =
            2 * ((w q₁ - w 5) / (w q₁ - w q₂) - constC (1 / 2 : ℂ)) * (w q₁ - w q₂) := by
          have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
            rw [← map_ofNat constC 2, ← map_mul]; norm_num
          field_simp [hw12_ne]; linear_combination (w q₁ - w q₂) * hhalf
        have h1 : V.valuation (w q₁ + w q₂ - 2 * w 5) < b := by
          rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hw12]
          exact (mul_lt_mul_of_pos_right hm'.2.2.2.1 H.bp).trans_eq (one_mul b)
        rw [show w q₂ - 2 * w 5 = (w q₁ + w q₂ - 2 * w 5) - w q₁ by ring]
        exact V.valuation.map_sub_lt h1 hwq1
      -- Subtract: (9/4) w 5 < b, contradicting V(w 5) = b!
      have h94 : V.valuation (realK (9 / 4 : ℝ) * w 5) < b := by
        have hrew : realK (9 / 4 : ℝ) * w 5 = (w q₂ + realK (1 / 4) * w 5) - (w q₂ - 2 * w 5) := by
          have h1 : realK (9 / 4 : ℝ) = realK (1 / 4) + 2 := by
            rw [← map_ofNat realK 2, ← map_add]; congr 1; norm_num
          rw [h1]; ring
        rw [hrew]; exact V.valuation.map_sub_lt hcen_w hmid_w
      have h94_val : V.valuation (realK (9 / 4 : ℝ)) = 1 := const_unit H.hv ((9 / 4 : ℝ) : ℂ) (by norm_num)
      rw [map_mul, h94_val, one_mul] at h94
      exact h94.ne hw5
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (U ∩ N0).card)
    obtain ⟨hxU, hxN0⟩ := Finset.mem_inter.mp hx
    rw [hU_eq] at hxU; simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases hxU with hxp1 | hxp2 | hx5
    · rw [hxp1] at hxN0
      have hp2not : p₂ ∉ N0 := fun hp2N => by
        have h2 : 2 ≤ (U ∩ N0).card := by
          have hsub : ({p₁, p₂} : Finset I) ⊆ U ∩ N0 := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hp1U, hxN0⟩
            · exact Finset.mem_inter.mpr ⟨hp2U, hp2N⟩
          exact (Finset.card_pair hmid.1).symm.trans_le (Finset.card_le_card hsub)
        omega
      exact hkill_end p₁ p₂ hmid.1 hmid.2.1 hmid.2.2.1 hp1F hp2F hU_eq hmid hxN0 hp2not
    · rw [hxp2] at hxN0
      have hp1not : p₁ ∉ N0 := fun hp1N => by
        have h2 : 2 ≤ (U ∩ N0).card := by
          have hsub : ({p₁, p₂} : Finset I) ⊆ U ∩ N0 := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hp1U, hp1N⟩
            · exact Finset.mem_inter.mpr ⟨hp2U, hxN0⟩
          exact (Finset.card_pair hmid.1).symm.trans_le (Finset.card_le_card hsub)
        omega
      have hw12_ne : w p₁ - w p₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq (hw_sep p₁ hp1U p₂ hp2U hmid.1).symm)
      have hz12_ne : z p₁ - z p₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V hmid.1)
      exact hkill_end p₂ p₁ hmid.1.symm hmid.2.2.1 hmid.2.1 hp2F hp1F
        (by rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm) (hmid.swap_ij hw12_ne hz12_ne) hxN0 hp1not
    · rw [hx5] at hxN0; exact h5not hxN0
  -- So 5 ∈ N0, p₁, p₂ ∉ N0, and N0 = {t₁, t₂, 5} with {t₁, t₂} = C_z \ U!
  have hw5_lt : V.valuation (w 5) < b := (Finset.mem_filter.mp h5_in_N0).2
  have hwp1 : V.valuation (w p₁) = b := by
    have h := hw_sep p₁ hp1U 5 h5U hmid.2.1
    by_contra hne
    exact (V.valuation.map_sub_lt ((gw p₁).lt_of_ne hne) hw5_lt).ne h
  have hwp2 : V.valuation (w p₂) = b := by
    have h := hw_sep p₂ hp2U 5 h5U hmid.2.2.1
    by_contra hne
    exact (V.valuation.map_sub_lt ((gw p₂).lt_of_ne hne) hw5_lt).ne h
  have hN0_er2 : (N0.erase 5).card = 2 := by
    rw [Finset.card_erase_of_mem h5_in_N0, hN0_3]
  obtain ⟨t₁, t₂, ht12, hN0_er⟩ := Finset.card_eq_two.mp hN0_er2
  have hN0_eq : N0 = {t₁, t₂, 5} := by
    have h1 := Finset.insert_erase h5_in_N0
    rw [hN0_er] at h1
    rw [← h1]; ext l; simp [or_comm, or_assoc]
  have ht1_er : t₁ ∈ N0.erase 5 := by rw [hN0_er]; simp
  have ht2_er : t₂ ∈ N0.erase 5 := by rw [hN0_er]; simp
  have ht15 : t₁ ≠ 5 := (Finset.mem_erase.mp ht1_er).1
  have ht25 : t₂ ≠ 5 := (Finset.mem_erase.mp ht2_er).1
  have ht1N : t₁ ∈ N0 := by rw [hN0_eq]; simp
  have ht2N : t₂ ∈ N0 := by rw [hN0_eq]; simp
  have ht1F : t₁ ≠ F := by simpa using (Finset.mem_filter.mp ht1N).1
  have ht2F : t₂ ≠ F := by simpa using (Finset.mem_filter.mp ht2N).1
  have hwt1 : V.valuation (w t₁) < b := (Finset.mem_filter.mp ht1N).2
  have hwt2 : V.valuation (w t₂) < b := (Finset.mem_filter.mp ht2N).2
  have ht1_notU : t₁ ∉ U := fun h => by
    rw [hU_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hwt1.ne hwp1
    · exact hwt1.ne hwp2
    · exact ht15 rfl
  have ht2_notU : t₂ ∉ U := fun h => by
    rw [hU_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hwt2.ne hwp1
    · exact hwt2.ne hwp2
    · exact ht25 rfl
  have hC_eq : ({F}ᶜ : Finset I) = {p₁, p₂, 5, t₁, t₂} := by
    have hsub : ({p₁, p₂, 5, t₁, t₂} : Finset I) ⊆ ({F}ᶜ : Finset I) := by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      simp only [Finset.mem_compl, Finset.mem_singleton]
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> [exact hp1F; exact hp2F; exact B5.hF5.symm; exact ht1F; exact ht2F]
    have ht1p1 : t₁ ≠ p₁ := fun e => ht1_notU (e ▸ hp1U)
    have ht1p2 : t₁ ≠ p₂ := fun e => ht1_notU (e ▸ hp2U)
    have ht2p1 : t₂ ≠ p₁ := fun e => ht2_notU (e ▸ hp1U)
    have ht2p2 : t₂ ≠ p₂ := fun e => ht2_notU (e ▸ hp2U)
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_compl, Finset.card_singleton,
        Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1, ht1p1.symm, ht2p1.symm]),
        Finset.card_insert_of_notMem (by simp [hmid.2.2.1, ht1p2.symm, ht2p2.symm]),
        Finset.card_insert_of_notMem (by simp [ht15.symm, ht25.symm]),
        Finset.card_pair ht12]; decide)).symm
  -- Exact active-group scales on U = {p₁, p₂, 5}: all 3 u's equal d!
  have hu_U : V.valuation (u p₁ p₂) = d ∧ V.valuation (u p₁ 5) = d ∧ V.valuation (u p₂ 5) = d :=
    ⟨(M.w_force_eq_peak_of_z_le_delta H (hw_sep p₁ hp1U p₂ hp2U hmid.1) (hU.close hp1U hp2U)).1,
     (M.w_force_eq_peak_of_z_le_delta H (hw_sep p₁ hp1U 5 h5U hmid.2.1) (hU.close hp1U h5U)).1,
     (M.w_force_eq_peak_of_z_le_delta H (hw_sep p₂ hp2U 5 h5U hmid.2.2.1) (hU.close hp2U h5U)).1⟩
  -- 2. Prove V(z t₁ - z 5) = V(z t₂ - z 5) = s ≤ (a^2 * b^3)⁻¹ (via MidpointEstimate + (-1)^3 ≠ 1)!
  have hs_gt : δ < V.valuation (z t₁ - z 5) ∧ δ < V.valuation (z t₂ - z 5) :=
    ⟨(hU.out_gt h5U ht1_notU).trans_eq (V.valuation.map_sub_swap ..),
     (hU.out_gt h5U ht2_notU).trans_eq (V.valuation.map_sub_swap ..)⟩
  have hz_pt : ∀ (p : I), p ∈ ({p₁, p₂} : Finset I) → ∀ (t : I), t ∈ ({t₁, t₂} : Finset I) →
      V.valuation (z p - z t) = V.valuation (z t - z 5) ∧ V.valuation (w p - w t) = b := by
    intro p hp t ht
    have hpU : p ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
    have hwp : V.valuation (w p) = b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
    have hwt : V.valuation (w t) < b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have hts : δ < V.valuation (z t - z 5) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl
      · exact hs_gt.1
      · exact hs_gt.2
    refine ⟨?_, (V.valuation.map_sub_eq_of_lt_left (hwt.trans_eq hwp.symm)).trans hwp⟩
    rw [show z p - z t = (z p - z 5) - (z t - z 5) by ring]
    exact V.valuation.map_sub_eq_of_lt_right ((hU.close hpU h5U).trans_lt hts)
  have hu_pt_eq : ∀ (t : I), t ∈ ({t₁, t₂} : Finset I) →
      V.valuation (u p₁ t) = V.valuation (u p₂ t) ∧
      V.valuation (u p₁ t) < d ∧
      V.valuation (u p₁ t) ^ 2 * V.valuation (z t - z 5) * b = 1 := by
    intro t ht
    have h1 := hz_pt p₁ (by simp) t ht
    have h2 := hz_pt p₂ (by simp) t ht
    have htp1 : p₁ ≠ t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> [exact fun e => ht1_notU (e ▸ hp1U); exact fun e => ht2_notU (e ▸ hp1U)]
    have htp2 : p₂ ≠ t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> [exact fun e => ht1_notU (e ▸ hp2U); exact fun e => ht2_notU (e ▸ hp2U)]
    have hm1 := Cancellation.metric H.E V htp1; rw [h1.1, h1.2] at hm1
    have hm2 := Cancellation.metric H.E V htp2; rw [h2.1, h2.2] at hm2
    have hts : δ < V.valuation (z t - z 5) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> [exact hs_gt.1; exact hs_gt.2]
    have heq : V.valuation (u p₁ t) = V.valuation (u p₂ t) :=
      (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
        (mul_right_cancel₀ (mul_pos (hδp.trans hts) H.bp).ne' (by rw [← mul_assoc, ← mul_assoc, hm1, hm2]))
    have hlt_d : V.valuation (u p₁ t) < d := by
      by_contra! hge
      have hgt1 : 1 < V.valuation (u p₁ t) ^ 2 * V.valuation (z t - z 5) * b := by
        calc (1 : V.ValueGroup) = d ^ 2 * δ * b := by
              dsimp only [δ, delta]; rw [mul_right_comm, mul_inv_cancel₀ (mul_pos (pow_pos hdp 2) H.bp).ne']
          _ < d ^ 2 * V.valuation (z t - z 5) * b :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hts (pow_pos hdp 2)) H.bp
          _ ≤ V.valuation (u p₁ t) ^ 2 * V.valuation (z t - z 5) * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdp.le hge 2) zero_le) H.bp.le
      exact hgt1.ne' hm1
    exact ⟨heq, hlt_d, hm1⟩
  set N0_max : V.ValueGroup := max 1 (max (V.valuation (u p₁ t₁)) (V.valuation (u p₁ t₂)))
  have hN0_ge1 : 1 ≤ N0_max := le_max_left _ _
  have hN0_lt_d : N0_max < d := max_lt hd1 (max_lt (hu_pt_eq t₁ (by simp)).2.1 (hu_pt_eq t₂ (by simp)).2.1)
  have hG_lt : N0_max ^ 3 * b < d ^ 3 * b :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hN0_lt_d zero_le (by decide : 3 ≠ 0)) H.bp
  have hU_zNet_le : ∀ (p : I), p ∈ ({p₁, p₂} : Finset I) →
      V.valuation (if p = p₁ then CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5
                   else CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ N0_max ^ 3 * b := by
    intro p hp
    have hN3b : b ≤ N0_max ^ 3 * b := le_mul_of_one_le_left H.bp.le (one_le_pow₀ hN0_ge1)
    have hsplit_p : ∀ (q : I), ({p, q, 5} : Finset I) = U → p ≠ q → p ≠ 5 → q ≠ 5 →
        V.valuation (m (1 / 4) q * force u w p q + m (1 / 4) 5 * force u w p 5) ≤ N0_max ^ 3 * b := by
      intro q hU' hpq hp5 hq5
      have hpF : p ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      have htot := H.E.right.2 p
      have hsum : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl U] at hsum
      have hU_sum : ∑ l ∈ U, m (1 / 4) l * force u w p l =
          m (1 / 4) q * force u w p q + m (1 / 4) 5 * force u w p 5 := by
        rw [← hU', Finset.sum_insert (by simp [hpq, hp5]), Finset.sum_pair hq5]; simp [force]
      have hrew : m (1 / 4) q * force u w p q + m (1 / 4) 5 * force u w p 5 =
          w p - ∑ l ∈ Uᶜ, m (1 / 4) l * force u w p l := by linear_combination hsum - hU_sum
      rw [hrew]
      apply V.valuation.map_sub_le ((gw p).trans hN3b)
      apply V.valuation.map_sum_le; intro l hl
      rw [map_mul, mval H.hv H.hm, one_mul]
      have hl_notU : l ∉ U := Finset.mem_compl.mp hl
      by_cases hlF : l = F
      · rw [hlF]
        have hwp : V.valuation (w p) = b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
        have hwf : V.valuation (w p - w F) = b :=
          (V.valuation.map_sub_eq_of_lt_left (B5.hwF.trans_eq hwp.symm)).trans hwp
        have hu_lt : V.valuation (u p F) < 1 := by rw [H.E.symm]; exact B5.hu_out p hpF hwp
        rw [force, map_mul, map_pow, hwf]
        exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu_lt (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)).le.trans hN3b
      · have hlT : l ∈ ({t₁, t₂} : Finset I) := by
          have hmem : l ∈ ({p₁, p₂, 5, t₁, t₂} : Finset I) := hC_eq ▸ (by simpa using hlF)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · exact (hl_notU hp1U).elim
          · exact (hl_notU hp2U).elim
          · exact (hl_notU h5U).elim
          · simp
          · simp
        have hupt : V.valuation (u p l) ≤ N0_max := by
          have heq := (hu_pt_eq l hlT).1
          have h1 : V.valuation (u p l) = V.valuation (u p₁ l) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · rfl
            · exact heq.symm
          rw [h1]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlT
          rcases hlT with rfl | rfl
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
        rw [force, map_mul, map_pow, (hz_pt p hp l hlT).2]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hupt 3) H.bp.le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hpp1 | hpp2
    · rw [hpp1, if_pos rfl]
      have h := hsplit_p p₂ (by rw [hpp1]; exact hU_eq.symm) (by rw [hpp1]; exact hmid.1) (by rw [hpp1]; exact hmid.2.1) hmid.2.2.1
      rw [hpp1] at h; exact h
    · rw [hpp2, if_neg hmid.1.symm]
      have h := hsplit_p p₁ (by rw [hpp2, hU_eq]; ext l; simp [or_left_comm]) (by rw [hpp2]; exact hmid.1.symm) (by rw [hpp2]; exact hmid.2.2.1) hmid.2.1
      rw [hpp2] at h
      rwa [show CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ =
        m (1 / 4) p₁ * force u w p₂ p₁ + m (1 / 4) 5 * force u w p₂ 5 by unfold CancellingTriple.zNet; ring]
  have hmid_bd := Six.Midpoint.midpoint_zNet_bound H.E H.hv hmid.1 hmid.2.1 hmid.2.2.1
    hu_U.1 hu_U.2.1 hu_U.2.2
    (hw_sep p₁ hp1U p₂ hp2U hmid.1) (hw_sep p₁ hp1U 5 h5U hmid.2.1) (hw_sep p₂ hp2U 5 h5U hmid.2.2.1)
    hmid.2.2.2.1 hG_lt
    (by simpa [if_pos rfl] using hU_zNet_le p₁ (by simp))
    (by simpa [if_neg hmid.1.symm] using hU_zNet_le p₂ (by simp))
  -- From MidpointEstimate: V(zNet_z p₁), V(zNet_z p₂) < N0_max / b!
  have hzNet_lt : V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) < N0_max / b ∧
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) < N0_max / b := by
    have hlt_sq : ∀ x : V.ValueGroup, x ^ 2 * (b ^ 3 * d) ≤ N0_max ^ 3 * b → x < N0_max / b := fun x hx => by
      by_contra! hge
      have h1 : (N0_max / b) ^ 2 * (b ^ 3 * d) ≤ N0_max ^ 3 * b :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos (zero_lt_one.trans_le hN0_ge1) H.bp).le hge 2)
          (mul_pos (pow_pos H.bp 3) hdp).le).trans hx
      have hLHS : (N0_max / b) ^ 2 * (b ^ 3 * d) = N0_max ^ 2 * b * d := by
        rw [div_pow, div_eq_mul_inv, show b ^ 3 = b ^ 2 * b by rw [pow_succ]]
        calc N0_max ^ 2 * (b ^ 2)⁻¹ * (b ^ 2 * b * d)
            = N0_max ^ 2 * ((b ^ 2)⁻¹ * b ^ 2) * b * d := by simp only [mul_assoc]
          _ = N0_max ^ 2 * b * d := by rw [inv_mul_cancel₀ (pow_pos H.bp 2).ne', mul_one]
      rw [hLHS] at h1
      have hgt : N0_max ^ 3 * b < N0_max ^ 2 * b * d := by
        calc N0_max ^ 3 * b = N0_max ^ 2 * b * N0_max := by
              rw [pow_succ N0_max 2]; simp only [mul_comm, mul_left_comm]
          _ < N0_max ^ 2 * b * d :=
              mul_lt_mul_of_pos_left hN0_lt_d (mul_pos (pow_pos (zero_lt_one.trans_le hN0_ge1) 2) H.bp)
      exact hgt.not_ge h1
    exact ⟨hlt_sq _ hmid_bd.1, hlt_sq _ hmid_bd.2.1⟩
  -- Hence a ≤ N0_max / b (so a * b ≤ N0_max, hence N0_max > 1)!
  have hN0_ge_ab : a * b ≤ N0_max := by
    by_contra! hlt
    have hlt_a : N0_max / b < a := (div_lt_iff₀ H.bp).mpr hlt
    have hz1_lt : V.valuation (z p₁) < a := by
      have htot := H.E.left.2 p₁
      have hsum : ∑ l : I, m (1 / 4) l * force u z p₁ l = z p₁ := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← hsum, ← Finset.sum_add_sum_compl U]
      have hU_sum : ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 := by
        rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]
        simp [CancellingTriple.zNet, force]
      rw [hU_sum]
      apply V.valuation.map_add_lt (hzNet_lt.1.trans hlt_a)
      apply smallSum H.ap; intro l hl
      rw [map_mul, mval H.hv H.hm, one_mul]
      have hl_notU : l ∉ U := Finset.mem_compl.mp hl
      by_cases hlF : l = F
      · rw [hlF, force, map_mul, map_pow, H.E.symm p₁ F, V.valuation.map_sub_swap, B5.hz_gap p₁ hp1F]
        exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (B5.hu_out p₁ hp1F hwp1) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
      · have hlT : l ∈ ({t₁, t₂} : Finset I) := by
          have hmem : l ∈ ({p₁, p₂, 5, t₁, t₂} : Finset I) := hC_eq ▸ (by simpa using hlF)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> first | exact (hl_notU hp1U).elim | exact (hl_notU hp2U).elim | exact (hl_notU h5U).elim | simp
        have hp1l : p₁ ≠ l := fun e => hl_notU (e ▸ hp1U)
        have hmul := force_z_mul_w_eq (V := V) H.E hp1l
        rw [(hz_pt p₁ (by simp) l hlT).2] at hmul
        have hle : V.valuation (u p₁ l) ≤ N0_max := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlT
          rcases hlT with rfl | rfl
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
        have hfz_le : V.valuation (force u z p₁ l) ≤ N0_max / b := by
          rw [le_div_iff₀ H.bp, hmul]; exact hle
        exact hfz_le.trans_lt hlt_a
    exact hz1_lt.ne (B5.hz_in p₁ hp1F)
  -- Show BOTH t₁ and t₂ attain V(u p₁ t_k) = N0_max (else single t gives (-1)^3 = 1 contradiction)!
  have hkill_unique_t : ∀ (ta tb : I), ({t₁, t₂} : Finset I) = {ta, tb} →
      V.valuation (u p₁ ta) = N0_max → V.valuation (u p₁ tb) < N0_max → False := by
    intro ta tb htab huta hutb
    have htaT : ta ∈ ({t₁, t₂} : Finset I) := by rw [htab]; simp
    have htbT : tb ∈ ({t₁, t₂} : Finset I) := by rw [htab]; simp
    have hta_notU : ta ∉ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at htaT; rcases htaT with rfl | rfl <;> assumption
    have htb_notU : tb ∉ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at htbT; rcases htbT with rfl | rfl <;> assumption
    have htaF : ta ≠ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at htaT; rcases htaT with rfl | rfl <;> assumption
    have hta5 : ta ≠ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at htaT; rcases htaT with rfl | rfl <;> assumption
    have hta_m : m (1 / 4) ta = 1 := by rw [← real_mass, ordinary (1 / 4) hta5, map_one]
    have hfa_val : ∀ (p : I), p ∈ ({p₁, p₂} : Finset I) →
        V.valuation (force u z p ta) = N0_max / b := fun p hp => by
      have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      have hpta : p ≠ ta := fun e => hta_notU (e ▸ hpU)
      have hmul := force_z_mul_w_eq (V := V) H.E hpta
      rw [(hz_pt p hp ta htaT).2] at hmul
      rw [eq_div_iff H.bp.ne', hmul]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact huta
      · exact (hu_pt_eq ta htaT).1.symm.trans huta
    have hrow_p : ∀ (p : I), p ∈ ({p₁, p₂} : Finset I) →
        V.valuation (z p - force u z p ta) < N0_max / b := fun p hp => by
      have hpF : p ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      have hwp : V.valuation (w p) = b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      have htot := H.E.left.2 p
      have hsum : ∑ l : I, m (1 / 4) l * force u z p l = z p := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl U] at hsum
      have hUc_eq : Uᶜ = {F, ta, tb} := by
        have hFnotU : F ∉ U := fun h => (by simpa using hU_sub_C h : F ≠ F) rfl
        have hsub : ({F, ta, tb} : Finset I) ⊆ Uᶜ := by
          intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          simp only [Finset.mem_compl]
          rcases hl with rfl | rfl | rfl <;> assumption
        have htab_ne : ta ≠ tb := fun e => by
          have : ({t₁, t₂} : Finset I).card = 1 := by rw [htab, e, Finset.pair_eq_singleton, Finset.card_singleton]
          rw [Finset.card_pair ht12] at this; omega
        have htbF : tb ≠ F := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at htbT; rcases htbT with rfl | rfl <;> assumption
        have hU3 : U.card = 3 := by
          rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
        have hUc3 : Uᶜ.card = 3 := by
          have := Finset.card_add_card_compl U; have h6 : Fintype.card I = 6 := by decide
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [hUc3, Finset.card_insert_of_notMem (by simp [htaF.symm, htbF.symm]), Finset.card_pair htab_ne])).symm
      rw [hUc_eq, Finset.sum_insert (by
        have htbF : tb ≠ F := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at htbT; rcases htbT with rfl | rfl <;> assumption
        simp [htaF.symm, htbF.symm]),
        Finset.sum_pair (fun e => by
          have : ({t₁, t₂} : Finset I).card = 1 := by rw [htab, e, Finset.pair_eq_singleton, Finset.card_singleton]
          rw [Finset.card_pair ht12] at this; omega),
        hta_m, one_mul] at hsum
      have hU_net : V.valuation (∑ l ∈ U, m (1 / 4) l * force u z p l) < N0_max / b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hpp1 | hpp2
        · rw [hpp1]
          have h : ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 := by
            rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]
          rw [h]; exact hzNet_lt.1
        · rw [hpp2]
          have h : ∑ l ∈ U, m (1 / 4) l * force u z p₂ l = CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁ := by
            rw [show U = {p₂, 5, p₁} by
              rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
              Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
            simp [CancellingTriple.zNet, force]
          rw [h]; exact hzNet_lt.2
      have hF_lt : V.valuation (m (1 / 4) F * force u z p F) < N0_max / b := by
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, H.E.symm p F, V.valuation.map_sub_swap, B5.hz_gap p hpF]
        have h1 : V.valuation (u F p) ^ 3 * a < a :=
          (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (B5.hu_out p hpF hwp) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
        exact h1.trans_le ((le_div_iff₀ H.bp).mpr hN0_ge_ab)
      have htb_lt : V.valuation (m (1 / 4) tb * force u z p tb) < N0_max / b := by
        rw [map_mul, mval H.hv H.hm, one_mul]
        have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
        have hmul := force_z_mul_w_eq (V := V) H.E (show p ≠ tb from fun e => htb_notU (e ▸ hpU))
        rw [(hz_pt p hp tb htbT).2] at hmul
        rw [lt_div_iff₀ H.bp, hmul]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hutb
        · rwa [← (hu_pt_eq tb htbT).1]
      have hrew : z p - force u z p ta =
          (∑ l ∈ U, m (1 / 4) l * force u z p l) + m (1 / 4) F * force u z p F + m (1 / 4) tb * force u z p tb := by
        linear_combination -hsum
      rw [hrew]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt hU_net hF_lt) htb_lt
    -- This forces N0_max / b = a (else V(z p₁) = a < N0_max / b contradicts hrow_p)!
    have hNa : N0_max / b = a := by
      have h1 := hrow_p p₁ (by simp)
      have h2 := hfa_val p₁ (by simp)
      have hle : N0_max / b ≤ a := by
        by_contra! hgt
        have h3 : V.valuation (z p₁ - force u z p₁ ta) = N0_max / b :=
          (V.valuation.map_sub_eq_of_lt_right ((B5.hz_in p₁ hp1F).trans_lt hgt |>.trans_eq h2.symm)).trans h2
        exact h1.ne h3
      exact le_antisymm hle ((le_div_iff₀ H.bp).mpr hN0_ge_ab)
    -- Now (force u z p₁ ta / force u z p₂ ta)^2 → 1 (from z p₁ ≈ z p₂ ≈ z 5) AND → -1 (from metric + w p₁ ≈ -w p₂)!
    have hzp_eq : V.valuation (force u z p₁ ta - force u z p₂ ta) < a := by
      have hrew : force u z p₁ ta - force u z p₂ ta =
          (z p₁ - z p₂) - (z p₁ - force u z p₁ ta) + (z p₂ - force u z p₂ ta) := by ring
      rw [hrew]
      exact V.valuation.map_add_lt
        (V.valuation.map_sub_lt ((hU.close hp1U hp2U).trans_lt (delta_lt_a H M.large)) (hNa ▸ hrow_p p₁ (by simp)))
        (hNa ▸ hrow_p p₂ (by simp))
    have hf2_val : V.valuation (force u z p₂ ta) = a := (hfa_val p₂ (by simp)).trans hNa
    have hf2_ne : force u z p₂ ta ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hf2_val.symm)
    have hL_one : Lead V (force u z p₁ ta / force u z p₂ ta) 1 := by
      change V.valuation (force u z p₁ ta / force u z p₂ ta - constC 1) < 1
      rw [map_one, show force u z p₁ ta / force u z p₂ ta - 1 = (force u z p₁ ta - force u z p₂ ta) / force u z p₂ ta by
        field_simp [hf2_ne]]
      rw [V.valuation.map_div, hf2_val, div_lt_one₀ H.ap]; exact hzp_eq
    have hL_sq1 : Lead V ((force u z p₁ ta / force u z p₂ ta) ^ 2) 1 := by
      simpa only [sq, one_mul] using hL_one.mul hL_one H.hv
    -- Compute (force u z p₁ ta / force u z p₂ ta)^2 via metric = ((z p₂ - z ta)/(z p₁ - z ta)) * ((w p₂ - w ta)/(w p₁ - w ta))^3!
    have hL_z1 : Lead V ((z p₂ - z ta) / (z p₁ - z ta)) 1 := by
      have hzp1_val := (hz_pt p₁ (by simp) ta htaT).1
      have hts : δ < V.valuation (z ta - z 5) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at htaT; rcases htaT with rfl | rfl <;> [exact hs_gt.1; exact hs_gt.2]
      have hzp1_pos : 0 < V.valuation (z p₁ - z ta) := hzp1_val ▸ (hδp.trans hts)
      have hzp1_ne : z p₁ - z ta ≠ 0 := V.valuation.pos_iff.mp hzp1_pos
      change V.valuation ((z p₂ - z ta) / (z p₁ - z ta) - constC 1) < 1
      rw [map_one, show (z p₂ - z ta) / (z p₁ - z ta) - 1 = (z p₂ - z p₁) / (z p₁ - z ta) by
        field_simp [hzp1_ne]; ring]
      rw [V.valuation.map_div, div_lt_one₀ hzp1_pos, hzp1_val]
      exact (hU.close hp2U hp1U).trans_lt hts
    have hL_wneg1 : Lead V ((w p₂ - w ta) / (w p₁ - w ta)) (-1) := by
      -- w p₁ + w p₂ ≈ 0 from w-centering!
      have hw_sum : V.valuation (w p₁ + w p₂) < b := by
        have htot := H.E.right.1
        rw [← Finset.sum_add_sum_compl ({F} : Finset I), Finset.sum_singleton] at htot
        have hsub : N0 ⊆ ({F}ᶜ : Finset I) := Finset.filter_subset _ _
        have hC_sd : ({F}ᶜ : Finset I) \ N0 = {p₁, p₂} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨by simpa using hp1F, fun h => (Finset.mem_filter.mp h).2.ne hwp1⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨by simpa using hp2F, fun h => (Finset.mem_filter.mp h).2.ne hwp2⟩)⟩)
          (by rw [Finset.card_pair hmid.1]
              have := Finset.card_sdiff_add_card_eq_card hsub
              have hFc : ({F}ᶜ : Finset I).card = 5 := by rw [Finset.card_compl, Finset.card_singleton]; decide
              omega)).symm
        rw [← Finset.sum_sdiff hsub, hC_sd, Finset.sum_pair hmid.1] at htot
        have hm1 : m (1 / 4) p₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
        have hm2 : m (1 / 4) p₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
        rw [hm1, hm2, one_mul, one_mul] at htot
        have heq : w p₁ + w p₂ = -(m (1 / 4) F * w F + ∑ l ∈ N0, m (1 / 4) l * w l) := by linear_combination htot
        rw [heq, V.valuation.map_neg]
        apply V.valuation.map_add_lt
        · rw [map_mul, mval H.hv H.hm, one_mul]; exact B5.hwF
        · exact smallSum H.bp fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp hl).2
      have hw1_val := (hz_pt p₁ (by simp) ta htaT).2
      have hw1_ne : w p₁ - w ta ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw1_val.symm)
      have hwta : V.valuation (w ta) < b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at htaT; rcases htaT with rfl | rfl <;> assumption
      change V.valuation ((w p₂ - w ta) / (w p₁ - w ta) - constC (-1)) < 1
      rw [map_neg, map_one, show (w p₂ - w ta) / (w p₁ - w ta) - (-1) = ((w p₁ + w p₂) - 2 * w ta) / (w p₁ - w ta) by
        field_simp [hw1_ne]; ring]
      rw [V.valuation.map_div, hw1_val, div_lt_one₀ H.bp]
      exact V.valuation.map_sub_lt hw_sum (by rw [map_mul, val_two H.hv, one_mul]; exact hwta)
    have hL_sqneg1 : Lead V ((force u z p₁ ta / force u z p₂ ta) ^ 2) (-1) := by
      have h1 := H.E.dist p₁ ta (fun e => hta_notU (e ▸ hp1U))
      have h2 := H.E.dist p₂ ta (fun e => hta_notU (e ▸ hp2U))
      have hzp1_ne : z p₁ - z ta ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V (fun e => hta_notU (e ▸ hp1U)))
      have hwp1_ne : w p₁ - w ta ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V (fun e => hta_notU (e ▸ hp1U)))
      have hrew : (force u z p₁ ta / force u z p₂ ta) ^ 2 =
          ((z p₂ - z ta) / (z p₁ - z ta)) * ((w p₂ - w ta) / (w p₁ - w ta)) ^ 3 := by
        unfold force
        have hu2_ne : u p₂ ta ≠ 0 := V.valuation.pos_iff.mp (Cancellation.inverse_pos H.E V (fun e => hta_notU (e ▸ hp2U)))
        have hzp2_ne : z p₂ - z ta ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V (fun e => hta_notU (e ▸ hp2U)))
        have hrel : (u p₁ ta ^ 2 * ((z p₁ - z ta) * (w p₁ - w ta))) ^ 3 =
            (u p₂ ta ^ 2 * ((z p₂ - z ta) * (w p₂ - w ta))) ^ 3 := by rw [h1, h2]
        field_simp [hu2_ne, hzp2_ne, hzp1_ne, hwp1_ne]
        linear_combination hrel
      rw [hrew]
      have h3 := (hL_wneg1.mul hL_wneg1 H.hv).mul hL_wneg1 H.hv
      have h4 := hL_z1.mul h3 H.hv
      simpa only [pow_succ, pow_zero, one_mul, mul_neg, neg_mul, neg_neg, mul_one] using h4
    have h1eq := hL_sq1.unique hL_sqneg1 H.hv
    norm_num at h1eq
  have hut1_eq : V.valuation (u p₁ t₁) = N0_max := by
    by_contra hne
    have hlt1 : V.valuation (u p₁ t₁) < N0_max :=
      ((le_max_left _ _).trans (le_max_right _ _)).lt_of_ne hne
    have h2 : V.valuation (u p₁ t₂) = N0_max := by
      have hN1 : 1 < N0_max := H.large.trans_le hN0_ge_ab
      dsimp only [N0_max] at hN1 hlt1 ⊢
      rcases max_choice 1 (max (V.valuation (u p₁ t₁)) (V.valuation (u p₁ t₂))) with h | h
      · exact (hN1.ne h.symm).elim
      · rcases max_choice (V.valuation (u p₁ t₁)) (V.valuation (u p₁ t₂)) with h' | h'
        · exact (hlt1.ne (h'.symm.trans h.symm)).elim
        · exact h'.symm.trans h.symm
    exact hkill_unique_t t₂ t₁ (by rw [Finset.pair_comm]) h2 hlt1
  have hut2_eq : V.valuation (u p₁ t₂) = N0_max := by
    by_contra hne
    exact hkill_unique_t t₁ t₂ rfl hut1_eq (((le_max_right _ _).trans (le_max_right _ _)).lt_of_ne hne)
  -- Therefore s := V(z t₁ - z 5) = V(z t₂ - z 5) = (N0_max^2 * b)⁻¹ ≤ (a^2 * b^3)⁻¹ < b⁻¹!
  set s : V.ValueGroup := V.valuation (z t₁ - z 5)
  have hs_eq2 : V.valuation (z t₂ - z 5) = s := by
    have hm1 := (hu_pt_eq t₁ (by simp)).2.2; rw [hut1_eq] at hm1
    have hm2 := (hu_pt_eq t₂ (by simp)).2.2; rw [hut2_eq] at hm2
    have hN0_pos : 0 < N0_max := zero_lt_one.trans_le hN0_ge1
    exact mul_left_cancel₀ (pow_pos hN0_pos 2).ne'
      (mul_right_cancel₀ H.bp.ne' (hm2.trans hm1.symm))
  have hs_le : s ≤ (a ^ 2 * b ^ 3)⁻¹ := by
    have hm1 := (hu_pt_eq t₁ (by simp)).2.2; rw [hut1_eq] at hm1
    have h1 : (a * b) ^ 2 * s * b ≤ 1 := by
      rw [← hm1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans H.large).le hN0_ge_ab 2) zero_le) H.bp.le
    rw [vg_le_inv (mul_pos (pow_pos H.ap 2) (pow_pos H.bp 3))]
    calc s * (a ^ 2 * b ^ 3) = (a * b) ^ 2 * s * b := by
          rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ 1 := h1
  have hs_lt_binv : s < b⁻¹ := hs_le.trans_lt (by
    rw [inv_lt_inv₀ (mul_pos (pow_pos H.ap 2) (pow_pos H.bp 3)) H.bp]
    have h1 : 1 < (a * b) ^ 2 := one_lt_pow₀ H.large (by decide : 2 ≠ 0)
    calc b < (a * b) ^ 2 * b := lt_mul_of_one_lt_left H.bp h1
      _ = a ^ 2 * b ^ 3 := by rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm])
  have hspan : ∀ l : I, l ≠ F → V.valuation (z l - z 5) < b⁻¹ := fun l hlF => by
    have hmem : l ∈ ({p₁, p₂, 5, t₁, t₂} : Finset I) := hC_eq ▸ (by simpa using hlF)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hδ_lt_binv : δ < b⁻¹ := hs_gt.1.trans hs_lt_binv
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact (hU.close hp1U h5U).trans_lt hδ_lt_binv
    · exact (hU.close hp2U h5U).trans_lt hδ_lt_binv
    · simp [inv_pos.mpr H.bp]
    · exact hs_lt_binv
    · rwa [hs_eq2]
  -- 3. Apply k5_n3_finish: if ≥ 2 of T = {t₁, t₂, 5} attain K_F ≥ 1, then T cancels in BOTH z and w, hence is a midpoint triple!
  refine k5_n3_finish H hc strict gw h5_real B5 ht12 ht15 ht25 ht1F ht2F hN0_eq hspan ?_
  intro K_F hKF hlink ⟨x, y, hxT, hyT, hxy, hux, huy⟩
  have hKFp : 0 < K_F := zero_lt_one.trans_le hKF
  have hsp : 0 < s := hδp.trans hs_gt.1
  have hwxy_le : V.valuation (w x - w y) ≤ (K_F ^ 2 * a)⁻¹ := by
    have hxF : x ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hxT; rcases hxT with rfl | rfl | rfl <;> [exact ht1F; exact ht2F; exact B5.hF5.symm]
    have hyF : y ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hyT; rcases hyT with rfl | rfl | rfl <;> [exact ht1F; exact ht2F; exact B5.hF5.symm]
    have hwx : V.valuation (w F - w x) = (K_F ^ 2 * a)⁻¹ := by
      have hm := Cancellation.metric H.E V hxF.symm; rw [hux, B5.hz_gap x hxF] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hwy : V.valuation (w F - w y) = (K_F ^ 2 * a)⁻¹ := by
      have hm := Cancellation.metric H.E V hyF.symm; rw [huy, B5.hz_gap y hyF] at hm
      exact eq_inv_of_mul_eq_one_right hm
    rw [show w x - w y = (w F - w y) - (w F - w x) by ring]
    exact V.valuation.map_sub_le hwy.le hwx.le
  have hzT_le : ∀ α ∈ ({t₁, t₂, 5} : Finset I), ∀ β ∈ ({t₁, t₂, 5} : Finset I),
      V.valuation (z α - z β) ≤ s := fun α hα β hβ => by
    rw [show z α - z β = (z α - z 5) - (z β - z 5) by ring]
    apply V.valuation.map_sub_le
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl
      · exact le_rfl
      · exact hs_eq2.le
      · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl | rfl
      · exact le_rfl
      · exact hs_eq2.le
      · simp
  -- Show max internal z-force in T dominates ALL external z-forces at t₁, t₂!
  set Mz : V.ValueGroup := max (V.valuation (force u z t₁ t₂)) (max (V.valuation (force u z t₁ 5)) (V.valuation (force u z t₂ 5)))
  have hMz_sq : K_F ^ 6 * a ^ 3 / s ≤ Mz ^ 2 := by
    have hxy_le_Mz : V.valuation (force u z x y) ≤ Mz := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
      rcases hxT with hx1 | hx2 | hx5 <;> rcases hyT with hy1 | hy2 | hy5
      · rw [hx1, hy1] at hxy; exact (hxy rfl).elim
      · rw [hx1, hy2]; exact le_max_left _ _
      · rw [hx1, hy5]; exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [hx2, hy1, force_flip H.E V t₁ t₂]; exact le_max_left _ _
      · rw [hx2, hy2] at hxy; exact (hxy rfl).elim
      · rw [hx2, hy5]; exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [hx5, hy1, force_flip H.E V t₁ 5]; exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [hx5, hy2, force_flip H.E V t₂ 5]; exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [hx5, hy5] at hxy; exact (hxy rfl).elim
    have hm := Cancellation.metric H.E V hxy
    have hf := force_z_mul_w_eq (V := V) H.E hxy
    have hsq_xy : K_F ^ 6 * a ^ 3 / s ≤ V.valuation (force u z x y) ^ 2 := by
      have h1 : V.valuation (force u z x y) ^ 2 * (V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y)) = 1 := by
        calc V.valuation (force u z x y) ^ 2 * (V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y))
            = (V.valuation (force u z x y) * V.valuation (w x - w y)) ^ 2 * V.valuation (z x - z y) * V.valuation (w x - w y) := by
                rw [mul_pow, pow_succ (V.valuation (w x - w y)) 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
          _ = 1 := by rw [hf, hm]
      have hbound : V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y) ≤ s / (K_F ^ 6 * a ^ 3) := by
        calc V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y)
            ≤ ((K_F ^ 2 * a)⁻¹) ^ 3 * s :=
              mul_le_mul' (pow_le_pow_left₀ zero_le hwxy_le 3) (hzT_le x hxT y hyT)
          _ = s / (K_F ^ 6 * a ^ 3) := by
              rw [inv_pow, mul_pow, ← pow_mul, div_eq_mul_inv, mul_comm]
      have hpos : 0 < V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y) :=
        mul_pos (pow_pos (Cancellation.gap_pos H.E.swap V hxy) 3) (Cancellation.gap_pos H.E V hxy)
      have hmul : K_F ^ 6 * a ^ 3 / s * (V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y)) ≤ 1 := by
        calc K_F ^ 6 * a ^ 3 / s * (V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y))
            ≤ K_F ^ 6 * a ^ 3 / s * (s / (K_F ^ 6 * a ^ 3)) := mul_le_mul_of_nonneg_left hbound zero_le
          _ = 1 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc s⁻¹, inv_mul_cancel₀ hsp.ne', one_mul,
                mul_inv_cancel₀ (mul_pos (pow_pos hKFp 6) (pow_pos H.ap 3)).ne']
      rw [← h1] at hmul
      exact le_of_mul_le_mul_right hmul hpos
    exact hsq_xy.trans (pow_le_pow_left₀ zero_le hxy_le_Mz 2)
  have hMz_pos : 0 < Mz := by
    by_contra! h0; rw [le_zero_iff.mp h0, zero_pow (by decide)] at hMz_sq
    exact (div_pos (mul_pos (pow_pos hKFp 6) (pow_pos H.ap 3)) hsp).not_ge hMz_sq
  have hext_z_lt : ∀ t ∈ ({t₁, t₂} : Finset I),
      V.valuation (z t) < Mz ∧ ∀ l ∉ ({t₁, t₂, 5} : Finset I), V.valuation (force u z t l) < Mz := by
    intro t ht
    have hlt_of_sq : ∀ r : V.ValueGroup, r ^ 2 < K_F ^ 6 * a ^ 3 / s → r < Mz := fun r hr =>
      (pow_lt_pow_iff_left₀ zero_le hMz_pos.le (by decide : 2 ≠ 0)).mp (hr.trans_le hMz_sq)
    have htF : t ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have hs_lt_a : s < a := hs_lt_binv.trans (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
    have hKF6 : 1 ≤ K_F ^ 6 := one_le_pow₀ hKF
    refine ⟨hlt_of_sq _ (by
      rw [B5.hz_in t htF, lt_div_iff₀ hsp]
      calc a ^ 2 * s < a ^ 2 * a := mul_lt_mul_of_pos_left hs_lt_a (pow_pos H.ap 2)
        _ = a ^ 3 := (pow_succ a 2).symm
        _ ≤ K_F ^ 6 * a ^ 3 := le_mul_of_one_le_left (pow_pos H.ap 3).le hKF6), ?_⟩
    intro l hlT
    by_cases hlF : l = F
    · rw [hlF]
      apply hlt_of_sq
      rw [force, map_mul, map_pow, H.E.symm t F, V.valuation.map_sub_swap, B5.hz_gap t htF, mul_pow, ← pow_mul, lt_div_iff₀ hsp]
      calc V.valuation (u F t) ^ 6 * a ^ 2 * s
          ≤ K_F ^ 6 * a ^ 2 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (hlink t htF) 6) zero_le) hsp.le
        _ < K_F ^ 6 * a ^ 2 * a := mul_lt_mul_of_pos_left hs_lt_a (mul_pos (pow_pos hKFp 6) (pow_pos H.ap 2))
        _ = K_F ^ 6 * a ^ 3 := by rw [mul_assoc, ← pow_succ a 2]
    · have hlP : l ∈ ({p₁, p₂} : Finset I) := by
        have hmem : l ∈ ({p₁, p₂, 5, t₁, t₂} : Finset I) := hC_eq ▸ (by simpa using hlF)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem hlT
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact (hlT.2.2 rfl).elim
        · exact (hlT.1 rfl).elim
        · exact (hlT.2.1 rfl).elim
      apply hlt_of_sq
      have hne_tl : t ≠ l := fun e => by
        subst e; simp only [Finset.mem_insert, Finset.mem_singleton] at hlP
        rcases hlP with rfl | rfl <;> [exact (by simp at ht; rcases ht with rfl | rfl <;> [exact ht1_notU hp1U; exact ht2_notU hp1U]);
                                        exact (by simp at ht; rcases ht with rfl | rfl <;> [exact ht1_notU hp2U; exact ht2_notU hp2U])]
      have hmul := force_z_mul_w_eq (V := V) H.E hne_tl
      rw [V.valuation.map_sub_swap, (hz_pt l hlP t ht).2] at hmul
      have hu_eq : V.valuation (u t l) = N0_max := by
        rw [H.E.symm]
        have h1 : V.valuation (u l t) = V.valuation (u p₁ t) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlP
          rcases hlP with rfl | rfl
          · rfl
          · exact (hu_pt_eq t ht).1.symm
        rw [h1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have hfz_eq : V.valuation (force u z t l) = N0_max / b := by
        rw [eq_div_iff H.bp.ne', hmul, hu_eq]
      have hNsq : N0_max ^ 2 * s * b = 1 := by
        have := (hu_pt_eq t₁ (by simp)).2.2; rwa [hut1_eq] at this
      rw [hfz_eq, div_pow, lt_div_iff₀ hsp]
      have hLHS : N0_max ^ 2 / b ^ 2 * s = (b ^ 3)⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm]
        have h1 : N0_max ^ 2 * s = b⁻¹ := eq_inv_of_mul_eq_one_left hNsq
        rw [h1, ← mul_inv, pow_succ b 2, mul_comm b]
      rw [hLHS, inv_lt_iff_one_lt_mul₀ (pow_pos H.bp 3)]
      calc (1 : V.ValueGroup) < (a * b) ^ 3 := one_lt_pow₀ H.large (by decide : 3 ≠ 0)
        _ ≤ K_F ^ 6 * (a * b) ^ 3 := le_mul_of_one_le_left (pow_pos (zero_lt_one.trans H.large) 3).le hKF6
        _ = K_F ^ 6 * a ^ 3 * b ^ 3 := by rw [mul_pow, mul_assoc]
  -- Hence T = {t₁, t₂, 5} is a horizontal CancellingTriple (in z)!
  have hrow_z_T : ∀ (α β γ : I), α ∈ ({t₁, t₂} : Finset I) → β ≠ γ → ({t₁, t₂, 5} : Finset I) = {α, β, γ} →
      V.valuation (m (1 / 4) β * force u z α β + m (1 / 4) γ * force u z α γ) < Mz := by
    intro α β γ hα hβγ hTeq
    have hαβ : α ≠ β := fun e => by
      subst β
      have h3 : ({t₁, t₂, 5} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ht12, ht15]), Finset.card_pair ht25]
      have h2 : ({α, α, γ} : Finset I).card ≤ 2 := by
        rw [show ({α, α, γ} : Finset I) = {α, γ} by ext l; simp]; exact Finset.card_le_two
      rw [hTeq] at h3; omega
    have hαγ : α ≠ γ := fun e => by
      subst γ
      have h3 : ({t₁, t₂, 5} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ht12, ht15]), Finset.card_pair ht25]
      have h2 : ({α, β, α} : Finset I).card ≤ 2 := by
        rw [show ({α, β, α} : Finset I) = {α, β} by ext l; simp [or_comm]]; exact Finset.card_le_two
      rw [hTeq] at h3; omega
    have htot := H.E.left.2 α
    have hsum : ∑ l : I, m (1 / 4) l * force u z α l = z α := by
      rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← Finset.sum_add_sum_compl ({t₁, t₂, 5} : Finset I)] at hsum
    have hTs : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * force u z α l =
        m (1 / 4) β * force u z α β + m (1 / 4) γ * force u z α γ := by
      rw [hTeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]; simp [force]
    have hrew : m (1 / 4) β * force u z α β + m (1 / 4) γ * force u z α γ =
        z α - ∑ l ∈ ({t₁, t₂, 5} : Finset I)ᶜ, m (1 / 4) l * force u z α l := by
      linear_combination hsum - hTs
    rw [hrew]
    apply V.valuation.map_sub_lt (hext_z_lt α hα).1
    exact smallSum hMz_pos fun l hl => by
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact (hext_z_lt α hα).2 l (Finset.mem_compl.mp hl)
  -- At least one of the 3 edges of T achieves Mz; construct CancellingTriple (1/4) c V u w z t₁ t₂ 5!
  have hTz : CancellingTriple (1 / 4) c V u w z t₁ t₂ 5 := by
    have h1 := hrow_z_T t₁ t₂ 5 (by simp) ht25 rfl
    have h2 := hrow_z_T t₂ 5 t₁ (by simp) ht15.symm (by ext l; simp [or_comm, or_left_comm])
    have hm12 : V.valuation (force u z t₁ t₂) = Mz := by
      have hcases : V.valuation (force u z t₁ t₂) = Mz ∨ V.valuation (force u z t₁ 5) = Mz ∨ V.valuation (force u z t₂ 5) = Mz := by
        dsimp only [Mz]
        rcases max_choice (V.valuation (force u z t₁ t₂)) (max (V.valuation (force u z t₁ 5)) (V.valuation (force u z t₂ 5))) with h | h
        · exact .inl h.symm
        · rcases max_choice (V.valuation (force u z t₁ 5)) (V.valuation (force u z t₂ 5)) with h' | h'
          · exact .inr (.inl (h'.symm.trans h.symm))
          · exact .inr (.inr (h'.symm.trans h.symm))
      rcases hcases with h | h | h
      · exact h
      · by_contra hne
        have hlt : V.valuation (force u z t₁ t₂) < V.valuation (force u z t₁ 5) :=
          ((le_max_left _ _).lt_of_ne hne).trans_eq h.symm
        have heq := V.valuation.map_add_eq_of_lt_right
          (x := m (1 / 4) t₂ * force u z t₁ t₂) (y := m (1 / 4) 5 * force u z t₁ 5)
          (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hlt)
        rw [heq, map_mul, mval H.hv H.hm, one_mul, h] at h1; exact lt_irrefl _ h1
      · by_contra hne
        have hlt : V.valuation (force u z t₂ t₁) < V.valuation (force u z t₂ 5) := by
          rw [force_flip H.E V t₁ t₂]; exact ((le_max_left _ _).lt_of_ne hne).trans_eq h.symm
        have heq := V.valuation.map_add_eq_of_lt_left
          (x := m (1 / 4) 5 * force u z t₂ 5) (y := m (1 / 4) t₁ * force u z t₂ t₁)
          (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hlt)
        rw [heq, map_mul, mval H.hv H.hm, one_mul, h] at h2; exact lt_irrefl _ h2
    refine ⟨H.hm, H.hv, H.E.swap, ht12, ht15, ht25,
      h1.trans_le (hm12.symm.trans_le (le_max_left _ _)),
      h2.trans_le (by rw [force_flip H.E V t₁ t₂, hm12]; exact le_max_right _ _)⟩
  -- By hTz.scales, all 3 z-gaps in T equal s, all 3 w-gaps equal e₀ ≤ (K_F^2 * a)⁻¹, all 3 u's equal U_T!
  have hsT := hTz.scales
  set U_T := V.valuation (u t₂ 5)
  set e₀ := V.valuation (w t₂ - w 5)
  have hd_T : V.valuation (z t₂ - z 5) = s := hs_eq2
  have hUTp : 0 < U_T := hsT.1
  have he₀p : 0 < e₀ := hsT.2.2.1
  have hmet_T : U_T ^ 2 * e₀ * s = 1 := by
    have := hsT.2.2.2.2.2.2.2.2.2; rw [hd_T] at this; exact this
  have he₀_le : e₀ ≤ (K_F ^ 2 * a)⁻¹ := by
    have hxy_eq : V.valuation (w x - w y) = e₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
      rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hsT.2.2.2.2.2.2.2.2.1
      · rw [V.valuation.map_sub_swap]; exact hsT.2.2.2.2.2.2.2.1
      · rw [V.valuation.map_sub_swap]; exact hsT.2.2.2.2.2.2.2.2.1
      · exact (hxy rfl).elim
      · rfl
      · exact hsT.2.2.2.2.2.2.2.1
      · rw [V.valuation.map_sub_swap]
      · exact (hxy rfl).elim
    rwa [← hxy_eq]
  -- Now show ALL external w-forces at t₁, t₂ are < U_T^3 * e₀, so T cancels in w TOO!
  have he₀_lt_b : e₀ < b := he₀_le.trans_lt (by
    calc (K_F ^ 2 * a)⁻¹ ≤ a⁻¹ := inv_anti₀ H.ap (le_mul_of_one_le_left H.ap.le (one_le_pow₀ hKF))
      _ < b := lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le)
  have hFw_scale : V.valuation (force u w t₁ t₂) = U_T ^ 3 * e₀ ∧
      V.valuation (force u w t₁ 5) = U_T ^ 3 * e₀ ∧ V.valuation (force u w t₂ 5) = U_T ^ 3 * e₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [force, map_mul, map_pow, hsT.2.2.2.2.1, hsT.2.2.2.2.2.2.2.2.1]
    · rw [force, map_mul, map_pow, H.E.symm t₁ 5, hsT.2.2.2.1, V.valuation.map_sub_swap, hsT.2.2.2.2.2.2.2.1]
    · rw [force, map_mul, map_pow]
  have hFw_sq : (U_T ^ 3 * e₀) ^ 2 * (s ^ 3 * e₀) = 1 :=
    (vg_cube_sq U_T s e₀).trans (by rw [hmet_T, one_pow])
  have hFw_pos : 0 < U_T ^ 3 * e₀ := mul_pos (pow_pos hUTp 3) he₀p
  have hext_w_lt : ∀ t ∈ ({t₁, t₂} : Finset I),
      V.valuation (w t) < U_T ^ 3 * e₀ ∧ ∀ l ∉ ({t₁, t₂, 5} : Finset I), V.valuation (force u w t l) < U_T ^ 3 * e₀ := by
    intro t ht
    have hlt_of_sq : ∀ r : V.ValueGroup, r ^ 2 * (s ^ 3 * e₀) < 1 → r < U_T ^ 3 * e₀ := fun r hr => by
      have hsq : r ^ 2 < (U_T ^ 3 * e₀) ^ 2 :=
        lt_of_mul_lt_mul_right (hr.trans_eq hFw_sq.symm) (mul_pos (pow_pos hsp 3) he₀p).le
      exact (pow_lt_pow_iff_left₀ zero_le hFw_pos.le (by decide : 2 ≠ 0)).mp hsq
    have htF : t ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have hs3b3 : s ^ 3 * b ^ 3 < 1 := by
      have h1 : s * b < 1 := by simpa [inv_mul_cancel₀ H.bp.ne'] using mul_lt_mul_of_pos_right hs_lt_binv H.bp
      calc s ^ 3 * b ^ 3 = (s * b) ^ 3 := (mul_pow s b 3).symm
        _ < 1 := pow_lt_one₀ zero_le h1 (by decide : 3 ≠ 0)
    refine ⟨hlt_of_sq _ (by
      calc V.valuation (w t) ^ 2 * (s ^ 3 * e₀)
          ≤ b ^ 2 * (s ^ 3 * e₀) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (gw t) 2) zero_le
        _ < b ^ 2 * (s ^ 3 * b) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he₀_lt_b (pow_pos hsp 3)) (pow_pos H.bp 2)
        _ = s ^ 3 * b ^ 3 := by rw [pow_succ b 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ < 1 := hs3b3), ?_⟩
    intro l hlT
    by_cases hlF : l = F
    · rw [hlF]
      apply hlt_of_sq
      have hmul := force_w_mul_z_eq (V := V) H.E htF
      rw [V.valuation.map_sub_swap, B5.hz_gap t htF, H.E.symm t F] at hmul
      have hfw_le : V.valuation (force u w t F) ≤ K_F / a := by
        rw [le_div_iff₀ H.ap, hmul]; exact hlink t htF
      have hs_lt_a : s < a := hs_lt_binv.trans (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
      calc V.valuation (force u w t F) ^ 2 * (s ^ 3 * e₀)
          ≤ (K_F / a) ^ 2 * (s ^ 3 * (K_F ^ 2 * a)⁻¹) :=
              mul_le_mul' (pow_le_pow_left₀ zero_le hfw_le 2) (mul_le_mul_of_nonneg_left he₀_le zero_le)
        _ = s ^ 3 / a ^ 3 := by
              rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, pow_succ a 2]
              calc K_F ^ 2 * (a ^ 2)⁻¹ * (s ^ 3 * ((K_F ^ 2)⁻¹ * a⁻¹))
                  = (K_F ^ 2 * (K_F ^ 2)⁻¹) * s ^ 3 * ((a ^ 2)⁻¹ * a⁻¹) := by simp only [mul_comm, mul_left_comm, mul_assoc]
                _ = s ^ 3 * (a ^ 2 * a)⁻¹ := by rw [mul_inv_cancel₀ (pow_pos hKFp 2).ne', one_mul, mul_inv]
        _ < 1 := by rw [div_lt_one₀ (pow_pos H.ap 3)]; exact pow_lt_pow_left₀ hs_lt_a zero_le (by decide : 3 ≠ 0)
    · have hlP : l ∈ ({p₁, p₂} : Finset I) := by
        have hmem : l ∈ ({p₁, p₂, 5, t₁, t₂} : Finset I) := hC_eq ▸ (by simpa using hlF)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem hlT
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact (hlT.2.2 rfl).elim
        · exact (hlT.1 rfl).elim
        · exact (hlT.2.1 rfl).elim
      apply hlt_of_sq
      have hu_eq : V.valuation (u t l) = N0_max := by
        rw [H.E.symm]
        have h1 : V.valuation (u l t) = V.valuation (u p₁ t) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlP
          rcases hlP with rfl | rfl <;> [rfl; exact (hu_pt_eq t ht).1.symm]
        rw [h1]; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      have hfw_eq : V.valuation (force u w t l) = N0_max ^ 3 * b := by
        rw [force, map_mul, map_pow, hu_eq, V.valuation.map_sub_swap, (hz_pt l hlP t ht).2]
      have hNsq : N0_max ^ 2 * s * b = 1 := by
        have := (hu_pt_eq t₁ (by simp)).2.2; rwa [hut1_eq] at this
      rw [hfw_eq]
      calc (N0_max ^ 3 * b) ^ 2 * (s ^ 3 * e₀)
          < (N0_max ^ 3 * b) ^ 2 * (s ^ 3 * b) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he₀_lt_b (pow_pos hsp 3))
                (pow_pos (mul_pos (pow_pos (zero_lt_one.trans_le hN0_ge1) 3) H.bp) 2)
        _ = (N0_max ^ 2 * b * s) ^ 3 := vg_cube_sq N0_max s b
        _ = 1 := by rw [mul_assoc, mul_comm b s, ← mul_assoc, hNsq, one_pow]
  -- Hence T cancels in w TOO -> CancellingTriple (1/4) c V u z w t₁ t₂ 5!
  have hTw : CancellingTriple (1 / 4) c V u z w t₁ t₂ 5 := by
    have hrow_w : ∀ (α β γ : I), α ∈ ({t₁, t₂} : Finset I) → β ≠ γ → ({t₁, t₂, 5} : Finset I) = {α, β, γ} →
        V.valuation (m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ) < U_T ^ 3 * e₀ := by
      intro α β γ hα hβγ hTeq
      have hαβ : α ≠ β := fun e => by
        subst β
        have h3 : ({t₁, t₂, 5} : Finset I).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ht12, ht15]), Finset.card_pair ht25]
        have h2 : ({α, α, γ} : Finset I).card ≤ 2 := by
          rw [show ({α, α, γ} : Finset I) = {α, γ} by ext l; simp]; exact Finset.card_le_two
        rw [hTeq] at h3; omega
      have hαγ : α ≠ γ := fun e => by
        subst γ
        have h3 : ({t₁, t₂, 5} : Finset I).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ht12, ht15]), Finset.card_pair ht25]
        have h2 : ({α, β, α} : Finset I).card ≤ 2 := by
          rw [show ({α, β, α} : Finset I) = {α, β} by ext l; simp [or_comm]]; exact Finset.card_le_two
        rw [hTeq] at h3; omega
      have htot := H.E.right.2 α
      have hsum : ∑ l : I, m (1 / 4) l * force u w α l = w α := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.sum_add_sum_compl ({t₁, t₂, 5} : Finset I)] at hsum
      have hTs : ∑ l ∈ ({t₁, t₂, 5} : Finset I), m (1 / 4) l * force u w α l =
          m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ := by
        rw [hTeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]; simp [force]
      have hrew : m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ =
          w α - ∑ l ∈ ({t₁, t₂, 5} : Finset I)ᶜ, m (1 / 4) l * force u w α l := by
        linear_combination hsum - hTs
      rw [hrew]
      apply V.valuation.map_sub_lt (hext_w_lt α hα).1
      exact smallSum hFw_pos fun l hl => by
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact (hext_w_lt α hα).2 l (Finset.mem_compl.mp hl)
    refine ⟨H.hm, H.hv, H.E, ht12, ht15, ht25, ?_, ?_⟩
    · rw [hFw_scale.1, hFw_scale.2.1, max_self]; exact hrow_w t₁ t₂ 5 (by simp) ht25 rfl
    · rw [hFw_scale.2.2, force_flip H.E.swap V t₁ t₂, hFw_scale.1, max_self]
      exact hrow_w t₂ 5 t₁ (by simp) ht15.symm (by ext l; simp [or_comm, or_left_comm])
  -- By quarter_noncancel_or_midpoint on hTw: since hTz says zNet cancels, hTw MUST be IsMidpointTriple!
  have hT_mid : IsMidpointTriple V z w t₁ t₂ := by
    rcases hTw.quarter_noncancel_or_midpoint with ⟨hznc, _⟩ | ⟨a₁, a₂, hTeq, ha_mid⟩
    · exfalso
      have hcancel1 := hTz.cancel_i
      rw [← hTz.force_eq.1, max_self] at hcancel1
      have hscale : V.valuation (force u z t₁ t₂) = V.valuation (u t₂ 5) ^ 3 * V.valuation (z t₂ - z 5) := by
        rw [force, map_mul, map_pow, hsT.2.2.2.2.1, hsT.2.2.2.2.2.2.1]
      rw [hscale] at hcancel1
      exact hcancel1.ne hznc.1
    · have ha_mem : a₁ ∈ ({t₁, t₂, 5} : Finset I) ∧ a₂ ∈ ({t₁, t₂, 5} : Finset I) :=
        ⟨hTeq.symm ▸ by simp, hTeq.symm ▸ by simp⟩
      have h12_eq : (a₁ = t₁ ∧ a₂ = t₂) ∨ (a₁ = t₂ ∧ a₂ = t₁) := by
        have h1 := ha_mem.1; have h2 := ha_mem.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl
        · rcases h2 with h | rfl | h
          · exact (ha_mid.1 h.symm).elim
          · exact .inl ⟨rfl, rfl⟩
          · exact (ha_mid.2.2.1 h).elim
        · rcases h2 with rfl | h | h
          · exact .inr ⟨rfl, rfl⟩
          · exact (ha_mid.1 h.symm).elim
          · exact (ha_mid.2.2.1 h).elim
        · exact (ha_mid.2.1 rfl).elim
      rcases h12_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha_mid
      · exact ha_mid.swap_ij (V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V ht12.symm))
          (V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V ht12.symm))
  -- Since all 3 w-gaps in T equal e₀ ≤ (K_F^2 * a)⁻¹, all 3 links from F to T attain K_F!
  have hwx : V.valuation (w F - w x) = (K_F ^ 2 * a)⁻¹ := by
    have hxF : x ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hxT; rcases hxT with rfl | rfl | rfl <;> [exact ht1F; exact ht2F; exact B5.hF5.symm]
    have hm := Cancellation.metric H.E V hxF.symm; rw [hux, B5.hz_gap x hxF] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hall_eq : ∀ t ∈ ({t₁, t₂, 5} : Finset I), V.valuation (u F t) = K_F := fun t ht => by
    have htF : t ≠ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> [exact ht1F; exact ht2F; exact B5.hF5.symm]
    apply le_antisymm (hlink t htF)
    have hwft_le : V.valuation (w F - w t) ≤ (K_F ^ 2 * a)⁻¹ := by
      rw [show w F - w t = (w F - w x) + (w x - w t) by ring]
      apply V.valuation.map_add_le hwx.le
      by_cases hxt : x = t
      · subst hxt; simp
      have hxt_eq : V.valuation (w x - w t) = e₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ht
        rcases hxT with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        · exact (hxt rfl).elim
        · exact hsT.2.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hsT.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hsT.2.2.2.2.2.2.2.2.1
        · exact (hxt rfl).elim
        · rfl
        · exact hsT.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]
        · exact (hxt rfl).elim
      rwa [hxt_eq]
    have hm := Cancellation.metric H.E V htF.symm
    rw [B5.hz_gap t htF] at hm
    have hsq : K_F ^ 2 ≤ V.valuation (u F t) ^ 2 := by
      by_contra! hlt
      have h1 : V.valuation (u F t) ^ 2 * a * V.valuation (w F - w t) <
          K_F ^ 2 * a * (K_F ^ 2 * a)⁻¹ :=
        vg_lt_le (mul_lt_mul_of_pos_right hlt H.ap) hwft_le
          (inv_pos.mpr (mul_pos (pow_pos hKFp 2) H.ap))
      rw [hm, mul_inv_cancel₀ (mul_pos (pow_pos hKFp 2) H.ap).ne'] at h1
      exact lt_irrefl 1 h1
    exact (pow_le_pow_iff_left₀ hKFp.le zero_le (by decide : 2 ≠ 0)).mp hsq
  exact ⟨hT_mid, hall_eq t₁ (by simp), hall_eq t₂ (by simp), hall_eq 5 (by simp)⟩

end
end Six.Radial
#print axioms Six.Radial.k5_singular_triple_kill
#print axioms Six.Radial.k5_bounded_triple_kill
#print axioms Six.Radial.k5_n3_cell_impossible
#print axioms Six.Radial.k5_n3_vertical_impossible

import MidpointSection23A
import LightLargeActive
/-! Part IV (§24 "Four in the main class") at `μ = 1/4`: excludes every 4-member
main `z`-class `C_z` containing body `5`, in both the duplicate active cell case
(`U = C_z = {p₁, p₂, 5, P}`) and the vertical midpoint triangle + extra body case
(`U = {p₁, p₂, 5}`, `C_z = {p₁, p₂, 5, B}`).

Exports:
* `midpoint_k4_cell_impossible`
* `midpoint_k4_vertical_impossible` -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b d : V.ValueGroup}

private lemma realK_val4 (hv : underC V) {r : ℝ} (hr : r ≠ 0) :
    V.valuation (realK r) = 1 :=
  const_unit hv (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)

private lemma vg_le_inv4 {x y : V.ValueGroup} (hy : 0 < y) : x ≤ y⁻¹ ↔ x * y ≤ 1 :=
  ⟨fun h => (mul_le_mul_of_nonneg_right h hy.le).trans_eq (inv_mul_cancel₀ hy.ne'),
   fun h => le_of_mul_le_mul_right (h.trans_eq (inv_mul_cancel₀ hy.ne').symm) hy⟩

private lemma vg_lt_le4 {x y s t : V.ValueGroup} (h1 : x < y) (h2 : s ≤ t) (ht : 0 < t) :
    x * s < y * t :=
  (mul_le_mul_of_nonneg_left h2 zero_le).trans_lt (mul_lt_mul_of_pos_right h1 ht)

private lemma vg_le_lt4 {x y s t : V.ValueGroup} (h1 : x ≤ y) (h2 : s < t) (hy : 0 < y) :
    x * s < y * t :=
  (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt (mul_lt_mul_of_pos_left h2 hy)

private lemma binv_lt_a4 (H : Window (1 / 4) c u z w V a b) : b⁻¹ < a :=
  lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le

private lemma ainv_lt_b4 (H : Window (1 / 4) c u z w V a b) : a⁻¹ < b :=
  lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact H.large) H.ap.le

/-! ### Part 1: Shared `k = 4` basic facts and moment trace `(8)` -/

structure K4Basic (c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K)
    (a b : V.ValueGroup) (C_z : Finset I) (J K_o : I) : Prop where
  h5C : 5 ∈ C_z
  hJK : J ≠ K_o
  hCc : C_zᶜ = {J, K_o}
  hC_close : ∀ x ∈ C_z, V.valuation (z x - z 5) < a
  hzJ_gap : V.valuation (z J - z 5) = a
  hzK_gap : V.valuation (z K_o - z 5) = a

namespace K4Basic

lemma hC_card {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    C_z.card = 4 := by
  have h1 : C_z.card + C_zᶜ.card = 6 := by rw [Finset.card_add_card_compl]; decide
  rw [B4.hCc, Finset.card_pair B4.hJK] at h1; omega

lemma hJ_notC {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    J ∉ C_z := by
  have : J ∈ C_zᶜ := by rw [B4.hCc]; simp
  exact Finset.mem_compl.mp this

lemma hK_notC {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    K_o ∉ C_z := by
  have : K_o ∈ C_zᶜ := by rw [B4.hCc]; simp
  exact Finset.mem_compl.mp this

lemma hJ5 {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    J ≠ 5 := fun e => B4.hJ_notC (e ▸ B4.h5C)

lemma hK5 {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    K_o ≠ 5 := fun e => B4.hK_notC (e ▸ B4.h5C)

lemma hmJ {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    m (1 / 4) J = 1 := by
  rw [← real_mass, ordinary (1 / 4) B4.hJ5, map_one]

lemma hmK {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    m (1 / 4) K_o = 1 := by
  rw [← real_mass, ordinary (1 / 4) B4.hK5, map_one]

lemma swap {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    K4Basic c u z w V a b C_z K_o J :=
  ⟨B4.h5C, B4.hJK.symm, by rw [B4.hCc, Finset.pair_comm], B4.hC_close, B4.hzK_gap, B4.hzJ_gap⟩

lemma hz_gap_J {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o)
    {x : I} (hx : x ∈ C_z) : V.valuation (z J - z x) = a := by
  rw [show z J - z x = (z J - z 5) - (z x - z 5) by ring]
  exact (V.valuation.map_sub_eq_of_lt_left ((B4.hC_close x hx).trans_eq B4.hzJ_gap.symm)).trans B4.hzJ_gap

lemma hz_gap_K {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o)
    {x : I} (hx : x ∈ C_z) : V.valuation (z K_o - z x) = a :=
  B4.swap.hz_gap_J hx

lemma mass_sum_C {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    ∑ x ∈ C_z, m (1 / 4) x = realK (13 / 4) := by
  have htot : ∑ i : I, m (1 / 4) i = realK (21 / 4) := by
    rw [Fin.sum_univ_six]
    have h0 : m (1 / 4) 0 = 1 := by rw [← real_mass, ordinary (1 / 4) (by decide), map_one]
    have h1 : m (1 / 4) 1 = 1 := by rw [← real_mass, ordinary (1 / 4) (by decide), map_one]
    have h2 : m (1 / 4) 2 = 1 := by rw [← real_mass, ordinary (1 / 4) (by decide), map_one]
    have h3 : m (1 / 4) 3 = 1 := by rw [← real_mass, ordinary (1 / 4) (by decide), map_one]
    have h4 : m (1 / 4) 4 = 1 := by rw [← real_mass, ordinary (1 / 4) (by decide), map_one]
    have h5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
    rw [h0, h1, h2, h3, h4, h5]
    have h21 : realK (21 / 4 : ℝ) = 1 + 1 + 1 + 1 + 1 + realK (1 / 4) := by
      have : (21 / 4 : ℝ) = 1 + 1 + 1 + 1 + 1 + 1 / 4 := by norm_num
      rw [this]; simp only [map_add, map_one]
    rw [h21]
  rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, B4.hmJ, B4.hmK] at htot
  have h13 : realK (13 / 4 : ℝ) = realK (21 / 4) - (1 + 1) := by
    have : (13 / 4 : ℝ) = 21 / 4 - (1 + 1) := by norm_num
    rw [this]; simp only [map_sub, map_add, map_one]
  rw [h13]; linear_combination htot

lemma hz_cen (H : Window (1 / 4) c u z w V a b) {C_z : Finset I} {J K_o : I}
    (B4 : K4Basic c u z w V a b C_z J K_o) :
    V.valuation (z J + z K_o + realK (13 / 4) * z 5) < a := by
  have htot := H.E.left.1
  rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, B4.hmJ, B4.hmK, one_mul, one_mul] at htot
  have hdiff : z J + z K_o + realK (13 / 4) * z 5 = -(∑ x ∈ C_z, m (1 / 4) x * (z x - z 5)) := by
    have hs : ∑ x ∈ C_z, m (1 / 4) x * (z x - z 5) =
        (∑ x ∈ C_z, m (1 / 4) x * z x) - (∑ x ∈ C_z, m (1 / 4) x) * z 5 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hs, B4.mass_sum_C]; linear_combination htot
  rw [hdiff, V.valuation.map_neg]
  exact smallSum H.ap fun x hx => by
    rw [map_mul, mval H.hv H.hm, one_mul]; exact B4.hC_close x hx

lemma h8_diff (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o) :
    V.valuation ((z J - z 5) * w J + (z K_o - z 5) * w K_o) < a * b := by
  have h1 : ∑ i : I, m (1 / 4) i * (z i - z 5) * w i = constC c := by
    have hsum := sum_m_z_w_eq_c H.E
    have hwc := H.E.right.1
    have hrew : ∑ i : I, m (1 / 4) i * (z i - z 5) * w i =
        (∑ i : I, m (1 / 4) i * z i * w i) - z 5 * (∑ i : I, m (1 / 4) i * w i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hsum, hwc, mul_zero, sub_zero]
  rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, B4.hmJ, B4.hmK, one_mul, one_mul] at h1
  have hrew : (z J - z 5) * w J + (z K_o - z 5) * w K_o =
      constC c - ∑ x ∈ C_z, m (1 / 4) x * (z x - z 5) * w x := by
    linear_combination h1
  rw [hrew]
  apply V.valuation.map_sub_lt ((V.valuation_le_one_iff _).mpr (H.hv (c : ℂ)) |>.trans_lt H.large)
  apply smallSum (mul_pos H.ap H.bp); intro x hx
  rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
  exact vg_lt_le4 (B4.hC_close x hx) (gw x) H.bp

/-- If `J, K_o` share a `w`-value (`V(w J - w K_o) < b`), then `V(z 5) * V(w J) < a * b`. -/
lemma equal_w_forces_cw_lt (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o)
    (hwJK : V.valuation (w J - w K_o) < b) :
    V.valuation (z 5) * V.valuation (w J) < a * b := by
  have h8 := B4.h8_diff H gw
  have hcen := B4.hz_cen H
  have h21 : realK (21 / 4 : ℝ) = realK (13 / 4) + 2 := by
    have : (21 / 4 : ℝ) = 13 / 4 + 2 := by norm_num
    rw [this, map_add, map_ofNat]
  have hrew : realK (21 / 4 : ℝ) * z 5 * w J =
      (z J + z K_o + realK (13 / 4) * z 5) * w J -
      ((z J - z 5) * w J + (z K_o - z 5) * w K_o) -
      (z K_o - z 5) * (w J - w K_o) := by
    rw [h21]; ring
  have hlt : V.valuation (realK (21 / 4 : ℝ) * z 5 * w J) < a * b := by
    rw [hrew]
    apply V.valuation.map_sub_lt (V.valuation.map_sub_lt _ h8)
    · rw [map_mul, B4.hzK_gap]; exact mul_lt_mul_of_pos_left hwJK H.ap
    · rw [map_mul]; exact vg_lt_le4 hcen (gw J) H.bp
  rwa [map_mul, map_mul, realK_val4 H.hv (by norm_num), one_mul] at hlt

/-- When `C = 0` (`V(z 5) < a`), `J` and `K_o` have opposite nonzero `z` (`V(z J) = V(z K_o) = a`,
`V(z J + z K_o) < a`) and the SAME nonzero `w` (`V(w J) = V(w K_o) = b`, `V(w J - w K_o) < b`). -/
lemma zero_C_outsiders (H : Window (1 / 4) c u z w V a b) (_gz : Global V z a) (gw : Global V w b)
    {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o)
    (hC0 : V.valuation (z 5) < a) :
    V.valuation (z J) = a ∧ V.valuation (z K_o) = a ∧ V.valuation (z J + z K_o) < a ∧
    V.valuation (w J) = b ∧ V.valuation (w K_o) = b ∧ V.valuation (w J - w K_o) < b := by
  have hzJ : V.valuation (z J) = a := by
    rw [show z J = (z J - z 5) + z 5 by ring]
    exact (V.valuation.map_add_eq_of_lt_left (hC0.trans_eq B4.hzJ_gap.symm)).trans B4.hzJ_gap
  have hzK : V.valuation (z K_o) = a := by
    rw [show z K_o = (z K_o - z 5) + z 5 by ring]
    exact (V.valuation.map_add_eq_of_lt_left (hC0.trans_eq B4.hzK_gap.symm)).trans B4.hzK_gap
  have hzsum : V.valuation (z J + z K_o) < a := by
    rw [show z J + z K_o = (z J + z K_o + realK (13 / 4) * z 5) - realK (13 / 4) * z 5 by ring]
    exact V.valuation.map_sub_lt (B4.hz_cen H) (by rw [map_mul, realK_val4 H.hv (by norm_num), one_mul]; exact hC0)
  have hwJK : V.valuation (w J - w K_o) < b := by
    have hrew : z J * (w J - w K_o) =
        ((z J - z 5) * w J + (z K_o - z 5) * w K_o) - (z J + z K_o) * w K_o + z 5 * (w J + w K_o) := by ring
    have hlt : V.valuation (z J * (w J - w K_o)) < a * b := by
      rw [hrew]
      apply V.valuation.map_add_lt (V.valuation.map_sub_lt (B4.h8_diff H gw) _) _
      · rw [map_mul]; exact vg_lt_le4 hzsum (gw K_o) H.bp
      · rw [map_mul]; exact vg_lt_le4 hC0 (V.valuation.map_add_le (gw J) (gw K_o)) H.bp
    rw [map_mul, hzJ] at hlt
    exact lt_of_mul_lt_mul_left hlt H.ap.le
  -- Since V(z x) < a for all x ∈ C_z, H.attains must occur at J or K_o, giving V(w J) = V(w K_o) = b!
  have hwJ : V.valuation (w J) = b := by
    obtain ⟨i₀, hi₀z, hi₀w⟩ := H.attains
    have hi₀_notC : i₀ ∉ C_z := fun h => by
      have hlt : V.valuation (z i₀) < a := by
        rw [show z i₀ = (z i₀ - z 5) + z 5 by ring]; exact V.valuation.map_add_lt (B4.hC_close i₀ h) hC0
      exact hlt.ne hi₀z
    have hi₀_mem : i₀ ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hi₀_notC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_mem
    rcases hi₀_mem with h | h
    · exact h ▸ hi₀w
    · rw [h] at hi₀w
      rw [show w J = (w J - w K_o) + w K_o by ring]
      exact (V.valuation.map_add_eq_of_lt_right (hwJK.trans_eq hi₀w.symm)).trans hi₀w
  have hwK : V.valuation (w K_o) = b := by
    rw [show w K_o = w J - (w J - w K_o) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left (hwJK.trans_eq hwJ.symm)).trans hwJ
  exact ⟨hzJ, hzK, hzsum, hwJ, hwK, hwJK⟩

/-- Independent-directions bound: if outsider `J` has `V(w J - w K_o) = b` and matches AT MOST
one `P ∈ C_z` in `w` (`∀ x ∈ C_z, x ≠ P → V(w J - w x) = b`), then `V(u J P) ≤ 1` and `V(u J K_o) ≤ 1`. -/
lemma indep_link_le_one (H : Window (1 / 4) c u z w V a b) (gz : Global V z a) (gw : Global V w b)
    {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o)
    (hwJK : V.valuation (w J - w K_o) = b)
    {P : I} (hPC : P ∈ C_z) (hother : ∀ x ∈ C_z, x ≠ P → V.valuation (w J - w x) = b) :
    V.valuation (u J P) ≤ 1 ∧ V.valuation (u J K_o) ≤ 1 := by
  have hJP : J ≠ P := fun e => B4.hJ_notC (e ▸ hPC)
  have hu_oth : ∀ x ∈ C_z, x ≠ P → V.valuation (u J x) < 1 := fun x hx hxP =>
    u_lt_one_of_ab_q H (B4.hz_gap_J hx) (hother x hx hxP)
  have huP_le : V.valuation (u J P) ≤ 1 := by
    by_contra! hgt
    have hfzP : V.valuation (force u z J P) = V.valuation (u J P) ^ 3 * a := by
      rw [force, map_mul, map_pow, B4.hz_gap_J hPC]
    have hfzP_gt : a < V.valuation (force u z J P) := by
      rw [hfzP]; exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hgt (by decide : 3 ≠ 0))
    -- From J's z-row, V(force u z J K_o) = V(force u z J P) = V(u J P)^3 * a!
    have hfzK : V.valuation (force u z J K_o) = V.valuation (u J P) ^ 3 * a := by
      have htot := H.E.left.2 J
      have hsum : ∑ l : I, m (1 / 4) l * force u z J l = z J := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      have hsplit : m (1 / 4) P * force u z J P + m (1 / 4) K_o * force u z J K_o =
          z J - ∑ l ∈ C_z.erase P, m (1 / 4) l * force u z J l := by
        rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK,
          ← Finset.add_sum_erase _ _ hPC] at hsum
        simp only [force, sub_self, mul_zero, zero_add] at hsum
        unfold force; linear_combination hsum
      have hrem : V.valuation (m (1 / 4) P * force u z J P + m (1 / 4) K_o * force u z J K_o) <
          V.valuation (force u z J P) := by
        rw [hsplit]
        apply V.valuation.map_sub_lt ((gz J).trans_lt hfzP_gt)
        apply smallSum (H.ap.trans hfzP_gt); intro x hx
        have ⟨hxP, hxC⟩ := Finset.mem_erase.mp hx
        rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B4.hz_gap_J hxC]
        exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hu_oth x hxC hxP) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)).trans hfzP_gt
      by_contra hne
      rw [← hfzP] at hne
      rcases lt_or_gt_of_ne hne with lt | gt
      · have heq := V.valuation.map_add_eq_of_lt_left
          (x := m (1 / 4) P * force u z J P) (y := m (1 / 4) K_o * force u z J K_o)
          (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact lt)
        rw [heq, map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
      · have heq := V.valuation.map_add_eq_of_lt_right
          (x := m (1 / 4) P * force u z J P) (y := m (1 / 4) K_o * force u z J K_o)
          (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact gt)
        rw [heq, map_mul, mval H.hv H.hm, one_mul] at hrem; exact gt.not_gt hrem
    have huJK : V.valuation (u J K_o) = V.valuation (u J P) ^ 3 * a * b := by
      have hmul := force_z_mul_w_eq (V := V) H.E B4.hJK
      rw [hwJK, hfzK] at hmul; exact hmul.symm
    -- Now in J's w-row, force u w J K_o = V(u J K_o)^3 * b STRICTLY dominates EVERY other term!
    have huJK_gt1 : 1 < V.valuation (u J K_o) := by
      rw [huJK, mul_assoc]
      exact (one_lt_pow₀ hgt (by decide : 3 ≠ 0)).trans (lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hgt) 3) H.large)
    have hfwK : V.valuation (force u w J K_o) = V.valuation (u J K_o) ^ 3 * b := by
      rw [force, map_mul, map_pow, hwJK]
    have hfwK_gt_b : b < V.valuation (force u w J K_o) := by
      rw [hfwK]; exact lt_mul_of_one_lt_left H.bp (one_lt_pow₀ huJK_gt1 (by decide : 3 ≠ 0))
    have hfwP_lt : V.valuation (force u w J P) < V.valuation (force u w J K_o) := by
      have hmul := force_w_mul_z_eq (V := V) H.E hJP
      rw [B4.hz_gap_J hPC] at hmul
      have h1 : V.valuation (force u w J P) * a < V.valuation (force u w J K_o) * a := by
        rw [hmul, hfwK, huJK]
        have hu9 : V.valuation (u J P) < V.valuation (u J P) ^ 9 := by
          calc V.valuation (u J P) = V.valuation (u J P) ^ 1 := (pow_one _).symm
            _ < V.valuation (u J P) ^ 9 := pow_lt_pow_right₀ hgt (by decide : 1 < 9)
        have hab4 : 1 < (a * b) ^ 4 := one_lt_pow₀ H.large (by decide : 4 ≠ 0)
        calc V.valuation (u J P) < V.valuation (u J P) ^ 9 := hu9
          _ < V.valuation (u J P) ^ 9 * (a * b) ^ 4 := lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hgt) 9) hab4
          _ = (V.valuation (u J P) ^ 3 * a * b) ^ 3 * b * a := by
                rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show (3 : ℕ) * 3 = 9 by decide, pow_succ a 3, pow_succ b 3]
                simp only [mul_comm, mul_left_comm, mul_assoc]
      exact lt_of_mul_lt_mul_right h1 H.ap.le
    have hrem_w : V.valuation (m (1 / 4) K_o * force u w J K_o) < V.valuation (force u w J K_o) := by
      have htot := H.E.right.2 J
      have hsum : ∑ l : I, m (1 / 4) l * force u w J l = w J := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K_o)] at hsum
      rw [show m (1 / 4) K_o * force u w J K_o = w J - ∑ l ∈ Finset.univ.erase K_o, m (1 / 4) l * force u w J l by
        linear_combination hsum]
      apply V.valuation.map_sub_lt ((gw J).trans_lt hfwK_gt_b)
      apply smallSum (H.bp.trans hfwK_gt_b); intro l hl
      have hlK : l ≠ K_o := (Finset.mem_erase.mp hl).1
      by_cases hlJ : l = J
      · rw [hlJ, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hfwK_gt_b
      rw [map_mul, mval H.hv H.hm, one_mul]
      by_cases hlP : l = P
      · exact hlP ▸ hfwP_lt
      have hlC : l ∈ C_z := by
        by_contra hnot
        have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
      rw [force, map_mul, map_pow, hother l hlC hlP]
      exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hu_oth l hlC hlP) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)).trans hfwK_gt_b
    rw [map_mul, mval H.hv H.hm, one_mul] at hrem_w; exact lt_irrefl _ hrem_w
  refine ⟨huP_le, ?_⟩
  -- Once V(u J P) ≤ 1, V(force u w J P) ≤ a⁻¹ < b, so V(u J K_o) ≤ 1 directly from J's w-row!
  by_contra! hgt
  have hfwK : V.valuation (force u w J K_o) = V.valuation (u J K_o) ^ 3 * b := by
    rw [force, map_mul, map_pow, hwJK]
  have hfwK_gt_b : b < V.valuation (force u w J K_o) := by
    rw [hfwK]; exact lt_mul_of_one_lt_left H.bp (one_lt_pow₀ hgt (by decide : 3 ≠ 0))
  have hrem_w : V.valuation (m (1 / 4) K_o * force u w J K_o) < V.valuation (force u w J K_o) := by
    have htot := H.E.right.2 J
    have hsum : ∑ l : I, m (1 / 4) l * force u w J l = w J := by
      rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K_o)] at hsum
    rw [show m (1 / 4) K_o * force u w J K_o = w J - ∑ l ∈ Finset.univ.erase K_o, m (1 / 4) l * force u w J l by
      linear_combination hsum]
    apply V.valuation.map_sub_lt ((gw J).trans_lt hfwK_gt_b)
    apply smallSum (H.bp.trans hfwK_gt_b); intro l hl
    have hlK : l ≠ K_o := (Finset.mem_erase.mp hl).1
    by_cases hlJ : l = J
    · rw [hlJ, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hfwK_gt_b
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases hlP : l = P
    · rw [hlP]
      have hmul := force_w_mul_z_eq (V := V) H.E hJP; rw [B4.hz_gap_J hPC] at hmul
      have hle : V.valuation (force u w J P) ≤ a⁻¹ := by rw [vg_le_inv4 H.ap, hmul]; exact huP_le
      exact (hle.trans_lt (ainv_lt_b4 H)).trans hfwK_gt_b
    have hlC : l ∈ C_z := by
      by_contra hnot
      have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
    rw [force, map_mul, map_pow, hother l hlC hlP]
    exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (hu_oth l hlC hlP) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)).trans hfwK_gt_b
  rw [map_mul, mval H.hv H.hm, one_mul] at hrem_w; exact lt_irrefl _ hrem_w

/-- Shared helper for `C = 0`: if `J, K_o` share `W = d ≠ 0` and match AT MOST ONE `E ∈ C_z`
in `w` (`∀ x ∈ C_z, x ≠ E → V(w J - w x) = b`), then `False`!
(Kills BOTH the ordinary collinear horizontal triangle `{J, K_o, P}` AND the special-middle
`{J, K_o, 5}` via transposed `midpoint_zNet_bound`!) -/
lemma single_w_neighbor_C0_kill (H : Window (1 / 4) c u z w V a b) (gz : Global V z a) (gw : Global V w b)
    {C_z : Finset I} {J K_o : I} (B4 : K4Basic c u z w V a b C_z J K_o)
    (hC0 : V.valuation (z 5) < a)
    {E : I} (hEC : E ∈ C_z)
    (hother : ∀ x ∈ C_z, x ≠ E → V.valuation (w J - w x) = b) : False := by
  have ⟨hzJ, hzK, hzsum, hwJ, hwK, hwJK⟩ := B4.zero_C_outsiders H gz gw hC0
  have hJE : J ≠ E := fun e => B4.hJ_notC (e ▸ hEC)
  have hKE : K_o ≠ E := fun e => B4.hK_notC (e ▸ hEC)
  have hzE_lt : V.valuation (z E) < a := by
    rw [show z E = (z E - z 5) + z 5 by ring]; exact V.valuation.map_add_lt (B4.hC_close E hEC) hC0
  have hotherK : ∀ x ∈ C_z, x ≠ E → V.valuation (w K_o - w x) = b := fun x hx hxE => by
    rw [show w K_o - w x = (w J - w x) - (w J - w K_o) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left (hwJK.trans_eq (hother x hx hxE).symm)).trans (hother x hx hxE)
  have hzJK : V.valuation (z J - z K_o) = a := by
    rw [show z J - z K_o = 2 * z J - (z J + z K_o) by ring]
    have h2 : V.valuation (2 * z J) = a := by rw [map_mul, val_two H.hv, one_mul, hzJ]
    exact (V.valuation.map_sub_eq_of_lt_left (hzsum.trans_eq h2.symm)).trans h2
  -- Peak inverse inside T := {J, K_o, E}:
  set L : V.ValueGroup := max (V.valuation (u J K_o)) (max (V.valuation (u J E)) (V.valuation (u K_o E)))
  have hL_gt1 : 1 < L := by
    by_contra! hle
    have huJK : V.valuation (u J K_o) ≤ 1 := (le_max_left _ _).trans hle
    have huJE : V.valuation (u J E) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hle
    have hwJ_lt : V.valuation (w J) < b := by
      rw [← H.E.right.2 J]; apply smallSum H.bp; intro l _
      by_cases hlJ : l = J
      · rw [hlJ]; simp [H.bp]
      rw [show m (1 / 4) l * u J l ^ 3 * (w J - w l) = m (1 / 4) l * force u w J l by unfold force; ring,
        map_mul, mval H.hv H.hm, one_mul]
      by_cases hlK : l = K_o
      · rw [hlK]
        have hmul := force_w_mul_z_eq (V := V) H.E B4.hJK; rw [hzJK] at hmul
        exact ((vg_le_inv4 H.ap).mpr (hmul.symm ▸ huJK)).trans_lt (ainv_lt_b4 H)
      by_cases hlE : l = E
      · rw [hlE]
        have hmul := force_w_mul_z_eq (V := V) H.E hJE; rw [B4.hz_gap_J hEC] at hmul
        exact ((vg_le_inv4 H.ap).mpr (hmul.symm ▸ huJE)).trans_lt (ainv_lt_b4 H)
      have hlC : l ∈ C_z := by
        by_contra hnot
        have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
      have hu_lt := u_lt_one_of_ab_q H (B4.hz_gap_J hlC) (hother l hlC hlE)
      rw [force, map_mul, map_pow, hother l hlC hlE]
      exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu_lt (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)
    exact hwJ_lt.ne hwJ
  -- So {J, K_o, E} is a CancellingTriple (1/4) c V u w z J K_o E!
  have hfz_scale : V.valuation (force u z J K_o) = V.valuation (u J K_o) ^ 3 * a ∧
      V.valuation (force u z J E) = V.valuation (u J E) ^ 3 * a ∧
      V.valuation (force u z K_o E) = V.valuation (u K_o E) ^ 3 * a :=
    ⟨by rw [force, map_mul, map_pow, hzJK],
     by rw [force, map_mul, map_pow, B4.hz_gap_J hEC],
     by rw [force, map_mul, map_pow, B4.hz_gap_K hEC]⟩
  have hrow_cancel : ∀ (O O' : I), ({J, K_o} : Finset I) = {O, O'} →
      V.valuation (m (1 / 4) O' * force u z O O' + m (1 / 4) E * force u z O E) ≤ a := by
    intro O O' hOO'
    have hOO'_ne : O ≠ O' := fun e => by
      have : ({J, K_o} : Finset I).card = 1 := by rw [hOO', e, Finset.pair_eq_singleton, Finset.card_singleton]
      rw [Finset.card_pair B4.hJK] at this; omega
    have hO_in : O ∈ ({J, K_o} : Finset I) := by rw [hOO']; simp
    have hO_notC : O ∉ C_z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in
      rcases hO_in with h | h <;> rw [h] <;> [exact B4.hJ_notC; exact B4.hK_notC]
    have hOE : O ≠ E := fun e => hO_notC (e ▸ hEC)
    have htot := H.E.left.2 O
    have hsum : ∑ l : I, m (1 / 4) l * force u z O l = z O := by
      rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← Finset.sum_add_sum_compl C_z, B4.hCc, hOO', Finset.sum_pair hOO'_ne,
      ← Finset.add_sum_erase _ _ hEC] at hsum
    simp only [force, sub_self, mul_zero, zero_add] at hsum
    have hrew : m (1 / 4) O' * force u z O O' + m (1 / 4) E * force u z O E =
        z O - ∑ x ∈ C_z.erase E, m (1 / 4) x * force u z O x := by
      unfold force; linear_combination hsum
    rw [hrew]
    apply V.valuation.map_sub_le (gz O)
    apply V.valuation.map_sum_le; intro x hx
    have ⟨hxE, hxC⟩ := Finset.mem_erase.mp hx
    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in
    rcases hO_in with h | h
    · rw [h, B4.hz_gap_J hxC]
      exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hxC) (hother x hxC hxE)) (by decide : 3 ≠ 0)) H.ap).le.trans_eq (one_mul a)
    · rw [h, B4.hz_gap_K hxC]
      exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hxC) (hotherK x hxC hxE)) (by decide : 3 ≠ 0)) H.ap).le.trans_eq (one_mul a)
  have hL3a_gt : a < L ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0))
  have h_all_L : V.valuation (u J K_o) = L ∧ V.valuation (u J E) = L ∧ V.valuation (u K_o E) = L := by
    have hle1 : V.valuation (u J K_o) ≤ L := le_max_left _ _
    have hle2 : V.valuation (u J E) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hle3 : V.valuation (u K_o E) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have heq_J : V.valuation (u J K_o) = L ↔ V.valuation (u J E) = L := by
      constructor
      · intro h1; by_contra hne
        have hlt : V.valuation (u J E) < L := hle2.lt_of_ne hne
        have hc := (hrow_cancel J K_o rfl).trans_lt hL3a_gt
        have hbig : V.valuation (m (1 / 4) K_o * force u z J K_o) = L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, hfz_scale.1, h1]
        have hsm : V.valuation (m (1 / 4) E * force u z J E) < L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, hfz_scale.2.1]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
        exact ((V.valuation.map_add_eq_of_lt_left (hsm.trans_eq hbig.symm)).trans hbig).symm.trans_lt hc |> lt_irrefl _
      · intro h2; by_contra hne
        have hlt : V.valuation (u J K_o) < L := hle1.lt_of_ne hne
        have hc := (hrow_cancel J K_o rfl).trans_lt hL3a_gt
        have hbig : V.valuation (m (1 / 4) E * force u z J E) = L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, hfz_scale.2.1, h2]
        have hsm : V.valuation (m (1 / 4) K_o * force u z J K_o) < L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, hfz_scale.1]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
        exact ((V.valuation.map_add_eq_of_lt_right (hsm.trans_eq hbig.symm)).trans hbig).symm.trans_lt hc |> lt_irrefl _
    have heq_K : V.valuation (u J K_o) = L ↔ V.valuation (u K_o E) = L := by
      constructor
      · intro h1; by_contra hne
        have hlt : V.valuation (u K_o E) < L := hle3.lt_of_ne hne
        have hc := (hrow_cancel K_o J (by rw [Finset.pair_comm])).trans_lt hL3a_gt
        have hbig : V.valuation (m (1 / 4) J * force u z K_o J) = L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V J K_o, hfz_scale.1, h1]
        have hsm : V.valuation (m (1 / 4) E * force u z K_o E) < L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, hfz_scale.2.2]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
        exact ((V.valuation.map_add_eq_of_lt_left (hsm.trans_eq hbig.symm)).trans hbig).symm.trans_lt hc |> lt_irrefl _
      · intro h3; by_contra hne
        have hlt : V.valuation (u J K_o) < L := hle1.lt_of_ne hne
        have hc := (hrow_cancel K_o J (by rw [Finset.pair_comm])).trans_lt hL3a_gt
        have hbig : V.valuation (m (1 / 4) E * force u z K_o E) = L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, hfz_scale.2.2, h3]
        have hsm : V.valuation (m (1 / 4) J * force u z K_o J) < L ^ 3 * a := by
          rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V J K_o, hfz_scale.1]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
        exact ((V.valuation.map_add_eq_of_lt_right (hsm.trans_eq hbig.symm)).trans hbig).symm.trans_lt hc |> lt_irrefl _
    rcases le_max_iff.mp (le_rfl : L ≤ L) with h1 | h23
    · have e1 := hle1.antisymm h1; exact ⟨e1, heq_J.mp e1, heq_K.mp e1⟩
    · rcases le_max_iff.mp h23 with h2 | h3
      · have e2 := hle2.antisymm h2; have e1 := heq_J.mpr e2; exact ⟨e1, e2, heq_K.mp e1⟩
      · have e3 := hle3.antisymm h3; have e1 := heq_K.mpr e3; exact ⟨e1, heq_J.mp e1, e3⟩
  have hT : CancellingTriple (1 / 4) c V u w z J K_o E :=
    ⟨H.hm, H.hv, H.E.swap, B4.hJK, hJE, hKE,
     by rw [hfz_scale.1, hfz_scale.2.1, h_all_L.1, h_all_L.2.1, max_self]; exact (hrow_cancel J K_o rfl).trans_lt hL3a_gt,
     by rw [hfz_scale.2.2, force_flip H.E V J K_o, hfz_scale.1, h_all_L.1, h_all_L.2.2, max_self]
        have hc := (hrow_cancel K_o J (by rw [Finset.pair_comm])).trans_lt hL3a_gt
        rwa [add_comm] at hc⟩
  -- Ratio (z K_o - z E) / (z E - z J) → +1 (real!), ruling out noncollinear!
  have hL_ratio1 : Lead V ((z K_o - z E) / (z E - z J)) 1 := by
    have hzeJ : V.valuation (z E - z J) = a := by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hEC
    have hzeJ_ne : z E - z J ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzeJ.symm)
    change V.valuation ((z K_o - z E) / (z E - z J) - constC 1) < 1
    rw [map_one, show (z K_o - z E) / (z E - z J) - 1 = ((z J + z K_o) - 2 * z E) / (z E - z J) by
      field_simp [hzeJ_ne]; ring, V.valuation.map_div, hzeJ, div_lt_one₀ H.ap]
    exact V.valuation.map_sub_lt hzsum (by rw [map_mul, val_two H.hv, one_mul]; exact hzE_lt)
  rcases hT.quarter_noncancel_or_midpoint with ⟨_, v₀, hLv₀, hv₀_im, _⟩ | ⟨x₁, x₂, hTeq, hx_mid⟩
  · have h1 := Lead.unique hLv₀ hL_ratio1 H.hv
    rw [h1] at hv₀_im; exact hv₀_im Complex.one_im
  · -- Must be a midpoint triple containing body 5, hence E = 5 and {x₁, x₂} = {J, K_o}!
    have h5_in : (5 : I) ∈ ({J, K_o, E} : Finset I) := hTeq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_in
    have hE5 : E = 5 := by
      rcases h5_in with h | h | h
      · exact (B4.hJ5 h.symm).elim
      · exact (B4.hK5 h.symm).elim
      · exact h.symm
    subst hE5
    have hmidJK : IsMidpointTriple V w z J K_o := by
      have hx1 : x₁ ∈ ({J, K_o, 5} : Finset I) := hTeq.symm ▸ by simp
      have hx2 : x₂ ∈ ({J, K_o, 5} : Finset I) := hTeq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl
      · rcases hx2 with h | rfl | h
        · exact (hx_mid.1 h.symm).elim
        · exact hx_mid
        · exact (hx_mid.2.2.1 h).elim
      · rcases hx2 with rfl | h | h
        · exact hx_mid.swap_ij (V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V B4.hJK.symm))
            (V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V B4.hJK.symm))
        · exact (hx_mid.1 h.symm).elim
        · exact (hx_mid.2.2.1 h).elim
      · exact (hx_mid.2.1 rfl).elim
    -- Apply midpoint_zNet_bound transposed on H.E.swap with G = a < L^3 * a!
    have hbd := midpoint_zNet_bound H.E.swap H.hv B4.hJK B4.hJ5 B4.hK5
      h_all_L.1 h_all_L.2.1 h_all_L.2.2 hzJK (B4.hz_gap_J hEC) (B4.hz_gap_K hEC)
      hmidJK.2.2.2.1 hL3a_gt (hrow_cancel J K_o rfl)
      (by
        have h := hrow_cancel K_o J (by rw [Finset.pair_comm])
        rwa [show CancellingTriple.zNet (1 / 4) u z K_o 5 J =
          m (1 / 4) J * force u z K_o J + m (1 / 4) 5 * force u z K_o 5 by unfold CancellingTriple.zNet; ring])
    have hwNet_lt : V.valuation (CancellingTriple.zNet (1 / 4) u w J K_o 5) < b := by
      have hsq : V.valuation (CancellingTriple.zNet (1 / 4) u w J K_o 5) ^ 2 < b ^ 2 := by
        have hba : a < b ^ 2 * (a ^ 3 * L) := by
          have h1 : 1 < (a * b) ^ 2 * L :=
            (one_lt_pow₀ H.large (by decide : 2 ≠ 0)).trans (lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans H.large) 2) hL_gt1)
          calc a < ((a * b) ^ 2 * L) * a := lt_mul_of_one_lt_left H.ap h1
            _ = b ^ 2 * (a ^ 3 * L) := by rw [mul_pow, pow_succ a 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
        exact lt_of_mul_lt_mul_right (hbd.1.trans_lt hba) (mul_pos (pow_pos H.ap 3) (zero_lt_one.trans hL_gt1)).le
      exact (pow_lt_pow_iff_left₀ zero_le H.bp.le (by decide : 2 ≠ 0)).mp hsq
    -- Contradicts V(w J) = b via J's w-row!
    have hwJ_lt : V.valuation (w J) < b := by
      have htot := H.E.right.2 J
      have hsum : ∑ l : I, m (1 / 4) l * force u w J l = w J := by
        rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
      rw [← hsum, ← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK,
        ← Finset.add_sum_erase _ _ hEC]
      have hrew : (m (1 / 4) 5 * force u w J 5 + ∑ x ∈ C_z.erase 5, m (1 / 4) x * force u w J x) +
          (m (1 / 4) J * force u w J J + m (1 / 4) K_o * force u w J K_o) =
          CancellingTriple.zNet (1 / 4) u w J K_o 5 + ∑ x ∈ C_z.erase 5, m (1 / 4) x * force u w J x := by
        unfold CancellingTriple.zNet force; ring
      rw [hrew]
      apply V.valuation.map_add_lt hwNet_lt
      apply smallSum H.bp; intro x hx
      have ⟨hx5, hxC⟩ := Finset.mem_erase.mp hx
      rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hother x hxC hx5]
      exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hxC) (hother x hxC hx5)) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)
    exact hwJ_lt.ne hwJ

end K4Basic

/-! ### Part 2: §24 Duplicate active cell (`U = C_z = {p₁, p₂, 5, P}`) -/

theorem midpoint_k4_cell_impossible (H : Window (1 / 4) c u z w V a b)
    (gz : Global V z a) (gw : Global V w b)
    {i₁ j₁ p₁ p₂ P J K_o : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    {C_z : Finset I} (B4 : K4Basic c u z w V a b C_z J K_o)
    (hC_eq : C_z = {p₁, p₂, 5, P})
    (hU : ActiveGroup V z w b (delta d b) C_z)
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hP_notT : P ∉ ({p₁, p₂, 5} : Finset I))
    (he₀ : V.valuation (w p₁ - w 5) = V.valuation (w p₁ - w p₂) ∧
           V.valuation (w p₂ - w 5) = V.valuation (w p₁ - w p₂) ∧
           V.valuation (w p₁ - w p₂) < b)
    (hwP5 : V.valuation (w P - w 5) = b) : False := by
  have h5C : 5 ∈ C_z := B4.h5C
  have hp1C : p₁ ∈ C_z := by rw [hC_eq]; simp
  have hp2C : p₂ ∈ C_z := by rw [hC_eq]; simp
  have hPC : P ∈ C_z := by rw [hC_eq]; simp
  have hPp1 : P ≠ p₁ := fun e => hP_notT (by simp [e])
  have hPp2 : P ≠ p₂ := fun e => hP_notT (by simp [e])
  have hP5 : P ≠ 5 := fun e => hP_notT (by simp [e])
  have hmP : m (1 / 4) P = 1 := by rw [← real_mass, ordinary (1 / 4) hP5, map_one]
  have hmp1 : m (1 / 4) p₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
  have hmp2 : m (1 / 4) p₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
  have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
  have hw_T_close : ∀ x ∈ ({p₁, p₂, 5} : Finset I), V.valuation (w x - w 5) < b := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · rw [hx, he₀.1]; exact he₀.2.2
    · rw [hx, he₀.2.1]; exact he₀.2.2
    · rw [hx, sub_self, map_zero]; exact H.bp
  have hw_P_T : ∀ x ∈ ({p₁, p₂, 5} : Finset I), V.valuation (w P - w x) = b := fun x hx => by
    rw [show w P - w x = (w P - w 5) - (w x - w 5) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left ((hw_T_close x hx).trans_eq hwP5.symm)).trans hwP5
  have hC_wsum : V.valuation (w P + realK (9 / 4) * w 5 + w J + w K_o) < b := by
    have htot := H.E.right.1
    rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, B4.hmJ, B4.hmK, one_mul, one_mul,
      hC_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1, hPp1.symm]),
      Finset.sum_insert (by simp [hmid.2.2.1, hPp2.symm]),
      Finset.sum_pair hP5.symm, hmp1, hmp2, hm5, hmP, one_mul, one_mul, one_mul] at htot
    have h94 : realK (9 / 4 : ℝ) = 2 + realK (1 / 4) := by
      have : (9 / 4 : ℝ) = 2 + 1 / 4 := by norm_num
      rw [this, map_add, map_ofNat]
    have hrew : w P + realK (9 / 4) * w 5 + w J + w K_o = -((w p₁ - w 5) + (w p₂ - w 5)) := by
      rw [h94]; linear_combination htot
    rw [hrew, V.valuation.map_neg]
    exact V.valuation.map_add_lt (hw_T_close p₁ (by simp)) (hw_T_close p₂ (by simp))
  by_cases hwJK : V.valuation (w J - w K_o) = b
  · -- Case 1a: distinct outsider W's (V(w J - w K_o) = b)!
    -- First: C ≠ 0 (else zero_C_outsiders gives V(w J - w K_o) < b)!
    have hz5 : V.valuation (z 5) = a := by
      by_contra hne
      have hC0 := (gz 5).lt_of_ne hne
      exact (B4.zero_C_outsiders H gz gw hC0).2.2.2.2.2.ne hwJK
    -- At least one outsider O does not match T in w (V(w O - w 5) = b)!
    have hkill_O : ∀ (O O' : I), K4Basic c u z w V a b C_z O O' →
        V.valuation (w O - w O') = b → V.valuation (w O - w 5) = b → False := by
      intro O O' B4' hwOO' hwO5
      have hwO_T : ∀ x ∈ ({p₁, p₂, 5} : Finset I), V.valuation (w O - w x) = b := fun x hx => by
        rw [show w O - w x = (w O - w 5) - (w x - w 5) by ring]
        exact (V.valuation.map_sub_eq_of_lt_left ((hw_T_close x hx).trans_eq hwO5.symm)).trans hwO5
      have hO_oth : ∀ x ∈ C_z, x ≠ P → V.valuation (w O - w x) = b := fun x hx hxP => by
        have hxT : x ∈ ({p₁, p₂, 5} : Finset I) := by
          rw [hC_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr h)
          · exact (hxP h).elim
        exact hwO_T x hxT
      have ⟨huOP, huOO'⟩ := B4'.indep_link_le_one H gz gw hwOO' hPC hO_oth
      by_cases hzOO' : V.valuation (z O - z O') < a
      · -- Common outsider Z: w O + w O' < b, w P + (9/4) w 5 < b, both outsiders need W-match in C_z!
        have hzO : V.valuation (z O) = a := by
          have h2 : V.valuation (2 * z O + realK (13 / 4) * z 5) < a := by
            rw [show 2 * z O + realK (13 / 4) * z 5 = (z O + z O' + realK (13 / 4) * z 5) + (z O - z O') by ring]
            exact V.valuation.map_add_lt (B4'.hz_cen H) hzOO'
          have h13 : V.valuation (realK (13 / 4) * z 5) = a := by
            rw [map_mul, realK_val4 H.hv (by norm_num), one_mul, hz5]
          have h2z : V.valuation (2 * z O) = a := by
            rw [show 2 * z O = (2 * z O + realK (13 / 4) * z 5) - realK (13 / 4) * z 5 by ring]
            exact (V.valuation.map_sub_eq_of_lt_right (h2.trans_eq h13.symm)).trans h13
          rwa [map_mul, val_two H.hv, one_mul] at h2z
        have hzO' : V.valuation (z O') = a := by
          rw [show z O' = z O - (z O - z O') by ring]
          exact (V.valuation.map_sub_eq_of_lt_left (hzOO'.trans_eq hzO.symm)).trans hzO
        -- By (8): (z O - z 5) * (w O + w O') < a * b ⇒ V(w O + w O') < b!
        have hw_sum : V.valuation (w O + w O') < b := by
          have hrew : (z O - z 5) * (w O + w O') =
              ((z O - z 5) * w O + (z O' - z 5) * w O') + (z O - z O') * w O' := by ring
          have hlt : V.valuation ((z O - z 5) * (w O + w O')) < a * b := by
            rw [hrew]
            exact V.valuation.map_add_lt (B4'.h8_diff H gw) (by rw [map_mul]; exact vg_lt_le4 hzOO' (gw O') H.bp)
          rw [map_mul, B4'.hzJ_gap] at hlt
          exact lt_of_mul_lt_mul_left hlt H.ap.le
        have hwP_approx : V.valuation (w P + realK (9 / 4) * w 5) < b := by
          have hsum_O : w O + w O' = w J + w K_o := by
            have hset : ({O, O'} : Finset I) = {J, K_o} := B4'.hCc.symm.trans B4.hCc
            have h1 : O ∈ ({J, K_o} : Finset I) := hset ▸ by simp
            have h2 : O' ∈ ({J, K_o} : Finset I) := hset ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (B4'.hJK rfl).elim
            · rfl
            · ring
            · exact (B4'.hJK rfl).elim
          rw [show w P + realK (9 / 4) * w 5 = (w P + realK (9 / 4) * w 5 + w J + w K_o) - (w O + w O') by
            linear_combination hsum_O]
          exact V.valuation.map_sub_lt hC_wsum hw_sum
        -- O MUST match P (else O's z-row has all terms < a, contradicting hzO)!
        have hwOP : V.valuation (w O - w P) < b := by
          by_contra hne
          have hOP_b : V.valuation (w O - w P) = b := (V.valuation.map_sub_le (gw O) (gw P)).antisymm (not_lt.mp hne)
          have hzO_lt : V.valuation (z O) < a := by
            rw [← H.E.left.2 O]; apply smallSum H.ap; intro l _
            by_cases hlO : l = O
            · rw [hlO]; simp [H.ap]
            rw [show m (1 / 4) l * u O l ^ 3 * (z O - z l) = m (1 / 4) l * force u z O l by unfold force; ring,
              map_mul, mval H.hv H.hm, one_mul]
            by_cases hlO' : l = O'
            · rw [hlO']
              have hmul := force_z_mul_w_eq (V := V) H.E B4'.hJK; rw [hwOO'] at hmul
              exact ((vg_le_inv4 H.bp).mpr (hmul.symm ▸ huOO')).trans_lt (binv_lt_a4 H)
            have hlC : l ∈ C_z := by
              by_contra hnot
              have hmem : l ∈ ({O, O'} : Finset I) := B4'.hCc ▸ Finset.mem_compl.mpr hnot
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlO hlO'
            have hwl : V.valuation (w O - w l) = b := by
              by_cases hlP : l = P
              · exact hlP ▸ hOP_b
              · exact hO_oth l hlC hlP
            rw [force, map_mul, map_pow, B4'.hz_gap_J hlC]
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4'.hz_gap_J hlC) hwl) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
          exact hzO_lt.ne hzO
        -- Now V(w 5) = b (since w P ≈ -(9/4) w 5 and V(w P - w 5) = b), and w O' ≈ -w O ≈ -w P ≈ +(9/4) w 5,
        -- so O' matches NEITHER P NOR T in w!
        have hw5 : V.valuation (w 5) = b := by
          have h13 : realK (13 / 4 : ℝ) = realK (9 / 4) + 1 := by
            have : (13 / 4 : ℝ) = 9 / 4 + 1 := by norm_num
            rw [this, map_add, map_one]
          have hrew : realK (13 / 4 : ℝ) * w 5 = (w P + realK (9 / 4) * w 5) - (w P - w 5) := by rw [h13]; ring
          have hval : V.valuation (realK (13 / 4 : ℝ) * w 5) = b := by
            rw [hrew]; exact (V.valuation.map_sub_eq_of_lt_right (hwP_approx.trans_eq hwP5.symm)).trans hwP5
          rwa [map_mul, realK_val4 H.hv (by norm_num), one_mul] at hval
        have hwO'_P : V.valuation (w O' - w P) = b := by
          have h18 : realK (9 / 2 : ℝ) = realK (9 / 4) + realK (9 / 4) := by
            have : (9 / 2 : ℝ) = 9 / 4 + 9 / 4 := by norm_num
            rw [this, map_add]
          have hrew : w O' - w P = (w O + w O') - (w O - w P) - 2 * (w P + realK (9 / 4) * w 5) + realK (9 / 2) * w 5 := by
            rw [h18]; ring
          have h92 : V.valuation (realK (9 / 2 : ℝ) * w 5) = b := by
            rw [map_mul, realK_val4 H.hv (by norm_num), one_mul, hw5]
          have hsm : V.valuation ((w O + w O') - (w O - w P) - 2 * (w P + realK (9 / 4) * w 5)) < b :=
            V.valuation.map_sub_lt (V.valuation.map_sub_lt hw_sum hwOP)
              (by rw [map_mul, val_two H.hv, one_mul]; exact hwP_approx)
          rw [hrew]; exact (V.valuation.map_add_eq_of_lt_right (hsm.trans_eq h92.symm)).trans h92
        have hwO'_5 : V.valuation (w O' - w 5) = b := by
          have h54 : realK (5 / 4 : ℝ) = realK (9 / 4) - 1 := by
            have : (5 / 4 : ℝ) = 9 / 4 - 1 := by norm_num
            rw [this, map_sub, map_one]
          have hrew : w O' - w 5 = (w O + w O') - (w O - w P) - (w P + realK (9 / 4) * w 5) + realK (5 / 4) * w 5 := by
            rw [h54]; ring
          have h54v : V.valuation (realK (5 / 4 : ℝ) * w 5) = b := by
            rw [map_mul, realK_val4 H.hv (by norm_num), one_mul, hw5]
          have hsm : V.valuation ((w O + w O') - (w O - w P) - (w P + realK (9 / 4) * w 5)) < b :=
            V.valuation.map_sub_lt (V.valuation.map_sub_lt hw_sum hwOP) hwP_approx
          rw [hrew]; exact (V.valuation.map_add_eq_of_lt_right (hsm.trans_eq h54v.symm)).trans h54v
        -- So O' has NO W-match in C_z at all, contradicting hzO' via O''s z-row!
        have hzO'_lt : V.valuation (z O') < a := by
          rw [← H.E.left.2 O']; apply smallSum H.ap; intro l _
          by_cases hlO' : l = O'
          · rw [hlO']; simp [H.ap]
          rw [show m (1 / 4) l * u O' l ^ 3 * (z O' - z l) = m (1 / 4) l * force u z O' l by unfold force; ring,
            map_mul, mval H.hv H.hm, one_mul]
          by_cases hlO : l = O
          · rw [hlO, force_flip H.E V O O']
            have hmul := force_z_mul_w_eq (V := V) H.E B4'.hJK; rw [hwOO'] at hmul
            exact ((vg_le_inv4 H.bp).mpr (hmul.symm ▸ huOO')).trans_lt (binv_lt_a4 H)
          have hlC : l ∈ C_z := by
            by_contra hnot
            have hmem : l ∈ ({O, O'} : Finset I) := B4'.hCc ▸ Finset.mem_compl.mpr hnot
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlO hlO'
          have hwl : V.valuation (w O' - w l) = b := by
            by_cases hlP : l = P
            · exact hlP ▸ hwO'_P
            · have hxT : l ∈ ({p₁, p₂, 5} : Finset I) := by
                rw [hC_eq] at hlC; simp only [Finset.mem_insert, Finset.mem_singleton] at hlC ⊢
                rcases hlC with h | h | h | h
                · exact .inl h
                · exact .inr (.inl h)
                · exact .inr (.inr h)
                · exact (hlP h).elim
              rw [show w O' - w l = (w O' - w 5) - (w l - w 5) by ring]
              exact (V.valuation.map_sub_eq_of_lt_left ((hw_T_close l hxT).trans_eq hwO'_5.symm)).trans hwO'_5
          rw [force, map_mul, map_pow, B4'.hz_gap_K hlC]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4'.hz_gap_K hlC) hwl) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
        exact hzO'_lt.ne hzO'
      · -- Distinct outsider Z (V(z O - z O') = a): O's w-row forces V(w O) < b, then (8) forces V(w O') < b!
        have hzOO'_a : V.valuation (z O - z O') = a :=
          (V.valuation.map_sub_le (gz O) (gz O')).antisymm (not_lt.mp hzOO')
        have hwO_lt : V.valuation (w O) < b := by
          rw [← H.E.right.2 O]; apply smallSum H.bp; intro l _
          by_cases hlO : l = O
          · rw [hlO]; simp [H.bp]
          rw [show m (1 / 4) l * u O l ^ 3 * (w O - w l) = m (1 / 4) l * force u w O l by unfold force; ring,
            map_mul, mval H.hv H.hm, one_mul]
          by_cases hlO' : l = O'
          · rw [hlO', force, map_mul, map_pow, hwOO']
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hzOO'_a hwOO') (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)
          by_cases hlP : l = P
          · rw [hlP]
            have hOP : O ≠ P := fun e => B4'.hJ_notC (e ▸ hPC)
            have hmul := force_w_mul_z_eq (V := V) H.E hOP; rw [B4'.hz_gap_J hPC] at hmul
            exact ((vg_le_inv4 H.ap).mpr (hmul.symm ▸ huOP)).trans_lt (ainv_lt_b4 H)
          have hlC : l ∈ C_z := by
            by_contra hnot
            have hmem : l ∈ ({O, O'} : Finset I) := B4'.hCc ▸ Finset.mem_compl.mpr hnot
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlO hlO'
          rw [force, map_mul, map_pow, hO_oth l hlC hlP]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4'.hz_gap_J hlC) (hO_oth l hlC hlP)) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)
        have hwO'_lt : V.valuation (w O') < b := by
          have h1 : V.valuation ((z O' - z 5) * w O') < a * b := by
            rw [show (z O' - z 5) * w O' = ((z O - z 5) * w O + (z O' - z 5) * w O') - (z O - z 5) * w O by ring]
            exact V.valuation.map_sub_lt (B4'.h8_diff H gw) (by rw [map_mul, B4'.hzJ_gap]; exact mul_lt_mul_of_pos_left hwO_lt H.ap)
          rw [map_mul, B4'.hzK_gap] at h1
          exact lt_of_mul_lt_mul_left h1 H.ap.le
        exact (V.valuation.map_sub_lt hwO_lt hwO'_lt).ne hwOO'
    by_cases hwJ5 : V.valuation (w J - w 5) = b
    · exact hkill_O J K_o B4 hwJK hwJ5
    · have hwJ5_lt : V.valuation (w J - w 5) < b := (V.valuation.map_sub_le (gw J) (gw 5)).lt_of_ne hwJ5
      have hwK5 : V.valuation (w K_o - w 5) = b := by
        rw [show w K_o - w 5 = (w J - w 5) - (w J - w K_o) by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hwJ5_lt.trans_eq hwJK.symm)).trans hwJK
      exact hkill_O K_o J B4.swap (by rwa [V.valuation.map_sub_swap]) hwK5
  · -- Case 1b: equal outsider W's (V(w J - w K_o) < b)!
    have hwJK_lt : V.valuation (w J - w K_o) < b := (V.valuation.map_sub_le (gw J) (gw K_o)).lt_of_ne hwJK
    have hcw := B4.equal_w_forces_cw_lt H gw hwJK_lt
    by_cases hwJ_lt : V.valuation (w J) < b
    · -- Subcase 1b-i: d_w = 0 (V(w J) < b, V(w K_o) < b) => C ≠ 0, sum outsider z-rows contradicts z-centering!
      have hwK_lt : V.valuation (w K_o) < b := by
        rw [show w K_o = w J - (w J - w K_o) by ring]; exact V.valuation.map_sub_lt hwJ_lt hwJK_lt
      have hz5 : V.valuation (z 5) = a := by
        by_contra hne
        exact hwJ_lt.ne (B4.zero_C_outsiders H gz gw ((gz 5).lt_of_ne hne)).2.2.2.1
      have hwP_approx : V.valuation (w P + realK (9 / 4) * w 5) < b := by
        rw [show w P + realK (9 / 4) * w 5 = (w P + realK (9 / 4) * w 5 + w J + w K_o) - w J - w K_o by ring]
        exact V.valuation.map_sub_lt (V.valuation.map_sub_lt hC_wsum hwJ_lt) hwK_lt
      have hw5 : V.valuation (w 5) = b := by
        have h13 : realK (13 / 4 : ℝ) = realK (9 / 4) + 1 := by
          have : (13 / 4 : ℝ) = 9 / 4 + 1 := by norm_num
          rw [this, map_add, map_one]
        have hrew : realK (13 / 4 : ℝ) * w 5 = (w P + realK (9 / 4) * w 5) - (w P - w 5) := by rw [h13]; ring
        have hval : V.valuation (realK (13 / 4 : ℝ) * w 5) = b := by
          rw [hrew]; exact (V.valuation.map_sub_eq_of_lt_right (hwP_approx.trans_eq hwP5.symm)).trans hwP5
        rwa [map_mul, realK_val4 H.hv (by norm_num), one_mul] at hval
      have hwP : V.valuation (w P) = b := by
        have h94 : V.valuation (realK (9 / 4 : ℝ) * w 5) = b := by
          rw [map_mul, realK_val4 H.hv (by norm_num), one_mul, hw5]
        rw [show w P = (w P + realK (9 / 4) * w 5) - realK (9 / 4) * w 5 by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hwP_approx.trans_eq h94.symm)).trans h94
      have hw_C_b : ∀ x ∈ C_z, V.valuation (w x) = b := fun x hx => by
        rw [hC_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h
        · rw [h, show w p₁ = (w p₁ - w 5) + w 5 by ring]
          exact (V.valuation.map_add_eq_of_lt_right ((hw_T_close p₁ (by simp)).trans_eq hw5.symm)).trans hw5
        · rw [h, show w p₂ = (w p₂ - w 5) + w 5 by ring]
          exact (V.valuation.map_add_eq_of_lt_right ((hw_T_close p₂ (by simp)).trans_eq hw5.symm)).trans hw5
        · exact h ▸ hw5
        · exact h ▸ hwP
      -- Sum J's and K_o's z-rows: mutual JK cancels, leaving V(z J + z K_o) < a!
      have hJK_zsum : V.valuation (z J + z K_o) < a := by
        have hJ_row : ∑ l : I, m (1 / 4) l * force u z J l = z J := by
          rw [← H.E.left.2 J]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
        have hK_row : ∑ l : I, m (1 / 4) l * force u z K_o l = z K_o := by
          rw [← H.E.left.2 K_o]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
        rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, B4.hmJ, B4.hmK, one_mul, one_mul] at hJ_row hK_row
        have hcancel : force u z J K_o + force u z K_o J = 0 := by
          unfold force; rw [H.E.symm K_o J]; ring
        have hrew : z J + z K_o =
            (∑ x ∈ C_z, m (1 / 4) x * force u z J x) + ∑ x ∈ C_z, m (1 / 4) x * force u z K_o x := by
          have hJJ : force u z J J = 0 := by simp [force]
          have hKK : force u z K_o K_o = 0 := by simp [force]
          linear_combination -hJ_row - hK_row + hcancel + hJJ + hKK
        rw [hrew]
        apply V.valuation.map_add_lt
        · apply smallSum H.ap; intro x hx
          have hwx : V.valuation (w J - w x) = b :=
            (V.valuation.map_sub_eq_of_lt_right (hwJ_lt.trans_eq (hw_C_b x hx).symm)).trans (hw_C_b x hx)
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B4.hz_gap_J hx]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hx) hwx) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
        · apply smallSum H.ap; intro x hx
          have hwx : V.valuation (w K_o - w x) = b :=
            (V.valuation.map_sub_eq_of_lt_right (hwK_lt.trans_eq (hw_C_b x hx).symm)).trans (hw_C_b x hx)
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B4.hz_gap_K hx]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hx) hwx) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
      have h13_lt : V.valuation (realK (13 / 4 : ℝ) * z 5) < a := by
        rw [show realK (13 / 4) * z 5 = (z J + z K_o + realK (13 / 4) * z 5) - (z J + z K_o) by ring]
        exact V.valuation.map_sub_lt (B4.hz_cen H) hJK_zsum
      rw [map_mul, realK_val4 H.hv (by norm_num), one_mul] at h13_lt
      exact h13_lt.ne hz5
    · -- Subcase 1b-ii: d_w ≠ 0 (V(w J) = b) => C = 0!
      have hwJ : V.valuation (w J) = b := (gw J).antisymm (not_lt.mp hwJ_lt)
      have hC0 : V.valuation (z 5) < a := lt_of_mul_lt_mul_right (hwJ ▸ hcw) H.bp.le
      have ⟨hzJ, hzK, hzsum, _, hwK, _⟩ := B4.zero_C_outsiders H gz gw hC0
      by_cases hwJ5 : V.valuation (w J - w 5) < b
      · -- (α) J, K_o match T: on H.swap, F := P is the lone outsider of 5-member w-class {P}ᶜ,
        -- with V(u P p₁) = V(u P p₂) = V(u P 5) = d > 1 → killed by k5_singular_triple_kill H.swap!
        have hwK5 : V.valuation (w K_o - w 5) < b := by
          rw [show w K_o - w 5 = (w J - w 5) - (w J - w K_o) by ring]; exact V.valuation.map_sub_lt hwJ5 hwJK_lt
        have hw_all_close : ∀ l : I, l ≠ P → V.valuation (w l - w 5) < b := fun l hlP => by
          by_cases hlC : l ∈ C_z
          · rw [hC_eq] at hlC; simp only [Finset.mem_insert, Finset.mem_singleton] at hlC
            rcases hlC with h | h | h | h
            · exact h ▸ hw_T_close p₁ (by simp)
            · exact h ▸ hw_T_close p₂ (by simp)
            · exact h ▸ hw_T_close 5 (by simp)
            · exact (hlP h).elim
          · have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hlC
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h <;> rw [h] <;> assumption
        have hzP_lt : V.valuation (z P) < a := by
          rw [show z P = (z P - z 5) + z 5 by ring]; exact V.valuation.map_add_lt (B4.hC_close P hPC) hC0
        have B5_P : K5Basic c u w z V b a P :=
          mkK5Basic H.swap gw gz hP5 hw_all_close
        have hd1 : 1 < d := H.large.trans_le M.large
        have hdp : 0 < d := zero_lt_one.trans hd1
        have huPT : ∀ x ∈ ({p₁, p₂, 5} : Finset I), V.valuation (u P x) = d := fun x hx => by
          have hxC : x ∈ C_z := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hPx : P ≠ x := fun e => hP_notT (e ▸ hx)
          have hle : V.valuation (u P x) ≤ d := M.best P (Finset.mem_univ _) x (Finset.mem_univ _) (.inr (hw_P_T x hx))
          have hge : d ≤ V.valuation (u P x) := by
            have hm := Cancellation.metric H.E V hPx
            rw [hw_P_T x hx] at hm
            have h1 : V.valuation (u P x) ^ 2 * delta d b * b ≥ 1 := by
              rw [← hm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU.close hPC hxC) zero_le) H.bp.le
            have h2 : d ^ 2 * (delta d b * b) = 1 := by
              dsimp only [delta]; rw [mul_inv, mul_assoc (d ^ 2)⁻¹, inv_mul_cancel₀ H.bp.ne',
                mul_one, mul_inv_cancel₀ (pow_pos hdp 2).ne']
            have h1' : d ^ 2 * (delta d b * b) ≤ V.valuation (u P x) ^ 2 * (delta d b * b) := by
              rw [h2, ← mul_assoc]; exact h1
            have hsq : d ^ 2 ≤ V.valuation (u P x) ^ 2 :=
              le_of_mul_le_mul_right h1' (mul_pos (delta_pos hdp H.bp) H.bp)
            exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
          exact le_antisymm hle hge
        have huP_oth : ∀ l : I, l ≠ P → l ≠ p₁ → l ≠ p₂ → l ≠ 5 → V.valuation (u P l) < d := by
          intro l hlP h1 h2 h5
          have hl_notC : l ∉ C_z := by rw [hC_eq]; simp [h1, h2, h5, hlP]
          have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hl_notC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          have hzl : V.valuation (z P - z l) = a := by
            rw [V.valuation.map_sub_swap]
            rcases hmem with h | h <;> rw [h] <;> [exact B4.hz_gap_J hPC; exact B4.hz_gap_K hPC]
          have hwl : V.valuation (w P - w l) = b := by
            rw [show w P - w l = (w P - w 5) - (w l - w 5) by ring]
            exact (V.valuation.map_sub_eq_of_lt_left ((hw_all_close l hlP).trans_eq hwP5.symm)).trans hwP5
          exact (u_lt_one_of_ab_q H hzl hwl).trans hd1
        -- Section energy on {P}ᶜ is < d via work_bound_at H.E.swap at w 5!
        have hE_lt : V.valuation (sectionEnergy (1 / 4) u ({P}ᶜ : Finset I) ({P}ᶜ : Finset I)) < d := by
          have hwork := work_sum H.E.swap ({P}ᶜ : Finset I) (w 5)
          have hsum_eq : sectionEnergy (1 / 4) u ({P}ᶜ : Finset I) ({P}ᶜ : Finset I) =
              2 * ∑ l ∈ ({P}ᶜ : Finset I), m (1 / 4) l * (w l - w 5) * (∑ q ∈ ({P}ᶜ : Finset I), m (1 / 4) q * force u z l q) :=
            hwork
          rw [hsum_eq, map_mul, val_two H.hv, one_mul]
          apply smallSum hdp; intro l hl
          have hlP : l ≠ P := by simpa using hl
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
          have hrow_eq : ∑ q ∈ ({P}ᶜ : Finset I), m (1 / 4) q * force u z l q =
              z l - m (1 / 4) P * force u z l P := by
            have htot := H.E.left.2 l
            have hs : ∑ q : I, m (1 / 4) q * force u z l q = z l := by
              rw [← htot]; exact Finset.sum_congr rfl fun q _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl ({P} : Finset I), Finset.sum_singleton] at hs
            linear_combination hs
          rw [hrow_eq]
          have hfzP_le : V.valuation (m (1 / 4) P * force u z l P) ≤ d / b := by
            rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V P l]
            have hmul := force_z_mul_w_eq (V := V) H.E hlP.symm
            have hwl : V.valuation (w P - w l) = b := by
              rw [show w P - w l = (w P - w 5) - (w l - w 5) by ring]
              exact (V.valuation.map_sub_eq_of_lt_left ((hw_all_close l hlP).trans_eq hwP5.symm)).trans hwP5
            rw [hwl] at hmul
            rw [le_div_iff₀ H.bp, hmul]
            by_cases h1 : l = p₁
            · exact (h1 ▸ huPT p₁ (by simp)).le
            by_cases h2 : l = p₂
            · exact (h2 ▸ huPT p₂ (by simp)).le
            by_cases h5 : l = 5
            · exact (h5 ▸ huPT 5 (by simp)).le
            exact (huP_oth l hlP h1 h2 h5).le
          have hterm_le : V.valuation (z l - m (1 / 4) P * force u z l P) ≤ d / b :=
            V.valuation.map_sub_le ((gz l).trans ((le_div_iff₀ H.bp).mpr M.large)) hfzP_le
          exact (vg_lt_le4 (hw_all_close l hlP) hterm_le (div_pos hdp H.bp)).trans_eq (mul_div_cancel₀ d H.bp.ne')
        exact k5_singular_triple_kill H.swap B5_P hmid.swap_zw hPp1.symm hPp2.symm hd1
          (huPT p₁ (by simp)) (huPT p₂ (by simp)) (huPT 5 (by simp)) huP_oth hE_lt
      · -- (β) J, K_o do NOT match T ⇒ they match AT MOST P in C_z ⇒ single_w_neighbor_C0_kill!
        have hwJ5_b : V.valuation (w J - w 5) = b := (V.valuation.map_sub_le (gw J) (gw 5)).antisymm (not_lt.mp hwJ5)
        exact B4.single_w_neighbor_C0_kill H gz gw hC0 hPC fun x hx hxP => by
          have hxT : x ∈ ({p₁, p₂, 5} : Finset I) := by
            rw [hC_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with h | h | h | h
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr h)
            · exact (hxP h).elim
          rw [show w J - w x = (w J - w 5) - (w x - w 5) by ring]
          exact (V.valuation.map_sub_eq_of_lt_left ((hw_T_close x hxT).trans_eq hwJ5_b.symm)).trans hwJ5_b

/-! ### Part 3: §24 Vertical midpoint triangle `U = {p₁, p₂, 5}` + extra body `B` -/

set_option maxHeartbeats 1200000 in
theorem midpoint_k4_vertical_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    {i₁ j₁ p₁ p₂ B J K_o : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    {U C_z : Finset I} (B4 : K4Basic c u z w V a b C_z J K_o)
    (hU : ActiveGroup V z w b (delta d b) U) (hU_eq : U = {p₁, p₂, 5})
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hw_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b)
    (hBU : B ∉ U) (hC_eq : C_z = insert B U) : False := by
  set δ := delta d b
  have hd1 : 1 < d := H.large.trans_le M.large
  have hdp : 0 < d := zero_lt_one.trans hd1
  have h5U : 5 ∈ U := by rw [hU_eq]; simp
  have hp1U : p₁ ∈ U := by rw [hU_eq]; simp
  have hp2U : p₂ ∈ U := by rw [hU_eq]; simp
  have hBC : B ∈ C_z := by rw [hC_eq]; simp
  have hB5 : B ≠ 5 := fun e => hBU (e ▸ h5U)
  have hBp1 : B ≠ p₁ := fun e => hBU (e ▸ hp1U)
  have hBp2 : B ≠ p₂ := fun e => hBU (e ▸ hp2U)
  have hmB : m (1 / 4) B = 1 := by rw [← real_mass, ordinary (1 / 4) hB5, map_one]
  have hmp1 : m (1 / 4) p₁ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.1, map_one]
  have hmp2 : m (1 / 4) p₂ = 1 := by rw [← real_mass, ordinary (1 / 4) hmid.2.2.1, map_one]
  have hm5 : m (1 / 4) 5 = realK (1 / 4) := by rw [← real_mass, Disk.last_mass]
  set s := V.valuation (z B - z 5)
  have hs_gt : δ < s := by
    dsimp only [s]; rw [V.valuation.map_sub_swap]; exact hU.out_gt h5U hBU
  have hs_lt : s < a := B4.hC_close B hBC
  have hsp : 0 < s := (delta_pos hdp H.bp).trans hs_gt
  have hz_Bx : ∀ x ∈ U, V.valuation (z B - z x) = s := fun x hx => by
    rw [show z B - z x = (z B - z 5) - (z x - z 5) by ring]
    exact (V.valuation.map_sub_eq_of_lt_left ((hU.close hx h5U).trans_lt hs_gt)).trans rfl
  -- Internal inverse scale inside U is d:
  have hu_U : V.valuation (u p₁ p₂) = d ∧ V.valuation (u p₁ 5) = d ∧ V.valuation (u p₂ 5) = d := by
    have h1 : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (u x y) = d := fun x hx y hy hxy => by
      have hle := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inr (hw_sep x hx y hy hxy))
      have hm := Cancellation.metric H.E V hxy
      rw [hw_sep x hx y hy hxy] at hm
      have hge : d ≤ V.valuation (u x y) := by
        have h1 : 1 ≤ V.valuation (u x y) ^ 2 * δ * b := by
          rw [← hm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU.close hx hy) zero_le) H.bp.le
        have h2 : d ^ 2 * (δ * b) = 1 := by
          dsimp only [δ, delta]; rw [mul_inv, mul_assoc (d ^ 2)⁻¹, inv_mul_cancel₀ H.bp.ne',
            mul_one, mul_inv_cancel₀ (pow_pos hdp 2).ne']
        have h1' : d ^ 2 * (δ * b) ≤ V.valuation (u x y) ^ 2 * (δ * b) := by
          rw [h2, ← mul_assoc]; exact h1
        exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
          (le_of_mul_le_mul_right h1' (mul_pos (delta_pos hdp H.bp) H.bp))
      exact le_antisymm hle hge
    exact ⟨h1 p₁ hp1U p₂ hp2U hmid.1, h1 p₁ hp1U 5 h5U hmid.2.1, h1 p₂ hp2U 5 h5U hmid.2.2.1⟩
  -- Helper: from bounds V(zNet_w(U, p₁)) ≤ G and V(zNet_w(U, p₂)) ≤ G with G < d^3 * b,
  -- get midpoint_zNet_bound for U!
  have hU_mid_bd : ∀ {G : V.ValueGroup}, G < d ^ 3 * b →
      V.valuation (CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5) ≤ G →
      V.valuation (CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ G →
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) ^ 2 * (b ^ 3 * d) ≤ G ∧
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) ^ 2 * (b ^ 3 * d) ≤ G ∧
      V.valuation (CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂) ^ 2 * (b ^ 3 * d) ≤ G := fun hGd h1 h2 =>
    midpoint_zNet_bound H.E H.hv hmid.1 hmid.2.1 hmid.2.2.1
      hu_U.1 hu_U.2.1 hu_U.2.2 (hw_sep p₁ hp1U p₂ hp2U hmid.1)
      (hw_sep p₁ hp1U 5 h5U hmid.2.1) (hw_sep p₂ hp2U 5 h5U hmid.2.2.1) hmid.2.2.2.1 hGd h1 h2
  -- Helper: if V(zNet_w(U, p₁)) ≤ b and V(zNet_w(U, p₂)) ≤ b, then V(zNet_z(U, x)) < a for all x ∈ U!
  have hU_zNet_lt_a_of_b :
      V.valuation (CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5) ≤ b →
      V.valuation (CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ b →
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) < a ∧
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) < a ∧
      V.valuation (CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂) < a := fun h1 h2 => by
    have hbd := hU_mid_bd (lt_mul_of_one_lt_left H.bp (one_lt_pow₀ hd1 (by decide : 3 ≠ 0))) h1 h2
    have hba : b < a ^ 2 * (b ^ 3 * d) := by
      have h1' : 1 < (a * b) ^ 2 * d :=
        (one_lt_pow₀ H.large (by decide : 2 ≠ 0)).trans_le (le_mul_of_one_le_right zero_le hd1.le)
      calc b < ((a * b) ^ 2 * d) * b := lt_mul_of_one_lt_left H.bp h1'
        _ = a ^ 2 * (b ^ 3 * d) := by rw [mul_pow, pow_succ b 2]; simp only [mul_comm, mul_left_comm]
    have hlt : ∀ r : V.ValueGroup, r ^ 2 * (b ^ 3 * d) ≤ b → r < a := fun r hr =>
      (pow_lt_pow_iff_left₀ zero_le H.ap.le (by decide : 2 ≠ 0)).mp
        (lt_of_mul_lt_mul_right (hr.trans_lt hba) (mul_pos (pow_pos H.bp 3) hdp).le)
    exact ⟨hlt _ hbd.1, hlt _ hbd.2.1, hlt _ hbd.2.2⟩
  -- Helper: if x ∈ U has V(zNet_z(U, x)) < a, V(force u z x B) < a, and V(w x - w J) = V(w x - w K_o) = b,
  -- then V(z x) < a!
  have hz_lt_of_no_match : ∀ x ∈ U,
      V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < a →
      V.valuation (force u z x B) < a →
      V.valuation (w x - w J) = b → V.valuation (w x - w K_o) = b →
      V.valuation (z x) < a := fun x hxU hU_lt hfB hwJ hwK => by
    have htot := H.E.left.2 x
    have hsum : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
      rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
    rw [← hsum, ← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU]
    have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
    apply V.valuation.map_add_lt
    · exact V.valuation.map_add_lt (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hfB) hU_lt
    · apply V.valuation.map_add_lt
      · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, V.valuation.map_sub_swap, B4.hz_gap_J hxC]
        have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hxC) hwJ
        exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
      · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, V.valuation.map_sub_swap, B4.hz_gap_K hxC]
        have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_K hxC) hwK
        exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
  -- Helper: when x ∈ C_z is the UNIQUE w-match of {J, K_o} (or neither matches x), bound
  -- V(m J * force u w x J + m K_o * force u w x K_o) ≤ b!
  have hJK_w_sum_le_b : ∀ x ∈ C_z,
      (∀ y ∈ C_z, y ≠ x → V.valuation (w x - w y) = b) →
      V.valuation (m (1 / 4) J * force u w x J + m (1 / 4) K_o * force u w x K_o) ≤ b := by
    intro x hxC hx_sep
    by_cases hwJK : V.valuation (w J - w K_o) = b
    · apply V.valuation.map_add_le
      · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V J x]
        by_cases hmx : V.valuation (w J - w x) = b
        · rw [force, map_mul, map_pow, hmx]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hxC) hmx) (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
        · have hlt : V.valuation (w J - w x) < b := (V.valuation.map_sub_le (gw J) (gw x)).lt_of_ne hmx
          have hoth : ∀ y ∈ C_z, y ≠ x → V.valuation (w J - w y) = b := fun y hy hyx => by
            rw [show w J - w y = (w J - w x) + (w x - w y) by ring]
            exact (V.valuation.map_add_eq_of_lt_right (hlt.trans_eq (hx_sep y hy hyx).symm)).trans (hx_sep y hy hyx)
          have hu := (B4.indep_link_le_one H gz gw hwJK hxC hoth).1
          have hJx : J ≠ x := fun e => B4.hJ_notC (e ▸ hxC)
          have hmul := force_w_mul_z_eq (V := V) H.E hJx; rw [B4.hz_gap_J hxC] at hmul
          exact ((vg_le_inv4 H.ap).mpr (hmul.symm ▸ hu)).trans (ainv_lt_b4 H).le
      · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V K_o x]
        by_cases hmx : V.valuation (w K_o - w x) = b
        · rw [force, map_mul, map_pow, hmx]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hxC) hmx) (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
        · have hlt : V.valuation (w K_o - w x) < b := (V.valuation.map_sub_le (gw K_o) (gw x)).lt_of_ne hmx
          have hoth : ∀ y ∈ C_z, y ≠ x → V.valuation (w K_o - w y) = b := fun y hy hyx => by
            rw [show w K_o - w y = (w K_o - w x) + (w x - w y) by ring]
            exact (V.valuation.map_add_eq_of_lt_right (hlt.trans_eq (hx_sep y hy hyx).symm)).trans (hx_sep y hy hyx)
          have hu := (B4.swap.indep_link_le_one H gz gw (by rwa [V.valuation.map_sub_swap]) hxC hoth).1
          have hKx : K_o ≠ x := fun e => B4.hK_notC (e ▸ hxC)
          have hmul := force_w_mul_z_eq (V := V) H.E hKx; rw [B4.hz_gap_K hxC] at hmul
          exact ((vg_le_inv4 H.ap).mpr (hmul.symm ▸ hu)).trans (ainv_lt_b4 H).le
    · -- Equal outsider W's (V(w J - w K_o) < b): if x matches them, sum J & K_o w-rows!
      have hwJK_lt : V.valuation (w J - w K_o) < b := (V.valuation.map_sub_le (gw J) (gw K_o)).lt_of_ne hwJK
      by_cases hmx : V.valuation (w J - w x) = b
      · have hmxK : V.valuation (w K_o - w x) = b := by
          rw [show w K_o - w x = (w J - w x) - (w J - w K_o) by ring]
          exact (V.valuation.map_sub_eq_of_lt_left (hwJK_lt.trans_eq hmx.symm)).trans hmx
        apply V.valuation.map_add_le
        · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V J x, force, map_mul, map_pow, hmx]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hxC) hmx) (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
        · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V K_o x, force, map_mul, map_pow, hmxK]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hxC) hmxK) (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
      · have hltJ : V.valuation (w J - w x) < b := (V.valuation.map_sub_le (gw J) (gw x)).lt_of_ne hmx
        have hltK : V.valuation (w K_o - w x) < b := by
          rw [show w K_o - w x = (w J - w x) - (w J - w K_o) by ring]; exact V.valuation.map_sub_lt hltJ hwJK_lt
        have hJ_row : ∑ l : I, m (1 / 4) l * force u w J l = w J := by
          rw [← H.E.right.2 J]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
        have hK_row : ∑ l : I, m (1 / 4) l * force u w K_o l = w K_o := by
          rw [← H.E.right.2 K_o]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
        rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, B4.hmJ, B4.hmK, one_mul, one_mul,
          ← Finset.add_sum_erase _ _ hxC] at hJ_row hK_row
        have hcancel : force u w J K_o + force u w K_o J = 0 := by
          unfold force; rw [H.E.symm K_o J]; ring
        have hflipJ : force u w x J = -force u w J x := by unfold force; rw [H.E.symm x J]; ring
        have hflipK : force u w x K_o = -force u w K_o x := by unfold force; rw [H.E.symm x K_o]; ring
        have hrew : m (1 / 4) x * (m (1 / 4) J * force u w x J + m (1 / 4) K_o * force u w x K_o) =
            -(w J + w K_o) + (∑ y ∈ C_z.erase x, m (1 / 4) y * force u w J y) +
            (∑ y ∈ C_z.erase x, m (1 / 4) y * force u w K_o y) := by
          have hJJ : force u w J J = 0 := by simp [force]
          have hKK : force u w K_o K_o = 0 := by simp [force]
          rw [B4.hmJ, B4.hmK, one_mul, one_mul, hflipJ, hflipK]
          linear_combination -hJ_row - hK_row + hcancel + hJJ + hKK
        have hval := congrArg V.valuation hrew
        rw [map_mul, mval H.hv H.hm, one_mul] at hval
        rw [hval]
        apply V.valuation.map_add_le (V.valuation.map_add_le (by rw [V.valuation.map_neg]; exact V.valuation.map_add_le (gw J) (gw K_o)) _) _
        · apply V.valuation.map_sum_le; intro y hy
          have ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
          have hwy : V.valuation (w J - w y) = b := by
            rw [show w J - w y = (w J - w x) + (w x - w y) by ring]
            exact (V.valuation.map_add_eq_of_lt_right (hltJ.trans_eq (hx_sep y hyC hyx).symm)).trans (hx_sep y hyC hyx)
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwy]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hyC) hwy) (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
        · apply V.valuation.map_sum_le; intro y hy
          have ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
          have hwy : V.valuation (w K_o - w y) = b := by
            rw [show w K_o - w y = (w K_o - w x) + (w x - w y) by ring]
            exact (V.valuation.map_add_eq_of_lt_right (hltK.trans_eq (hx_sep y hyC hyx).symm)).trans (hx_sep y hyC hyx)
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwy]
          exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hyC) hwy) (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
  -- Helper: from `V(zNet_z(U, x)) < a` for all `x ∈ U`, `V(force u z x B) < a` for all `x ∈ U`,
  -- and `V(z 5) = a`, pigeonhole gives a contradiction (3 w-separated labels in U, only 2 outsiders J, K_o)!
  have hU_pigeonhole :
      V.valuation (z 5) = a →
      (∀ x ∈ U, V.valuation (force u z x B) < a) →
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) < a →
      V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) < a →
      V.valuation (CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂) < a → False := by
    intro hz5 hfB hz1 hz2 hz5n
    have hneed : ∀ x ∈ U, V.valuation (w x - w J) < b ∨ V.valuation (w x - w K_o) < b := fun x hxU => by
      by_contra hnone; push Not at hnone
      have hwJ : V.valuation (w x - w J) = b := (V.valuation.map_sub_le (gw x) (gw J)).antisymm hnone.1
      have hwK : V.valuation (w x - w K_o) = b := (V.valuation.map_sub_le (gw x) (gw K_o)).antisymm hnone.2
      have hU_lt : V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < a := by
        have hx' : x ∈ ({p₁, p₂, 5} : Finset I) := hU_eq ▸ hxU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with hx | hx | hx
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
          rw [h]; exact hz5n
      have hzx : V.valuation (z x) = a := by
        have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
        rw [show z x = (z x - z 5) + z 5 by ring]
        exact (V.valuation.map_add_eq_of_lt_right ((B4.hC_close x hxC).trans_eq hz5.symm)).trans hz5
      exact (hz_lt_of_no_match x hxU hU_lt (hfB x hxU) hwJ hwK).ne hzx
    have huniq : ∀ O : I, ∀ x ∈ U, ∀ y ∈ U, V.valuation (w x - w O) < b → V.valuation (w y - w O) < b → x = y := by
      intro O x hx y hy h1 h2; by_contra hne
      have hlt : V.valuation (w x - w y) < b := by
        rw [show w x - w y = (w x - w O) - (w y - w O) by ring]; exact V.valuation.map_sub_lt h1 h2
      exact hlt.ne (hw_sep x hx y hy hne)
    rcases hneed p₁ hp1U with h1 | h1 <;> rcases hneed p₂ hp2U with h2 | h2 <;> rcases hneed 5 h5U with h5 | h5
    · exact hmid.1 (huniq J p₁ hp1U p₂ hp2U h1 h2)
    · exact hmid.1 (huniq J p₁ hp1U p₂ hp2U h1 h2)
    · exact hmid.2.1 (huniq J p₁ hp1U 5 h5U h1 h5)
    · exact hmid.2.2.1 (huniq K_o p₂ hp2U 5 h5U h2 h5)
    · exact hmid.2.2.1 (huniq J p₂ hp2U 5 h5U h2 h5)
    · exact hmid.2.1 (huniq K_o p₁ hp1U 5 h5U h1 h5)
    · exact hmid.1 (huniq K_o p₁ hp1U p₂ hp2U h1 h2)
    · exact hmid.1 (huniq K_o p₁ hp1U p₂ hp2U h1 h2)
  -- NOW SPLIT: Does B duplicate a W-value in U?
  by_cases hdup : ∃ E ∈ U, V.valuation (w B - w E) < b
  · -- Case 2B: B duplicates E ∈ U!
    obtain ⟨E, hEU, hwBE⟩ := hdup
    have hEC : E ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hEU
    have hBE : B ≠ E := fun e => hBU (e ▸ hEU)
    have hw_B_oth : ∀ x ∈ U, x ≠ E → V.valuation (w B - w x) = b := fun x hx hxE => by
      rw [show w B - w x = (w B - w E) + (w E - w x) by ring]
      exact (V.valuation.map_add_eq_of_lt_right (hwBE.trans_eq (hw_sep E hEU x hx hxE.symm).symm)).trans (hw_sep E hEU x hx hxE.symm)
    -- At B, force u w B E strictly dominates force u w B x for all x ∈ U \ {E}!
    have hBE_dom_w : ∀ x ∈ U, x ≠ E → V.valuation (u B x) < V.valuation (u B E) ∧
        V.valuation (force u w B x) < V.valuation (force u w B E) ∧
        V.valuation (force u z B x) < V.valuation (force u z B E) := fun x hx hxE => by
      have hBx : B ≠ x := fun e => hBU (e ▸ hx)
      have hmE := Cancellation.metric H.E V hBE; rw [hz_Bx E hEU] at hmE
      have hmx := Cancellation.metric H.E V hBx; rw [hz_Bx x hx, hw_B_oth x hx hxE] at hmx
      have hu_lt : V.valuation (u B x) < V.valuation (u B E) := by
        have hsq : V.valuation (u B x) ^ 2 < V.valuation (u B E) ^ 2 := by
          by_contra! hge
          have h1 : V.valuation (u B E) ^ 2 * s * V.valuation (w B - w E) < V.valuation (u B x) ^ 2 * s * b :=
            vg_le_lt4 (mul_le_mul_of_nonneg_right hge hsp.le) hwBE (mul_pos (pow_pos (Cancellation.inverse_pos H.E V hBx) 2) hsp)
          rw [hmE, hmx] at h1; exact lt_irrefl 1 h1
        exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
      have hfw : V.valuation (force u w B x) < V.valuation (force u w B E) := by
        have h1 := force_w_mul_z_eq (V := V) H.E hBx; rw [hz_Bx x hx] at h1
        have h2 := force_w_mul_z_eq (V := V) H.E hBE; rw [hz_Bx E hEU] at h2
        exact lt_of_mul_lt_mul_right (by rwa [h1, h2]) hsp.le
      have hfz : V.valuation (force u z B x) < V.valuation (force u z B E) := by
        have h1 := force_z_mul_w_eq (V := V) H.E hBx; rw [hw_B_oth x hx hxE] at h1
        have h2 := force_z_mul_w_eq (V := V) H.E hBE
        have hlt1 : V.valuation (force u z B x) * b < V.valuation (force u z B E) * V.valuation (w B - w E) := by
          rw [h1, h2]; exact hu_lt
        have hlt2 : V.valuation (force u z B E) * V.valuation (w B - w E) < V.valuation (force u z B E) * b :=
          mul_lt_mul_of_pos_left hwBE (by rw [force, map_mul, map_pow]; exact mul_pos (pow_pos (Cancellation.inverse_pos H.E V hBE) 3) (Cancellation.gap_pos H.E V hBE))
        exact lt_of_mul_lt_mul_right (hlt1.trans hlt2) H.bp.le
      exact ⟨hu_lt, hfw, hfz⟩
    -- Key helper: if V(w B - w E) ≤ (L^2 * a)⁻¹ with L > 0, then L^3 * a < V(force u z B E)!
    have hBE_z_big : ∀ {L : V.ValueGroup}, 0 < L → V.valuation (w B - w E) ≤ (L ^ 2 * a)⁻¹ →
        L ^ 3 * a < V.valuation (force u z B E) := fun {L} hLp hw_le => by
      have hmE := Cancellation.metric H.E V hBE; rw [hz_Bx E hEU] at hmE
      have hfz_mul := force_z_mul_w_eq (V := V) H.E hBE
      have hfz_sq : V.valuation (force u z B E) ^ 2 * (s * V.valuation (w B - w E) ^ 3) = 1 := by
        calc V.valuation (force u z B E) ^ 2 * (s * V.valuation (w B - w E) ^ 3)
            = (V.valuation (force u z B E) * V.valuation (w B - w E)) ^ 2 * s * V.valuation (w B - w E) := by
                rw [mul_pow, pow_succ (V.valuation (w B - w E)) 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
          _ = 1 := by rw [hfz_mul]; exact hmE
      have hlt_one : (L ^ 3 * a) ^ 2 * (s * V.valuation (w B - w E) ^ 3) < 1 := by
        have h1 : s * V.valuation (w B - w E) ^ 3 < a * ((L ^ 2 * a)⁻¹) ^ 3 :=
          vg_lt_le4 hs_lt (pow_le_pow_left₀ zero_le hw_le 3) (pow_pos (inv_pos.mpr (mul_pos (pow_pos hLp 2) H.ap)) 3)
        have hpos : 0 < (L ^ 3 * a) ^ 2 := pow_pos (mul_pos (pow_pos hLp 3) H.ap) 2
        calc (L ^ 3 * a) ^ 2 * (s * V.valuation (w B - w E) ^ 3)
            < (L ^ 3 * a) ^ 2 * (a * ((L ^ 2 * a)⁻¹) ^ 3) := mul_lt_mul_of_pos_left h1 hpos
          _ = 1 := by
                rw [mul_pow, inv_pow, mul_pow, ← pow_mul, ← pow_mul, show (3 : ℕ) * 2 = 6 by decide, mul_inv]
                have hA : (L ^ 6 * a ^ 3) * ((L ^ 6)⁻¹ * (a ^ 3)⁻¹) = 1 := by
                  rw [← mul_inv, mul_inv_cancel₀ (mul_pos (pow_pos hLp 6) (pow_pos H.ap 3)).ne']
                rw [← hA, pow_succ a 2]; simp only [mul_comm, mul_left_comm, mul_assoc]
      have hsq : (L ^ 3 * a) ^ 2 < V.valuation (force u z B E) ^ 2 :=
        lt_of_mul_lt_mul_right (hlt_one.trans_eq hfz_sq.symm)
          (mul_pos hsp (pow_pos (Cancellation.gap_pos H.E.swap V hBE) 3)).le
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
    -- Helper: if V(force u w B E) ≤ b, then b⁻¹ < s (so V(u B x) < 1 and V(force u z B x) < a for all x ∈ U \ {E})!
    have hs_gt_binv_of : V.valuation (force u w B E) ≤ b →
        b⁻¹ < s ∧ ∀ x ∈ U, x ≠ E → V.valuation (u B x) < 1 ∧ V.valuation (force u z B x) < a := by
      intro hfw_le
      have hmul := force_w_mul_z_eq (V := V) H.E hBE; rw [hz_Bx E hEU] at hmul
      have huBE_le : V.valuation (u B E) ≤ b * s := by rw [← hmul]; exact mul_le_mul_of_nonneg_right hfw_le hsp.le
      have hmE := Cancellation.metric H.E V hBE; rw [hz_Bx E hEU] at hmE
      have h1 : 1 < (b * s) ^ 3 := by
        calc (1 : V.ValueGroup) = V.valuation (u B E) ^ 2 * s * V.valuation (w B - w E) := hmE.symm
          _ < (b * s) ^ 2 * s * b := vg_le_lt4 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le huBE_le 2) hsp.le) hwBE (mul_pos (pow_pos (mul_pos H.bp hsp) 2) hsp)
          _ = (b * s) ^ 3 := by rw [pow_succ (b * s) 2]; simp only [mul_comm, mul_assoc]
      have hbs : 1 < b * s := by
        by_contra! hle; exact h1.not_ge (pow_le_one₀ zero_le hle)
      have hs_gt_b : b⁻¹ < s := lt_of_mul_lt_mul_left (by rwa [mul_inv_cancel₀ H.bp.ne']) H.bp.le
      refine ⟨hs_gt_b, fun x hx hxE => ?_⟩
      have hBx : B ≠ x := fun e => hBU (e ▸ hx)
      have hmx := Cancellation.metric H.E V hBx; rw [hz_Bx x hx, hw_B_oth x hx hxE] at hmx
      have hu_lt1 : V.valuation (u B x) < 1 := by
        by_contra! hge
        have h2 : 1 < V.valuation (u B x) ^ 2 * s * b := by
          calc (1 : V.ValueGroup) < b * s := hbs
            _ = 1 * s * b := by rw [one_mul, mul_comm]
            _ ≤ V.valuation (u B x) ^ 2 * s * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_le_pow₀ hge) hsp.le) H.bp.le
        rw [hmx] at h2; exact lt_irrefl 1 h2
      have hfz_lt : V.valuation (force u z B x) < a := by
        have hmulx := force_z_mul_w_eq (V := V) H.E hBx; rw [hw_B_oth x hx hxE] at hmulx
        have hle : V.valuation (force u z B x) ≤ b⁻¹ := by rw [vg_le_inv4 H.bp, hmulx]; exact hu_lt1.le
        exact hle.trans_lt (binv_lt_a4 H)
      exact ⟨hu_lt1, hfz_lt⟩
    -- NOW SPLIT BY C = 0 vs C ≠ 0!
    by_cases hC0 : V.valuation (z 5) < a
    · -- Case 2B-1: C = 0!
      have ⟨hzJ, hzK, hzsum, hwJ, hwK, hwJK⟩ := B4.zero_C_outsiders H gz gw hC0
      by_cases hwJB : V.valuation (w J - w B) = b
      · -- J, K_o do NOT match B (nor E) ⇒ match at most ONE x ∈ U \ {E} ⇒ single_w_neighbor_C0_kill!
        have hwJE : V.valuation (w J - w E) = b := by
          rw [show w J - w E = (w J - w B) + (w B - w E) by ring]
          exact (V.valuation.map_add_eq_of_lt_left (hwBE.trans_eq hwJB.symm)).trans hwJB
        by_cases hmatch : ∃ x ∈ U, V.valuation (w J - w x) < b
        · obtain ⟨x, hxU, hwx⟩ := hmatch
          have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
          have hxE : x ≠ E := fun e => (e ▸ hwx).ne hwJE
          exact B4.single_w_neighbor_C0_kill H gz gw hC0 hxC fun y hy hyx => by
            rw [hC_eq] at hy
            rcases Finset.mem_insert.mp hy with hyB | hyU
            · exact hyB ▸ hwJB
            · rw [show w J - w y = (w J - w x) + (w x - w y) by ring]
              exact (V.valuation.map_add_eq_of_lt_right (hwx.trans_eq (hw_sep x hxU y hyU hyx.symm).symm)).trans (hw_sep x hxU y hyU hyx.symm)
        · push Not at hmatch
          exact B4.single_w_neighbor_C0_kill H gz gw hC0 hBC fun y hy hyB => by
            rw [hC_eq] at hy
            rcases Finset.mem_insert.mp hy with h | hyU
            · exact (hyB h).elim
            · exact (V.valuation.map_sub_le (gw J) (gw y)).antisymm (hmatch y hyU)
      · -- J, K_o DO match B (and E): E ≠ 5 by w-centering, so {B, E, J, K_o} are all ordinary!
        have hwJB_lt : V.valuation (w J - w B) < b := (V.valuation.map_sub_le (gw J) (gw B)).lt_of_ne hwJB
        have hwJE_lt : V.valuation (w J - w E) < b := by
          rw [show w J - w E = (w J - w B) + (w B - w E) by ring]; exact V.valuation.map_add_lt hwJB_lt hwBE
        have hwKB_lt : V.valuation (w K_o - w B) < b := by
          rw [show w K_o - w B = (w J - w B) - (w J - w K_o) by ring]; exact V.valuation.map_sub_lt hwJB_lt hwJK
        have hwKE_lt : V.valuation (w K_o - w E) < b := by
          rw [show w K_o - w E = (w J - w E) - (w J - w K_o) by ring]; exact V.valuation.map_sub_lt hwJE_lt hwJK
        have hE5 : E ≠ 5 := by
          intro hE5; subst hE5
          have hw12 : V.valuation (w p₁ - w p₂) = b := hw_sep p₁ hp1U p₂ hp2U hmid.1
          have hw12_ne : w p₁ - w p₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12.symm)
          have hmid_w : V.valuation (w p₁ + w p₂ - 2 * w 5) < b := by
            have hrew : w p₁ + w p₂ - 2 * w 5 =
                2 * ((w p₁ - w 5) / (w p₁ - w p₂) - constC (1 / 2 : ℂ)) * (w p₁ - w p₂) := by
              have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by rw [← map_ofNat constC 2, ← map_mul]; norm_num
              field_simp [hw12_ne]; linear_combination (w p₁ - w p₂) * hhalf
            rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hw12]
            exact (mul_lt_mul_of_pos_right hmid.2.2.2.1 H.bp).trans_eq (one_mul b)
          have htot := H.E.right.1
          rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU, hU_eq,
            Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
            hmB, hmp1, hmp2, hm5, B4.hmJ, B4.hmK,
            one_mul, one_mul, one_mul, one_mul, one_mul] at htot
          have h21 : realK (21 / 4 : ℝ) = realK (1 / 4) + 5 := by
            have : (21 / 4 : ℝ) = 1 / 4 + 5 := by norm_num
            rw [this, map_add, map_ofNat]
          have hrew : realK (21 / 4 : ℝ) * w J =
              (w J - w B) + (w J - w K_o) + realK (9 / 4) * (w J - w 5) - (w p₁ + w p₂ - 2 * w 5) := by
            have h94 : realK (9 / 4 : ℝ) = realK (1 / 4) + 2 := by
              have : (9 / 4 : ℝ) = 1 / 4 + 2 := by norm_num
              rw [this, map_add, map_ofNat]
            rw [h21, h94]; linear_combination htot
          have hlt : V.valuation (realK (21 / 4 : ℝ) * w J) < b := by
            rw [hrew]
            exact V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_add_lt hwJB_lt hwJK)
              (by rw [map_mul, realK_val4 H.hv (by norm_num), one_mul]; exact hwJE_lt)) hmid_w
          rw [map_mul, realK_val4 H.hv (by norm_num), one_mul] at hlt
          exact hlt.ne hwJ
        -- Let L := max inverse among links incident to {J, K_o} inside {B, E, J, K_o}!
        set L : V.ValueGroup := max (V.valuation (u J K_o))
          (max (V.valuation (u J B)) (max (V.valuation (u J E)) (max (V.valuation (u K_o B)) (V.valuation (u K_o E)))))
        have hJK_le : V.valuation (u J K_o) ≤ L := le_max_left _ _
        have hJB_le : V.valuation (u J B) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
        have hJE_le : V.valuation (u J E) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hKB_le : V.valuation (u K_o B) ≤ L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hKE_le : V.valuation (u K_o E) ≤ L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hzJK : V.valuation (z J - z K_o) = a := by
          rw [show z J - z K_o = 2 * z J - (z J + z K_o) by ring]
          have h2 : V.valuation (2 * z J) = a := by rw [map_mul, val_two H.hv, one_mul, hzJ]
          exact (V.valuation.map_sub_eq_of_lt_left (hzsum.trans_eq h2.symm)).trans h2
        have hw_O_oth : ∀ O ∈ ({J, K_o} : Finset I), ∀ x ∈ U, x ≠ E → V.valuation (w O - w x) = b := fun O hO x hx hxE => by
          have hwOE : V.valuation (w O - w E) < b := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> assumption
          rw [show w O - w x = (w O - w E) + (w E - w x) by ring]
          exact (V.valuation.map_add_eq_of_lt_right (hwOE.trans_eq (hw_sep E hEU x hx hxE.symm).symm)).trans (hw_sep E hEU x hx hxE.symm)
        -- 1. 1 < L (else J's w-row gives V(w J) < b)!
        have hL_gt1 : 1 < L := by
          by_contra! hle
          have hwJ_lt : V.valuation (w J) < b := by
            rw [← H.E.right.2 J]; apply smallSum H.bp; intro l _
            by_cases hlJ : l = J
            · rw [hlJ]; simp [H.bp]
            rw [show m (1 / 4) l * u J l ^ 3 * (w J - w l) = m (1 / 4) l * force u w J l by unfold force; ring,
              map_mul, mval H.hv H.hm, one_mul]
            by_cases hlK : l = K_o
            · rw [hlK]; have hm := force_w_mul_z_eq (V := V) H.E B4.hJK; rw [hzJK] at hm
              exact ((vg_le_inv4 H.ap).mpr (hm.symm ▸ (hJK_le.trans hle))).trans_lt (ainv_lt_b4 H)
            by_cases hlB : l = B
            · rw [hlB]; have hJB : J ≠ B := fun e => B4.hJ_notC (e ▸ hBC)
              have hm := force_w_mul_z_eq (V := V) H.E hJB; rw [B4.hz_gap_J hBC] at hm
              exact ((vg_le_inv4 H.ap).mpr (hm.symm ▸ (hJB_le.trans hle))).trans_lt (ainv_lt_b4 H)
            by_cases hlE : l = E
            · rw [hlE]; have hJE : J ≠ E := fun e => B4.hJ_notC (e ▸ hEC)
              have hm := force_w_mul_z_eq (V := V) H.E hJE; rw [B4.hz_gap_J hEC] at hm
              exact ((vg_le_inv4 H.ap).mpr (hm.symm ▸ (hJE_le.trans hle))).trans_lt (ainv_lt_b4 H)
            have hlU : l ∈ U := by
              have hlC : l ∈ C_z := by
                by_contra hnot
                have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
              rw [hC_eq] at hlC; exact (Finset.mem_insert.mp hlC).resolve_left hlB
            have hwl := hw_O_oth J (by simp) l hlU hlE
            have hlC : l ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hlU
            rw [force, map_mul, map_pow, hwl]
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hlC) hwl) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)
          exact hwJ_lt.ne hwJ
        have hLp : 0 < L := zero_lt_one.trans hL_gt1
        -- 2. (L^2 * a)⁻¹ < V(w B - w E) (else force u z B E > L^3 * a dominates B's z-row)!
        have hwBE_gt : (L ^ 2 * a)⁻¹ < V.valuation (w B - w E) := by
          by_contra! hle
          have hbig := hBE_z_big hLp hle
          have hL3a_gt : a < L ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0))
          have hrem : V.valuation (m (1 / 4) E * force u z B E) < V.valuation (force u z B E) := by
            have htot := H.E.left.2 B
            have hsum : ∑ l : I, m (1 / 4) l * force u z B l = z B := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E)] at hsum
            rw [show m (1 / 4) E * force u z B E = z B - ∑ l ∈ Finset.univ.erase E, m (1 / 4) l * force u z B l by
              linear_combination hsum]
            apply V.valuation.map_sub_lt ((gz B).trans_lt (hL3a_gt.trans hbig))
            apply smallSum (H.ap.trans (hL3a_gt.trans hbig)); intro l hl
            have hlE : l ≠ E := (Finset.mem_erase.mp hl).1
            by_cases hlB : l = B
            · rw [hlB, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.ap.trans (hL3a_gt.trans hbig)
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlJ : l = J
            · rw [hlJ, force_flip H.E V J B, force, map_mul, map_pow, B4.hz_gap_J hBC]
              exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hJB_le 3) H.ap.le).trans_lt hbig
            by_cases hlK : l = K_o
            · rw [hlK, force_flip H.E V K_o B, force, map_mul, map_pow, B4.hz_gap_K hBC]
              exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hKB_le 3) H.ap.le).trans_lt hbig
            have hlU : l ∈ U := by
              have hlC : l ∈ C_z := by
                by_contra hnot
                have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
              rw [hC_eq] at hlC; exact (Finset.mem_insert.mp hlC).resolve_left hlB
            exact (hBE_dom_w l hlU hlE).2.2
          rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
        -- 3. Any O ∈ {J, K_o} can attain L with AT MOST ONE of B, E (since V(w B - w E) > (L^2 * a)⁻¹)!
        have hnot_both_BE : ∀ O ∈ ({J, K_o} : Finset I), ¬(V.valuation (u O B) = L ∧ V.valuation (u O E) = L) := by
          intro O hO ⟨h1, h2⟩
          have hOB : O ≠ B := fun e => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h | h <;> rw [h] at e <;> [exact B4.hJ_notC (e ▸ hBC); exact B4.hK_notC (e ▸ hBC)]
          have hOE : O ≠ E := fun e => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h | h <;> rw [h] at e <;> [exact B4.hJ_notC (e ▸ hEC); exact B4.hK_notC (e ▸ hEC)]
          have hzOB : V.valuation (z O - z B) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact B4.hz_gap_J hBC; exact B4.hz_gap_K hBC]
          have hzOE : V.valuation (z O - z E) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact B4.hz_gap_J hEC; exact B4.hz_gap_K hEC]
          have hm1 := Cancellation.metric H.E V hOB; rw [h1, hzOB] at hm1
          have hm2 := Cancellation.metric H.E V hOE; rw [h2, hzOE] at hm2
          have hw1 : V.valuation (w O - w B) ≤ (L ^ 2 * a)⁻¹ := (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr
            (by rw [mul_comm]; exact hm1.le)
          have hw2 : V.valuation (w O - w E) ≤ (L ^ 2 * a)⁻¹ := (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr
            (by rw [mul_comm]; exact hm2.le)
          have hle : V.valuation (w B - w E) ≤ (L ^ 2 * a)⁻¹ := by
            rw [show w B - w E = (w O - w E) - (w O - w B) by ring]; exact V.valuation.map_sub_le hw2 hw1
          exact hwBE_gt.not_ge hle
        -- 4. By O's z-row, any O ∈ {J, K_o} incident to an L-link MUST have ≥ 2 L-links,
        -- hence V(u J K_o) = L AND ∃ X ∈ {B, E}, V(u J X) = L ∧ V(u K_o X) = L!
        have hL3a_gt : a < L ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0))
        have hrow_O_cancel : ∀ (O O' : I), ({J, K_o} : Finset I) = {O, O'} →
            V.valuation (m (1 / 4) O' * force u z O O' + m (1 / 4) B * force u z O B + m (1 / 4) E * force u z O E) < L ^ 3 * a := by
          intro O O' hOO'
          have hOO'_ne : O ≠ O' := fun e => by
            have : ({J, K_o} : Finset I).card = 1 := by rw [hOO', e, Finset.pair_eq_singleton, Finset.card_singleton]
            rw [Finset.card_pair B4.hJK] at this; omega
          have hO_in : O ∈ ({J, K_o} : Finset I) := by rw [hOO']; simp
          have htot := H.E.left.2 O
          have hsum : ∑ l : I, m (1 / 4) l * force u z O l = z O := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl C_z, B4.hCc, hOO', Finset.sum_pair hOO'_ne,
            hC_eq, Finset.sum_insert hBU, ← Finset.add_sum_erase _ _ hEU] at hsum
          simp only [force, sub_self, mul_zero, zero_add] at hsum
          have hrew : m (1 / 4) O' * force u z O O' + m (1 / 4) B * force u z O B + m (1 / 4) E * force u z O E =
              z O - ∑ x ∈ U.erase E, m (1 / 4) x * force u z O x := by
            unfold force; linear_combination hsum
          rw [hrew]
          apply V.valuation.map_sub_lt ((gz O).trans_lt hL3a_gt)
          apply smallSum (H.ap.trans hL3a_gt); intro x hx
          have ⟨hxE, hxU⟩ := Finset.mem_erase.mp hx
          have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
          have hwl := hw_O_oth O hO_in x hxU hxE
          have hzl : V.valuation (z O - z x) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in
            rcases hO_in with h | h <;> rw [h] <;> [exact B4.hz_gap_J hxC; exact B4.hz_gap_K hxC]
          rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzl]
          exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hzl hwl) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)).trans hL3a_gt
        have h_force_L : ∀ (O : I), O ∈ ({J, K_o} : Finset I) →
            (V.valuation (u J K_o) = L ∨ V.valuation (u O B) = L ∨ V.valuation (u O E) = L) →
            V.valuation (u J K_o) = L ∧ (V.valuation (u O B) = L ∨ V.valuation (u O E) = L) := by
          intro O hO hhas
          obtain ⟨O', hOO'⟩ : ∃ O', ({J, K_o} : Finset I) = {O, O'} := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h | h <;> [exact ⟨K_o, by rw [h]⟩; exact ⟨J, by rw [h, Finset.pair_comm]⟩]
          have hhc := hrow_O_cancel O O' hOO'
          have huOO' : V.valuation (u O O') = V.valuation (u J K_o) := by
            have h1 : O ∈ ({J, K_o} : Finset I) := hO
            have h2 : O' ∈ ({J, K_o} : Finset I) := by rw [hOO']; simp
            have hne : O ≠ O' := fun e => by
              have : ({J, K_o} : Finset I).card = 1 := by rw [hOO', e, Finset.pair_eq_singleton, Finset.card_singleton]
              rw [Finset.card_pair B4.hJK] at this; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (hne rfl).elim
            · rfl
            · rw [H.E.symm]
            · exact (hne rfl).elim
          have hzOO' : V.valuation (z O - z O') = a := by
            have h1 : O ∈ ({J, K_o} : Finset I) := hO
            have h2 : O' ∈ ({J, K_o} : Finset I) := by rw [hOO']; simp
            have hne : O ≠ O' := fun e => by
              have : ({J, K_o} : Finset I).card = 1 := by rw [hOO', e, Finset.pair_eq_singleton, Finset.card_singleton]
              rw [Finset.card_pair B4.hJK] at this; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (hne rfl).elim
            · exact hzJK
            · rw [V.valuation.map_sub_swap]; exact hzJK
            · exact (hne rfl).elim
          have hzOB : V.valuation (z O - z B) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact B4.hz_gap_J hBC; exact B4.hz_gap_K hBC]
          have hzOE : V.valuation (z O - z E) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact B4.hz_gap_J hEC; exact B4.hz_gap_K hEC]
          have hOB_le : V.valuation (u O B) ≤ L := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact hJB_le; exact hKB_le]
          have hOE_le : V.valuation (u O E) ≤ L := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact hJE_le; exact hKE_le]
          -- By ultrametric, if exactly one of the 3 terms has valuation L^3 * a, sum has valuation L^3 * a, contradicting hhc!
          have hkill_one : ∀ (x y z_t : K), V.valuation x = L ^ 3 * a → V.valuation y < L ^ 3 * a →
              V.valuation z_t < L ^ 3 * a → V.valuation (x + y + z_t) < L ^ 3 * a → False := fun x y z_t hx hy hz hs => by
            have h1 : V.valuation (x + (y + z_t)) = L ^ 3 * a :=
              (V.valuation.map_add_eq_of_lt_left ((V.valuation.map_add_lt hy hz).trans_eq hx.symm)).trans hx
            rw [add_assoc] at hs; exact h1.symm.trans_lt hs |> lt_irrefl _
          have hf1 : V.valuation (m (1 / 4) O' * force u z O O') = V.valuation (u J K_o) ^ 3 * a := by
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, huOO', hzOO']
          have hf2 : V.valuation (m (1 / 4) B * force u z O B) = V.valuation (u O B) ^ 3 * a := by
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzOB]
          have hf3 : V.valuation (m (1 / 4) E * force u z O E) = V.valuation (u O E) ^ 3 * a := by
            rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzOE]
          have hnot_both := hnot_both_BE O hO
          rcases hhas with h1 | h2 | h3
          · refine ⟨h1, ?_⟩
            by_contra hnone; push Not at hnone
            exact hkill_one _ _ _ (by rw [hf1, h1])
              (by rw [hf2]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hOB_le.lt_of_ne hnone.1) zero_le (by decide : 3 ≠ 0)) H.ap)
              (by rw [hf3]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hOE_le.lt_of_ne hnone.2) zero_le (by decide : 3 ≠ 0)) H.ap)
              hhc
          · refine ⟨?_, .inl h2⟩
            by_contra hne
            have h3_lt : V.valuation (u O E) < L := hOE_le.lt_of_ne (fun h3 => hnot_both ⟨h2, h3⟩)
            exact hkill_one _ _ _ (by rw [hf2, h2])
              (by rw [hf1]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hJK_le.lt_of_ne hne) zero_le (by decide : 3 ≠ 0)) H.ap)
              (by rw [hf3]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h3_lt zero_le (by decide : 3 ≠ 0)) H.ap)
              (by rwa [show ∀ x y z_t : K, x + y + z_t = y + x + z_t by intros; ring] at hhc)
          · refine ⟨?_, .inr h3⟩
            by_contra hne
            have h2_lt : V.valuation (u O B) < L := hOB_le.lt_of_ne (fun h2 => hnot_both ⟨h2, h3⟩)
            exact hkill_one _ _ _ (by rw [hf3, h3])
              (by rw [hf1]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hJK_le.lt_of_ne hne) zero_le (by decide : 3 ≠ 0)) H.ap)
              (by rw [hf2]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h2_lt zero_le (by decide : 3 ≠ 0)) H.ap)
              (by rwa [show ∀ x y z_t : K, x + y + z_t = z_t + x + y by intros; ring] at hhc)
        -- Find an L-link!
        have hex_L : V.valuation (u J K_o) = L ∧ ∃ X ∈ ({B, E} : Finset I), V.valuation (u J X) = L ∧ V.valuation (u K_o X) = L := by
          have huJK_eq : V.valuation (u J K_o) = L := by
            rcases le_max_iff.mp (le_rfl : L ≤ L) with h1 | hrest
            · exact hJK_le.antisymm h1
            · rcases le_max_iff.mp hrest with h2 | hrest2
              · exact (h_force_L J (by simp) (.inr (.inl (hJB_le.antisymm h2)))).1
              · rcases le_max_iff.mp hrest2 with h3 | hrest3
                · exact (h_force_L J (by simp) (.inr (.inr (hJE_le.antisymm h3)))).1
                · rcases le_max_iff.mp hrest3 with h4 | h5
                  · exact (h_force_L K_o (by simp) (.inr (.inl (hKB_le.antisymm h4)))).1
                  · exact (h_force_L K_o (by simp) (.inr (.inr (hKE_le.antisymm h5)))).1
          have hJX := (h_force_L J (by simp) (.inl huJK_eq)).2
          have hmJK := Cancellation.metric H.E V B4.hJK; rw [huJK_eq, hzJK] at hmJK
          have hwJK_le : V.valuation (w J - w K_o) ≤ (L ^ 2 * a)⁻¹ :=
            (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr (by rw [mul_comm]; exact hmJK.le)
          refine ⟨huJK_eq, ?_⟩
          rcases hJX with hJB | hJE
          · refine ⟨B, by simp, hJB, ?_⟩
            have hJB_ne : J ≠ B := fun e => B4.hJ_notC (e ▸ hBC)
            have hKB_ne : K_o ≠ B := fun e => B4.hK_notC (e ▸ hBC)
            have hmJB := Cancellation.metric H.E V hJB_ne; rw [hJB, B4.hz_gap_J hBC] at hmJB
            have hwJB_le : V.valuation (w J - w B) ≤ (L ^ 2 * a)⁻¹ :=
              (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr (by rw [mul_comm]; exact hmJB.le)
            have hwKB_le : V.valuation (w K_o - w B) ≤ (L ^ 2 * a)⁻¹ := by
              rw [show w K_o - w B = (w J - w B) - (w J - w K_o) by ring]; exact V.valuation.map_sub_le hwJB_le hwJK_le
            have hmKB := Cancellation.metric H.E V hKB_ne; rw [B4.hz_gap_K hBC] at hmKB
            have hge : L ≤ V.valuation (u K_o B) := by
              have hsq : L ^ 2 ≤ V.valuation (u K_o B) ^ 2 := by
                by_contra! hlt
                have h1 : V.valuation (u K_o B) ^ 2 * a * V.valuation (w K_o - w B) < L ^ 2 * a * (L ^ 2 * a)⁻¹ :=
                  vg_lt_le4 (mul_lt_mul_of_pos_right hlt H.ap) hwKB_le (inv_pos.mpr (mul_pos (pow_pos hLp 2) H.ap))
                rw [hmKB, mul_inv_cancel₀ (mul_pos (pow_pos hLp 2) H.ap).ne'] at h1; exact lt_irrefl 1 h1
              exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
            exact le_antisymm hKB_le hge
          · refine ⟨E, by simp, hJE, ?_⟩
            have hJE_ne : J ≠ E := fun e => B4.hJ_notC (e ▸ hEC)
            have hKE_ne : K_o ≠ E := fun e => B4.hK_notC (e ▸ hEC)
            have hmJE := Cancellation.metric H.E V hJE_ne; rw [hJE, B4.hz_gap_J hEC] at hmJE
            have hwJE_le : V.valuation (w J - w E) ≤ (L ^ 2 * a)⁻¹ :=
              (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr (by rw [mul_comm]; exact hmJE.le)
            have hwKE_le : V.valuation (w K_o - w E) ≤ (L ^ 2 * a)⁻¹ := by
              rw [show w K_o - w E = (w J - w E) - (w J - w K_o) by ring]; exact V.valuation.map_sub_le hwJE_le hwJK_le
            have hmKE := Cancellation.metric H.E V hKE_ne; rw [B4.hz_gap_K hEC] at hmKE
            have hge : L ≤ V.valuation (u K_o E) := by
              have hsq : L ^ 2 ≤ V.valuation (u K_o E) ^ 2 := by
                by_contra! hlt
                have h1 : V.valuation (u K_o E) ^ 2 * a * V.valuation (w K_o - w E) < L ^ 2 * a * (L ^ 2 * a)⁻¹ :=
                  vg_lt_le4 (mul_lt_mul_of_pos_right hlt H.ap) hwKE_le (inv_pos.mpr (mul_pos (pow_pos hLp 2) H.ap))
                rw [hmKE, mul_inv_cancel₀ (mul_pos (pow_pos hLp 2) H.ap).ne'] at h1; exact lt_irrefl 1 h1
              exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
            exact le_antisymm hKE_le hge
        obtain ⟨huJK_eq, X, hX_in, huJX, huKX⟩ := hex_L
        -- {J, K_o, X} is an ordinary collinear CancellingTriple in z → impossible by quarter_noncancel_or_midpoint!
        have hX5 : X ≠ 5 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in; rcases hX_in with rfl | rfl <;> assumption
        have hXC : X ∈ C_z := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in; rcases hX_in with rfl | rfl <;> assumption
        have hJX_ne : J ≠ X := fun e => B4.hJ_notC (e ▸ hXC)
        have hKX_ne : K_o ≠ X := fun e => B4.hK_notC (e ▸ hXC)
        have hcancel_O : ∀ (O O' : I), ({J, K_o} : Finset I) = {O, O'} →
            V.valuation (m (1 / 4) O' * force u z O O' + m (1 / 4) X * force u z O X) < L ^ 3 * a := by
          intro O O' hOO'
          have hO_in : O ∈ ({J, K_o} : Finset I) := by rw [hOO']; simp
          have hhc := hrow_O_cancel O O' hOO'
          have hX_in' : X ∈ ({B, E} : Finset I) := hX_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in'
          rcases hX_in' with hXB | hXE
          · rw [hXB]
            have huOE_lt : V.valuation (u O E) < L := by
              have hOE_le : V.valuation (u O E) ≤ L := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in; rcases hO_in with h | h <;> rw [h] <;> [exact hJE_le; exact hKE_le]
              have hOB_eq : V.valuation (u O B) = L := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in; rcases hO_in with h | h <;> rw [h, ← hXB] <;> assumption
              exact hOE_le.lt_of_ne fun h => hnot_both_BE O hO_in ⟨hOB_eq, h⟩
            have hfE_lt : V.valuation (m (1 / 4) E * force u z O E) < L ^ 3 * a := by
              have hzOE : V.valuation (z O - z E) = a := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in; rcases hO_in with h | h <;> rw [h] <;> [exact B4.hz_gap_J hEC; exact B4.hz_gap_K hEC]
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzOE]
              exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ huOE_lt zero_le (by decide : 3 ≠ 0)) H.ap
            rw [show m (1 / 4) O' * force u z O O' + m (1 / 4) B * force u z O B =
                (m (1 / 4) O' * force u z O O' + m (1 / 4) B * force u z O B + m (1 / 4) E * force u z O E) -
                m (1 / 4) E * force u z O E by ring]
            exact V.valuation.map_sub_lt hhc hfE_lt
          · rw [hXE]
            have huOB_lt : V.valuation (u O B) < L := by
              have hOB_le : V.valuation (u O B) ≤ L := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in; rcases hO_in with h | h <;> rw [h] <;> [exact hJB_le; exact hKB_le]
              have hOE_eq : V.valuation (u O E) = L := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in; rcases hO_in with h | h <;> rw [h, ← hXE] <;> assumption
              exact hOB_le.lt_of_ne fun h => hnot_both_BE O hO_in ⟨h, hOE_eq⟩
            have hfB_lt : V.valuation (m (1 / 4) B * force u z O B) < L ^ 3 * a := by
              have hzOB : V.valuation (z O - z B) = a := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hO_in; rcases hO_in with h | h <;> rw [h] <;> [exact B4.hz_gap_J hBC; exact B4.hz_gap_K hBC]
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hzOB]
              exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ huOB_lt zero_le (by decide : 3 ≠ 0)) H.ap
            rw [show m (1 / 4) O' * force u z O O' + m (1 / 4) E * force u z O E =
                (m (1 / 4) O' * force u z O O' + m (1 / 4) B * force u z O B + m (1 / 4) E * force u z O E) -
                m (1 / 4) B * force u z O B by ring]
            exact V.valuation.map_sub_lt hhc hfB_lt
        have hT : CancellingTriple (1 / 4) c V u w z J K_o X :=
          ⟨H.hm, H.hv, H.E.swap, B4.hJK, hJX_ne, hKX_ne,
           by rw [force, map_mul, map_pow, huJK_eq, hzJK, force, map_mul, map_pow, huJX, B4.hz_gap_J hXC, max_self]
              exact hcancel_O J K_o rfl,
           by have hf1 : V.valuation (force u z K_o X) = L ^ 3 * a := by
                rw [force, map_mul, map_pow, huKX, B4.hz_gap_K hXC]
              have hf2 : V.valuation (force u z K_o J) = L ^ 3 * a := by
                rw [← force_flip H.E V K_o J, force, map_mul, map_pow, huJK_eq, hzJK]
              rw [hf1, hf2, max_self]
              have hc := hcancel_O K_o J (by rw [Finset.pair_comm]); rwa [add_comm] at hc⟩
        have hzX_lt : V.valuation (z X) < a := by
          rw [show z X = (z X - z 5) + z 5 by ring]; exact V.valuation.map_add_lt (B4.hC_close X hXC) hC0
        have hL_ratio1 : Lead V ((z K_o - z X) / (z X - z J)) 1 := by
          have hzXJ : V.valuation (z X - z J) = a := by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hXC
          have hzXJ_ne : z X - z J ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzXJ.symm)
          change V.valuation ((z K_o - z X) / (z X - z J) - constC 1) < 1
          rw [map_one, show (z K_o - z X) / (z X - z J) - 1 = ((z J + z K_o) - 2 * z X) / (z X - z J) by
            field_simp [hzXJ_ne]; ring, V.valuation.map_div, hzXJ, div_lt_one₀ H.ap]
          exact V.valuation.map_sub_lt hzsum (by rw [map_mul, val_two H.hv, one_mul]; exact hzX_lt)
        rcases hT.quarter_noncancel_or_midpoint with ⟨_, v₀, hLv₀, hv₀_im, _⟩ | ⟨x₁, x₂, hTeq, _⟩
        · have h1 := Lead.unique hLv₀ hL_ratio1 H.hv
          rw [h1] at hv₀_im; exact hv₀_im Complex.one_im
        · have h5_in : (5 : I) ∈ ({J, K_o, X} : Finset I) := hTeq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5_in
          rcases h5_in with h | h | h
          · exact B4.hJ5 h.symm
          · exact B4.hK5 h.symm
          · exact hX5 h.symm
    · -- Case 2B-2: C ≠ 0 (V(z 5) = a)!
      have hz5 : V.valuation (z 5) = a := (gz 5).antisymm (not_lt.mp hC0)
      by_cases hwJK : V.valuation (w J - w K_o) = b
      · -- Subcase 2B-2a: C ≠ 0 and distinct outsider W's (V(w J - w K_o) = b)!
        -- Helper: for any outsider O matching B & E (so not matching U \ {E}), V(u O B) ≤ 1 ∧ V(u O E) ≤ 1!
        have hOB_OE_le1 : ∀ (O O' : I), K4Basic c u z w V a b C_z O O' →
            V.valuation (w O - w O') = b → V.valuation (w O - w B) < b →
            V.valuation (u O B) ≤ 1 ∧ V.valuation (u O E) ≤ 1 := by
          intro O O' B4' hwOO' hwOB
          have hwOE : V.valuation (w O - w E) < b := by
            rw [show w O - w E = (w O - w B) + (w B - w E) by ring]; exact V.valuation.map_add_lt hwOB hwBE
          have hwO_oth : ∀ x ∈ U, x ≠ E → V.valuation (w O - w x) = b := fun x hx hxE => by
            rw [show w O - w x = (w O - w E) + (w E - w x) by ring]
            exact (V.valuation.map_add_eq_of_lt_right (hwOE.trans_eq (hw_sep E hEU x hx hxE.symm).symm)).trans (hw_sep E hEU x hx hxE.symm)
          have hwO'_B : V.valuation (w O' - w B) = b := by
            rw [show w O' - w B = (w O - w B) - (w O - w O') by ring]
            exact (V.valuation.map_sub_eq_of_lt_right (hwOB.trans_eq hwOO'.symm)).trans hwOO'
          by_contra hnot
          push Not at hnot
          set L : V.ValueGroup := max (V.valuation (u O B)) (V.valuation (u O E))
          have hL_gt1 : 1 < L := by
            by_cases h1 : 1 < V.valuation (u O B)
            · exact h1.trans_le (le_max_left _ _)
            · exact (hnot (not_lt.mp h1)).trans_le (le_max_right _ _)
          have hLp : 0 < L := zero_lt_one.trans hL_gt1
          have hL3a_gt : a < L ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0))
          -- First: V(u O B) = V(u O E) = L (else unique peak L^3 * a in O's z-row forces u O O' = L^3 * a * b,
          -- dominating O's w-row!)
          have heq_L : V.valuation (u O B) = L ∧ V.valuation (u O E) = L := by
            have hkill_asym : ∀ (X Y : I), ({B, E} : Finset I) = {X, Y} →
                V.valuation (u O X) = L → V.valuation (u O Y) < L → False := by
              intro X Y hXY huX huY
              have hX_in : X ∈ ({B, E} : Finset I) := by rw [hXY]; simp
              have hY_in : Y ∈ ({B, E} : Finset I) := by rw [hXY]; simp
              have hXC : X ∈ C_z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in; rcases hX_in with rfl | rfl <;> assumption
              have hYC : Y ∈ C_z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hY_in; rcases hY_in with rfl | rfl <;> assumption
              have hXY_ne : X ≠ Y := fun e => by
                have : ({B, E} : Finset I).card = 1 := by rw [hXY, e, Finset.pair_eq_singleton, Finset.card_singleton]
                rw [Finset.card_pair hBE] at this; omega
              have hOX : O ≠ X := fun e => B4'.hJ_notC (e ▸ hXC)
              have hOY : O ≠ Y := fun e => B4'.hJ_notC (e ▸ hYC)
              have hfzX : V.valuation (force u z O X) = L ^ 3 * a := by
                rw [force, map_mul, map_pow, huX, B4'.hz_gap_J hXC]
              have hfzO' : V.valuation (force u z O O') = L ^ 3 * a := by
                have htot := H.E.left.2 O
                have hsum : ∑ l : I, m (1 / 4) l * force u z O l = z O := by
                  rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                have hsplit : m (1 / 4) X * force u z O X + m (1 / 4) O' * force u z O O' =
                    z O - m (1 / 4) Y * force u z O Y - ∑ x ∈ U.erase E, m (1 / 4) x * force u z O x := by
                  rw [← Finset.sum_add_sum_compl C_z, B4'.hCc, Finset.sum_pair B4'.hJK,
                    hC_eq, Finset.sum_insert hBU, ← Finset.add_sum_erase _ _ hEU] at hsum
                  simp only [force, sub_self, mul_zero, zero_add] at hsum
                  have hBE_XY : m (1 / 4) B * force u z O B + m (1 / 4) E * force u z O E =
                      m (1 / 4) X * force u z O X + m (1 / 4) Y * force u z O Y := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in hY_in
                    rcases hX_in with rfl | rfl <;> rcases hY_in with rfl | rfl
                    · exact (hXY_ne rfl).elim
                    · rfl
                    · ring
                    · exact (hXY_ne rfl).elim
                  unfold force at hBE_XY ⊢; linear_combination hsum - hBE_XY
                have hrem : V.valuation (m (1 / 4) X * force u z O X + m (1 / 4) O' * force u z O O') < L ^ 3 * a := by
                  rw [hsplit]
                  apply V.valuation.map_sub_lt (V.valuation.map_sub_lt ((gz O).trans_lt hL3a_gt) _) _
                  · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B4'.hz_gap_J hYC]
                    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ huY zero_le (by decide : 3 ≠ 0)) H.ap
                  · apply smallSum (H.ap.trans hL3a_gt); intro x hx
                    have ⟨hxE, hxU⟩ := Finset.mem_erase.mp hx
                    have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
                    rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, B4'.hz_gap_J hxC]
                    exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4'.hz_gap_J hxC) (hwO_oth x hxU hxE)) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)).trans hL3a_gt
                by_contra hne
                rcases lt_or_gt_of_ne hne with lt | gt
                · have heq := V.valuation.map_add_eq_of_lt_left
                    (x := m (1 / 4) X * force u z O X) (y := m (1 / 4) O' * force u z O O')
                    (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, hfzX]; exact lt)
                  rw [heq, map_mul, mval H.hv H.hm, one_mul, hfzX] at hrem; exact lt_irrefl _ hrem
                · have heq := V.valuation.map_add_eq_of_lt_right
                    (x := m (1 / 4) X * force u z O X) (y := m (1 / 4) O' * force u z O O')
                    (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, hfzX]; exact gt)
                  rw [heq, map_mul, mval H.hv H.hm, one_mul] at hrem; exact gt.not_gt hrem
              have huOO' : V.valuation (u O O') = L ^ 3 * a * b := by
                have hmul := force_z_mul_w_eq (V := V) H.E B4'.hJK
                rw [hwOO', hfzO'] at hmul; exact hmul.symm
              have huOO'_gt1 : 1 < V.valuation (u O O') := by
                rw [huOO', mul_assoc]
                exact (one_lt_pow₀ hL_gt1 (by decide : 3 ≠ 0)).trans (lt_mul_of_one_lt_right (pow_pos hLp 3) H.large)
              have hfwO' : V.valuation (force u w O O') = V.valuation (u O O') ^ 3 * b := by
                rw [force, map_mul, map_pow, hwOO']
              have hfwO'_gt_b : b < V.valuation (force u w O O') := by
                rw [hfwO']; exact lt_mul_of_one_lt_left H.bp (one_lt_pow₀ huOO'_gt1 (by decide : 3 ≠ 0))
              have hLa_lt : L / a < V.valuation (force u w O O') := by
                rw [div_lt_iff₀ H.ap, hfwO', huOO']
                have hu9 : L < L ^ 9 := by
                  calc L = L ^ 1 := (pow_one L).symm
                    _ < L ^ 9 := pow_lt_pow_right₀ hL_gt1 (by decide : 1 < 9)
                have hab4 : 1 < (a * b) ^ 4 := one_lt_pow₀ H.large (by decide : 4 ≠ 0)
                calc L < L ^ 9 := hu9
                  _ < L ^ 9 * (a * b) ^ 4 := lt_mul_of_one_lt_right (pow_pos hLp 9) hab4
                  _ = (L ^ 3 * a * b) ^ 3 * b * a := by
                        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show (3 : ℕ) * 3 = 9 by decide, pow_succ a 3, pow_succ b 3]
                        simp only [mul_comm, mul_left_comm, mul_assoc]
              have hrem_w : V.valuation (m (1 / 4) O' * force u w O O') < V.valuation (force u w O O') := by
                have htot := H.E.right.2 O
                have hsum : ∑ l : I, m (1 / 4) l * force u w O l = w O := by
                  rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ O')] at hsum
                rw [show m (1 / 4) O' * force u w O O' = w O - ∑ l ∈ Finset.univ.erase O', m (1 / 4) l * force u w O l by
                  linear_combination hsum]
                apply V.valuation.map_sub_lt ((gw O).trans_lt hfwO'_gt_b)
                apply smallSum (H.bp.trans hfwO'_gt_b); intro l hl
                have hlO' : l ≠ O' := (Finset.mem_erase.mp hl).1
                by_cases hlO : l = O
                · rw [hlO, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hfwO'_gt_b
                rw [map_mul, mval H.hv H.hm, one_mul]
                by_cases hlX : l = X
                · rw [hlX]; have hmul := force_w_mul_z_eq (V := V) H.E hOX; rw [B4'.hz_gap_J hXC, huX] at hmul
                  have hle : V.valuation (force u w O X) ≤ L / a := by rw [le_div_iff₀ H.ap, hmul]
                  exact hle.trans_lt hLa_lt
                by_cases hlY : l = Y
                · rw [hlY]; have hmul := force_w_mul_z_eq (V := V) H.E hOY; rw [B4'.hz_gap_J hYC] at hmul
                  have hle : V.valuation (force u w O Y) ≤ L / a := by rw [le_div_iff₀ H.ap, hmul]; exact huY.le
                  exact hle.trans_lt hLa_lt
                have hlU : l ∈ U ∧ l ≠ E := by
                  have hlC : l ∈ C_z := by
                    by_contra hnot
                    have hmem : l ∈ ({O, O'} : Finset I) := B4'.hCc ▸ Finset.mem_compl.mpr hnot
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlO hlO'
                  have hl_notBE : l ∉ ({B, E} : Finset I) := by rw [hXY]; simp [hlX, hlY]
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl_notBE
                  rw [hC_eq] at hlC; exact ⟨(Finset.mem_insert.mp hlC).resolve_left hl_notBE.1, hl_notBE.2⟩
                have hlC : l ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hlU.1
                rw [force, map_mul, map_pow, hwO_oth l hlU.1 hlU.2]
                exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4'.hz_gap_J hlC) (hwO_oth l hlU.1 hlU.2)) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)).trans hfwO'_gt_b
              rw [map_mul, mval H.hv H.hm, one_mul] at hrem_w; exact lt_irrefl _ hrem_w
            rcases lt_trichotomy (V.valuation (u O B)) (V.valuation (u O E)) with lt | eq | gt
            · exact (hkill_asym E B (by rw [Finset.pair_comm]) (max_eq_right lt.le).symm (lt.trans_eq (max_eq_right lt.le).symm)).elim
            · exact ⟨by dsimp only [L]; rw [eq, max_self], by dsimp only [L]; rw [eq, max_self]⟩
            · exact (hkill_asym B E rfl (max_eq_left gt.le).symm (gt.trans_eq (max_eq_left gt.le).symm)).elim
          -- Since V(u O B) = V(u O E) = L, V(w B - w E) ≤ (L^2 * a)⁻¹, so force u z B E > L^3 * a dominates B's z-row!
          have hOB : O ≠ B := fun e => B4'.hJ_notC (e ▸ hBC)
          have hOE : O ≠ E := fun e => B4'.hJ_notC (e ▸ hEC)
          have hm1 := Cancellation.metric H.E V hOB; rw [heq_L.1, B4'.hz_gap_J hBC] at hm1
          have hm2 := Cancellation.metric H.E V hOE; rw [heq_L.2, B4'.hz_gap_J hEC] at hm2
          have hw1 : V.valuation (w O - w B) ≤ (L ^ 2 * a)⁻¹ :=
            (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr (by rw [mul_comm]; exact hm1.le)
          have hw2 : V.valuation (w O - w E) ≤ (L ^ 2 * a)⁻¹ :=
            (vg_le_inv4 (mul_pos (pow_pos hLp 2) H.ap)).mpr (by rw [mul_comm]; exact hm2.le)
          have hwBE_le : V.valuation (w B - w E) ≤ (L ^ 2 * a)⁻¹ := by
            rw [show w B - w E = (w O - w E) - (w O - w B) by ring]; exact V.valuation.map_sub_le hw2 hw1
          have hbig := hBE_z_big hLp hwBE_le
          have hrem : V.valuation (m (1 / 4) E * force u z B E) < V.valuation (force u z B E) := by
            have htot := H.E.left.2 B
            have hsum : ∑ l : I, m (1 / 4) l * force u z B l = z B := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E)] at hsum
            rw [show m (1 / 4) E * force u z B E = z B - ∑ l ∈ Finset.univ.erase E, m (1 / 4) l * force u z B l by
              linear_combination hsum]
            apply V.valuation.map_sub_lt ((gz B).trans_lt (hL3a_gt.trans hbig))
            apply smallSum (H.ap.trans (hL3a_gt.trans hbig)); intro l hl
            have hlE : l ≠ E := (Finset.mem_erase.mp hl).1
            by_cases hlB : l = B
            · rw [hlB, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.ap.trans (hL3a_gt.trans hbig)
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlO : l = O
            · rw [hlO, force_flip H.E V O B, force, map_mul, map_pow, heq_L.1, B4'.hz_gap_J hBC]; exact hbig
            by_cases hlO' : l = O'
            · rw [hlO', force_flip H.E V O' B, force, map_mul, map_pow, B4'.hz_gap_K hBC]
              exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4'.hz_gap_K hBC) hwO'_B) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)).trans (hL3a_gt.trans hbig)
            have hlU : l ∈ U := by
              have hlC : l ∈ C_z := by
                by_contra hnot
                have hmem : l ∈ ({O, O'} : Finset I) := B4'.hCc ▸ Finset.mem_compl.mpr hnot
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlO hlO'
              rw [hC_eq] at hlC; exact (Finset.mem_insert.mp hlC).resolve_left hlB
            exact (hBE_dom_w l hlU hlE).2.2
          rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
        -- Therefore ALL exterior w-forces on B and E from {J, K_o} are < b!
        have hBE_ext_w_lt : ∀ X ∈ ({B, E} : Finset I), ∀ O ∈ ({J, K_o} : Finset I), V.valuation (force u w X O) < b := by
          intro X hX O hO
          have hXC : X ∈ C_z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
          have hXO : O ≠ X := fun e => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with h | h <;> rw [h] at e <;> [exact B4.hJ_notC (e ▸ hXC); exact B4.hK_notC (e ▸ hXC)]
          rw [force_flip H.E.swap V O X]
          have hOX_z : V.valuation (z O - z X) = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rcases hO with h | h <;> rw [h] <;> [exact B4.hz_gap_J hXC; exact B4.hz_gap_K hXC]
          by_cases hwOB : V.valuation (w O - w B) < b
          · have hu : V.valuation (u O X) ≤ 1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hO hX
              rcases hO with hO_eq | hO_eq
              · rw [hO_eq] at hwOB ⊢
                have h := hOB_OE_le1 J K_o B4 hwJK hwOB
                rcases hX with hX_eq | hX_eq <;> rw [hX_eq] <;> [exact h.1; exact h.2]
              · rw [hO_eq] at hwOB ⊢
                have h := hOB_OE_le1 K_o J B4.swap (by rwa [V.valuation.map_sub_swap]) hwOB
                rcases hX with hX_eq | hX_eq <;> rw [hX_eq] <;> [exact h.1; exact h.2]
            have hmul := force_w_mul_z_eq (V := V) H.E hXO; rw [hOX_z] at hmul
            exact ((vg_le_inv4 H.ap).mpr (hmul.symm ▸ hu)).trans_lt (ainv_lt_b4 H)
          · have hwOB_b : V.valuation (w O - w B) = b := (V.valuation.map_sub_le (gw O) (gw B)).antisymm (not_lt.mp hwOB)
            have hwOX_b : V.valuation (w O - w X) = b := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with hX_eq | hX_eq
              · rw [hX_eq]; exact hwOB_b
              · rw [hX_eq, show w O - w E = (w O - w B) + (w B - w E) by ring]
                exact (V.valuation.map_add_eq_of_lt_left (hwBE.trans_eq hwOB_b.symm)).trans hwOB_b
            rw [force, map_mul, map_pow, hwOX_b]
            exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hOX_z hwOX_b) (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)
        -- From B's w-row (since force u w B E dominates U \ {E}): V(force u w B E) ≤ b!
        have hfwBE_le : V.valuation (force u w B E) ≤ b := by
          by_contra! hgt
          have hrem : V.valuation (m (1 / 4) E * force u w B E) < V.valuation (force u w B E) := by
            have htot := H.E.right.2 B
            have hsum : ∑ l : I, m (1 / 4) l * force u w B l = w B := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E)] at hsum
            rw [show m (1 / 4) E * force u w B E = w B - ∑ l ∈ Finset.univ.erase E, m (1 / 4) l * force u w B l by
              linear_combination hsum]
            apply V.valuation.map_sub_lt ((gw B).trans_lt hgt)
            apply smallSum (H.bp.trans hgt); intro l hl
            have hlE : l ≠ E := (Finset.mem_erase.mp hl).1
            by_cases hlB : l = B
            · rw [hlB, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hgt
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases hlJ : l = J
            · exact (hlJ ▸ hBE_ext_w_lt B (by simp) J (by simp)).trans hgt
            by_cases hlK : l = K_o
            · exact (hlK ▸ hBE_ext_w_lt B (by simp) K_o (by simp)).trans hgt
            have hlU : l ∈ U := by
              have hlC : l ∈ C_z := by
                by_contra hnot
                have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
              rw [hC_eq] at hlC; exact (Finset.mem_insert.mp hlC).resolve_left hlB
            exact (hBE_dom_w l hlU hlE).2.1
          rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
        have ⟨_, hBx_small⟩ := hs_gt_binv_of hfwBE_le
        -- Therefore V(zNet_w(U, p₁)) ≤ b and V(zNet_w(U, p₂)) ≤ b ⇒ V(zNet_z(U, x)) < a for ALL x ∈ U!
        have hzNet_w_le : ∀ p ∈ ({p₁, p₂} : Finset I),
            V.valuation (if p = p₁ then CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5
              else CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ b := by
          intro p hp
          have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
          have hpC : p ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hpU
          have hU_w_sum : V.valuation (∑ l ∈ U, m (1 / 4) l * force u w p l) ≤ b := by
            have htot := H.E.right.2 p
            have hsum : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU] at hsum
            rw [show ∑ l ∈ U, m (1 / 4) l * force u w p l =
                w p - m (1 / 4) B * force u w p B - (m (1 / 4) J * force u w p J + m (1 / 4) K_o * force u w p K_o) by
              linear_combination hsum]
            apply V.valuation.map_sub_le (V.valuation.map_sub_le (gw p) _) _
            · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V B p]
              by_cases hpE : p = E
              · exact hpE ▸ hfwBE_le
              · exact (hBE_dom_w p hpU hpE).2.1.le.trans hfwBE_le
            · by_cases hpE : p = E
              · rw [hpE]
                exact V.valuation.map_add_le
                  (by rw [map_mul, mval H.hv H.hm, one_mul]; exact (hBE_ext_w_lt E (by simp) J (by simp)).le)
                  (by rw [map_mul, mval H.hv H.hm, one_mul]; exact (hBE_ext_w_lt E (by simp) K_o (by simp)).le)
              · exact hJK_w_sum_le_b p hpC fun y hy hyp => by
                  rw [hC_eq] at hy
                  rcases Finset.mem_insert.mp hy with hyB | hyU
                  · rw [hyB, V.valuation.map_sub_swap]; exact hw_B_oth p hpU hpE
                  · exact hw_sep p hpU y hyU hyp.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with hpp1 | hpp2
          · rw [hpp1, if_pos rfl]
            have h : ∑ l ∈ U, m (1 / 4) l * force u w p₁ l = CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5 := by
              rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]
            rw [← h, ← hpp1]; exact hU_w_sum
          · rw [hpp2, if_neg hmid.1.symm]
            have h : ∑ l ∈ U, m (1 / 4) l * force u w p₂ l = CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ := by
              rw [show U = {p₂, 5, p₁} by
                rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
              simp [CancellingTriple.zNet, force]
            rw [← h, ← hpp2]; exact hU_w_sum
        have ⟨hz1, hz2, hz5n⟩ := hU_zNet_lt_a_of_b (by simpa using hzNet_w_le p₁ (by simp))
          (by simpa [hmid.1.symm] using hzNet_w_le p₂ (by simp))
        -- Each x ∈ U \ {E} (2 distinct w-values!) needs a W-match in {J, K_o} (2 distinct outsiders!),
        -- leaving B, E with NO W-match in {J, K_o}!
        have hU_z_lt : ∀ x ∈ U, V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < a := fun x hxU => by
          have hx' : x ∈ ({p₁, p₂, 5} : Finset I) := hU_eq ▸ hxU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with hx | hx | hx
          · rw [hx, show ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 by
              rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]]
            exact hz1
          · rw [hx, show ∑ l ∈ U, m (1 / 4) l * force u z p₂ l = CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁ by
              rw [show U = {p₂, 5, p₁} by
                rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
              simp [CancellingTriple.zNet, force]]
            exact hz2
          · rw [hx, show ∑ l ∈ U, m (1 / 4) l * force u z 5 l = CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂ by
              rw [show U = {5, p₁, p₂} by
                rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                Finset.sum_insert (by simp [hmid.2.1.symm, hmid.2.2.1.symm]), Finset.sum_pair hmid.1]
              simp [CancellingTriple.zNet, force]]
            exact hz5n
        have hneed_oth : ∀ x ∈ U.erase E, V.valuation (w x - w J) < b ∨ V.valuation (w x - w K_o) < b := fun x hx => by
          have ⟨hxE, hxU⟩ := Finset.mem_erase.mp hx
          have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
          by_contra hnone; push Not at hnone
          have hwJx : V.valuation (w x - w J) = b := (V.valuation.map_sub_le (gw x) (gw J)).antisymm hnone.1
          have hwKx : V.valuation (w x - w K_o) = b := (V.valuation.map_sub_le (gw x) (gw K_o)).antisymm hnone.2
          have hzx : V.valuation (z x) = a := by
            rw [show z x = (z x - z 5) + z 5 by ring]
            exact (V.valuation.map_add_eq_of_lt_right ((B4.hC_close x hxC).trans_eq hz5.symm)).trans hz5
          exact (hz_lt_of_no_match x hxU (hU_z_lt x hxU) (by rw [force_flip H.E V B x]; exact (hBx_small x hxU hxE).2) hwJx hwKx).ne hzx
        -- The 2 distinct elements of U.erase E consume BOTH J and K_o, so NEITHER J nor K_o matches E (or B)!
        have hcard2 : (U.erase E).card = 2 := by
          have hU3 : U.card = 3 := by
            rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
          rw [Finset.card_erase_of_mem hEU, hU3]
        obtain ⟨u₁, u₂, hu12, hUer⟩ := Finset.card_eq_two.mp hcard2
        have hu1_er : u₁ ∈ U.erase E := by rw [hUer]; simp
        have hu2_er : u₂ ∈ U.erase E := by rw [hUer]; simp
        have hu1U : u₁ ∈ U := (Finset.mem_erase.mp hu1_er).2
        have hu2U : u₂ ∈ U := (Finset.mem_erase.mp hu2_er).2
        have hu1E : u₁ ≠ E := (Finset.mem_erase.mp hu1_er).1
        have hu2E : u₂ ≠ E := (Finset.mem_erase.mp hu2_er).1
        have huniq_U : ∀ O : I, ∀ x ∈ U, ∀ y ∈ U, V.valuation (w x - w O) < b → V.valuation (w y - w O) < b → x = y := by
          intro O x hx y hy h1 h2; by_contra hne
          have hlt : V.valuation (w x - w y) < b := by
            rw [show w x - w y = (w x - w O) - (w y - w O) by ring]; exact V.valuation.map_sub_lt h1 h2
          exact hlt.ne (hw_sep x hx y hy hne)
        have hO_not_E : ∀ O ∈ ({J, K_o} : Finset I), V.valuation (w O - w E) = b ∧ V.valuation (w O - w B) = b := by
          have hJK_taken : (V.valuation (w u₁ - w J) < b ∧ V.valuation (w u₂ - w K_o) < b) ∨
              (V.valuation (w u₁ - w K_o) < b ∧ V.valuation (w u₂ - w J) < b) := by
            rcases hneed_oth u₁ hu1_er with h1 | h1 <;> rcases hneed_oth u₂ hu2_er with h2 | h2
            · exact (hu12 (huniq_U J u₁ hu1U u₂ hu2U h1 h2)).elim
            · exact .inl ⟨h1, h2⟩
            · exact .inr ⟨h1, h2⟩
            · exact (hu12 (huniq_U K_o u₁ hu1U u₂ hu2U h1 h2)).elim
          intro O hO
          have hOE : V.valuation (w O - w E) = b := by
            by_contra hne
            have hlt : V.valuation (w E - w O) < b := by
              rw [V.valuation.map_sub_swap]; exact (V.valuation.map_sub_le (gw O) (gw E)).lt_of_ne hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hO
            rcases hO with hO_eq | hO_eq
            · rw [hO_eq] at hlt
              rcases hJK_taken with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hu1E (huniq_U J u₁ hu1U E hEU h1 hlt)
              · exact hu2E (huniq_U J u₂ hu2U E hEU h2 hlt)
            · rw [hO_eq] at hlt
              rcases hJK_taken with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hu2E (huniq_U K_o u₂ hu2U E hEU h2 hlt)
              · exact hu1E (huniq_U K_o u₁ hu1U E hEU h1 hlt)
          have hOB : V.valuation (w O - w B) = b := by
            rw [show w O - w B = (w O - w E) - (w B - w E) by ring]
            exact (V.valuation.map_sub_eq_of_lt_left (hwBE.trans_eq hOE.symm)).trans hOE
          exact ⟨hOE, hOB⟩
        -- Sum mass-weighted z-rows of B and E: mutual BE cancels, leaving V(m B * z B + m E * z E) < a!
        have hBE_zsum_lt : V.valuation (m (1 / 4) B * z B + m (1 / 4) E * z E) < a := by
          have hB_row : ∑ l : I, m (1 / 4) l * force u z B l = z B := by
            rw [← H.E.left.2 B]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          have hE_row : ∑ l : I, m (1 / 4) l * force u z E l = z E := by
            rw [← H.E.left.2 E]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK,
            hC_eq, Finset.sum_insert hBU, ← Finset.add_sum_erase _ _ hEU] at hB_row
          rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU] at hE_row
          have hcancel : m (1 / 4) B * (m (1 / 4) E * force u z B E) + m (1 / 4) E * (m (1 / 4) B * force u z E B) = 0 := by
            unfold force; rw [H.E.symm E B]; ring
          have hBB : force u z B B = 0 := by simp [force]
          have hrew : m (1 / 4) B * z B + m (1 / 4) E * z E =
              m (1 / 4) B * (∑ x ∈ U.erase E, m (1 / 4) x * force u z B x) +
              m (1 / 4) E * (∑ l ∈ U, m (1 / 4) l * force u z E l) +
              m (1 / 4) B * (m (1 / 4) J * force u z B J + m (1 / 4) K_o * force u z B K_o) +
              m (1 / 4) E * (m (1 / 4) J * force u z E J + m (1 / 4) K_o * force u z E K_o) := by
            linear_combination -m (1 / 4) B * hB_row - m (1 / 4) E * hE_row + hcancel + m (1 / 4) B * m (1 / 4) B * hBB
          rw [hrew]
          have h1 : V.valuation (m (1 / 4) B * ∑ x ∈ U.erase E, m (1 / 4) x * force u z B x) < a := by
            rw [map_mul, mval H.hv H.hm, one_mul]
            apply smallSum H.ap; intro x hx
            have ⟨hxE, hxU⟩ := Finset.mem_erase.mp hx
            rw [map_mul, mval H.hv H.hm, one_mul]; exact (hBx_small x hxU hxE).2
          have h2 : V.valuation (m (1 / 4) E * ∑ l ∈ U, m (1 / 4) l * force u z E l) < a := by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact hU_z_lt E hEU
          have h3 : V.valuation (m (1 / 4) B * (m (1 / 4) J * force u z B J + m (1 / 4) K_o * force u z B K_o)) < a := by
            rw [map_mul, mval H.hv H.hm, one_mul]
            apply V.valuation.map_add_lt
            · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V J B, force, map_mul, map_pow, B4.hz_gap_J hBC]
              exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hBC) (hO_not_E J (by simp)).2) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
            · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V K_o B, force, map_mul, map_pow, B4.hz_gap_K hBC]
              exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hBC) (hO_not_E K_o (by simp)).2) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
          have h4 : V.valuation (m (1 / 4) E * (m (1 / 4) J * force u z E J + m (1 / 4) K_o * force u z E K_o)) < a := by
            rw [map_mul, mval H.hv H.hm, one_mul]
            apply V.valuation.map_add_lt
            · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V J E, force, map_mul, map_pow, B4.hz_gap_J hEC]
              exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_J hEC) (hO_not_E J (by simp)).1) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
            · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V K_o E, force, map_mul, map_pow, B4.hz_gap_K hEC]
              exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H (B4.hz_gap_K hEC) (hO_not_E K_o (by simp)).1) (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)
          exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt h1 h2) h3) h4
        -- Contradicts V(m B * z B + m E * z E) = V((m B + m E) * z 5) = a!
        have hBE_zsum_eq : V.valuation (m (1 / 4) B * z B + m (1 / 4) E * z E) = a := by
          have hm_sum : V.valuation ((m (1 / 4) B + m (1 / 4) E) * z 5) = a := by
            rw [map_mul, hz5]
            by_cases hE5 : E = 5
            · rw [hE5, hmB, hm5, show (1 : K) + realK (1 / 4) = realK (5 / 4) by
                have : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
                rw [this, map_add, map_one], realK_val4 H.hv (by norm_num), one_mul]
            · have hmE : m (1 / 4) E = 1 := by rw [← real_mass, ordinary (1 / 4) hE5, map_one]
              rw [hmB, hmE, show (1 : K) + 1 = 2 by ring, val_two H.hv, one_mul]
          rw [show m (1 / 4) B * z B + m (1 / 4) E * z E =
              m (1 / 4) B * (z B - z 5) + m (1 / 4) E * (z E - z 5) + (m (1 / 4) B + m (1 / 4) E) * z 5 by ring]
          have hdiff : V.valuation (m (1 / 4) B * (z B - z 5) + m (1 / 4) E * (z E - z 5)) < a :=
            V.valuation.map_add_lt
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact B4.hC_close B hBC)
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact B4.hC_close E hEC)
          exact (V.valuation.map_add_eq_of_lt_right (hdiff.trans_eq hm_sum.symm)).trans hm_sum
        exact hBE_zsum_lt.ne hBE_zsum_eq
      · -- Subcase 2B-2b: C ≠ 0 and equal outsider W's (V(w J - w K_o) < b ⇒ V(w J) < b ∧ V(w K_o) < b)!
        have hwJK_lt : V.valuation (w J - w K_o) < b := (V.valuation.map_sub_le (gw J) (gw K_o)).lt_of_ne hwJK
        have hwJ_lt : V.valuation (w J) < b := lt_of_mul_lt_mul_left (hz5 ▸ B4.equal_w_forces_cw_lt H gw hwJK_lt) H.ap.le
        have hwK_lt : V.valuation (w K_o) < b := by
          rw [show w K_o = w J - (w J - w K_o) by ring]; exact V.valuation.map_sub_lt hwJ_lt hwJK_lt
        by_cases hwB_lt : V.valuation (w B) < b
        · -- J, K_o match B (and E) at W = 0: E MUST be 5 by w-centering, and p₁, p₂ get leading z-force
          -- from B alone → +1 = -1 contradiction!
          have hwE_lt : V.valuation (w E) < b := by
            rw [show w E = w B - (w B - w E) by ring]; exact V.valuation.map_sub_lt hwB_lt hwBE
          have hmid_w : V.valuation (w p₁ + w p₂ - 2 * w 5) < b := by
            have hw12 : V.valuation (w p₁ - w p₂) = b := hw_sep p₁ hp1U p₂ hp2U hmid.1
            have hw12_ne : w p₁ - w p₂ ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hw12.symm)
            have hrew : w p₁ + w p₂ - 2 * w 5 =
                2 * ((w p₁ - w 5) / (w p₁ - w p₂) - constC (1 / 2 : ℂ)) * (w p₁ - w p₂) := by
              have hhalf : (2 : K) * constC (1 / 2 : ℂ) = 1 := by rw [← map_ofNat constC 2, ← map_mul]; norm_num
              field_simp [hw12_ne]; linear_combination (w p₁ - w p₂) * hhalf
            rw [hrew, map_mul, map_mul, val_two H.hv, one_mul, hw12]
            exact (mul_lt_mul_of_pos_right hmid.2.2.2.1 H.bp).trans_eq (one_mul b)
          have hcen_w : V.valuation (w p₁ + w p₂ + realK (1 / 4) * w 5) < b := by
            have htot := H.E.right.1
            rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU, hU_eq,
              Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
              hmB, hmp1, hmp2, hm5, B4.hmJ, B4.hmK,
              one_mul, one_mul, one_mul, one_mul, one_mul] at htot
            rw [show w p₁ + w p₂ + realK (1 / 4) * w 5 = -(w B + w J + w K_o) by linear_combination htot,
              V.valuation.map_neg]
            exact V.valuation.map_add_lt (V.valuation.map_add_lt hwB_lt hwJ_lt) hwK_lt
          have hw5_lt : V.valuation (w 5) < b := by
            have h94 : realK (9 / 4 : ℝ) = realK (1 / 4) + 2 := by
              have : (9 / 4 : ℝ) = 1 / 4 + 2 := by norm_num
              rw [this, map_add, map_ofNat]
            have hlt : V.valuation (realK (9 / 4 : ℝ) * w 5) < b := by
              rw [show realK (9 / 4) * w 5 = (w p₁ + w p₂ + realK (1 / 4) * w 5) - (w p₁ + w p₂ - 2 * w 5) by rw [h94]; ring]
              exact V.valuation.map_sub_lt hcen_w hmid_w
            rwa [map_mul, realK_val4 H.hv (by norm_num), one_mul] at hlt
          have hE5 : E = 5 := by
            by_contra hne
            exact (V.valuation.map_sub_lt hwE_lt hw5_lt).ne (hw_sep E hEU 5 h5U hne)
          subst hE5
          have hwp1 : V.valuation (w p₁) = b := by
            have h := hw_sep p₁ hp1U 5 h5U hmid.2.1
            by_contra hne; exact (V.valuation.map_sub_lt ((gw p₁).lt_of_ne hne) hw5_lt).ne h
          have hwp2 : V.valuation (w p₂) = b := by
            have h := hw_sep p₂ hp2U 5 h5U hmid.2.2.1
            by_contra hne; exact (V.valuation.map_sub_lt ((gw p₂).lt_of_ne hne) hw5_lt).ne h
          have hw12_sum : V.valuation (w p₁ + w p₂) < b := by
            rw [show w p₁ + w p₂ = (w p₁ + w p₂ - 2 * w 5) + 2 * w 5 by ring]
            exact V.valuation.map_add_lt hmid_w (by rw [map_mul, val_two H.hv, one_mul]; exact hw5_lt)
          -- For p ∈ {p₁, p₂}: V(w p - w B) = b and V(z p - z B) = s > δ, so V(u p₁ B) = V(u p₂ B) = L₀ < d!
          have huB_eq : V.valuation (u p₁ B) = V.valuation (u p₂ B) ∧ V.valuation (u p₁ B) < d := by
            have hm1 := Cancellation.metric H.E V hBp1.symm
            rw [V.valuation.map_sub_swap, hz_Bx p₁ hp1U, V.valuation.map_sub_swap, hw_B_oth p₁ hp1U hmid.2.1] at hm1
            have hm2 := Cancellation.metric H.E V hBp2.symm
            rw [V.valuation.map_sub_swap, hz_Bx p₂ hp2U, V.valuation.map_sub_swap, hw_B_oth p₂ hp2U hmid.2.2.1] at hm2
            have heq : V.valuation (u p₁ B) = V.valuation (u p₂ B) :=
              (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
                (mul_right_cancel₀ (mul_pos hsp H.bp).ne' (by rw [← mul_assoc, ← mul_assoc, hm1, hm2]))
            have hlt_d : V.valuation (u p₁ B) < d := by
              have hsq : V.valuation (u p₁ B) ^ 2 < d ^ 2 := by
                have hd_eq : d ^ 2 * δ * b = 1 := by
                  dsimp only [δ, delta]; rw [mul_inv, mul_assoc (d ^ 2), mul_assoc (d ^ 2)⁻¹,
                    inv_mul_cancel₀ H.bp.ne', mul_one, mul_inv_cancel₀ (pow_pos hdp 2).ne']
                by_contra! hge
                have h1 : d ^ 2 * δ * b < V.valuation (u p₁ B) ^ 2 * s * b :=
                  mul_lt_mul_of_pos_right (vg_le_lt4 hge hs_gt (pow_pos (Cancellation.inverse_pos H.E V hBp1.symm) 2)) H.bp
                rw [hd_eq, hm1] at h1; exact lt_irrefl 1 h1
              exact (pow_lt_pow_iff_left₀ zero_le hdp.le (by decide : 2 ≠ 0)).mp hsq
            exact ⟨heq, hlt_d⟩
          set L₀ : V.ValueGroup := max 1 (V.valuation (u p₁ B))
          have hL0_ge1 : 1 ≤ L₀ := le_max_left _ _
          have hL0_lt_d : L₀ < d := max_lt hd1 huB_eq.2
          have hL0p : 0 < L₀ := zero_lt_one.trans_le hL0_ge1
          have hG_lt_d : L₀ ^ 3 * b < d ^ 3 * b :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hL0_lt_d zero_le (by decide : 3 ≠ 0)) H.bp
          -- Bound zNet_w(U, p₁) and zNet_w(U, p₂) by G := L₀^3 * b!
          have hzNet_w_le : V.valuation (CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5) ≤ L₀ ^ 3 * b ∧
              V.valuation (CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ L₀ ^ 3 * b := by
            have hrow_p : ∀ p ∈ ({p₁, p₂} : Finset I), V.valuation (∑ l ∈ U, m (1 / 4) l * force u w p l) ≤ L₀ ^ 3 * b := by
              intro p hp
              have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
              have hpC : p ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hpU
              have hp5 : p ≠ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> [exact hmid.2.1; exact hmid.2.2.1]
              have hwp_b : V.valuation (w p) = b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
              have htot := H.E.right.2 p
              have hsum : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
                rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
              rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU] at hsum
              rw [show ∑ l ∈ U, m (1 / 4) l * force u w p l =
                  w p - m (1 / 4) B * force u w p B - m (1 / 4) J * force u w p J - m (1 / 4) K_o * force u w p K_o by
                linear_combination hsum]
              have hb_le : b ≤ L₀ ^ 3 * b := le_mul_of_one_le_left H.bp.le (one_le_pow₀ hL0_ge1)
              apply V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le ((gw p).trans hb_le) _) _) _
              · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, V.valuation.map_sub_swap, hw_B_oth p hpU hp5]
                have hup : V.valuation (u p B) ≤ L₀ := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl
                  · exact le_max_right _ _
                  · rw [← huB_eq.1]; exact le_max_right _ _
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hup 3) H.bp.le
              · have hwpJ : V.valuation (w p - w J) = b :=
                  (V.valuation.map_sub_eq_of_lt_left (hwJ_lt.trans_eq hwp_b.symm)).trans hwp_b
                rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwpJ]
                have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hpC) hwpJ
                exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)).trans hb_le
              · have hwpK : V.valuation (w p - w K_o) = b :=
                  (V.valuation.map_sub_eq_of_lt_left (hwK_lt.trans_eq hwp_b.symm)).trans hwp_b
                rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwpK]
                have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_K hpC) hwpK
                exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)).trans hb_le
            refine ⟨?_, ?_⟩
            · have h : ∑ l ∈ U, m (1 / 4) l * force u w p₁ l = CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5 := by
                rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]
              rw [← h]; exact hrow_p p₁ (by simp)
            · have h : ∑ l ∈ U, m (1 / 4) l * force u w p₂ l = CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ := by
                rw [show U = {p₂, 5, p₁} by
                  rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                  Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
                simp [CancellingTriple.zNet, force]
              rw [← h]; exact hrow_p p₂ (by simp)
          have hbd := hU_mid_bd hG_lt_d hzNet_w_le.1 hzNet_w_le.2
          have hzNet_lt_L0 : V.valuation (CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5) < L₀ / b ∧
              V.valuation (CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁) < L₀ / b := by
            have hlt : ∀ r : V.ValueGroup, r ^ 2 * (b ^ 3 * d) ≤ L₀ ^ 3 * b → r < L₀ / b := fun r hr => by
              have h1 : L₀ ^ 3 * b < (L₀ / b) ^ 2 * (b ^ 3 * d) := by
                rw [div_pow, div_eq_mul_inv, pow_succ b 2]
                calc L₀ ^ 3 * b = L₀ ^ 2 * L₀ * b := by rw [pow_succ L₀ 2]
                  _ < L₀ ^ 2 * d * b := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hL0_lt_d (pow_pos hL0p 2)) H.bp
                  _ = L₀ ^ 2 * (b ^ 2)⁻¹ * (b ^ 2 * b * d) := by
                        symm
                        rw [mul_assoc (L₀ ^ 2), ← mul_assoc (b ^ 2)⁻¹, ← mul_assoc (b ^ 2)⁻¹,
                          inv_mul_cancel₀ (pow_pos H.bp 2).ne', one_mul, mul_comm b d, ← mul_assoc]
              have hsq : r ^ 2 < (L₀ / b) ^ 2 := lt_of_mul_lt_mul_right (hr.trans_lt h1) (mul_pos (pow_pos H.bp 3) hdp).le
              exact (pow_lt_pow_iff_left₀ zero_le (div_pos hL0p H.bp).le (by decide : 2 ≠ 0)).mp hsq
            exact ⟨hlt _ hbd.1, hlt _ hbd.2.1⟩
          -- From p₁'s z-row, V(z p₁) = a forces force u z p₁ B to supply a (so L₀ = V(u p₁ B) = a * b)!
          have hrow_p_z : ∀ p ∈ ({p₁, p₂} : Finset I), V.valuation (z p - force u z p B) < max a (L₀ / b) := by
            intro p hp
            have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
            have hpC : p ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hpU
            have hwp_b : V.valuation (w p) = b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
            have htot := H.E.left.2 p
            have hsum : ∑ l : I, m (1 / 4) l * force u z p l = z p := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU,
              hmB, one_mul] at hsum
            rw [show z p - force u z p B = (∑ l ∈ U, m (1 / 4) l * force u z p l) +
                m (1 / 4) J * force u z p J + m (1 / 4) K_o * force u z p K_o by linear_combination -hsum]
            have hU_lt : V.valuation (∑ l ∈ U, m (1 / 4) l * force u z p l) < max a (L₀ / b) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with hpp1 | hpp2
              · rw [hpp1, show ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 by
                  rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]]
                exact hzNet_lt_L0.1.trans_le (le_max_right _ _)
              · rw [hpp2, show ∑ l ∈ U, m (1 / 4) l * force u z p₂ l = CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁ by
                  rw [show U = {p₂, 5, p₁} by
                    rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                    Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
                  simp [CancellingTriple.zNet, force]]
                exact hzNet_lt_L0.2.trans_le (le_max_right _ _)
            have hJ_lt : V.valuation (m (1 / 4) J * force u z p J) < max a (L₀ / b) := by
              have hwpJ : V.valuation (w p - w J) = b :=
                (V.valuation.map_sub_eq_of_lt_left (hwJ_lt.trans_eq hwp_b.symm)).trans hwp_b
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, V.valuation.map_sub_swap, B4.hz_gap_J hpC]
              have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hpC) hwpJ
              exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)).trans_le (le_max_left _ _)
            have hK_lt : V.valuation (m (1 / 4) K_o * force u z p K_o) < max a (L₀ / b) := by
              have hwpK : V.valuation (w p - w K_o) = b :=
                (V.valuation.map_sub_eq_of_lt_left (hwK_lt.trans_eq hwp_b.symm)).trans hwp_b
              rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, V.valuation.map_sub_swap, B4.hz_gap_K hpC]
              have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_K hpC) hwpK
              exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.ap).trans_eq (one_mul a)).trans_le (le_max_left _ _)
            exact V.valuation.map_add_lt (V.valuation.map_add_lt hU_lt hJ_lt) hK_lt
          have hzp1 : V.valuation (z p₁) = a := by
            have hp1C : p₁ ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hp1U
            rw [show z p₁ = (z p₁ - z 5) + z 5 by ring]
            exact (V.valuation.map_add_eq_of_lt_right ((B4.hC_close p₁ hp1C).trans_eq hz5.symm)).trans hz5
          have hfz1_eq : V.valuation (force u z p₁ B) = V.valuation (u p₁ B) / b := by
            have hm := force_z_mul_w_eq (V := V) H.E hBp1.symm
            rw [V.valuation.map_sub_swap, hw_B_oth p₁ hp1U hmid.2.1] at hm
            rw [eq_div_iff H.bp.ne']; exact hm
          have hfz2_eq : V.valuation (force u z p₂ B) = V.valuation (u p₁ B) / b := by
            have hm := force_z_mul_w_eq (V := V) H.E hBp2.symm
            rw [V.valuation.map_sub_swap, hw_B_oth p₂ hp2U hmid.2.2.1, ← huB_eq.1] at hm
            rw [eq_div_iff H.bp.ne']; exact hm
          have hL0_eq : L₀ / b = a ∧ V.valuation (force u z p₁ B) = a ∧ V.valuation (force u z p₂ B) = a := by
            have h1 := hrow_p_z p₁ (by simp)
            have hge : a ≤ V.valuation (u p₁ B) / b := by
              by_contra! hlt
              have hL0_le : L₀ / b < a := by
                rw [div_lt_iff₀ H.bp]; exact max_lt H.large ((div_lt_iff₀ H.bp).mp hlt)
              rw [max_eq_left hL0_le.le] at h1
              have h3 : V.valuation (z p₁ - force u z p₁ B) = a :=
                (V.valuation.map_sub_eq_of_lt_left ((hfz1_eq ▸ hlt).trans_eq hzp1.symm)).trans hzp1
              exact h1.ne h3
            have hu_gt1 : 1 < V.valuation (u p₁ B) := H.large.trans_le ((le_div_iff₀ H.bp).mp hge)
            have hL0_u : L₀ = V.valuation (u p₁ B) := max_eq_right hu_gt1.le
            have hle : V.valuation (u p₁ B) / b ≤ a := by
              by_contra! hgt
              rw [hL0_u, max_eq_right hgt.le] at h1
              have h3 : V.valuation (z p₁ - force u z p₁ B) = V.valuation (u p₁ B) / b :=
                (V.valuation.map_sub_eq_of_lt_right ((hzp1.trans_lt hgt).trans_eq hfz1_eq.symm)).trans hfz1_eq
              exact h1.ne h3
            have heq := le_antisymm hle hge
            exact ⟨hL0_u ▸ heq, hfz1_eq.trans heq, hfz2_eq.trans heq⟩
          -- Now force u z p₁ B / force u z p₂ B → +1 AND its square → -1, contradiction!
          have hf2_ne : force u z p₂ B ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hL0_eq.2.2.symm)
          have hL_one : Lead V (force u z p₁ B / force u z p₂ B) 1 := by
            have hdiff : V.valuation (force u z p₁ B - force u z p₂ B) < a := by
              have hrew : force u z p₁ B - force u z p₂ B =
                  (z p₁ - z p₂) - (z p₁ - force u z p₁ B) + (z p₂ - force u z p₂ B) := by ring
              have hmax : max a (L₀ / b) = a := by rw [hL0_eq.1, max_self]
              rw [hrew]
              exact V.valuation.map_add_lt
                (V.valuation.map_sub_lt ((hU.close hp1U hp2U).trans_lt (delta_lt_a H M.large)) (hmax ▸ hrow_p_z p₁ (by simp)))
                (hmax ▸ hrow_p_z p₂ (by simp))
            change V.valuation (force u z p₁ B / force u z p₂ B - constC 1) < 1
            rw [map_one, show force u z p₁ B / force u z p₂ B - 1 = (force u z p₁ B - force u z p₂ B) / force u z p₂ B by
              field_simp [hf2_ne], V.valuation.map_div, hL0_eq.2.2, div_lt_one₀ H.ap]
            exact hdiff
          have hL_sq1 : Lead V ((force u z p₁ B / force u z p₂ B) ^ 2) 1 := by
            simpa only [sq, one_mul] using hL_one.mul hL_one H.hv
          have hL_z1 : Lead V ((z p₂ - z B) / (z p₁ - z B)) 1 := by
            have hzp1B : V.valuation (z p₁ - z B) = s := by rw [V.valuation.map_sub_swap]; exact hz_Bx p₁ hp1U
            have hne : z p₁ - z B ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq hzp1B.symm)
            change V.valuation ((z p₂ - z B) / (z p₁ - z B) - constC 1) < 1
            rw [map_one, show (z p₂ - z B) / (z p₁ - z B) - 1 = (z p₂ - z p₁) / (z p₁ - z B) by
              field_simp [hne]; ring, V.valuation.map_div, hzp1B, div_lt_one₀ hsp]
            exact (hU.close hp2U hp1U).trans_lt hs_gt
          have hL_wneg1 : Lead V ((w p₂ - w B) / (w p₁ - w B)) (-1) := by
            have hwp1B : V.valuation (w p₁ - w B) = b := by rw [V.valuation.map_sub_swap]; exact hw_B_oth p₁ hp1U hmid.2.1
            have hne : w p₁ - w B ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hwp1B.symm)
            change V.valuation ((w p₂ - w B) / (w p₁ - w B) - constC (-1 : ℂ)) < 1
            rw [map_neg, map_one, show (w p₂ - w B) / (w p₁ - w B) - (-1 : K) = ((w p₁ + w p₂) - 2 * w B) / (w p₁ - w B) by
              field_simp [hne]; ring, V.valuation.map_div, hwp1B, div_lt_one₀ H.bp]
            exact V.valuation.map_sub_lt hw12_sum (by rw [map_mul, val_two H.hv, one_mul]; exact hwB_lt)
          have hsq_id : (force u z p₁ B / force u z p₂ B) ^ 2 =
              ((z p₂ - z B) / (z p₁ - z B)) * ((w p₂ - w B) / (w p₁ - w B)) ^ 3 := by
            have hm1 := H.E.dist p₁ B hBp1.symm
            have hm2 := H.E.dist p₂ B hBp2.symm
            have hz1_ne : z p₁ - z B ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V hBp1.symm)
            have hw1_ne : w p₁ - w B ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V hBp1.symm)
            have hz2_ne : z p₂ - z B ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V hBp2.symm)
            have hw2_ne : w p₂ - w B ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V hBp2.symm)
            have hu2_ne : u p₂ B ≠ 0 := V.valuation.pos_iff.mp (Cancellation.inverse_pos H.E V hBp2.symm)
            have h1 : (force u z p₁ B) ^ 2 * ((z p₁ - z B) * (w p₁ - w B) ^ 3) = 1 := by
              unfold force; linear_combination (u p₁ B ^ 4 * (z p₁ - z B) ^ 2 * (w p₁ - w B) ^ 2 + u p₁ B ^ 2 * (z p₁ - z B) * (w p₁ - w B) + 1) * hm1
            have h2 : (force u z p₂ B) ^ 2 * ((z p₂ - z B) * (w p₂ - w B) ^ 3) = 1 := by
              unfold force; linear_combination (u p₂ B ^ 4 * (z p₂ - z B) ^ 2 * (w p₂ - w B) ^ 2 + u p₂ B ^ 2 * (z p₂ - z B) * (w p₂ - w B) + 1) * hm2
            have h3 : (force u z p₁ B) ^ 2 * ((z p₁ - z B) * (w p₁ - w B) ^ 3) =
                (force u z p₂ B) ^ 2 * ((z p₂ - z B) * (w p₂ - w B) ^ 3) := h1.trans h2.symm
            rw [div_pow, div_pow, ← mul_div_mul_comm,
              div_eq_div_iff (pow_ne_zero 2 hf2_ne) (mul_ne_zero hz1_ne (pow_ne_zero 3 hw1_ne))]
            linear_combination h3
          have hL_sq_neg1 : Lead V ((force u z p₁ B / force u z p₂ B) ^ 2) (-1) := by
            rw [hsq_id]
            have hcube : Lead V (((w p₂ - w B) / (w p₁ - w B)) ^ 3) (-1) := by
              have h2 := hL_wneg1.mul hL_wneg1 H.hv
              have h3 := h2.mul hL_wneg1 H.hv
              simpa only [pow_succ, pow_zero, one_mul, neg_mul, neg_neg] using h3
            simpa only [one_mul] using hL_z1.mul hcube H.hv
          have hcon := Lead.unique hL_sq1 hL_sq_neg1 H.hv
          norm_num at hcon
        · -- J, K_o do NOT match B (nor E): V(w B) = b, V(w E) = b, so V(force u w B E) ≤ b ⇒ b⁻¹ < s,
          -- midpoint_zNet_bound (G = b) gives V(zNet_z(U, x)) < a, and J, K_o share W = 0 so match ≤ 1 of U \ {E}!
          have hwB_b : V.valuation (w B) = b := (gw B).antisymm (not_lt.mp hwB_lt)
          have hwE_b : V.valuation (w E) = b := by
            rw [show w E = w B - (w B - w E) by ring]
            exact (V.valuation.map_sub_eq_of_lt_left (hwBE.trans_eq hwB_b.symm)).trans hwB_b
          have hwBJ : V.valuation (w B - w J) = b := (V.valuation.map_sub_eq_of_lt_left (hwJ_lt.trans_eq hwB_b.symm)).trans hwB_b
          have hwBK : V.valuation (w B - w K_o) = b := (V.valuation.map_sub_eq_of_lt_left (hwK_lt.trans_eq hwB_b.symm)).trans hwB_b
          have hwEJ : V.valuation (w E - w J) = b := (V.valuation.map_sub_eq_of_lt_left (hwJ_lt.trans_eq hwE_b.symm)).trans hwE_b
          have hwEK : V.valuation (w E - w K_o) = b := (V.valuation.map_sub_eq_of_lt_left (hwK_lt.trans_eq hwE_b.symm)).trans hwE_b
          have hfwBE_le : V.valuation (force u w B E) ≤ b := by
            by_contra! hgt
            have hrem : V.valuation (m (1 / 4) E * force u w B E) < V.valuation (force u w B E) := by
              have htot := H.E.right.2 B
              have hsum : ∑ l : I, m (1 / 4) l * force u w B l = w B := by
                rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E)] at hsum
              rw [show m (1 / 4) E * force u w B E = w B - ∑ l ∈ Finset.univ.erase E, m (1 / 4) l * force u w B l by
                linear_combination hsum]
              apply V.valuation.map_sub_lt ((gw B).trans_lt hgt)
              apply smallSum (H.bp.trans hgt); intro l hl
              have hlE : l ≠ E := (Finset.mem_erase.mp hl).1
              by_cases hlB : l = B
              · rw [hlB, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.bp.trans hgt
              rw [map_mul, mval H.hv H.hm, one_mul]
              by_cases hlJ : l = J
              · rw [hlJ, force, map_mul, map_pow, hwBJ]
                have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hBC) hwBJ
                exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)).trans hgt
              by_cases hlK : l = K_o
              · rw [hlK, force, map_mul, map_pow, hwBK]
                have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_K hBC) hwBK
                exact ((mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp).trans_eq (one_mul b)).trans hgt
              have hlU : l ∈ U := by
                have hlC : l ∈ C_z := by
                  by_contra hnot
                  have hmem : l ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hnot
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hlJ hlK
                rw [hC_eq] at hlC; exact (Finset.mem_insert.mp hlC).resolve_left hlB
              exact (hBE_dom_w l hlU hlE).2.1
            rw [map_mul, mval H.hv H.hm, one_mul] at hrem; exact lt_irrefl _ hrem
          have ⟨_, hBx_small⟩ := hs_gt_binv_of hfwBE_le
          have hzNet_w_le : ∀ p ∈ ({p₁, p₂} : Finset I),
              V.valuation (if p = p₁ then CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5
                else CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ b := by
            intro p hp
            have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
            have hpC : p ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hpU
            have hU_w_sum : V.valuation (∑ l ∈ U, m (1 / 4) l * force u w p l) ≤ b := by
              have htot := H.E.right.2 p
              have hsum : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
                rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
              rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU] at hsum
              rw [show ∑ l ∈ U, m (1 / 4) l * force u w p l =
                  w p - m (1 / 4) B * force u w p B - (m (1 / 4) J * force u w p J + m (1 / 4) K_o * force u w p K_o) by
                linear_combination hsum]
              apply V.valuation.map_sub_le (V.valuation.map_sub_le (gw p) _) _
              · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V B p]
                by_cases hpE : p = E
                · exact hpE ▸ hfwBE_le
                · exact (hBE_dom_w p hpU hpE).2.1.le.trans hfwBE_le
              · by_cases hpE : p = E
                · rw [hpE]
                  apply V.valuation.map_add_le
                  · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwEJ]
                    have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_J hEC) hwEJ
                    exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
                  · rw [map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hwEK]
                    have hu := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact B4.hz_gap_K hEC) hwEK
                    exact (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0)) H.bp).le.trans_eq (one_mul b)
                · exact hJK_w_sum_le_b p hpC fun y hy hyp => by
                    rw [hC_eq] at hy
                    rcases Finset.mem_insert.mp hy with hyB | hyU
                    · rw [hyB, V.valuation.map_sub_swap]; exact hw_B_oth p hpU hpE
                    · exact hw_sep p hpU y hyU hyp.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with hpp1 | hpp2
            · rw [hpp1, if_pos rfl]
              have h : ∑ l ∈ U, m (1 / 4) l * force u w p₁ l = CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5 := by
                rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]
              rw [← h, ← hpp1]; exact hU_w_sum
            · rw [hpp2, if_neg hmid.1.symm]
              have h : ∑ l ∈ U, m (1 / 4) l * force u w p₂ l = CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ := by
                rw [show U = {p₂, 5, p₁} by
                  rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                  Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
                simp [CancellingTriple.zNet, force]
              rw [← h, ← hpp2]; exact hU_w_sum
          have ⟨hz1, hz2, hz5n⟩ := hU_zNet_lt_a_of_b (by simpa using hzNet_w_le p₁ (by simp))
            (by simpa [hmid.1.symm] using hzNet_w_le p₂ (by simp))
          -- Now U.erase E has 2 w-separated elements, so at least one has V(w x) = b, contradicting hz5!
          have hcard2 : (U.erase E).card = 2 := by
            have hU3 : U.card = 3 := by
              rw [hU_eq, Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
            rw [Finset.card_erase_of_mem hEU, hU3]
          obtain ⟨u₁, u₂, hu12, hUer⟩ := Finset.card_eq_two.mp hcard2
          have hu1_er : u₁ ∈ U.erase E := by rw [hUer]; simp
          have hu2_er : u₂ ∈ U.erase E := by rw [hUer]; simp
          have hu1U : u₁ ∈ U := (Finset.mem_erase.mp hu1_er).2
          have hu2U : u₂ ∈ U := (Finset.mem_erase.mp hu2_er).2
          have hu1E : u₁ ≠ E := (Finset.mem_erase.mp hu1_er).1
          have hu2E : u₂ ≠ E := (Finset.mem_erase.mp hu2_er).1
          obtain ⟨x, hxU, hxE, hwx_b⟩ : ∃ x ∈ U, x ≠ E ∧ V.valuation (w x) = b := by
            by_cases h1 : V.valuation (w u₁) = b
            · exact ⟨u₁, hu1U, hu1E, h1⟩
            · have hlt1 : V.valuation (w u₁) < b := (gw u₁).lt_of_ne h1
              have h2 : V.valuation (w u₂) = b := by
                by_contra hne; exact (V.valuation.map_sub_lt hlt1 ((gw u₂).lt_of_ne hne)).ne (hw_sep u₁ hu1U u₂ hu2U hu12)
              exact ⟨u₂, hu2U, hu2E, h2⟩
          have hxC : x ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU
          have hzx : V.valuation (z x) = a := by
            rw [show z x = (z x - z 5) + z 5 by ring]
            exact (V.valuation.map_add_eq_of_lt_right ((B4.hC_close x hxC).trans_eq hz5.symm)).trans hz5
          have hU_z_lt : V.valuation (∑ l ∈ U, m (1 / 4) l * force u z x l) < a := by
            have hx' : x ∈ ({p₁, p₂, 5} : Finset I) := hU_eq ▸ hxU
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with hx | hx | hx
            · rw [hx, show ∑ l ∈ U, m (1 / 4) l * force u z p₁ l = CancellingTriple.zNet (1 / 4) u z p₁ p₂ 5 by
                rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]]
              exact hz1
            · rw [hx, show ∑ l ∈ U, m (1 / 4) l * force u z p₂ l = CancellingTriple.zNet (1 / 4) u z p₂ 5 p₁ by
                rw [show U = {p₂, 5, p₁} by
                  rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                  Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
                simp [CancellingTriple.zNet, force]]
              exact hz2
            · rw [hx, show ∑ l ∈ U, m (1 / 4) l * force u z 5 l = CancellingTriple.zNet (1 / 4) u z 5 p₁ p₂ by
                rw [show U = {5, p₁, p₂} by
                  rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                  Finset.sum_insert (by simp [hmid.2.1.symm, hmid.2.2.1.symm]), Finset.sum_pair hmid.1]
                simp [CancellingTriple.zNet, force]]
              exact hz5n
          have hwxJ : V.valuation (w x - w J) = b := (V.valuation.map_sub_eq_of_lt_left (hwJ_lt.trans_eq hwx_b.symm)).trans hwx_b
          have hwxK : V.valuation (w x - w K_o) = b := (V.valuation.map_sub_eq_of_lt_left (hwK_lt.trans_eq hwx_b.symm)).trans hwx_b
          exact (hz_lt_of_no_match x hxU hU_z_lt (by rw [force_flip H.E V B x]; exact (hBx_small x hxU hxE).2) hwxJ hwxK).ne hzx
  · -- Case 2A: B does NOT duplicate a W-value in U!
    push Not at hdup
    have hw_sep_C : ∀ p ∈ C_z, ∀ q ∈ C_z, p ≠ q → V.valuation (w p - w q) = b := by
      intro p hp q hq hpq
      rw [hC_eq] at hp hq
      rcases Finset.mem_insert.mp hp with hpB | hpU <;> rcases Finset.mem_insert.mp hq with hqB | hqU
      · exact (hpq (hpB.trans hqB.symm)).elim
      · rw [hpB]; exact (V.valuation.map_sub_le (gw B) (gw q)).antisymm (hdup q hqU)
      · rw [hqB, V.valuation.map_sub_swap]; exact (V.valuation.map_sub_le (gw B) (gw p)).antisymm (hdup p hpU)
      · exact hw_sep p hpU q hqU hpq
    by_cases hC0 : V.valuation (z 5) < a
    · -- Subcase 2A-i: C = 0 ⇒ ONE LINE via zero_large_active_quarter_impossible!
      exact zero_large_active_quarter_impossible H gw B4.hC_card.ge hw_sep_C fun p hp => by
        rw [show z p = (z p - z 5) + z 5 by ring]; exact V.valuation.map_add_lt (B4.hC_close p hp) hC0
    · have hz5 : V.valuation (z 5) = a := (gz 5).antisymm (not_lt.mp hC0)
      by_cases hs_lt_binv : s < b⁻¹
      · -- Subcase 2A-ii: C ≠ 0 and s < b⁻¹ ⇒ TEN LINES via light_large_active_group_impossible_of_one_lt!
        set D_B : V.ValueGroup := V.valuation (u B 5)
        have hmet := Cancellation.metric H.E V hB5
        rw [hw_sep_C B hBC 5 B4.h5C hB5] at hmet
        have hs_eq_D : s = (D_B ^ 2 * b)⁻¹ := by
          have h1 : s * (D_B ^ 2 * b) = 1 := by
            rw [← hmet]; dsimp only [s, D_B]; simp only [mul_comm, mul_left_comm]
          exact eq_inv_of_mul_eq_one_left h1
        have hDB_gt1 : 1 < D_B := by
          have hsb : s * b < 1 := by simpa [inv_mul_cancel₀ H.bp.ne'] using mul_lt_mul_of_pos_right hs_lt_binv H.bp
          have hsq : 1 < D_B ^ 2 := by
            by_contra! hle
            have h1 : D_B ^ 2 * (s * b) < 1 :=
              (mul_le_mul_of_nonneg_right hle (mul_pos hsp H.bp).le).trans_lt (by rwa [one_mul])
            rw [← mul_assoc, hmet] at h1; exact lt_irrefl 1 h1
          by_contra! hle; exact hsq.not_ge (pow_le_one₀ zero_le hle)
        refine light_large_active_group_impossible_of_one_lt (by norm_num) (by norm_num) hc strict H gz gw
          hDB_gt1 B4.hC_card.ge B4.h5C ?_ hw_sep_C ?_ ?_
        · intro p hp q hq
          rw [← hs_eq_D]
          rw [hC_eq] at hp hq
          rcases Finset.mem_insert.mp hp with hpB | hpU <;> rcases Finset.mem_insert.mp hq with hqB | hqU
          · rw [hpB, hqB, sub_self, map_zero]; exact hsp.le
          · rw [hpB, hz_Bx q hqU]
          · rw [hqB, V.valuation.map_sub_swap, hz_Bx p hpU]
          · exact (hU.close hpU hqU).trans hs_gt.le
        · intro p hp
          rw [show z p = (z p - z 5) + z 5 by ring]
          exact (V.valuation.map_add_eq_of_lt_right ((B4.hC_close p hp).trans_eq hz5.symm)).trans hz5
        · intro q hq hlt
          have hq_mem : q ∈ ({J, K_o} : Finset I) := B4.hCc ▸ Finset.mem_compl.mpr hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with h | h <;> rw [h] at hlt
          · exact (hlt.ne B4.hzJ_gap).elim
          · exact (hlt.ne B4.hzK_gap).elim
      · -- Subcase 2A-iii: C ≠ 0 and b⁻¹ ≤ s ⇒ V(zNet_w(U, p₁)), V(zNet_w(U, p₂)) ≤ b ⇒ pigeonhole!
        push Not at hs_lt_binv
        have hBx_le : ∀ x ∈ U, V.valuation (u B x) ≤ 1 ∧ V.valuation (force u w B x) ≤ b ∧ V.valuation (force u z B x) < a := fun x hxU => by
          have hBx : B ≠ x := fun e => hBU (e ▸ hxU)
          have hwx : V.valuation (w B - w x) = b := hw_sep_C B hBC x (by rw [hC_eq]; exact Finset.mem_insert_of_mem hxU) hBx
          have hmx := Cancellation.metric H.E V hBx; rw [hz_Bx x hxU, hwx] at hmx
          have hu_le : V.valuation (u B x) ≤ 1 := by
            by_contra! hgt
            have hsb : 1 ≤ s * b := by simpa [inv_mul_cancel₀ H.bp.ne'] using mul_le_mul_of_nonneg_right hs_lt_binv H.bp.le
            have h1 : 1 < V.valuation (u B x) ^ 2 * (s * b) :=
              (one_lt_pow₀ hgt (by decide : 2 ≠ 0)).trans_le (le_mul_of_one_le_right zero_le hsb)
            rw [← mul_assoc, hmx] at h1; exact lt_irrefl 1 h1
          have hfw : V.valuation (force u w B x) ≤ b := by
            rw [force, map_mul, map_pow, hwx]
            exact (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hu_le) H.bp.le).trans_eq (one_mul b)
          have hfz : V.valuation (force u z B x) < a := by
            have hmul := force_z_mul_w_eq (V := V) H.E hBx; rw [hwx] at hmul
            exact ((vg_le_inv4 H.bp).mpr (hmul.symm ▸ hu_le)).trans_lt (binv_lt_a4 H)
          exact ⟨hu_le, hfw, hfz⟩
        have hzNet_w_le : ∀ p ∈ ({p₁, p₂} : Finset I),
            V.valuation (if p = p₁ then CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5
              else CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁) ≤ b := by
          intro p hp
          have hpU : p ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
          have hpC : p ∈ C_z := by rw [hC_eq]; exact Finset.mem_insert_of_mem hpU
          have hU_w_sum : V.valuation (∑ l ∈ U, m (1 / 4) l * force u w p l) ≤ b := by
            have htot := H.E.right.2 p
            have hsum : ∑ l : I, m (1 / 4) l * force u w p l = w p := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl C_z, B4.hCc, Finset.sum_pair B4.hJK, hC_eq, Finset.sum_insert hBU] at hsum
            rw [show ∑ l ∈ U, m (1 / 4) l * force u w p l =
                w p - m (1 / 4) B * force u w p B - (m (1 / 4) J * force u w p J + m (1 / 4) K_o * force u w p K_o) by
              linear_combination hsum]
            apply V.valuation.map_sub_le (V.valuation.map_sub_le (gw p) _) _
            · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V B p]; exact (hBx_le p hpU).2.1
            · exact hJK_w_sum_le_b p hpC fun y hy hyp => hw_sep_C p hpC y hy hyp.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with hpp1 | hpp2
          · rw [hpp1, if_pos rfl]
            have h : ∑ l ∈ U, m (1 / 4) l * force u w p₁ l = CancellingTriple.zNet (1 / 4) u w p₁ p₂ 5 := by
              rw [hU_eq, Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1]; simp [CancellingTriple.zNet, force]
            rw [← h, ← hpp1]; exact hU_w_sum
          · rw [hpp2, if_neg hmid.1.symm]
            have h : ∑ l ∈ U, m (1 / 4) l * force u w p₂ l = CancellingTriple.zNet (1 / 4) u w p₂ 5 p₁ := by
              rw [show U = {p₂, 5, p₁} by
                rw [hU_eq]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
                Finset.sum_insert (by simp [hmid.2.2.1, hmid.1.symm]), Finset.sum_pair hmid.2.1.symm]
              simp [CancellingTriple.zNet, force]
            rw [← h, ← hpp2]; exact hU_w_sum
        have ⟨hz1, hz2, hz5n⟩ := hU_zNet_lt_a_of_b (by simpa using hzNet_w_le p₁ (by simp))
          (by simpa [hmid.1.symm] using hzNet_w_le p₂ (by simp))
        exact hU_pigeonhole hz5 (fun x hx => by rw [force_flip H.E V B x]; exact (hBx_le x hx).2.2) hz1 hz2 hz5n

end
end Six.Radial
#print axioms Six.Radial.midpoint_k4_cell_impossible
#print axioms Six.Radial.midpoint_k4_vertical_impossible

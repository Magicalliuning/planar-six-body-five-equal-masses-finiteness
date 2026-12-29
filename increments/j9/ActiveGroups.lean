import HeavyTriangle
import ZonePeak
/-! Active groups in a global window with a disruptive crossing (Jandhyala §6).
Given `Window μ c u z w V a b`, `Global V z a`, `Global V w b`, `1 ≤ μ`, and
`Major V u z w a b d Finset.univ i₁ j₁`, define `δ := (d ^ 2 * b)⁻¹` and
equivalence classes `zGroup V z δ i` (z-gap ≤ δ). An `ActiveGroup` is a
`zGroup` containing two labels with `w`-gap `b`. We prove:
  * `moment_trace`: `∑ i, m μ i * z i * w i = constC c` (hence valuation `≤ 1 < a * b`),
  * `global_major_exists`: a `Major` edge exists in either `(z, w)` or `(w, z)` orientation,
  * `active_group_exists`: `zGroup V z δ i₁` is an `ActiveGroup`,
  * `no_strong_cell_duplicate`: no label `q ≠ p` in `p ∈ U`'s `(z, w)`-cell has
    `V(force u w p q) ≥ d ^ 3 * b` (using `CancellingTriple.triple_z_noncancel` when
    the cell or `w`-fibre has size 3, and box/moment/row elimination when size ≥ 4),
  * `no_duplicate_in_active`: distinct labels in `U` have `w`-gap `b`,
  * `active_ext_w_lt`: every edge from `p ∈ U` to `q ∉ U` has `V(force u w p q) < d ^ 3 * b`,
  * `active_internal_balance`: `V(∑ q ∈ U, m μ q * force u w p q) < d ^ 3 * b`,
  * `active_card_ge_three` and `active_card_le_five` (`3 ≤ U.card ≤ 5`),
  * `single_active_per_z_fibre`: each `z`-fibre contains at most one `ActiveGroup`,
  * `active_cancelling_triple`: every `ActiveGroup` of size 3 yields a `CancellingTriple`,
  * `active_size_split`: either some `ActiveGroup` (in `z` or `w`) has size ≥ 4, or
    every `ActiveGroup` (in both orientations) has size 3. -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b d : V.ValueGroup} {i j k r s p q : I} {U : Finset I}

private lemma realK_unit (hV : underC V) {x : ℝ} (hx : x ≠ 0) :
    V.valuation (realK x) = 1 :=
  const_unit hV (x : ℂ) (Complex.ofReal_ne_zero.mpr hx)

private lemma vg_mul_lt_left {x y z : V.ValueGroup} (h : y < z) (hx : 0 < x) :
    x * y < x * z := mul_lt_mul_of_pos_left h hx

private lemma vg_mul_lt_right {x y z : V.ValueGroup} (h : x < y) (hz : 0 < z) :
    x * z < y * z := mul_lt_mul_of_pos_right h hz

private lemma vg_mul_le_left {x y z : V.ValueGroup} (h : y ≤ z) :
    x * y ≤ x * z := mul_le_mul' le_rfl h

private lemma vg_mul_le_right {x y z : V.ValueGroup} (h : x ≤ y) :
    x * z ≤ y * z := mul_le_mul' h le_rfl

private lemma card_univ_I : (Finset.univ : Finset I).card = 6 := by decide

private lemma fintype_card_I : Fintype.card I = 6 := by decide

/-! ### Part 1: Moment trace `(8)` and global `Major` extraction -/

theorem moment_trace (E : Equations μ c u z w) :
    ∑ i, m μ i * z i * w i = constC c := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have h1 : ∑ i, m μ i * z i * w i =
      ∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∑ j, m μ j * force u z i j = z i := L.row i
    calc m μ i * z i * w i
        = m μ i * (∑ j, m μ j * force u z i j) * w i := by rw [hrow]
      _ = ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w i := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold force; ring
  have h2 : ∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w i =
      -(∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [E.symm j i]; ring
  have h2eq : (2 : K) * ∑ i, m μ i * z i * w i = (2 : K) * constC c := by
    calc (2 : K) * ∑ i, m μ i * z i * w i
        = (∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w i) +
            (∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w i) := by rw [← h1]; ring
      _ = (∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w i) -
            (∑ i, ∑ j, m μ i * m μ j * u i j ^ 3 * (z i - z j) * w j) := by
          rw [h2]; ring
      _ = ∑ i, ∑ j, m μ i * m μ j * (u i j ^ 3 * ((z i - z j) * (w i - w j))) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i, ∑ j, m μ i * m μ j * u i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases ij : i = j
          · subst j; simp [E.diag]
          · congr 1; linear_combination u i j * E.dist i j ij
      _ = 2 * constC c := E.energy
  have h2ne : (2 : K) ≠ 0 := fun e => (by norm_num : (2 : ℂ) ≠ 0)
    (constC.injective (by simpa only [map_ofNat, map_zero] using e))
  exact mul_left_cancel₀ h2ne h2eq

lemma moment_trace_le_one (H : Window μ c u z w V a b) :
    V.valuation (∑ i, m μ i * z i * w i) ≤ 1 := by
  rw [moment_trace H.E]
  exact (V.valuation_le_one_iff _).mpr (H.hv (c : ℂ))

lemma moment_trace_lt_ab (H : Window μ c u z w V a b) :
    V.valuation (∑ i, m μ i * z i * w i) < a * b :=
  (moment_trace_le_one H).trans_lt H.large

lemma global_zone (_H : Window μ c u z w V a b) (gz : Global V z a) (gw : Global V w b) :
    Zone V u z w a b Finset.univ :=
  ⟨fun i _ => box_mem.mpr ⟨gz i, gw i⟩, fun _ _ => Finset.mem_univ _,
    fun _ _ _ h => (h (Finset.mem_univ _)).elim⟩

theorem global_major_exists (_H : Window μ c u z w V a b)
    (gz : Global V z a) (gw : Global V w b)
    (D : Disrupted V u z w a b ∨ Disrupted V u w z b a) :
    ∃ i j d, Major V u z w a b d Finset.univ i j ∨
      Major V u w z b a d Finset.univ i j := by
  apply major_exists V u z w a b Finset.univ
  rcases D with ⟨i, j, X, hinv, _, _, _, _⟩ | ⟨i, j, X, hinv, _, _, _, _⟩
  · exact ⟨i, Finset.mem_univ _, j, Finset.mem_univ _,
      .inr (le_antisymm (V.valuation.map_sub_le (gw i) (gw j)) X.cross), hinv⟩
  · exact ⟨i, Finset.mem_univ _, j, Finset.mem_univ _,
      .inl (le_antisymm (V.valuation.map_sub_le (gz i) (gz j)) X.cross),
      (mul_comm a b).trans_le hinv⟩

/-! ### Part 2: Scale `δ`, `zGroup`, `ActiveGroup`, and basic bounds -/

def delta (d b : V.ValueGroup) : V.ValueGroup := (d ^ 2 * b)⁻¹

def zGroup (V : ValuationSubring K) (z : Point) (δ : V.ValueGroup) (i : I) : Finset I :=
  Finset.univ.filter fun j => V.valuation (z j - z i) ≤ δ

@[simp] lemma mem_zGroup {δ : V.ValueGroup} :
    j ∈ zGroup V z δ i ↔ V.valuation (z j - z i) ≤ δ := by simp [zGroup]

lemma self_mem_zGroup {δ : V.ValueGroup} (i : I) : i ∈ zGroup V z δ i := by simp

lemma zGroup_eq {δ : V.ValueGroup} (h : j ∈ zGroup V z δ i) :
    zGroup V z δ j = zGroup V z δ i := by
  have close := mem_zGroup.mp h
  ext t; rw [mem_zGroup, mem_zGroup]
  constructor
  · intro ht
    have := V.valuation.map_add_le ht close
    rwa [sub_add_sub_cancel] at this
  · intro ht
    rw [V.valuation.map_sub_swap] at close
    have := V.valuation.map_add_le ht close
    rwa [sub_add_sub_cancel] at this

lemma zGroup_gap {δ : V.ValueGroup} (hp : p ∈ zGroup V z δ i) (hq : q ∈ zGroup V z δ i) :
    V.valuation (z p - z q) ≤ δ := by
  have e1 := mem_zGroup.mp hp
  have e2 := mem_zGroup.mp hq
  rw [V.valuation.map_sub_swap] at e2
  have := V.valuation.map_add_le e1 e2
  rwa [sub_add_sub_cancel] at this

def ActiveGroup (V : ValuationSubring K) (z w : Point) (b δ : V.ValueGroup) (U : Finset I) : Prop :=
  (∃ i, U = zGroup V z δ i) ∧ ∃ p ∈ U, ∃ q ∈ U, V.valuation (w p - w q) = b

lemma ActiveGroup.mem_eq {δ : V.ValueGroup} (hU : ActiveGroup V z w b δ U) (hp : p ∈ U) :
    U = zGroup V z δ p := by
  obtain ⟨i, rfl⟩ := hU.1
  exact (zGroup_eq hp).symm

lemma ActiveGroup.close {δ : V.ValueGroup} (hU : ActiveGroup V z w b δ U)
    (hp : p ∈ U) (hq : q ∈ U) : V.valuation (z p - z q) ≤ δ := by
  obtain ⟨i, rfl⟩ := hU.1
  exact zGroup_gap hp hq

lemma ActiveGroup.out_gt {δ : V.ValueGroup} (hU : ActiveGroup V z w b δ U)
    (hp : p ∈ U) (hq : q ∉ U) : δ < V.valuation (z p - z q) := by
  by_contra! le
  rw [hU.mem_eq hp] at hq
  exact hq (mem_zGroup.mpr (by rwa [V.valuation.map_sub_swap]))

lemma delta_pos (hd : 0 < d) (hb : 0 < b) : 0 < delta d b :=
  inv_pos.mpr (mul_pos (pow_pos hd 2) hb)

lemma delta_lt_a (H : Window μ c u z w V a b) (hl : a * b ≤ d) :
    delta d b < a := by
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le hl
  have hd1 : 1 < d := H.large.trans_le hl
  have hmul : 1 < a * (d ^ 2 * b) := by
    calc (1 : V.ValueGroup) < a * b := H.large
      _ = a * (1 * b) := by rw [one_mul]
      _ < a * (d ^ 2 * b) := vg_mul_lt_left
          (vg_mul_lt_right (one_lt_pow₀ hd1 (by decide : 2 ≠ 0)) H.bp) H.ap
  unfold delta
  calc (d ^ 2 * b)⁻¹ = 1 * (d ^ 2 * b)⁻¹ := (one_mul _).symm
    _ < (a * (d ^ 2 * b)) * (d ^ 2 * b)⁻¹ := vg_mul_lt_right hmul (delta_pos hd H.bp)
    _ = a := mul_inv_cancel_right₀ (mul_pos (pow_pos hd 2) H.bp).ne' a

lemma Major.z_ge_delta {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hw : V.valuation (w p - w q) = b) :
    delta d b ≤ V.valuation (z p - z q) := by
  have ne : p ≠ q := gap_ne H.bp hw
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have hu : V.valuation (u p q) ≤ d := M.best p (Finset.mem_univ _) q (Finset.mem_univ _) (.inr hw)
  have met := Cancellation.metric H.E V ne
  rw [hw] at met
  have hle : V.valuation (u p q) ^ 2 * V.valuation (z p - z q) * b ≤ d ^ 2 * V.valuation (z p - z q) * b :=
    vg_mul_le_right (vg_mul_le_right (pow_le_pow_left₀ zero_le hu 2))
  rw [met] at hle
  unfold delta
  have hmul : (d ^ 2 * b)⁻¹ * 1 ≤ (d ^ 2 * b)⁻¹ * (d ^ 2 * b * V.valuation (z p - z q)) :=
    vg_mul_le_left (by calc (1 : V.ValueGroup) ≤ d ^ 2 * V.valuation (z p - z q) * b := hle
      _ = d ^ 2 * b * V.valuation (z p - z q) := by ac_rfl)
  rwa [mul_one, inv_mul_cancel_left₀ (mul_pos (pow_pos hd 2) H.bp).ne'] at hmul

lemma Major.u_eq_d_iff_z_eq_delta {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hw : V.valuation (w p - w q) = b) :
    V.valuation (u p q) = d ↔ V.valuation (z p - z q) = delta d b := by
  have ne : p ≠ q := gap_ne H.bp hw
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have met := Cancellation.metric H.E V ne
  rw [hw] at met
  have hdb_ne : d ^ 2 * b ≠ 0 := (mul_pos (pow_pos hd 2) H.bp).ne'
  constructor
  · intro hu; rw [hu] at met
    unfold delta
    apply mul_left_cancel₀ hdb_ne
    rw [mul_inv_cancel₀ hdb_ne]
    calc d ^ 2 * b * V.valuation (z p - z q) = d ^ 2 * V.valuation (z p - z q) * b := by ac_rfl
      _ = 1 := met
  · intro hz; rw [hz] at met
    unfold delta at met
    have hsq : V.valuation (u p q) ^ 2 = d ^ 2 := by
      apply mul_right_cancel₀ (mul_pos (inv_pos.mpr (mul_pos (pow_pos hd 2) H.bp)) H.bp).ne'
      calc V.valuation (u p q) ^ 2 * ((d ^ 2 * b)⁻¹ * b)
          = V.valuation (u p q) ^ 2 * (d ^ 2 * b)⁻¹ * b := by ac_rfl
        _ = 1 := met
        _ = (d ^ 2 * b) * (d ^ 2 * b)⁻¹ := (mul_inv_cancel₀ hdb_ne).symm
        _ = d ^ 2 * ((d ^ 2 * b)⁻¹ * b) := by ac_rfl
    exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq

lemma Major.z_gt_delta_imp_force_lt {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hw : V.valuation (w p - w q) = b)
    (hz : delta d b < V.valuation (z p - z q)) :
    V.valuation (force u w p q) < d ^ 3 * b := by
  have hu_le : V.valuation (u p q) ≤ d := M.best p (Finset.mem_univ _) q (Finset.mem_univ _) (.inr hw)
  have hu_lt : V.valuation (u p q) < d := hu_le.lt_of_ne fun heq =>
    hz.ne' ((M.u_eq_d_iff_z_eq_delta H hw).mp heq)
  rw [force, map_mul, map_pow, hw]
  exact vg_mul_lt_right (pow_lt_pow_left₀ hu_lt zero_le (by decide : 3 ≠ 0)) H.bp

lemma Major.w_force_eq_peak_of_z_le_delta {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hw : V.valuation (w p - w q) = b)
    (hz : V.valuation (z p - z q) ≤ delta d b) :
    V.valuation (u p q) = d ∧ V.valuation (force u w p q) = d ^ 3 * b := by
  have hzeq : V.valuation (z p - z q) = delta d b := le_antisymm hz (M.z_ge_delta H hw)
  have hu : V.valuation (u p q) = d := (M.u_eq_d_iff_z_eq_delta H hw).mpr hzeq
  exact ⟨hu, by rw [force, map_mul, map_pow, hu, hw]⟩

lemma Major.active_group_exists {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) :
    ActiveGroup V z w b (delta d b) (zGroup V z (delta d b) i₁) := by
  have hzeq : V.valuation (z j₁ - z i₁) = delta d b := by
    rw [V.valuation.map_sub_swap]
    exact (M.u_eq_d_iff_z_eq_delta H M.gap).mp M.hit
  exact ⟨⟨i₁, rfl⟩, i₁, self_mem_zGroup i₁, j₁, mem_zGroup.mpr hzeq.le, M.gap⟩

lemma Major.z_sep_w_force_lt {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hz : V.valuation (z p - z q) = a) :
    V.valuation (force u w p q) < d ^ 3 * b := by
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have hd1 : 1 < d := H.large.trans_le M.large
  have hu : V.valuation (u p q) ≤ d := M.best p (Finset.mem_univ _) q (Finset.mem_univ _) (.inl hz)
  apply lt_of_mul_lt_mul_right _ H.ap.le
  rw [← hz, ← map_mul, L.work p q (gap_ne H.ap hz), hz, mul_assoc, mul_comm b a]
  exact hu.trans_lt ((show d < d ^ 3 by
    simpa only [pow_one] using pow_lt_pow_right₀ hd1 (by decide : 1 < 3)).trans_le
    (le_mul_of_one_le_right zero_le H.large.le))

lemma Major.w_sep_z_force_le {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hw : V.valuation (w p - w q) = b) :
    V.valuation (force u z p q) ≤ d / b := by
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have hu : V.valuation (u p q) ≤ d := M.best p (Finset.mem_univ _) q (Finset.mem_univ _) (.inr hw)
  rw [le_div_iff₀ H.bp, ← hw, ← map_mul, L.work p q (gap_ne H.bp hw)]
  exact hu

lemma Major.cell_force_gt_peak {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (pq : p ≠ q)
    (hz : V.valuation (z p - z q) ≤ delta d b) (hw : V.valuation (w p - w q) < b) :
    d ^ 3 * b < V.valuation (force u w p q) := by
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have hzp : 0 < V.valuation (z p - z q) := Cancellation.gap_pos H.E V pq
  have met := Cancellation.metric H.E V pq
  have hprod : V.valuation (z p - z q) * V.valuation (w p - w q) < delta d b * b :=
    (vg_mul_le_right hz).trans_lt (vg_mul_lt_left hw (delta_pos hd H.bp))
  have hdb : delta d b * b = (d ^ 2)⁻¹ := by
    unfold delta; rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
  rw [hdb] at hprod
  have hu_gt : d < V.valuation (u p q) := by
    by_contra! le
    have h1 : V.valuation (u p q) ^ 2 * (V.valuation (z p - z q) * V.valuation (w p - w q)) <
        d ^ 2 * (d ^ 2)⁻¹ := by
      have : V.valuation (u p q) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ zero_le le 2
      exact (vg_mul_le_right this).trans_lt (vg_mul_lt_left hprod (pow_pos hd 2))
    rw [← mul_assoc, met, mul_inv_cancel₀ (pow_pos hd 2).ne'] at h1
    exact lt_irrefl 1 h1
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have hw_eq : force u w p q * (z p - z q) = u p q := by
    simpa only [Function.comp_apply, Equiv.refl_apply] using L.work p q pq
  rw [show V.valuation (force u w p q) = V.valuation (u p q) / V.valuation (z p - z q) by
    rw [eq_div_iff hzp.ne', ← map_mul, hw_eq]]
  rw [lt_div_iff₀ hzp]
  calc d ^ 3 * b * V.valuation (z p - z q)
      ≤ d ^ 3 * b * delta d b := vg_mul_le_left hz
    _ = d := by
        unfold delta
        calc d ^ 3 * b * (d ^ 2 * b)⁻¹ = d * ((d ^ 2 * b) * (d ^ 2 * b)⁻¹) := by
              rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
          _ = d * 1 := by rw [mul_inv_cancel₀ (mul_pos (pow_pos hd 2) H.bp).ne']
          _ = d := mul_one d
    _ < V.valuation (u p q) := hu_gt

lemma Major.swap_of_cross {i₁ j₁ : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    (H : Window μ c u z w V a b) (hz : V.valuation (z p - z q) = a)
    (hw : V.valuation (w p - w q) ≤ delta d a) :
    Major V u w z b a d Finset.univ p q := by
  have ne : p ≠ q := gap_ne H.ap hz
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have hu_le : V.valuation (u p q) ≤ d := M.best p (Finset.mem_univ _) q (Finset.mem_univ _) (.inl hz)
  have met := Cancellation.metric H.E V ne
  rw [hz] at met
  have hu_ge : d ≤ V.valuation (u p q) := by
    by_contra! lt
    have h1 : V.valuation (u p q) ^ 2 * a * V.valuation (w p - w q) < d ^ 2 * a * delta d a := by
      have hsq : V.valuation (u p q) ^ 2 < d ^ 2 := pow_lt_pow_left₀ lt zero_le (by decide : 2 ≠ 0)
      have hpos : 0 < V.valuation (w p - w q) := Cancellation.gap_pos H.E.swap V ne
      exact (vg_mul_lt_right (vg_mul_lt_right hsq H.ap) hpos).trans_le
        (vg_mul_le_left hw)
    rw [met, show d ^ 2 * a * delta d a = 1 by
      unfold delta; exact mul_inv_cancel₀ (mul_pos (pow_pos hd 2) H.ap).ne'] at h1
    exact lt_irrefl 1 h1
  exact ⟨Finset.mem_univ _, Finset.mem_univ _, hz, le_antisymm hu_le hu_ge,
    (mul_comm b a).trans_le M.large, fun x _ y _ hc => M.best x (Finset.mem_univ _) y (Finset.mem_univ _) hc.symm⟩

/-! ### Part 3: Cell-duplicate elimination (`|F_p| ≥ 4`, `|W_p| = 3`, `|W_p| ≥ 4`) -/

private lemma z_fibre_card_le_five (H : Window μ c u z w V a b) (p : I) :
    (Finset.univ.filter fun t => V.valuation (z t - z p) < a).card ≤ 5 := by
  let Z := Finset.univ.filter fun t => V.valuation (z t - z p) < a
  by_contra! hgt
  have hZ : Z = Finset.univ := Finset.eq_univ_of_card Z (by
    have h1 : Z.card ≤ 6 := (Finset.card_le_univ Z).trans_eq fintype_card_I
    have h2 : 5 < Z.card := hgt
    rw [fintype_card_I]; omega)
  obtain ⟨c₀, hc₀⟩ := H.attains
  have hall : ∀ t : I, V.valuation (z t - z c₀) < a := fun t => by
    have htZ : t ∈ Z := hZ.symm ▸ Finset.mem_univ t
    have hcZ : c₀ ∈ Z := hZ.symm ▸ Finset.mem_univ c₀
    have ht : V.valuation (z t - z p) < a := (Finset.mem_filter.mp htZ).2
    have hc : V.valuation (z c₀ - z p) < a := (Finset.mem_filter.mp hcZ).2
    rw [V.valuation.map_sub_swap] at hc
    simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt ht hc
  have hM_pos : 0 < ∑ t : I, mass μ t :=
    Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) Finset.univ_nonempty
  have hM_val : V.valuation (∑ t : I, m μ t) = 1 := by
    rw [show ∑ t : I, m μ t = realK (∑ t : I, mass μ t) by
      rw [map_sum]; exact Finset.sum_congr rfl fun t _ => real_mass μ t]
    exact realK_unit H.hv hM_pos.ne'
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

private lemma isolated_corner_impossible (H : Window μ c u z w V a b) (q : I)
    (hzq : V.valuation (z q) = a)
    (hz : ∀ t, t ≠ q → V.valuation (z q - z t) = a)
    (hw : ∀ t, t ≠ q → V.valuation (w q - w t) = b) : False := by
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have hsm : V.valuation (∑ t : I, m μ t * force u z q t) < a := by
    apply smallSum H.ap
    intro t _
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases qt : q = t
    · subst t; simp [force, H.ap]
    · have met := Cancellation.metric H.E V qt
      rw [hz t (Ne.symm qt), hw t (Ne.symm qt)] at met
      have hu_lt : V.valuation (u q t) < 1 := by
        by_contra! ge
        have h1 : 1 < V.valuation (u q t) ^ 2 * a * b := by
          calc (1 : V.ValueGroup) < a * b := H.large
            _ = 1 * a * b := by rw [one_mul]
            _ ≤ V.valuation (u q t) ^ 2 * a * b :=
              vg_mul_le_right (vg_mul_le_right (one_le_pow₀ ge))
        exact h1.ne' met
      rw [force, map_mul, map_pow, hz t (Ne.symm qt)]
      simpa only [one_mul] using vg_mul_lt_right (pow_lt_one₀ zero_le hu_lt (by decide : 3 ≠ 0)) H.ap
  rw [L.row q, hzq] at hsm
  exact lt_irrefl a hsm

private lemma no_cell_card_ge_four (H : Window μ c u z w V a b)
    (gz : Global V z a) (gw : Global V w b)
    {p r : I} (hr_z : V.valuation (z r - z p) < a) (hr_w : V.valuation (w r - w p) = b) :
    (Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b).card ≤ 3 := by
  let F := Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b
  by_contra! hgt
  have hgt' : 3 < F.card := hgt
  have hF_ge4 : 4 ≤ F.card := by omega
  have hr_out : r ∈ Fᶜ := Finset.mem_compl.mpr fun hr =>
    (Finset.mem_filter.mp hr).2.2.ne hr_w
  have hF_eq4 : F.card = 4 := by
    by_contra hne
    have hF_le6 : F.card ≤ 6 := (Finset.card_le_univ F).trans_eq fintype_card_I
    have hcard1 : Fᶜ.card = 1 := by
      have hpos : 1 ≤ Fᶜ.card := Finset.card_pos.mpr ⟨r, hr_out⟩
      have hsum : F.card + Fᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I]
      omega
    have hFc1 : Fᶜ = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr_out, fun y hy =>
      Finset.card_le_one.mp hcard1.le y hy r hr_out⟩
    have hsub : Finset.univ ⊆ Finset.univ.filter fun t => V.valuation (z t - z p) < a := by
      intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases ht : t ∈ F
      · exact (Finset.mem_filter.mp ht).2.1
      · have htr : t = r := Finset.mem_singleton.mp (hFc1 ▸ Finset.mem_compl.mpr ht)
        rwa [htr]
    have h6 : 6 ≤ (Finset.univ.filter fun t => V.valuation (z t - z p) < a).card :=
      card_univ_I.symm.trans_le (Finset.card_le_card hsub)
    exact not_lt_of_ge (z_fibre_card_le_five H p) (by omega)
  have hFc2 : Fᶜ.card = 2 := by
    have hsum : F.card + Fᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I]
    omega
  have hex_s : ∃ s ∈ Fᶜ, s ≠ r := by
    by_contra! hall
    have hle1 : Fᶜ.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => (hall x hx).trans (hall y hy).symm
    omega
  obtain ⟨s, hs_out, hsr⟩ := hex_s
  have hFc_eq : Fᶜ = {r, s} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hr_out, Finset.singleton_subset_iff.mpr hs_out⟩)
    (by rw [Finset.card_pair hsr.symm, hFc2])).symm
  have hsum_z : (∑ t ∈ F, m μ t * z t) + m μ r * z r + m μ s * z s = 0 := by
    have := Finset.sum_add_sum_compl F (fun t => m μ t * z t)
    rw [hFc_eq, Finset.sum_pair hsr.symm, H.E.left.1] at this
    linear_combination this
  have hsum_w : (∑ t ∈ F, m μ t * w t) + m μ r * w r + m μ s * w s = 0 := by
    have := Finset.sum_add_sum_compl F (fun t => m μ t * w t)
    rw [hFc_eq, Finset.sum_pair hsr.symm, H.E.right.1] at this
    linear_combination this
  have hM_pos : 0 < ∑ t ∈ F, mass μ t :=
    Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) (Finset.card_pos.mp (by omega))
  have hMF_eq : ∑ t ∈ F, m μ t = realK (∑ t ∈ F, mass μ t) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ => real_mass μ t
  have hMF_val : V.valuation (∑ t ∈ F, m μ t) = 1 := by
    rw [hMF_eq]; exact realK_unit H.hv hM_pos.ne'
  have hMr_pos : 0 < mass μ r := mass_pos_of_pos H.hm r
  have hMs_pos : 0 < mass μ s := mass_pos_of_pos H.hm s
  obtain ⟨c₀, hc₀⟩ := H.attains
  by_cases hzp : V.valuation (z p) = a
  · have hs_z_rel : V.valuation (z s + realK ((∑ t ∈ F, mass μ t + mass μ r) / mass μ s) * z p) < a := by
      have hrew : m μ s * (z s + realK ((∑ t ∈ F, mass μ t + mass μ r) / mass μ s) * z p) =
          -(∑ t ∈ F, m μ t * (z t - z p)) - m μ r * (z r - z p) := by
        have hms_k : m μ s * realK ((∑ t ∈ F, mass μ t + mass μ r) / mass μ s) =
            (∑ t ∈ F, m μ t) + m μ r := by
          rw [← real_mass μ s, hMF_eq, ← real_mass μ r, ← map_add, ← map_mul,
            mul_div_cancel₀ _ hMs_pos.ne']
        have hdiff : ∑ t ∈ F, m μ t * (z t - z p) =
            (∑ t ∈ F, m μ t * z t) - (∑ t ∈ F, m μ t) * z p := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        linear_combination hsum_z + z p * hms_k + hdiff
      have hval := congrArg V.valuation hrew
      rw [map_mul, mval H.hv H.hm, one_mul] at hval
      rw [hval]
      apply V.valuation.map_sub_lt
      · rw [V.valuation.map_neg]
        exact smallSum H.ap fun t ht => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp ht).2.1
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hr_z
    have hcoeff_pos : 0 < (∑ t ∈ F, mass μ t + mass μ r) / mass μ s :=
      div_pos (add_pos hM_pos hMr_pos) hMs_pos
    have hz_s_eq : V.valuation (z s) = a := by
      have hcval : V.valuation (realK ((∑ t ∈ F, mass μ t + mass μ r) / mass μ s) * z p) = a := by
        rw [map_mul, realK_unit H.hv hcoeff_pos.ne', one_mul, hzp]
      have := V.valuation.map_sub_eq_of_lt_right (hs_z_rel.trans_eq hcval.symm)
      rw [add_sub_cancel_right] at this
      exact this.trans hcval
    have hz_s_sep : ∀ t, t ≠ s → V.valuation (z s - z t) = a := fun t hts => by
      have ht_close : V.valuation (z t - z p) < a := by
        by_cases ht : t ∈ F
        · exact (Finset.mem_filter.mp ht).2.1
        · have htr : t = r := by
            rcases Finset.mem_insert.mp (hFc_eq ▸ Finset.mem_compl.mpr ht) with h | h
            · exact h
            · exact (hts (Finset.mem_singleton.mp h)).elim
          rwa [htr]
      have hc1_pos : 0 < 1 + (∑ t ∈ F, mass μ t + mass μ r) / mass μ s := by linarith
      have hc1_val : V.valuation (realK (1 + (∑ t ∈ F, mass μ t + mass μ r) / mass μ s) * z p) = a := by
        rw [map_mul, realK_unit H.hv hc1_pos.ne', one_mul, hzp]
      have hrew : z s - z t =
          (z s + realK ((∑ t ∈ F, mass μ t + mass μ r) / mass μ s) * z p) - (z t - z p) -
          realK (1 + (∑ t ∈ F, mass μ t + mass μ r) / mass μ s) * z p := by
        rw [map_add, map_one]; ring
      rw [hrew, V.valuation.map_sub_eq_of_lt_right
        ((V.valuation.map_sub_lt hs_z_rel ht_close).trans_eq hc1_val.symm), hc1_val]
    by_cases hwp : V.valuation (w p) = b
    · have htr : V.valuation (∑ t : I, m μ t * z t * w t) < a * b := moment_trace_lt_ab H
      have hsum_tr : (∑ t ∈ F, m μ t * z t * w t) + m μ r * z r * w r + m μ s * z s * w s =
          ∑ t : I, m μ t * z t * w t := by
        have := Finset.sum_add_sum_compl F (fun t => m μ t * z t * w t)
        rw [hFc_eq, Finset.sum_pair hsr.symm] at this
        linear_combination this
      have hsub_tr : V.valuation ((∑ t ∈ F, m μ t * z t * w t) + m μ r * z r * w r +
          m μ s * z s * w s - z p * ((∑ t ∈ F, m μ t * w t) + m μ r * w r + m μ s * w s)) < a * b := by
        rw [hsum_tr, hsum_w, mul_zero, sub_zero]; exact htr
      have hsimp_tr : (∑ t ∈ F, m μ t * z t * w t) + m μ r * z r * w r + m μ s * z s * w s -
          z p * ((∑ t ∈ F, m μ t * w t) + m μ r * w r + m μ s * w s) =
          (∑ t ∈ F, m μ t * (z t - z p) * w t) + m μ r * (z r - z p) * w r +
            m μ s * (z s - z p) * w s := by
        have hF : ∑ t ∈ F, m μ t * (z t - z p) * w t =
            (∑ t ∈ F, m μ t * z t * w t) - z p * (∑ t ∈ F, m μ t * w t) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hF]; ring
      rw [hsimp_tr] at hsub_tr
      have hF_tr : V.valuation (∑ t ∈ F, m μ t * (z t - z p) * w t) < a * b :=
        smallSum (mul_pos H.ap H.bp) fun t ht => by
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
          exact (vg_mul_le_left (gw t)).trans_lt (vg_mul_lt_right (Finset.mem_filter.mp ht).2.1 H.bp)
      have hr_tr : V.valuation (m μ r * (z r - z p) * w r) < a * b := by
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (vg_mul_le_left (gw r)).trans_lt (vg_mul_lt_right hr_z H.bp)
      have hs_tr : V.valuation (m μ s * (z s - z p) * w s) < a * b := by
        have := V.valuation.map_sub_lt (V.valuation.map_sub_lt hsub_tr hF_tr) hr_tr
        have heq : (∑ t ∈ F, m μ t * (z t - z p) * w t) + m μ r * (z r - z p) * w r +
            m μ s * (z s - z p) * w s - (∑ t ∈ F, m μ t * (z t - z p) * w t) -
            m μ r * (z r - z p) * w r = m μ s * (z s - z p) * w s := by ring
        rwa [heq] at this
      have hps : s ≠ p := fun e => (Finset.mem_compl.mp hs_out)
        (e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap], by simp [H.bp]⟩)
      rw [map_mul, map_mul, mval H.hv H.hm, one_mul, hz_s_sep p hps.symm] at hs_tr
      have hws_lt : V.valuation (w s) < b := lt_of_mul_lt_mul_left hs_tr H.ap.le
      have hwr_eq : V.valuation (w r) = b := by
        have hF_w : V.valuation (∑ t ∈ F, m μ t * w t) = b := by
          have hrew : ∑ t ∈ F, m μ t * w t =
              (∑ t ∈ F, m μ t) * w p + ∑ t ∈ F, m μ t * (w t - w p) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ => by ring
          have hsm : V.valuation (∑ t ∈ F, m μ t * (w t - w p)) < b :=
            smallSum H.bp fun t ht => by
              rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp ht).2.2
          rw [hrew, V.valuation.map_add_eq_of_lt_left
            (by rw [map_mul, hMF_val, one_mul, hwp]; exact hsm), map_mul, hMF_val, one_mul, hwp]
        have heq : m μ r * w r = -(∑ t ∈ F, m μ t * w t) - m μ s * w s := by linear_combination hsum_w
        have hv := congrArg V.valuation heq
        rw [map_mul, mval H.hv H.hm, one_mul, V.valuation.map_sub_eq_of_lt_left
          (by rw [V.valuation.map_neg, hF_w, map_mul, mval H.hv H.hm, one_mul]; exact hws_lt),
          V.valuation.map_neg, hF_w] at hv
        exact hv
      have hws_sep : ∀ t, t ≠ s → V.valuation (w s - w t) = b := fun t hts => by
        have ht_eq : V.valuation (w t) = b := by
          by_cases ht : t ∈ F
          · have := V.valuation.map_add_eq_of_lt_right (x := w t - w p) (y := w p)
              (by rw [hwp]; exact (Finset.mem_filter.mp ht).2.2)
            rwa [sub_add_cancel, hwp] at this
          · have htr : t = r := by
              rcases Finset.mem_insert.mp (hFc_eq ▸ Finset.mem_compl.mpr ht) with h | h
              · exact h
              · exact (hts (Finset.mem_singleton.mp h)).elim
            rwa [htr]
        have := V.valuation.map_sub_eq_of_lt_right (x := w s) (y := w t) (by rwa [ht_eq])
        rwa [ht_eq] at this
      exact isolated_corner_impossible H s hz_s_eq hz_s_sep hws_sep
    · have hw_plt : V.valuation (w p) < b := (gw p).lt_of_ne hwp
      have hw_F_lt : ∀ t ∈ F, V.valuation (w t) < b := fun t ht => by
        have := V.valuation.map_add_lt (Finset.mem_filter.mp ht).2.2 hw_plt
        rwa [sub_add_cancel] at this
      have hwr_eq : V.valuation (w r) = b := by
        have := V.valuation.map_add_eq_of_lt_right (x := w p) (y := w r - w p) (by rwa [hr_w])
        rw [add_sub_cancel, hr_w] at this; exact this
      have hws_rel : V.valuation (w s + realK (mass μ r / mass μ s) * w r) < b := by
        have hrew : m μ s * (w s + realK (mass μ r / mass μ s) * w r) =
            -(∑ t ∈ F, m μ t * w t) := by
          have hms_k : m μ s * realK (mass μ r / mass μ s) = m μ r := by
            rw [← real_mass μ s, ← real_mass μ r, ← map_mul, mul_div_cancel₀ _ hMs_pos.ne']
          linear_combination hsum_w + w r * hms_k
        have hval := congrArg V.valuation hrew
        rw [map_mul, mval H.hv H.hm, one_mul, V.valuation.map_neg] at hval
        rw [hval]
        exact smallSum H.bp fun t ht => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hw_F_lt t ht
      have hws_eq : V.valuation (w s) = b := by
        have hcval : V.valuation (realK (mass μ r / mass μ s) * w r) = b := by
          rw [map_mul, realK_unit H.hv (div_pos hMr_pos hMs_pos).ne',
            one_mul, hwr_eq]
        have := V.valuation.map_sub_eq_of_lt_right (hws_rel.trans_eq hcval.symm)
        rw [add_sub_cancel_right] at this; exact this.trans hcval
      have hws_sep : ∀ t, t ≠ s → V.valuation (w s - w t) = b := fun t hts => by
        by_cases ht : t ∈ F
        · have := V.valuation.map_sub_eq_of_lt_left (x := w s) (y := w t)
            (by rw [hws_eq]; exact hw_F_lt t ht)
          rwa [hws_eq] at this
        · have htr : t = r := by
            rcases Finset.mem_insert.mp (hFc_eq ▸ Finset.mem_compl.mpr ht) with h | h
            · exact h
            · exact (hts (Finset.mem_singleton.mp h)).elim
          rw [htr]
          have hc1 : 0 < 1 + mass μ r / mass μ s := by positivity
          have hcval : V.valuation (realK (1 + mass μ r / mass μ s) * w r) = b := by
            rw [map_mul, realK_unit H.hv hc1.ne', one_mul, hwr_eq]
          have hrew : w s - w r = (w s + realK (mass μ r / mass μ s) * w r) -
              realK (1 + mass μ r / mass μ s) * w r := by rw [map_add, map_one]; ring
          rw [hrew, V.valuation.map_sub_eq_of_lt_right (hws_rel.trans_eq hcval.symm), hcval]
      exact isolated_corner_impossible H s hz_s_eq hz_s_sep hws_sep
  · have hz_plt : V.valuation (z p) < a := (gz p).lt_of_ne hzp
    have hz_F_lt : ∀ t ∈ F, V.valuation (z t) < a := fun t ht => by
      have := V.valuation.map_add_lt (Finset.mem_filter.mp ht).2.1 hz_plt
      rwa [sub_add_cancel] at this
    have hz_r_lt : V.valuation (z r) < a := by
      have := V.valuation.map_add_lt hr_z hz_plt
      rwa [sub_add_cancel] at this
    have hc_in : c₀ ∈ Fᶜ := Finset.mem_compl.mpr fun hc => (hz_F_lt c₀ hc).ne hc₀.1
    have hcs : c₀ = s := by
      rcases Finset.mem_insert.mp (hFc_eq ▸ hc_in) with h | h
      · exact (hz_r_lt.ne (h ▸ hc₀.1)).elim
      · exact Finset.mem_singleton.mp h
    have heq : m μ s * z s = -(∑ t ∈ F, m μ t * z t) - m μ r * z r := by linear_combination hsum_z
    have hval := congrArg V.valuation heq
    have hzs_eq : V.valuation (z s) = a := by rw [← hcs]; exact hc₀.1
    rw [map_mul, mval H.hv H.hm, one_mul, hzs_eq] at hval
    have hF_lt : V.valuation (∑ t ∈ F, m μ t * z t) < a :=
      smallSum H.ap fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hz_F_lt t ht
    have hsm : V.valuation (-(∑ t ∈ F, m μ t * z t) - m μ r * z r) < a :=
      V.valuation.map_sub_lt (by rwa [V.valuation.map_neg])
        (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hz_r_lt)
    exact hsm.ne hval.symm

private lemma strong_imp_z_gt {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    {x y : I} (xy : x ≠ y) (hw : V.valuation (w x - w y) < b)
    (hge : d ^ 3 * b ≤ V.valuation (force u w x y)) :
    d / b < V.valuation (force u z x y) ∧ a < V.valuation (force u z x y) := by
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have hwp : 0 < V.valuation (w x - w y) := Cancellation.gap_pos H.E.swap V xy
  have hmet := Cancellation.metric H.E V xy
  have hpow : (d / b) ^ 3 < V.valuation (force u z x y) ^ 3 := by
    have hLHS : (d / b) ^ 3 * b ^ 4 = d ^ 3 * b := by
      rw [div_pow, show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, ← mul_assoc,
        div_mul_cancel₀ _ (pow_pos H.bp 3).ne']
    have hRHS : V.valuation (force u z x y) ^ 3 * V.valuation (w x - w y) ^ 4 =
        V.valuation (force u w x y) := by
      unfold force; simp only [map_mul, map_pow]
      calc (V.valuation (u x y) ^ 3 * V.valuation (z x - z y)) ^ 3 * V.valuation (w x - w y) ^ 4
          = (V.valuation (u x y) ^ 3 * V.valuation (w x - w y)) *
              (V.valuation (u x y) ^ 2 * V.valuation (z x - z y) * V.valuation (w x - w y)) ^ 3 := by
                simp only [mul_pow, ← pow_mul]
                have e1 : V.valuation (u x y) ^ (3 * 3) = V.valuation (u x y) ^ 3 * V.valuation (u x y) ^ (2 * 3) := by
                  rw [← pow_add]
                have e2 : V.valuation (w x - w y) ^ 4 = V.valuation (w x - w y) * V.valuation (w x - w y) ^ 3 := by
                  rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
                rw [e1, e2]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = V.valuation (u x y) ^ 3 * V.valuation (w x - w y) := by rw [hmet, one_pow, mul_one]
    have hFz_pos : 0 < V.valuation (force u z x y) := by
      rw [force, map_mul, map_pow]
      exact mul_pos (pow_pos (Cancellation.inverse_pos H.E V xy) 3) (Cancellation.gap_pos H.E V xy)
    have hmul : (d / b) ^ 3 * b ^ 4 < V.valuation (force u z x y) ^ 3 * b ^ 4 := by
      calc (d / b) ^ 3 * b ^ 4 = d ^ 3 * b := hLHS
        _ ≤ V.valuation (force u w x y) := hge
        _ = V.valuation (force u z x y) ^ 3 * V.valuation (w x - w y) ^ 4 := hRHS.symm
        _ < V.valuation (force u z x y) ^ 3 * b ^ 4 :=
            vg_mul_lt_left (pow_lt_pow_left₀ hw zero_le (by decide : 4 ≠ 0)) (pow_pos hFz_pos 3)
    exact lt_of_mul_lt_mul_right hmul (pow_pos H.bp 4).le
  have hdb : d / b < V.valuation (force u z x y) :=
    (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp hpow
  exact ⟨hdb, ((le_div_iff₀ H.bp).mpr M.large).trans_lt hdb⟩

private lemma no_unique_max_w_row (H : Window μ c u z w V a b) (gw : Global V w b)
    {x y : I} {B : V.ValueGroup} (hB : b < B) (hxy : B ≤ V.valuation (force u w x y))
    (hother : ∀ l, l ≠ x → l ≠ y → V.valuation (force u w x l) < B) : False := by
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have hsum : ∑ l ∈ Finset.univ.erase y, m μ l * force u w x l =
      w x - m μ y * force u w x y := by
    have htot := L.row x
    rw [← Finset.sum_erase_add _ (fun l => m μ l * force u w x l) (Finset.mem_univ y)] at htot
    linear_combination htot
  have hsm : V.valuation (∑ l ∈ Finset.univ.erase y, m μ l * force u w x l) < B := by
    apply smallSum (H.bp.trans hB)
    intro l hl
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases lx : l = x
    · subst l; simp [force, H.bp.trans hB]
    · exact hother l lx (Finset.mem_erase.mp hl).1
  rw [hsum] at hsm
  have hbig : V.valuation (w x - m μ y * force u w x y) = V.valuation (force u w x y) := by
    rw [V.valuation.map_sub_eq_of_lt_right
      (by rw [map_mul, mval H.hv H.hm, one_mul]; exact ((gw x).trans_lt hB).trans_le hxy),
      map_mul, mval H.hv H.hm, one_mul]
  rw [hbig] at hsm
  exact hsm.not_ge hxy

/-- Key cell-exclusion lemma: for any label `p` in an `ActiveGroup`, no other label `q`
in the same `(z, w)`-cell can exert a `w`-force of valuation `≥ d ^ 3 * b`. -/
theorem no_strong_cell_duplicate {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    (hU : ActiveGroup V z w b (delta d b) U)
    (hp : p ∈ U) (pq : p ≠ q)
    (hzpq : V.valuation (z p - z q) < a) (hwpq : V.valuation (w p - w q) < b) :
    V.valuation (force u w p q) < d ^ 3 * b := by
  by_contra! hge
  set δ := delta d b
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have hd1 : 1 < d := H.large.trans_le M.large
  have hδ_lt_a : δ < a := delta_lt_a H M.large
  have hpeak_gt_b : b < d ^ 3 * b := M.high H
  have hpeak_pos : 0 < d ^ 3 * b := H.bp.trans hpeak_gt_b
  -- Witness r ∈ U with V(w r - w p) = b.
  have hex_r : ∃ r ∈ U, V.valuation (w r - w p) = b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hU.2
    by_cases hxp : V.valuation (w x - w p) = b
    · exact ⟨x, hx, hxp⟩
    · have hxl : V.valuation (w x - w p) < b := (V.valuation.map_sub_le (gw x) (gw p)).lt_of_ne hxp
      have hyp : V.valuation (w y - w p) = b := by
        by_contra hne
        have hyl : V.valuation (w y - w p) < b := (V.valuation.map_sub_le (gw y) (gw p)).lt_of_ne hne
        rw [V.valuation.map_sub_swap] at hyl
        exact (V.valuation.map_add_lt hxl hyl).ne (by rwa [sub_add_sub_cancel])
      exact ⟨y, hy, hyp⟩
  obtain ⟨r, hrU, hr_w⟩ := hex_r
  have hr_z : V.valuation (z r - z p) < a := (hU.close hrU hp).trans_lt hδ_lt_a
  -- Cell F and w-fibre W around p.
  let F := Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b
  let W := Finset.univ.filter fun t => V.valuation (w t - w p) < b
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap], by simp [H.bp]⟩
  have hqF : q ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [V.valuation.map_sub_swap],
    by rwa [V.valuation.map_sub_swap]⟩
  have hFW : F ⊆ W := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  have hr_Wc : r ∈ Wᶜ := Finset.mem_compl.mpr fun hr => (Finset.mem_filter.mp hr).2.ne hr_w
  have hWc_eq : ∀ y ∈ Wᶜ, V.valuation (w y - w p) = b := fun y hy =>
    (V.valuation.map_sub_le (gw y) (gw p)).antisymm
      (le_of_not_gt fun hlt => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have hW_Wc_gap : ∀ x ∈ W, ∀ y ∈ Wᶜ, V.valuation (w x - w y) = b := fun x hx y hy => by
    have hxw := (Finset.mem_filter.mp hx).2
    have hyw := hWc_eq y hy
    rw [show w x - w y = (w x - w p) - (w y - w p) by ring,
      V.valuation.map_sub_eq_of_lt_right (hxw.trans_eq hyw.symm), hyw]
  have hF_WF_zgap : ∀ x ∈ F, ∀ y ∈ W \ F, V.valuation (z x - z y) = a := fun x hx y hy => by
    have hxz := (Finset.mem_filter.mp hx).2.1
    obtain ⟨hyW, hyF⟩ := Finset.mem_sdiff.mp hy
    have hyz : V.valuation (z y - z p) = a := (V.valuation.map_sub_le (gz y) (gz p)).antisymm
      (le_of_not_gt fun hlt => hyF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (Finset.mem_filter.mp hyW).2⟩))
    rw [show z x - z y = (z x - z p) - (z y - z p) by ring,
      V.valuation.map_sub_eq_of_lt_right (hxz.trans_eq hyz.symm), hyz]
  have hF_ext_le : ∀ x ∈ F, ∀ y ∉ F, V.valuation (force u w x y) ≤ d ^ 3 * b := by
    intro x hx y hy
    by_cases hyW : y ∈ W
    · exact (M.z_sep_w_force_lt H (hF_WF_zgap x hx y (Finset.mem_sdiff.mpr ⟨hyW, hy⟩))).le
    · have hxyw := hW_Wc_gap x (hFW hx) y (Finset.mem_compl.mpr hyW)
      have hu := M.best x (Finset.mem_univ _) y (Finset.mem_univ _) (.inr hxyw)
      rw [force, map_mul, map_pow, hxyw]
      exact vg_mul_le_right (pow_le_pow_left₀ zero_le hu 3)
  -- Any strong edge inside the same w-fibre forces a 3rd label in that w-fibre.
  have hthird_z : ∀ {x y : I}, x ≠ y → V.valuation (w x - w y) < b →
      d ^ 3 * b ≤ V.valuation (force u w x y) →
      ∃ t, t ≠ x ∧ t ≠ y ∧ V.valuation (w x - w t) < b ∧
        V.valuation (force u z x y) ≤ V.valuation (force u z x t) := by
    intro x y xy hw hstr
    have ⟨hdb, ha_lt⟩ := strong_imp_z_gt M H xy hw hstr
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have hsum : ∑ l ∈ Finset.univ.erase y, m μ l * force u z x l =
        z x - m μ y * force u z x y := by
      have htot := L.row x
      rw [← Finset.sum_erase_add _ (fun l => m μ l * force u z x l) (Finset.mem_univ y)] at htot
      linear_combination htot
    have heq : V.valuation (∑ l ∈ Finset.univ.erase y, m μ l * force u z x l) =
        V.valuation (force u z x y) := by
      rw [hsum, V.valuation.map_sub_eq_of_lt_right
        (by rw [map_mul, mval H.hv H.hm, one_mul]; exact (gz x).trans_lt ha_lt),
        map_mul, mval H.hv H.hm, one_mul]
    have hFz_pos : 0 < V.valuation (force u z x y) := H.ap.trans ha_lt
    have hex : ∃ t ∈ Finset.univ.erase y, V.valuation (force u z x y) ≤ V.valuation (force u z x t) := by
      by_contra! hall
      have hsm : V.valuation (∑ l ∈ Finset.univ.erase y, m μ l * force u z x l) <
          V.valuation (force u z x y) :=
        smallSum hFz_pos fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]; exact hall l hl
      exact hsm.ne heq
    obtain ⟨t, ht, hge_t⟩ := hex
    have htx : t ≠ x := fun e => by
      subst t; rw [show force u z x x = 0 by simp [force], map_zero] at hge_t
      exact hFz_pos.not_ge hge_t
    have hwt : V.valuation (w x - w t) < b := by
      by_contra hnb
      have hbw : V.valuation (w x - w t) = b :=
        (V.valuation.map_sub_le (gw x) (gw t)).antisymm (le_of_not_gt hnb)
      exact ((M.w_sep_z_force_le H hbw).trans_lt hdb).not_ge hge_t
    exact ⟨t, htx, (Finset.mem_erase.mp ht).1, hwt, hge_t⟩
  -- Bound |F| ≤ 3 and |W| ≥ 3.
  have hF_le3 : F.card ≤ 3 := no_cell_card_ge_four H gz gw hr_z hr_w
  have hF_ge2 : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨p, hpF, q, hqF, pq⟩
  obtain ⟨t₀, ht₀p, ht₀q, ht₀w, ht₀z⟩ := hthird_z pq hwpq hge
  have ht₀W : t₀ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [V.valuation.map_sub_swap]⟩
  have hW_ge3 : 3 ≤ W.card := by
    have hsub : ({p, q, t₀} : Finset I) ⊆ W := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hFW hpF
      · exact hFW hqF
      · exact ht₀W
    have hcard : ({p, q, t₀} : Finset I).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [pq, ht₀p.symm]), Finset.card_pair ht₀q.symm]
    exact hcard.symm.trans_le (Finset.card_le_card hsub)
  -- Helper killing any CancellingTriple inside F with peak ≥ d^3 * b (3 + 3 + 1 = 7 > 6).
  have hkill_F_trip : ∀ {x y t : I}, x ∈ F → y ∈ F → t ∈ F →
      CancellingTriple μ c V u z w x y t →
      d ^ 3 * b ≤ V.valuation (force u w y t) → False := by
    intro x y t hxF hyF htF hT hpeak
    have hF_eq : F = {x, y, t} := (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hT.ij, hT.ik]),
            Finset.card_pair hT.jk]
          have hsub : ({x, y, t} : Finset I) ⊆ F := by
            intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption
          have h3 : 3 ≤ F.card := (by rw [Finset.card_insert_of_notMem (by simp [hT.ij, hT.ik]), Finset.card_pair hT.jk] : ({x, y, t} : Finset I).card = 3).symm.trans_le (Finset.card_le_card hsub)
          exact le_trans hF_le3 (by omega))).symm
    have hs := hT.scales
    set U₀ := V.valuation (u y t)
    set e₀ := V.valuation (w y - w t)
    set d₀ := V.valuation (z y - z t)
    have hup : 0 < U₀ := hs.1
    have hep : 0 < e₀ := hs.2.1
    have hdp : 0 < d₀ := hs.2.2.1
    have hmet : U₀ ^ 2 * d₀ * e₀ = 1 := hs.2.2.2.2.2.2.2.2.2
    have he₀_lt_b : e₀ < b := by
      have hyw := (Finset.mem_filter.mp hyF).2.2
      have htw := (Finset.mem_filter.mp htF).2.2
      rw [V.valuation.map_sub_swap] at htw
      simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt hyw htw
    have hd₀_lt_a : d₀ < a := by
      have hyz := (Finset.mem_filter.mp hyF).2.1
      have htz := (Finset.mem_filter.mp htF).2.1
      rw [V.valuation.map_sub_swap] at htz
      simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt hyz htz
    have ⟨hdb, ha_lt⟩ := strong_imp_z_gt M H hT.jk he₀_lt_b hpeak
    have hZ_eq : V.valuation (force u z y t) = U₀ ^ 3 * d₀ := by rw [force, map_mul, map_pow]
    rw [hZ_eq] at hdb ha_lt
    have hznc := hT.triple_z_noncancel hm
    have hnb : ∀ (α β γ : I), α ∈ F → β ≠ γ → F = {α, β, γ} →
        V.valuation (CancellingTriple.zNet μ u z α β γ) = U₀ ^ 3 * d₀ →
        ∃ s ∈ W \ F, V.valuation (w α - w s) < e₀ := by
      intro α β γ hαF hβγ hFeq hnet
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have hrow : ∑ l ∈ (Finset.univ.erase β).erase γ, m μ l * force u z α l =
          z α - CancellingTriple.zNet μ u z α β γ := by
        have htot := L.row α
        rw [← Finset.sum_erase_add _ (fun l => m μ l * force u z α l) (Finset.mem_univ β),
          ← Finset.sum_erase_add _ (fun l => m μ l * force u z α l)
            (Finset.mem_erase.mpr ⟨hβγ.symm, Finset.mem_univ γ⟩)] at htot
        unfold CancellingTriple.zNet; linear_combination htot
      have hsum_eq : V.valuation (∑ l ∈ (Finset.univ.erase β).erase γ, m μ l * force u z α l) =
          U₀ ^ 3 * d₀ := by
        rw [hrow, V.valuation.map_sub_eq_of_lt_right (((gz α).trans_lt ha_lt).trans_eq hnet.symm), hnet]
      have hZ_pos : 0 < U₀ ^ 3 * d₀ := mul_pos (pow_pos hup 3) hdp
      have hex_big : ∃ s ∈ (Finset.univ.erase β).erase γ,
          U₀ ^ 3 * d₀ ≤ V.valuation (force u z α s) := by
        by_contra! hall
        have hsm : V.valuation (∑ l ∈ (Finset.univ.erase β).erase γ, m μ l * force u z α l) <
            U₀ ^ 3 * d₀ :=
          smallSum hZ_pos fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact hall l hl
        exact hsm.ne hsum_eq
      obtain ⟨s, hs_mem, hs_big⟩ := hex_big
      have hsγ : s ≠ γ := (Finset.mem_erase.mp hs_mem).1
      have hsβ : s ≠ β := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_mem).2).1
      have hsα : s ≠ α := fun e => by
        subst s; rw [show force u z α α = 0 by simp [force], map_zero] at hs_big
        exact hZ_pos.not_ge hs_big
      have hs_out : s ∉ F := by
        rw [hFeq]; simp [hsα, hsβ, hsγ]
      have hsW : s ∈ W := by
        by_contra hnw
        have hbw := hW_Wc_gap α (hFW hαF) s (Finset.mem_compl.mpr hnw)
        exact ((M.w_sep_z_force_le H hbw).trans_lt hdb).not_ge hs_big
      have hsWF : s ∈ W \ F := Finset.mem_sdiff.mpr ⟨hsW, hs_out⟩
      have hsz : V.valuation (z α - z s) = a := hF_WF_zgap α hαF s hsWF
      refine ⟨s, hsWF, ?_⟩
      by_contra! hge_e
      have hne_s : α ≠ s := gap_ne H.ap hsz
      have hmet_s := Cancellation.metric H.E V hne_s
      rw [hsz] at hmet_s
      have hL_s : V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3 = 1 := by
        have hw_eq_s : force u z α s * (w α - w s) = u α s := by
          have := (cut_laws H.E (Equiv.refl _)).work α s hne_s
          unfold force at this ⊢; exact this
        have hw_s : V.valuation (force u z α s) * V.valuation (w α - w s) = V.valuation (u α s) := by
          rw [← map_mul, hw_eq_s]
        calc V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3
            = (V.valuation (force u z α s) * V.valuation (w α - w s)) ^ 2 * a *
                V.valuation (w α - w s) := by
                  simp only [mul_pow]
                  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; ac_rfl
          _ = V.valuation (u α s) ^ 2 * a * V.valuation (w α - w s) := by rw [hw_s]
          _ = 1 := hmet_s
      have hR : (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3 = 1 := by
        calc (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3 = (U₀ ^ 2 * d₀ * e₀) ^ 3 := by
              simp only [mul_pow, ← pow_mul]
              have hd3 : d₀ ^ 3 = d₀ * d₀ ^ 2 := by rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
              rw [hd3]; simp only [mul_comm, mul_left_comm, mul_assoc]
          _ = 1 := by rw [hmet, one_pow]
      have hlt : (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3 <
          V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3 :=
        lt_of_lt_of_le
          (vg_mul_lt_right (vg_mul_lt_left hd₀_lt_a (pow_pos hZ_pos 2)) (pow_pos hep 3))
          (mul_le_mul' (vg_mul_le_right (pow_le_pow_left₀ zero_le hs_big 2))
            (pow_le_pow_left₀ zero_le hge_e 3))
      rw [hR, hL_s] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨sx, hsx, hwsx⟩ := hnb x y t hxF hT.jk hF_eq hznc.1
    obtain ⟨sy, hsy, hwsy⟩ := hnb y t x hyF hT.ik.symm (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm]) hznc.2.1
    obtain ⟨st, hst, hwst⟩ := hnb t x y htF hT.ij (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm]) hznc.2.2
    have hsep_ne : ∀ {α β sα sβ : I}, V.valuation (w α - w β) = e₀ →
        V.valuation (w α - w sα) < e₀ → V.valuation (w β - w sβ) < e₀ → sα ≠ sβ := by
      intro α β sα sβ hg h1 h2 heq
      subst sβ; rw [V.valuation.map_sub_swap (w β) (w sα)] at h2
      have := V.valuation.map_add_lt h1 h2
      rw [sub_add_sub_cancel, hg] at this
      exact lt_irrefl e₀ this
    have hsxy : sx ≠ sy := hsep_ne hs.2.2.2.2.2.2.1 hwsx hwsy
    have hsxt : sx ≠ st := hsep_ne (by rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.1) hwsx hwst
    have hsyt : sy ≠ st := hsep_ne rfl hwsy hwst
    have h7 : (F ∪ ({sx, sy, st} ∪ {r})).card = 7 := by
      have hd1 : Disjoint F ({sx, sy, st} ∪ {r}) := Finset.disjoint_left.mpr fun l hl h => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with (rfl | rfl | rfl) | rfl
        · exact (Finset.mem_sdiff.mp hsx).2 hl
        · exact (Finset.mem_sdiff.mp hsy).2 hl
        · exact (Finset.mem_sdiff.mp hst).2 hl
        · exact (Finset.mem_compl.mp hr_Wc) (hFW hl)
      have hd2 : Disjoint ({sx, sy, st} : Finset I) {r} := Finset.disjoint_left.mpr fun l hl h => by
        have hlr : l = r := Finset.mem_singleton.mp h
        subst l; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact (Finset.mem_compl.mp hr_Wc) (Finset.mem_sdiff.mp hsx).1
        · exact (Finset.mem_compl.mp hr_Wc) (Finset.mem_sdiff.mp hsy).1
        · exact (Finset.mem_compl.mp hr_Wc) (Finset.mem_sdiff.mp hst).1
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        show F.card = 3 by rw [hF_eq, Finset.card_insert_of_notMem (by simp [hT.ij, hT.ik]),
          Finset.card_pair hT.jk],
        Finset.card_insert_of_notMem (by simp [hsxy, hsxt]), Finset.card_pair hsyt,
        Finset.card_singleton]
    have hle6 : (F ∪ ({sx, sy, st} ∪ {r})).card ≤ 6 :=
      (Finset.card_le_univ _).trans_eq fintype_card_I
    omega
  -- Split on |W| = 3 vs |W| ≥ 4.
  by_cases hW3 : W.card = 3
  · -- W = {p, q, t₀}: z-forces cancel inside W, giving CancellingTriple (z ↔ w)!
    have hW_eq : W = {p, q, t₀} := (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · exact hFW hpF
          · exact hFW hqF
          · exact ht₀W)
      (by rw [Finset.card_insert_of_notMem (by simp [pq, ht₀p.symm]),
            Finset.card_pair ht₀q.symm, hW3])).symm
    have hWc3 : Wᶜ.card = 3 := by
      have hsum : W.card + Wᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I]
      omega
    have ⟨hdb_pq, ha_pq⟩ := strong_imp_z_gt M H pq hwpq hge
    have hZ_pos : 0 < V.valuation (force u z p q) := H.ap.trans ha_pq
    have hci_W : V.valuation (m μ q * force u z p q + m μ t₀ * force u z p t₀) <
        max (V.valuation (force u z p q)) (V.valuation (force u z p t₀)) := by
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have hsum : ∑ l ∈ W, m μ l * force u z p l + ∑ l ∈ Wᶜ, m μ l * force u z p l = z p := by
        rw [Finset.sum_add_sum_compl]; exact L.row p
      have hWsum : ∑ l ∈ W, m μ l * force u z p l =
          m μ q * force u z p q + m μ t₀ * force u z p t₀ := by
        rw [hW_eq, Finset.sum_insert (by simp [pq, ht₀p.symm]), Finset.sum_pair ht₀q.symm]
        simp [force]
      have hWc_lt : V.valuation (∑ l ∈ Wᶜ, m μ l * force u z p l) < V.valuation (force u z p q) :=
        smallSum hZ_pos fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact (M.w_sep_z_force_le H (hW_Wc_gap p (hFW hpF) l hl)).trans_lt hdb_pq
      have heq : m μ q * force u z p q + m μ t₀ * force u z p t₀ =
          z p - ∑ l ∈ Wᶜ, m μ l * force u z p l := by linear_combination hsum - hWsum
      rw [heq]
      exact (V.valuation.map_sub_lt ((gz p).trans_lt ha_pq) hWc_lt).trans_le (le_max_left _ _)
    have hcj_W : V.valuation (m μ t₀ * force u z q t₀ + m μ p * force u z q p) <
        max (V.valuation (force u z q t₀)) (V.valuation (force u z q p)) := by
      have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
      have hsum : ∑ l ∈ W, m μ l * force u z q l + ∑ l ∈ Wᶜ, m μ l * force u z q l = z q := by
        rw [Finset.sum_add_sum_compl]; exact L.row q
      have hWsum : ∑ l ∈ W, m μ l * force u z q l =
          m μ t₀ * force u z q t₀ + m μ p * force u z q p := by
        rw [show W = {q, t₀, p} by rw [hW_eq]; ext l; simp [or_comm, or_left_comm],
          Finset.sum_insert (by simp [ht₀q.symm, pq.symm]), Finset.sum_pair ht₀p]
        simp [force]
      have hWc_lt : V.valuation (∑ l ∈ Wᶜ, m μ l * force u z q l) < V.valuation (force u z p q) :=
        smallSum hZ_pos fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact (M.w_sep_z_force_le H (hW_Wc_gap q (hFW hqF) l hl)).trans_lt hdb_pq
      have heq : m μ t₀ * force u z q t₀ + m μ p * force u z q p =
          z q - ∑ l ∈ Wᶜ, m μ l * force u z q l := by linear_combination hsum - hWsum
      rw [heq]
      have hflip : V.valuation (force u z q p) = V.valuation (force u z p q) :=
        force_flip H.E V p q
      exact (V.valuation.map_sub_lt ((gz q).trans_lt ha_pq) hWc_lt).trans_le
        (hflip.symm.trans_le (le_max_right _ _))
    have hwt : CancellingTriple μ c V u w z p q t₀ :=
      ⟨H.hm, H.hv, H.E.swap, pq, ht₀p.symm, ht₀q.symm, hci_W, hcj_W⟩
    have hs := hwt.scales
    set U₀ := V.valuation (u q t₀)
    set d₀ := V.valuation (z q - z t₀)
    set e₀ := V.valuation (w q - w t₀)
    have hup : 0 < U₀ := hs.1
    have hdp : 0 < d₀ := hs.2.1
    have hep : 0 < e₀ := hs.2.2.1
    have hd₀_eq : d₀ = V.valuation (z p - z q) := hs.2.2.2.2.2.2.1.symm
    have he₀_eq : e₀ = V.valuation (w p - w q) := hs.2.2.2.2.2.2.2.2.1.symm
    have hu₀_eq : U₀ = V.valuation (u p q) := hs.2.2.2.2.1.symm
    have hd₀_lt_a : d₀ < a := hd₀_eq ▸ hzpq
    have he₀_lt_b : e₀ < b := he₀_eq ▸ hwpq
    have hE_ge : d ^ 3 * b ≤ U₀ ^ 3 * e₀ := by
      have : V.valuation (force u w p q) = U₀ ^ 3 * e₀ := by
        rw [force, map_mul, map_pow, hu₀_eq, he₀_eq]
      rwa [← this]
    have hwnc := hwt.triple_z_noncancel hm
    have hnb_w : ∀ (α β γ : I), α ∈ W → β ≠ γ → W = {α, β, γ} →
        V.valuation (CancellingTriple.zNet μ u w α β γ) = U₀ ^ 3 * e₀ →
        ∃ s ∈ Wᶜ, V.valuation (z α - z s) = δ := by
      intro α β γ hαW hβγ hWeq hnet
      have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
      have hrow : ∑ l ∈ Wᶜ, m μ l * force u w α l = w α - CancellingTriple.zNet μ u w α β γ := by
        have htot := L.row α
        rw [← Finset.sum_add_sum_compl W (fun l => m μ l * force u w α l)] at htot
        have hWsum : ∑ l ∈ W, m μ l * force u w α l = CancellingTriple.zNet μ u w α β γ := by
          have hαβ : α ≠ β := by
            intro e; subst β
            have : W.card ≤ 2 := by
              have : ({α, α, γ} : Finset I) = {α, γ} := by ext l; simp
              rw [hWeq, this]; exact Finset.card_le_two
            omega
          have hαγ : α ≠ γ := by
            intro e; subst γ
            have : W.card ≤ 2 := by
              have : ({α, β, α} : Finset I) = {α, β} := by ext l; simp [or_comm]
              rw [hWeq, this]; exact Finset.card_le_two
            omega
          rw [hWeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]
          unfold CancellingTriple.zNet; simp [force]
        linear_combination htot - hWsum
      have hsum_eq : V.valuation (∑ l ∈ Wᶜ, m μ l * force u w α l) = U₀ ^ 3 * e₀ := by
        rw [hrow, V.valuation.map_sub_eq_of_lt_right
          (((gw α).trans_lt (hpeak_gt_b.trans_le hE_ge)).trans_eq hnet.symm), hnet]
      have hE_pos : 0 < U₀ ^ 3 * e₀ := hpeak_pos.trans_le hE_ge
      have hex_big : ∃ s ∈ Wᶜ, U₀ ^ 3 * e₀ ≤ V.valuation (force u w α s) := by
        by_contra! hall
        have hsm : V.valuation (∑ l ∈ Wᶜ, m μ l * force u w α l) < U₀ ^ 3 * e₀ :=
          smallSum hE_pos fun l hl => by
            rw [map_mul, mval H.hv H.hm, one_mul]; exact hall l hl
        exact hsm.ne hsum_eq
      obtain ⟨s, hsWc, hs_big⟩ := hex_big
      have hbw := hW_Wc_gap α hαW s hsWc
      have hu_le : V.valuation (u α s) ≤ d := M.best α (Finset.mem_univ _) s (Finset.mem_univ _) (.inr hbw)
      have hF_le : V.valuation (force u w α s) ≤ d ^ 3 * b := by
        rw [force, map_mul, map_pow, hbw]; exact vg_mul_le_right (pow_le_pow_left₀ zero_le hu_le 3)
      have hF_eq : V.valuation (force u w α s) = d ^ 3 * b :=
        le_antisymm hF_le (hE_ge.trans hs_big)
      have hu_eq : V.valuation (u α s) = d := by
        rw [force, map_mul, map_pow, hbw] at hF_eq
        exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.bp.ne' hF_eq)
      exact ⟨s, hsWc, (M.u_eq_d_iff_z_eq_delta H hbw).mp hu_eq⟩
    obtain ⟨rp, hrp, hzrp⟩ := hnb_w p q t₀ (hFW hpF) ht₀q.symm hW_eq hwnc.1
    obtain ⟨rq, hrq, hzrq⟩ := hnb_w q t₀ p (hFW hqF) ht₀p (by rw [hW_eq]; ext l; simp [or_comm, or_left_comm]) hwnc.2.1
    obtain ⟨rt, hrt, hzrt⟩ := hnb_w t₀ p q ht₀W pq (by rw [hW_eq]; ext l; simp [or_comm, or_left_comm]) hwnc.2.2
    -- Show U₀^3 * e₀ = d^3 * b (from rp's edge), hence d < U₀ and δ < d₀.
    have hE_eq : U₀ ^ 3 * e₀ = d ^ 3 * b := by
      have hle' : U₀ ^ 3 * e₀ ≤ d ^ 3 * b := by
        have hL : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have hrow : ∑ l ∈ Wᶜ, m μ l * force u w p l = w p - CancellingTriple.zNet μ u w p q t₀ := by
          have htot : ∑ l, m μ l * force u w p l = w p := hL.row p
          rw [← Finset.sum_add_sum_compl W (fun l => m μ l * force u w p l)] at htot
          have hWsum : ∑ l ∈ W, m μ l * force u w p l = CancellingTriple.zNet μ u w p q t₀ := by
            rw [hW_eq, Finset.sum_insert (by simp [pq, ht₀p.symm]), Finset.sum_pair ht₀q.symm]
            unfold CancellingTriple.zNet; simp [force]
          linear_combination htot - hWsum
        have hsum_eq : V.valuation (∑ l ∈ Wᶜ, m μ l * force u w p l) = U₀ ^ 3 * e₀ := by
          rw [hrow, V.valuation.map_sub_eq_of_lt_right
            (((gw p).trans_lt (hpeak_gt_b.trans_le hE_ge)).trans_eq hwnc.1.symm), hwnc.1]
        have hsum_le : V.valuation (∑ l ∈ Wᶜ, m μ l * force u w p l) ≤ d ^ 3 * b := by
          by_contra! hgt
          have hsm : V.valuation (∑ l ∈ Wᶜ, m μ l * force u w p l) < V.valuation (∑ l ∈ Wᶜ, m μ l * force u w p l) := by
            apply smallSum (hpeak_pos.trans hgt)
            intro l hl
            rw [map_mul, mval H.hv H.hm, one_mul]
            have hbwl := hW_Wc_gap p (hFW hpF) l hl
            rw [force, map_mul, map_pow, hbwl]
            exact (vg_mul_le_right (pow_le_pow_left₀ zero_le (M.best p (Finset.mem_univ _) l (Finset.mem_univ _) (.inr hbwl)) 3)).trans_lt hgt
          exact lt_irrefl _ hsm
        exact hsum_eq.symm.trans_le hsum_le
      exact le_antisymm hle' hE_ge
    have hd_lt_U : d < U₀ := by
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
      have : d ^ 3 * b < U₀ ^ 3 * b := by
        rw [← hE_eq]; exact vg_mul_lt_left he₀_lt_b (pow_pos hup 3)
      exact lt_of_mul_lt_mul_right this H.bp.le
    have hδ_lt_d₀ : δ < d₀ := by
      have hmet_w : U₀ ^ 2 * e₀ * d₀ = 1 := hs.2.2.2.2.2.2.2.2.2
      have hcmp : U₀ ^ 2 * e₀ < d ^ 2 * b := by
        apply lt_of_mul_lt_mul_right _ hup.le
        calc U₀ ^ 2 * e₀ * U₀ = U₀ ^ 3 * e₀ := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; ac_rfl
          _ = d ^ 3 * b := hE_eq
          _ = d ^ 2 * b * d := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; ac_rfl
          _ < d ^ 2 * b * U₀ := vg_mul_lt_left hd_lt_U (mul_pos (pow_pos hd 2) H.bp)
      unfold δ delta
      have hmul : (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀) < 1 := by
        calc (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀) < (d ^ 2 * b)⁻¹ * (d ^ 2 * b) :=
              vg_mul_lt_left hcmp (delta_pos hd H.bp)
          _ = 1 := inv_mul_cancel₀ (mul_pos (pow_pos hd 2) H.bp).ne'
      calc (d ^ 2 * b)⁻¹ = (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀ * d₀) := by rw [hmet_w, mul_one]
        _ = (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀) * d₀ := by ac_rfl
        _ < 1 * d₀ := vg_mul_lt_right hmul hdp
        _ = d₀ := one_mul d₀
    have hsep_r : ∀ {α β rα rβ : I}, V.valuation (z α - z β) = d₀ →
        V.valuation (z α - z rα) = δ → V.valuation (z β - z rβ) = δ → rα ≠ rβ := by
      intro α β rα rβ hg h1 h2 heq
      subst rβ; rw [V.valuation.map_sub_swap (z β) (z rα)] at h2
      have := V.valuation.map_add_lt (h1.trans_lt hδ_lt_d₀) (h2.trans_lt hδ_lt_d₀)
      rw [sub_add_sub_cancel, hg] at this
      exact lt_irrefl d₀ this
    have hrpq : rp ≠ rq := hsep_r hs.2.2.2.2.2.2.1 hzrp hzrq
    have hrpt : rp ≠ rt := hsep_r (by rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.1) hzrp hzrt
    have hrqt : rq ≠ rt := hsep_r rfl hzrq hzrt
    have hWc_eq_r : Wᶜ = {rp, rq, rt} := (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hrpq, hrpt]),
            Finset.card_pair hrqt, hWc3])).symm
    have hsub : Finset.univ ⊆ Finset.univ.filter fun l => V.valuation (z l - z p) < a := by
      intro l _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hlW : l ∈ W
      · rw [hW_eq] at hlW; simp only [Finset.mem_insert, Finset.mem_singleton] at hlW
        rcases hlW with rfl | rfl | rfl
        · simp [H.ap]
        · rwa [V.valuation.map_sub_swap]
        · rw [hs.2.2.2.2.2.1]; exact hd₀_lt_a
      · have hlWc : l ∈ Wᶜ := Finset.mem_compl.mpr hlW
        rw [hWc_eq_r] at hlWc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlWc
        rcases hlWc with h | h | h
        · rw [h, V.valuation.map_sub_swap, hzrp]; exact hδ_lt_a
        · rw [h]
          have e1 : V.valuation (z rq - z q) < a := by
            rw [V.valuation.map_sub_swap, hzrq]; exact hδ_lt_a
          have e2 : V.valuation (z q - z p) < a := by rwa [V.valuation.map_sub_swap]
          simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2
        · rw [h]
          have e1 : V.valuation (z rt - z t₀) < a := by
            rw [V.valuation.map_sub_swap, hzrt]; exact hδ_lt_a
          have e2 : V.valuation (z t₀ - z p) < a := by
            rw [hs.2.2.2.2.2.1]; exact hd₀_lt_a
          simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2
    have h6 : 6 ≤ (Finset.univ.filter fun l => V.valuation (z l - z p) < a).card :=
      card_univ_I.symm.trans_le (Finset.card_le_card hsub)
    exact not_lt_of_ge (z_fibre_card_le_five H p) (by omega)
  · -- 4 ≤ W.card, so Wᶜ.card ≤ 2.
    have hW_ge4 : 4 ≤ W.card := by omega
    have hWc_le2 : Wᶜ.card ≤ 2 := by
      have hsum : W.card + Wᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_I]
      omega
    have hno_Wc_pair : ∀ x ∈ Wᶜ, ∀ y ∈ Wᶜ, x ≠ y → V.valuation (w x - w y) < b →
        V.valuation (force u w x y) < d ^ 3 * b := by
      intro x hx y hy xy hxyw
      by_contra! hstr
      obtain ⟨t, htx, hty, htw, _⟩ := hthird_z xy hxyw hstr
      have htWc : t ∈ Wᶜ := Finset.mem_compl.mpr fun htW => by
        have := hW_Wc_gap t htW x hx
        rw [V.valuation.map_sub_swap] at this
        exact htw.ne this
      have hsub : ({x, y, t} : Finset I) ⊆ Wᶜ := by
        intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      have hcard : ({x, y, t} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [xy, htx.symm]), Finset.card_pair hty.symm]
      have : 3 ≤ Wᶜ.card := hcard.symm.trans_le (Finset.card_le_card hsub)
      omega
    -- Helper: if r's only possible strong neighbor is p, contradiction!
    have hkill_r_row : ∀ {y : I}, y ∈ Wᶜ → y ∉ U → y ≠ r →
        (∀ s ∈ F, s ≠ p → s ∉ U) → False := by
      intro y hyWc hyU hyr hF_nonU
      have hWc_eq : Wᶜ = {r, y} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hr_Wc, Finset.singleton_subset_iff.mpr hyWc⟩)
        (by rw [Finset.card_pair hyr.symm]; exact hWc_le2)).symm
      have hrp_val : V.valuation (force u w r p) = d ^ 3 * b :=
        (M.w_force_eq_peak_of_z_le_delta H (by rw [V.valuation.map_sub_swap]; exact hW_Wc_gap p (hFW hpF) r hr_Wc)
          (hU.close hrU hp)).2
      apply no_unique_max_w_row H gw hpeak_gt_b hrp_val.ge
      intro l hlr hlp
      by_cases hlW : l ∈ W
      · by_cases hlF : l ∈ F
        · have hlU : l ∉ U := hF_nonU l hlF hlp
          have hbw : V.valuation (w r - w l) = b := by
            rw [V.valuation.map_sub_swap]; exact hW_Wc_gap l hlW r hr_Wc
          exact M.z_gt_delta_imp_force_lt H hbw (hU.out_gt hrU hlU)
        · have hlz : V.valuation (z l - z p) = a := by
            have := hF_WF_zgap p hpF l (Finset.mem_sdiff.mpr ⟨hlW, hlF⟩)
            rwa [V.valuation.map_sub_swap] at this
          have hrlz : V.valuation (z r - z l) = a := by
            rw [show z r - z l = (z r - z p) - (z l - z p) by ring,
              V.valuation.map_sub_eq_of_lt_right (hr_z.trans_eq hlz.symm), hlz]
          exact M.z_sep_w_force_lt H hrlz
      · have hly : l = y := by
          rcases Finset.mem_insert.mp (hWc_eq ▸ Finset.mem_compl.mpr hlW) with h | h
          · exact (hlr h).elim
          · exact Finset.mem_singleton.mp h
        subst l
        by_cases hbw : V.valuation (w r - w y) = b
        · exact M.z_gt_delta_imp_force_lt H hbw (hU.out_gt hrU hyU)
        · exact hno_Wc_pair r hr_Wc y hyWc hyr.symm
            ((V.valuation.map_sub_le (gw r) (gw y)).lt_of_ne hbw)
    -- Split on |F| = 2 vs |F| = 3.
    by_cases hF2 : F.card = 2
    · have hF_eq : F = {p, q} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hpF, Finset.singleton_subset_iff.mpr hqF⟩)
        (by rw [Finset.card_pair pq, hF2])).symm
      rcases hge.eq_or_lt with hge_eq | hge_gt
      · -- V(F_w p q) = d^3 * b, so q ∉ U; q needs y ∈ Wᶜ \ U, killing r's row!
        have hqU : q ∉ U := fun hqU =>
          lt_irrefl _ ((M.cell_force_gt_peak H pq (hU.close hp hqU) hwpq).trans_eq hge_eq.symm)
        have hex_y : ∃ y ∈ Wᶜ, d ^ 3 * b ≤ V.valuation (force u w q y) := by
          by_contra! hall
          apply no_unique_max_w_row H gw hpeak_gt_b (by rw [force_flip H.E.swap V p q]; exact hge_eq.le)
          intro l hlq hlp
          by_cases hlW : l ∈ W
          · have hlF : l ∉ F := by rw [hF_eq]; simp [hlp, hlq]
            exact M.z_sep_w_force_lt H (hF_WF_zgap q hqF l (Finset.mem_sdiff.mpr ⟨hlW, hlF⟩))
          · exact hall l (Finset.mem_compl.mpr hlW)
        obtain ⟨y, hyWc, hy_big⟩ := hex_y
        have hyU : y ∉ U := fun hyU =>
          (M.z_gt_delta_imp_force_lt H (hW_Wc_gap q (hFW hqF) y hyWc)
            (by rw [V.valuation.map_sub_swap]; exact hU.out_gt hyU hqU)).not_ge hy_big
        have hyr : y ≠ r := fun e => hyU (e ▸ hrU)
        exact hkill_r_row hyWc hyU hyr fun s hs hsp => by
          rw [hF_eq] at hs; rcases Finset.mem_insert.mp hs with rfl | h
          · exact (hsp rfl).elim
          · rwa [Finset.mem_singleton.mp h]
      · -- d^3 * b < V(F_w p q): unique strict max in p's w-row!
        apply no_unique_max_w_row H gw (hpeak_gt_b.trans hge_gt) le_rfl
        intro l hlp hlq
        have hlF : l ∉ F := by rw [hF_eq]; simp [hlp, hlq]
        exact (hF_ext_le p hpF l hlF).trans_lt hge_gt
    · -- |F| = 3: F = {p, q, t}.
      have hF3 : F.card = 3 := by omega
      have hex_t : ∃ t ∈ F, t ≠ p ∧ t ≠ q := by
        by_contra! hall
        have hsub : F ⊆ {p, q} := fun l hl => by
          by_cases hlp : l = p
          · simp [hlp]
          · simp [hall l hl hlp]
        have : F.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair pq)
        omega
      obtain ⟨t, htF, htp, htq⟩ := hex_t
      have hF_eq : F = {p, q, t} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [pq, htp.symm]),
              Finset.card_pair htq.symm, hF3])).symm
      let Mw := max (V.valuation (force u w p q))
        (max (V.valuation (force u w p t)) (V.valuation (force u w q t)))
      have hMw_ge : d ^ 3 * b ≤ Mw := hge.trans (le_max_left _ _)
      rcases hMw_ge.eq_or_lt with hMw_eq | hMw_gt
      · -- Mw = d^3 * b: q, t ∉ U; no edge from {q, t} to Wᶜ reaches d^3 * b ⇒ CancellingTriple q t p!
        have hqU : q ∉ U := fun hqU =>
          lt_irrefl _ ((M.cell_force_gt_peak H pq (hU.close hp hqU) hwpq).trans_le
            ((le_max_left _ _).trans_eq hMw_eq.symm))
        have htU : t ∉ U := fun htU => by
          have hwpt : V.valuation (w p - w t) < b := by
            rw [V.valuation.map_sub_swap]; exact (Finset.mem_filter.mp htF).2.2
          exact lt_irrefl _ ((M.cell_force_gt_peak H htp.symm (hU.close hp htU) hwpt).trans_le
            (((le_max_left _ _).trans (le_max_right _ _)).trans_eq hMw_eq.symm))
        have hF_nonU : ∀ s ∈ F, s ≠ p → s ∉ U := fun s hs hsp => by
          rw [hF_eq] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact (hsp rfl).elim
          · exact hqU
          · exact htU
        have hqt_ext_lt : ∀ x ∈ ({q, t} : Finset I), ∀ y ∉ F,
            V.valuation (force u w x y) < d ^ 3 * b := by
          intro x hx y hyF
          have hxF : x ∈ F := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hxU : x ∉ U := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          by_cases hyW : y ∈ W
          · exact M.z_sep_w_force_lt H (hF_WF_zgap x hxF y (Finset.mem_sdiff.mpr ⟨hyW, hyF⟩))
          · by_contra! hbig
            have hyWc : y ∈ Wᶜ := Finset.mem_compl.mpr hyW
            have hyU : y ∉ U := fun hyU =>
              (M.z_gt_delta_imp_force_lt H (hW_Wc_gap x (hFW hxF) y hyWc)
                (by rw [V.valuation.map_sub_swap]; exact hU.out_gt hyU hxU)).not_ge hbig
            exact hkill_r_row hyWc hyU (fun e => hyU (e ▸ hrU)) hF_nonU
        have hrow_F : ∀ (α β γ : I), α ∈ ({q, t} : Finset I) → β ≠ γ → F = {α, β, γ} →
            V.valuation (m μ β * force u w α β + m μ γ * force u w α γ) < d ^ 3 * b := by
          intro α β γ hα hβγ hFeq
          have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
          have htot := L.row α
          rw [← Finset.sum_add_sum_compl F (fun l => m μ l * force u w α l)] at htot
          have hαβ : α ≠ β := by
            intro e; subst β
            have : F.card ≤ 2 := by
              have : ({α, α, γ} : Finset I) = {α, γ} := by ext l; simp
              rw [hFeq, this]; exact Finset.card_le_two
            omega
          have hαγ : α ≠ γ := by
            intro e; subst γ
            have : F.card ≤ 2 := by
              have : ({α, β, α} : Finset I) = {α, β} := by ext l; simp [or_comm]
              rw [hFeq, this]; exact Finset.card_le_two
            omega
          have hFsum : ∑ l ∈ F, m μ l * force u w α l =
              m μ β * force u w α β + m μ γ * force u w α γ := by
            rw [hFeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]; simp [force]
          have heq : m μ β * force u w α β + m μ γ * force u w α γ =
              w α - ∑ l ∈ Fᶜ, m μ l * force u w α l := by linear_combination htot - hFsum
          rw [heq]
          exact V.valuation.map_sub_lt ((gw α).trans_lt hpeak_gt_b)
            (smallSum hpeak_pos fun l hl => by
              rw [map_mul, mval H.hv H.hm, one_mul]; exact hqt_ext_lt α hα l (Finset.mem_compl.mp hl))
        have hfpq_eq : V.valuation (force u w p q) = d ^ 3 * b :=
          le_antisymm ((le_max_left _ _).trans_eq hMw_eq.symm) hge
        have hcq : V.valuation (m μ t * force u w q t + m μ p * force u w q p) <
            max (V.valuation (force u w q t)) (V.valuation (force u w q p)) :=
          (hrow_F q t p (by simp) htp (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm])).trans_le
            (by rw [force_flip H.E.swap V p q, hfpq_eq]; exact le_max_right _ _)
        have hct : V.valuation (m μ p * force u w t p + m μ q * force u w t q) <
            max (V.valuation (force u w t p)) (V.valuation (force u w t q)) := by
          have hqt_eq : V.valuation (force u w q t) = d ^ 3 * b := by
            have e : V.valuation (force u w q t) = V.valuation (force u w q p) := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with lt | gt
              · have := V.valuation.map_add_eq_of_lt_right
                  (x := m μ t * force u w q t) (y := m μ p * force u w q p)
                  (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact lt)
                rw [max_eq_right lt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcq
                exact lt_irrefl _ hcq
              · have := V.valuation.map_add_eq_of_lt_left
                  (x := m μ t * force u w q t) (y := m μ p * force u w q p)
                  (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact gt)
                rw [max_eq_left gt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcq
                exact lt_irrefl _ hcq
            rw [e, force_flip H.E.swap V p q, hfpq_eq]
          exact (hrow_F t p q (by simp) pq (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm])).trans_le
            (by rw [force_flip H.E.swap V q t, hqt_eq]; exact le_max_right _ _)
        have hT : CancellingTriple μ c V u z w q t p :=
          ⟨H.hm, H.hv, H.E, htq.symm, pq.symm, htp, hcq, hct⟩
        exact hkill_F_trip hqF htF hpF hT (by
          have e := hT.force_eq
          rw [e.2, e.1, force_flip H.E.swap V p q, hfpq_eq])
      · -- d^3 * b < Mw: every external edge is < Mw, so the max triple inside F cancels!
        have hrow_Mw : ∀ (α β γ : I), β ≠ γ → F = {α, β, γ} →
            V.valuation (m μ β * force u w α β + m μ γ * force u w α γ) < Mw := by
          intro α β γ hβγ hFeq
          have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
          have htot := L.row α
          rw [← Finset.sum_add_sum_compl F (fun l => m μ l * force u w α l)] at htot
          have hαβ : α ≠ β := by
            intro e; subst β
            have : F.card ≤ 2 := by
              have : ({α, α, γ} : Finset I) = {α, γ} := by ext l; simp
              rw [hFeq, this]; exact Finset.card_le_two
            omega
          have hαγ : α ≠ γ := by
            intro e; subst γ
            have : F.card ≤ 2 := by
              have : ({α, β, α} : Finset I) = {α, β} := by ext l; simp [or_comm]
              rw [hFeq, this]; exact Finset.card_le_two
            omega
          have hFsum : ∑ l ∈ F, m μ l * force u w α l =
              m μ β * force u w α β + m μ γ * force u w α γ := by
            rw [hFeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]; simp [force]
          have hαF : α ∈ F := by rw [hFeq]; simp
          have heq : m μ β * force u w α β + m μ γ * force u w α γ =
              w α - ∑ l ∈ Fᶜ, m μ l * force u w α l := by linear_combination htot - hFsum
          rw [heq]
          exact V.valuation.map_sub_lt ((gw α).trans_lt (hpeak_gt_b.trans hMw_gt))
            (smallSum (hpeak_pos.trans hMw_gt) fun l hl => by
              rw [map_mul, mval H.hv H.hm, one_mul]
              exact (hF_ext_le α hαF l (Finset.mem_compl.mp hl)).trans_lt hMw_gt)
        have hmk_trip : ∀ (x y s : I), x ∈ F → y ∈ F → s ∈ F →
            x ≠ y → x ≠ s → y ≠ s → F = {x, y, s} →
            V.valuation (force u w y s) = Mw → False := by
          intro x y s hxF hyF hsF hxy hxs hys hFeq hmax
          have hcx := hrow_Mw x y s hys hFeq
          have hcy := hrow_Mw y s x hxs.symm (by rw [hFeq]; ext l; simp [or_comm, or_left_comm])
          have hcy' : V.valuation (m μ s * force u w y s + m μ x * force u w y x) <
              max (V.valuation (force u w y s)) (V.valuation (force u w y x)) :=
            hcy.trans_le (hmax.symm.trans_le (le_max_left _ _))
          have hyx_eq : V.valuation (force u w x y) = Mw := by
            have hflip := force_flip H.E.swap V x y
            by_contra hne
            have hne' : V.valuation (force u w y x) ≠ V.valuation (force u w y s) := by rwa [hflip, hmax]
            rcases lt_or_gt_of_ne hne' with lt | gt
            · have := V.valuation.map_add_eq_of_lt_left
                (x := m μ s * force u w y s) (y := m μ x * force u w y x)
                (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact lt)
              rw [max_eq_left lt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcy'
              exact lt_irrefl _ hcy'
            · have := V.valuation.map_add_eq_of_lt_right
                (x := m μ s * force u w y s) (y := m μ x * force u w y x)
                (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact gt)
              rw [max_eq_right gt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcy'
              exact lt_irrefl _ hcy'
          have hcx' : V.valuation (m μ y * force u w x y + m μ s * force u w x s) <
              max (V.valuation (force u w x y)) (V.valuation (force u w x s)) :=
            hcx.trans_le (hyx_eq.symm.trans_le (le_max_left _ _))
          exact hkill_F_trip hxF hyF hsF ⟨H.hm, H.hv, H.E, hxy, hxs, hys, hcx', hcy'⟩
            (hMw_gt.le.trans_eq hmax.symm)
        have hcases : V.valuation (force u w p q) = Mw ∨
            V.valuation (force u w p t) = Mw ∨ V.valuation (force u w q t) = Mw := by
          unfold Mw
          rcases max_choice (V.valuation (force u w p q))
            (max (V.valuation (force u w p t)) (V.valuation (force u w q t))) with h | h
          · exact .inl h.symm
          · rcases max_choice (V.valuation (force u w p t)) (V.valuation (force u w q t)) with h2 | h2
            · exact .inr (.inl (h.trans h2).symm)
            · exact .inr (.inr (h.trans h2).symm)
        rcases hcases with h1 | h2 | h3
        · exact hmk_trip t p q htF hpF hqF htp htq pq
            (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm]) h1
        · exact hmk_trip q p t hqF hpF htF pq.symm htq.symm htp.symm
            (by rw [hF_eq]; ext l; simp [or_left_comm]) h2
        · exact hmk_trip p q t hpF hqF htF pq htp.symm htq.symm hF_eq h3

/-! ### Part 4: Structure of active groups and the size-4 / size-3 split -/

theorem no_duplicate_in_active {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    (hU : ActiveGroup V z w b (delta d b) U)
    (hp : p ∈ U) (hq : q ∈ U) (pq : p ≠ q) :
    V.valuation (w p - w q) = b := by
  by_contra hne
  have hwpq : V.valuation (w p - w q) < b := (V.valuation.map_sub_le (gw p) (gw q)).lt_of_ne hne
  have hzpq : V.valuation (z p - z q) < a := (hU.close hp hq).trans_lt (delta_lt_a H M.large)
  exact (no_strong_cell_duplicate M H hm gz gw hU hp pq hzpq hwpq).not_gt
    (M.cell_force_gt_peak H pq (hU.close hp hq) hwpq)

theorem active_ext_w_lt {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    (hU : ActiveGroup V z w b (delta d b) U)
    (hp : p ∈ U) (hq : q ∉ U) :
    V.valuation (force u w p q) < d ^ 3 * b := by
  have pq : p ≠ q := fun e => hq (e ▸ hp)
  by_cases hz : V.valuation (z p - z q) = a
  · exact M.z_sep_w_force_lt H hz
  · have hzlt : V.valuation (z p - z q) < a := (V.valuation.map_sub_le (gz p) (gz q)).lt_of_ne hz
    by_cases hw : V.valuation (w p - w q) = b
    · exact M.z_gt_delta_imp_force_lt H hw (hU.out_gt hp hq)
    · have hwlt : V.valuation (w p - w q) < b := (V.valuation.map_sub_le (gw p) (gw q)).lt_of_ne hw
      exact no_strong_cell_duplicate M H hm gz gw hU hp pq hzlt hwlt

theorem active_internal_balance {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    (hU : ActiveGroup V z w b (delta d b) U) (hp : p ∈ U) :
    V.valuation (∑ q ∈ U, m μ q * force u w p q) < d ^ 3 * b := by
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have heq : ∑ q ∈ U, m μ q * force u w p q = w p - ∑ q ∈ Uᶜ, m μ q * force u w p q := by
    have htot := L.row p
    rw [← Finset.sum_add_sum_compl U (fun q => m μ q * force u w p q)] at htot
    linear_combination htot
  rw [heq]
  have hpeak_gt_b : b < d ^ 3 * b := M.high H
  exact V.valuation.map_sub_lt ((gw p).trans_lt hpeak_gt_b)
    (smallSum (H.bp.trans hpeak_gt_b) fun q hq => by
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact active_ext_w_lt M H hm gz gw hU hp (Finset.mem_compl.mp hq))

theorem active_card_ge_three {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    (hU : ActiveGroup V z w b (delta d b) U) :
    3 ≤ U.card := by
  obtain ⟨p, hp, q, hq, hw⟩ := hU.2
  have pq : p ≠ q := gap_ne H.bp hw
  have hbal := active_internal_balance M H hm gz gw hU hp
  have hfpq : V.valuation (force u w p q) = d ^ 3 * b :=
    (M.w_force_eq_peak_of_z_le_delta H hw (hU.close hp hq)).2
  have hex : ∃ t ∈ U, t ≠ p ∧ t ≠ q := by
    by_contra! hall
    have hUeq : U = {p, q} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩)
      (by have hsub : U ⊆ ({p, q} : Finset I) := fun l hl => by
            by_cases hlp : l = p
            · simp [hlp]
            · simp [hall l hl hlp]
          exact Finset.card_le_card hsub)).symm
    rw [hUeq, Finset.sum_pair pq, show force u w p p = 0 by simp [force],
      mul_zero, zero_add, map_mul, mval H.hv H.hm, one_mul, hfpq] at hbal
    exact lt_irrefl _ hbal
  obtain ⟨t, ht, htp, htq⟩ := hex
  have hsub : ({p, q, t} : Finset I) ⊆ U := by
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, t} : Finset I).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [pq, htp.symm]), Finset.card_pair htq.symm]
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

theorem active_card_le_five {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hU : ActiveGroup V z w b (delta d b) U) :
    U.card ≤ 5 := by
  obtain ⟨p, hp, _, _, _⟩ := hU.2
  have hsub : U ⊆ Finset.univ.filter fun t => V.valuation (z t - z p) < a := fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU.close ht hp).trans_lt (delta_lt_a H M.large)⟩
  exact (Finset.card_le_card hsub).trans (z_fibre_card_le_five H p)

theorem single_active_per_z_fibre {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    {U₁ U₂ : Finset I}
    (hU₁ : ActiveGroup V z w b (delta d b) U₁)
    (hU₂ : ActiveGroup V z w b (delta d b) U₂)
    {p₁ p₂ : I} (hp₁ : p₁ ∈ U₁) (hp₂ : p₂ ∈ U₂)
    (hfib : V.valuation (z p₁ - z p₂) < a) :
    U₁ = U₂ := by
  by_contra hne
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun t ht₁ ht₂ =>
    hne ((hU₁.mem_eq ht₁).trans (hU₂.mem_eq ht₂).symm)
  have hδa : delta d b < a := delta_lt_a H M.large
  have hsub : U₁ ∪ U₂ ⊆ Finset.univ.filter fun t => V.valuation (z t - z p₁) < a := fun t ht => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · exact (hU₁.close ht₁ hp₁).trans_lt hδa
    · have e1 : V.valuation (z t - z p₂) < a := (hU₂.close ht₂ hp₂).trans_lt hδa
      have e2 : V.valuation (z p₂ - z p₁) < a := by rwa [V.valuation.map_sub_swap]
      simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2
  have h6 : 6 ≤ (U₁ ∪ U₂).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have c1 := active_card_ge_three M H hm gz gw hU₁
    have c2 := active_card_ge_three M H hm gz gw hU₂
    omega
  have hle : (U₁ ∪ U₂).card ≤ (Finset.univ.filter fun t => V.valuation (z t - z p₁) < a).card :=
    Finset.card_le_card hsub
  exact not_lt_of_ge (z_fibre_card_le_five H p₁) (by omega)

theorem active_cancelling_triple {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b)
    (hU : ActiveGroup V z w b (delta d b) U)
    (hcard : U = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    CancellingTriple μ c V u z w i j k := by
  have hi : i ∈ U := by rw [hcard]; simp
  have hj : j ∈ U := by rw [hcard]; simp
  have hk : k ∈ U := by rw [hcard]; simp
  have hw_ij := no_duplicate_in_active M H hm gz gw hU hi hj hij
  have hw_ik := no_duplicate_in_active M H hm gz gw hU hi hk hik
  have hw_jk := no_duplicate_in_active M H hm gz gw hU hj hk hjk
  have hf_ij := (M.w_force_eq_peak_of_z_le_delta H hw_ij (hU.close hi hj)).2
  have hf_ik := (M.w_force_eq_peak_of_z_le_delta H hw_ik (hU.close hi hk)).2
  have hf_jk := (M.w_force_eq_peak_of_z_le_delta H hw_jk (hU.close hj hk)).2
  have hbi := active_internal_balance M H hm gz gw hU hi
  have hbj := active_internal_balance M H hm gz gw hU hj
  rw [hcard, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk,
    show force u w i i = 0 by simp [force], mul_zero, zero_add] at hbi
  rw [show U = {j, k, i} by rw [hcard]; ext l; simp [or_comm, or_left_comm],
    Finset.sum_insert (by simp [hjk, hij.symm]), Finset.sum_pair hik.symm,
    show force u w j j = 0 by simp [force], mul_zero, zero_add] at hbj
  exact ⟨H.hm, H.hv, H.E, hij, hik, hjk,
    hbi.trans_le (hf_ij.symm.trans_le (le_max_left _ _)),
    hbj.trans_le (hf_jk.symm.trans_le (le_max_left _ _))⟩

theorem active_size_split {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window μ c u z w V a b)
    (hm : 1 ≤ μ) (gz : Global V z a) (gw : Global V w b) :
    (∃ U, ActiveGroup V z w b (delta d b) U ∧ 4 ≤ U.card) ∨
    (∃ U, ActiveGroup V w z a (delta d a) U ∧ 4 ≤ U.card) ∨
    ((∀ U, ActiveGroup V z w b (delta d b) U → U.card = 3) ∧
     (∀ U, ActiveGroup V w z a (delta d a) U → U.card = 3)) := by
  by_cases h1 : ∃ U, ActiveGroup V z w b (delta d b) U ∧ 4 ≤ U.card
  · exact .inl h1
  by_cases h2 : ∃ U, ActiveGroup V w z a (delta d a) U ∧ 4 ≤ U.card
  · exact .inr (.inl h2)
  refine .inr (.inr ⟨?_, ?_⟩)
  · intro U hU
    have hge := active_card_ge_three M H hm gz gw hU
    have hle : ¬ 4 ≤ U.card := fun h4 => h1 ⟨U, hU, h4⟩
    omega
  · intro U hU
    obtain ⟨p, hp, q, hq, hz⟩ := hU.2
    have M' := M.swap_of_cross H hz (hU.close hp hq)
    have hge := active_card_ge_three M' H.swap hm gw gz hU
    have hle : ¬ 4 ≤ U.card := fun h4 => h2 ⟨U, hU, h4⟩
    omega

end
end Six.Radial
#print axioms Six.Radial.moment_trace
#print axioms Six.Radial.global_major_exists
#print axioms Six.Radial.Major.active_group_exists
#print axioms Six.Radial.no_strong_cell_duplicate
#print axioms Six.Radial.no_duplicate_in_active
#print axioms Six.Radial.active_ext_w_lt
#print axioms Six.Radial.active_internal_balance
#print axioms Six.Radial.active_card_ge_three
#print axioms Six.Radial.active_card_le_five
#print axioms Six.Radial.single_active_per_z_fibre
#print axioms Six.Radial.active_cancelling_triple
#print axioms Six.Radial.active_size_split

import HeavyProjection
import OuterPair
import Moments
import UnequalGaps
import CrossResidue
import Mathlib.RingTheory.Nullstellensatz
/-! Exclude any active group `U` with `|U| ≥ 4` for all `μ > 1`
(§7, §13, §14 of `body.tex`). Zero dependency on `h5` or `PhysicalSigns`. -/
namespace Six.Radial
open Cut Angle Center
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup}

/-- Helper: `1 < a * b` from `H : Window μ c u z w V a b`. -/
private lemma window_ab_gt1 (H : Window μ c u z w V a b) : 1 < a * b :=
  H.large

/-- Helper: `a⁻¹ < b` from `1 < a * b`. -/
private lemma window_ainv_lt_b (H : Window μ c u z w V a b) : a⁻¹ < b :=
  lt_of_mul_lt_mul_left (by rw [mul_inv_cancel₀ H.ap.ne']; exact window_ab_gt1 H) H.ap.le

/-- Helper: `b⁻¹ < a` from `1 < a * b`. -/
private lemma window_binv_lt_a (H : Window μ c u z w V a b) : b⁻¹ < a :=
  lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact window_ab_gt1 H) H.bp.le

/-- Helper: `V(force u z i j) = V(u i j) / V(w i - w j)` in product form. -/
private lemma force_mul_gap (E : Equations μ c u z w) {i j : I} (ij : i ≠ j) :
    V.valuation (force u z i j) * V.valuation (w i - w j) = V.valuation (u i j) := by
  have hd : force u z i j * (w i - w j) = u i j := by
    unfold force
    linear_combination u i j * E.dist i j ij
  simpa only [map_mul] using congrArg V.valuation hd

/-- Helper: if `V(force u z i j)` is bounded above and `V(z i - z j) = a`, then `V(u i j) ≤ d`. -/
private lemma u_le_of_fz_le {d : V.ValueGroup} {i j : I}
    (dz : V.valuation (z i - z j) = a) (ap : 0 < a)
    (hf : V.valuation (force u z i j) ≤ d ^ 3 * a) :
    V.valuation (u i j) ≤ d := by
  rw [force, map_mul, map_pow, dz] at hf
  exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
    (le_of_mul_le_mul_right hf ap)

/-- Helper: `Cut.pair` symmetry. -/
private lemma cut_pair_sym (E : Equations μ c u z w) (x y : I) :
    Cut.pair (m μ) u x y = Cut.pair (m μ) u y x := by
  rw [Cut.pair, Cut.pair, E.symm x y, mul_comm (m μ x)]

/-- Helper: `sectionEnergy` decomposition for `S ∪ {e}` (`e ∉ S`). -/
private lemma energy_insert (E : Equations μ c u z w) {S : Finset I} {e : I} (he : e ∉ S) :
    sectionEnergy μ u (insert e S) (insert e S) =
      sectionEnergy μ u S S + 2 * sectionEnergy μ u ({e} : Finset I) S := by
  rw [sectionEnergy, sectionEnergy, sectionEnergy, Finset.sum_insert he, Finset.sum_singleton]
  simp_rw [Finset.sum_insert he]
  rw [Finset.sum_add_distrib]
  have hdiag : Cut.pair (m μ) u e e = 0 := by simp [Cut.pair, E.diag]
  have hsw : ∑ x ∈ S, Cut.pair (m μ) u x e = ∑ x ∈ S, Cut.pair (m μ) u e x :=
    Finset.sum_congr rfl fun x _ => cut_pair_sym E x e
  rw [hdiag, zero_add, hsw]; ring

private lemma sectionEnergy_univ (E : Equations μ c u z w) :
    sectionEnergy μ u Finset.univ Finset.univ = realK (2 * c) := by
  have h := energy_partition E (S := Finset.univ) (T := ∅) (by simp)
  simpa [sectionEnergy] using h

private lemma sectionEnergy_pair (E : Equations μ c u z w) {x y : I} (xy : x ≠ y) :
    sectionEnergy μ u ({x, y} : Finset I) ({x, y} : Finset I) = 2 * Cut.pair (m μ) u x y := by
  rw [sectionEnergy, Finset.sum_pair xy, Finset.sum_pair xy, Finset.sum_pair xy]
  have hd1 : Cut.pair (m μ) u x x = 0 := by simp [Cut.pair, E.diag]
  have hd2 : Cut.pair (m μ) u y y = 0 := by simp [Cut.pair, E.diag]
  rw [hd1, hd2, zero_add, add_zero, cut_pair_sym E y x]; ring

/-- Helper: `sectionEnergy` split for `S` and `T = {x, y, e}` where `Sᶜ = {x, y}` and `e ∈ S`. -/
private lemma energy_split_triple (E : Equations μ c u z w) {S : Finset I} {x y e : I}
    (pair : Sᶜ = {x, y}) (xy : x ≠ y) (he : e ∈ S) :
    sectionEnergy μ u S S + sectionEnergy μ u ({x, y, e} : Finset I) ({x, y, e} : Finset I) +
      2 * sectionEnergy μ u (S.erase e) ({x, y} : Finset I) = realK (2 * c) := by
  have ox : x ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have oy : y ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have ex : x ≠ e := fun h => ox (h ▸ he)
  have ey : y ≠ e := fun h => oy (h ▸ he)
  have htot := energy_partition E pair
  have hT_ins : ({x, y, e} : Finset I) = insert e ({x, y} : Finset I) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
  have hT_eq : sectionEnergy μ u ({x, y, e} : Finset I) ({x, y, e} : Finset I) =
      sectionEnergy μ u ({x, y} : Finset I) ({x, y} : Finset I) +
      2 * (Cut.pair (m μ) u x e + Cut.pair (m μ) u y e) := by
    have hnot : e ∉ ({x, y} : Finset I) := by simp [ex.symm, ey.symm]
    rw [hT_ins, energy_insert E hnot]
    simp only [sectionEnergy, Finset.sum_singleton, Finset.sum_pair xy,
      cut_pair_sym E e x, cut_pair_sym E e y]
  have hcr : sectionEnergy μ u S ({x, y} : Finset I) =
      sectionEnergy μ u (S.erase e) ({x, y} : Finset I) +
      (Cut.pair (m μ) u x e + Cut.pair (m μ) u y e) := by
    rw [sectionEnergy, ← Finset.sum_erase_add _ _ he, Finset.sum_pair xy,
      cut_pair_sym E e x, cut_pair_sym E e y, sectionEnergy]
  linear_combination htot + hT_eq - 2 * hcr

/-- Helper: `z`-force at `i` cannot have a single strictly largest internal/external force. -/
private lemma row_no_solo (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {i j : I} (hzi : V.valuation (z i) < V.valuation (force u z i j))
    (hlow : ∀ t, t ≠ i → t ≠ j → V.valuation (force u z i t) < V.valuation (force u z i j)) :
    False := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have hid := L.row i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hid
  have bp : 0 < V.valuation (force u z i j) := lt_of_le_of_lt zero_le hzi
  have sm : V.valuation (∑ t ∈ Finset.univ.erase j, m μ t * force u z i t) <
      V.valuation (force u z i j) := by
    apply smallSum bp; intro t ht
    rw [map_mul, mval hv hm, one_mul]
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact bp
    · exact hlow t ti (Finset.mem_erase.mp ht).1
  have bad := V.valuation.map_sub_lt hzi sm
  rw [show z i - ∑ t ∈ Finset.univ.erase j, m μ t * force u z i t =
      m μ j * force u z i j by linear_combination -hid,
    map_mul, mval hv hm, one_mul] at bad
  exact lt_irrefl _ bad

/-- Helper: `z`-force at `i` has an edge achieving at least `V(z i)`. -/
private lemma row_exists_big (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {i : I} {M : V.ValueGroup} (Mp : 0 < M) (hzi : M ≤ V.valuation (z i)) :
    ∃ j, j ≠ i ∧ M ≤ V.valuation (force u z i j) := by
  by_contra! no
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have sm : V.valuation (z i) < M := by
    rw [← L.row i]
    apply smallSum Mp; intro t _
    rw [map_mul, mval hv hm, one_mul]
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact Mp
    · exact no t ti
  exact sm.not_ge hzi

/-- Helper: if `z i` is smaller than `M` and every edge except `j, k` is `< M`,
then `force u z i j` and `force u z i k` have equal valuation when one achieves `M`. -/
private lemma row_two_balance (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {i j k : I} (jk : j ≠ k) {M : V.ValueGroup}
    (hzi : V.valuation (z i) < M) (hpeak : V.valuation (force u z i j) = M)
    (hlow : ∀ t, t ≠ i → t ≠ j → t ≠ k → V.valuation (force u z i t) < M) :
    V.valuation (force u z i k) = M := by
  have Mp : 0 < M := lt_of_le_of_lt zero_le hzi
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  have hid := L.row i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨jk.symm, Finset.mem_univ k⟩)] at hid
  have sm : V.valuation (∑ t ∈ (Finset.univ.erase j).erase k, m μ t * force u z i t) < M := by
    apply smallSum Mp; intro t ht
    rw [map_mul, mval hv hm, one_mul]
    have tk := (Finset.mem_erase.mp ht).1
    have tj := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact Mp
    · exact hlow t ti tj tk
  have fj : V.valuation (m μ j * force u z i j) = M := by
    rw [map_mul, mval hv hm, one_mul, hpeak]
  have eq : m μ k * force u z i k =
      (z i - ∑ t ∈ (Finset.univ.erase j).erase k, m μ t * force u z i t) -
      m μ j * force u z i j := by linear_combination hid
  have fv := congrArg V.valuation eq
  rw [V.valuation.map_sub_eq_of_lt_right ((V.valuation.map_sub_lt hzi sm).trans_eq fj.symm),
    fj, map_mul, mval hv hm, one_mul] at fv
  exact fv

/-- Helper: `mass μ p + ∑ q ∈ S, mass μ q = 5 + μ` when `S = univ.erase p`. -/
private lemma mass_sum_erase (p : I) :
    ∑ q ∈ Finset.univ.erase p, mass μ q = 5 + μ - mass μ p := by
  have h := Finset.sum_erase_add Finset.univ (mass μ) (Finset.mem_univ p)
  rw [sum_mass] at h; linarith

/-- Helper: `∑ q ∈ S, m μ q = realK (∑ q ∈ S, mass μ q)`. -/
private lemma sum_m_eq_realK (S : Finset I) :
    ∑ q ∈ S, m μ q = realK (∑ q ∈ S, mass μ q) := by
  simp only [m, realK, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Helper: `m μ i = realK (mass μ i)`. -/
private lemma m_eq_realK (i : I) : m μ i = realK (mass μ i) := rfl

/-- Helper: mass sum over any nonempty `S` has valuation `1`. -/
private lemma realK_pos_unit (hv : underC V) {r : ℝ} (hr : r ≠ 0) :
    V.valuation (realK r) = 1 :=
  const_unit hv _ (Complex.ofReal_ne_zero.mpr hr)

/-- Helper: single-link energy contradiction (`5^(1/3) * μ^(2/3) < c`) when
`S = univ.erase F` has `V(sectionEnergy S S) < 1`, all `p ∈ S \ {q}` have `V(u F p) < 1`,
and `F` has `V(z p - z_rep) < a` on `S`. -/
private lemma single_link_impossible (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (H : Window μ c u z w V a b)
    {F q r₀ : I} (qF : q ≠ F)
    (hS_en : V.valuation (sectionEnergy μ u (Finset.univ.erase F) (Finset.univ.erase F)) < 1)
    (hS_cl : ∀ p ∈ Finset.univ.erase F, V.valuation (z p - z r₀) < a)
    (hr₀ : V.valuation (z r₀) = a)
    (hother : ∀ p ∈ Finset.univ.erase F, p ≠ q → V.valuation (u F p) < 1) :
    False := by
  have hmp : 0 < μ := zero_lt_one.trans_le hm
  let S : Finset I := Finset.univ.erase F
  have hqS : q ∈ S := Finset.mem_erase.mpr ⟨qF, Finset.mem_univ q⟩
  have hsumS : ∑ p ∈ S, mass μ p = 5 + μ - mass μ F := mass_sum_erase F
  have hMS_pos : 0 < 5 + μ - mass μ F := by
    have : mass μ F ≤ μ := by
      by_cases h5 : F = 5
      · rw [h5, Disk.last_mass]
      · rw [ordinary μ h5]; exact hm
    linarith
  have hM_pos : 0 < 5 + μ := by linarith
  -- Centering: `m F * z F + (5 + μ - m F) * z r₀ < a`
  have hcen : V.valuation (m μ F * z F + realK (5 + μ - mass μ F) * z r₀) < a := by
    have htot := H.E.left.1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ F)] at htot
    have hap : V.valuation ((∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀) < a := by
      have eq : (∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀ =
          ∑ p ∈ S, m μ p * (z p - z r₀) := by
        rw [← hsumS, ← sum_m_eq_realK, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [eq]; apply smallSum H.ap; intro p hp
      rw [map_mul, mval H.hv H.hm, one_mul]; exact hS_cl p hp
    have heq : m μ F * z F + realK (5 + μ - mass μ F) * z r₀ =
        -((∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀) := by
      linear_combination htot
    rw [heq, V.valuation.map_neg]; exact hap
  -- Thus `V(z F) = a` and `V(z F - z q) = a`
  have hzF : V.valuation (z F) = a := by
    have h1 : V.valuation (realK (5 + μ - mass μ F) * z r₀) = a := by
      rw [map_mul, realK_pos_unit H.hv hMS_pos.ne', one_mul, hr₀]
    have h := V.valuation.map_sub_eq_of_lt_right (hcen.trans_eq h1.symm)
    rw [show m μ F * z F + realK (5 + μ - mass μ F) * z r₀ -
        realK (5 + μ - mass μ F) * z r₀ = m μ F * z F by ring, h1,
      map_mul, mval H.hv H.hm, one_mul] at h
    exact h
  have hdz_lead : Lead V ((z F - z q) / z F) (((5 + μ) / (5 + μ - mass μ F) : ℝ) : ℂ) := by
    have hzF_nz : z F ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzF.symm)
    have h1 : V.valuation (m μ F * z F + realK (5 + μ - mass μ F) * z q) < a := by
      rw [show m μ F * z F + realK (5 + μ - mass μ F) * z q =
          (m μ F * z F + realK (5 + μ - mass μ F) * z r₀) -
          realK (5 + μ - mass μ F) * (z r₀ - z q) by ring]
      exact V.valuation.map_sub_lt hcen
        (by rw [map_mul, realK_pos_unit H.hv hMS_pos.ne', one_mul, V.valuation.map_sub_swap]
            exact hS_cl q hqS)
    have hid : realK (5 + μ - mass μ F) * (z F - z q) - realK (5 + μ) * z F =
        -(m μ F * z F + realK (5 + μ - mass μ F) * z q) := by
      have : realK (5 + μ - mass μ F) + m μ F = realK (5 + μ) := by
        rw [m_eq_realK, ← map_add]; congr 1; ring
      linear_combination z F * this
    have hsm : V.valuation (realK (5 + μ - mass μ F) * (z F - z q) - realK (5 + μ) * z F) < a := by
      rw [hid, V.valuation.map_neg]; exact h1
    unfold Lead
    have hcoef : realK (5 + μ - mass μ F) *
        ((z F - z q) / z F - constC (((5 + μ) / (5 + μ - mass μ F) : ℝ) : ℂ)) =
        (realK (5 + μ - mass μ F) * (z F - z q) - realK (5 + μ) * z F) / z F := by
      have hMS_nz : realK (5 + μ - mass μ F) ≠ 0 :=
        V.valuation.pos_iff.mp (zero_lt_one.trans_eq (realK_pos_unit H.hv hMS_pos.ne').symm)
      have hc_eq : realK (5 + μ - mass μ F) *
          constC (((5 + μ) / (5 + μ - mass μ F) : ℝ) : ℂ) = realK (5 + μ) := by
        change constC ((5 + μ - mass μ F : ℝ) : ℂ) * _ = constC ((5 + μ : ℝ) : ℂ)
        rw [← map_mul]; congr 1
        have hMS_c : ((5 + μ - mass μ F : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMS_pos.ne'
        push_cast at hMS_c ⊢; field_simp [hMS_c]
      field_simp
      linear_combination -z F * hc_eq
    have hv' := congrArg V.valuation hcoef
    rw [map_mul, realK_pos_unit H.hv hMS_pos.ne', one_mul, V.valuation.map_div, hzF] at hv'
    rw [hv', div_lt_one₀ H.ap]; exact hsm
  have hdz_val : V.valuation (z F - z q) = a := by
    have hr_ne : (((5 + μ) / (5 + μ - mass μ F) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hM_pos hMS_pos).ne'
    have hu := hdz_lead.unit H.hv hr_ne
    rw [V.valuation.map_div, hzF, div_eq_one_iff_eq H.ap.ne'] at hu
    exact hu
  -- `F`'s `z`-row gives `u F q ^ 3 ≈ (5 + μ - mass μ F) / ((5 + μ) * mass μ q)`
  let r₀_val : ℝ := (5 + μ - mass μ F) / ((5 + μ) * mass μ q)
  have hr₀_pos : 0 < r₀_val := div_pos hMS_pos (mul_pos hM_pos (mass_pos H.hm q))
  have hrow_sm : V.valuation (m μ q * force u z F q - z F) < a := by
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have hid := L.row F
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q)] at hid
    rw [show m μ q * force u z F q - z F =
        -(∑ p ∈ Finset.univ.erase q, m μ p * force u z F p) by linear_combination hid,
      V.valuation.map_neg]
    apply smallSum H.ap; intro p hp
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases pF : p = F
    · rw [pF, force, sub_self, mul_zero, map_zero]; exact H.ap
    · have hpS : p ∈ S := Finset.mem_erase.mpr ⟨pF, Finset.mem_univ p⟩
      have hup := hother p hpS (Finset.mem_erase.mp hp).1
      have hdzp : V.valuation (z F - z p) = a := by
        rw [show z F - z p = (z F - z q) + (z q - z p) by ring]
        have hqp : V.valuation (z q - z p) < a := by
          rw [show z q - z p = (z q - z r₀) - (z p - z r₀) by ring]
          exact V.valuation.map_sub_lt (hS_cl q hqS) (hS_cl p hpS)
        exact (V.valuation.map_add_eq_of_lt_left (hqp.trans_eq hdz_val.symm)).trans hdz_val
      rw [force, map_mul, map_pow, hdzp]
      exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hup (by decide))
  have hu_cube : Lead V (u F q ^ 3) (r₀_val : ℂ) := by
    have hzF_nz : z F ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzF.symm)
    have hprod : Lead V (m μ q * u F q ^ 3 * ((z F - z q) / z F)) 1 := by
      unfold Lead
      rw [map_one, show m μ q * u F q ^ 3 * ((z F - z q) / z F) - 1 =
          (m μ q * force u z F q - z F) / z F by unfold force; field_simp,
        V.valuation.map_div, hzF, div_lt_one₀ H.ap]
      exact hrow_sm
    have hden_ne : (mass μ q : ℂ) * (((5 + μ) / (5 + μ - mass μ F) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (mass_pos H.hm q).ne')
        (Complex.ofReal_ne_zero.mpr (div_pos hM_pos hMS_pos).ne')
    have hdiv := hprod.div ((Lead.exact_value V (mass μ q : ℂ)).mul hdz_lead H.hv) H.hv hden_ne
    have hlhs : m μ q * u F q ^ 3 * ((z F - z q) / z F) / (constC (mass μ q : ℂ) * ((z F - z q) / z F)) =
        u F q ^ 3 := by
      have hm_eq : constC (mass μ q : ℂ) = m μ q := rfl
      rw [hm_eq]
      have hm_nz : m μ q ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (mval H.hv H.hm q).symm)
      have hdz_nz : z F - z q ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hdz_val.symm)
      field_simp [hm_nz, hdz_nz, hzF_nz]
    have hrhs : (1 : ℂ) / ((mass μ q : ℂ) * (((5 + μ) / (5 + μ - mass μ F) : ℝ) : ℂ)) =
        (r₀_val : ℂ) := by
      unfold r₀_val; push_cast; field_simp
    rwa [hlhs, hrhs] at hdiv
  obtain ⟨d, hd, hlead_d⟩ := hu_cube.root3
  have hd_norm : ‖d‖ ^ 3 = r₀_val := by
    rw [← norm_pow, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
  -- Bound `2 * c` by `sectionEnergy S S + 2 * (m F * m q * u F q + small)`
  have hest : Estimate V (realK (2 * c)) (2 * (mass μ F * mass μ q * ‖d‖)) := by
    have hsplit : realK (2 * c) = sectionEnergy μ u S S +
        2 * ∑ p ∈ S, Cut.pair (m μ) u F p := by
      have h := energy_insert H.E (S := S) (e := F) (by simp [S])
      rw [show insert F S = Finset.univ by ext t; simp [S],
        sectionEnergy_univ H.E] at h
      simpa only [sectionEnergy, Finset.sum_singleton] using h
    rw [hsplit]
    have hrest : Estimate V (∑ p ∈ S, Cut.pair (m μ) u F p) (mass μ F * mass μ q * ‖d‖) := by
      let f : I → ℝ := fun p => if p = q then mass μ F * mass μ q * ‖d‖ else 0
      have hf_sum : ∑ p ∈ S, f p = mass μ F * mass μ q * ‖d‖ := by
        simp [f, hqS]
      rw [← hf_sum]
      apply Estimate.sum; intro p hp
      by_cases pq : p = q
      · subst p; simp only [f, if_true]
        refine ⟨(mass μ F * mass μ q : ℝ) * d, ?_, ?_⟩
        · rw [Cut.pair, m_eq_realK, m_eq_realK, ← map_mul]
          have : realK (mass μ F * mass μ q) * u F q - constC (((mass μ F * mass μ q : ℝ) : ℂ) * d) =
              realK (mass μ F * mass μ q) * (u F q - constC d) := by
            change realK (mass μ F * mass μ q) * u F q -
                realK (mass μ F * mass μ q) * constC d = _
            ring
          rw [this, map_mul, realK_pos_unit H.hv (mul_pos (mass_pos H.hm F) (mass_pos H.hm q)).ne',
            one_mul]
          exact hlead_d
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (mul_pos (mass_pos H.hm F) (mass_pos H.hm q))]
      · simp only [f, if_neg pq]
        refine Estimate.small ?_
        rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
        exact hother p hp pq
    have h2 : Estimate V (2 * ∑ p ∈ S, Cut.pair (m μ) u F p) (2 * (mass μ F * mass μ q * ‖d‖)) := by
      have h2eq : (2 : K) = realK 2 := by
        change (2 : K) = constC ((2 : ℝ) : ℂ); rw [Complex.ofReal_ofNat, map_ofNat]
      rw [h2eq]
      exact hrest.scale H.hv (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [zero_add] using (Estimate.small hS_en).add h2
  have hc_le : c ≤ mass μ F * mass μ q * ‖d‖ := by linarith [Estimate.bound H.hv hest]
  have hmass_cases : mass μ F = μ ∧ mass μ q = 1 ∨ mass μ F = 1 ∧ mass μ q = μ ∨
      mass μ F = 1 ∧ mass μ q = 1 := by
    by_cases hF5 : F = 5
    · exact .inl ⟨by rw [hF5, Disk.last_mass], ordinary μ fun h => qF (h.trans hF5.symm)⟩
    · by_cases hq5 : q = 5
      · exact .inr (.inl ⟨ordinary μ hF5, by rw [hq5, Disk.last_mass]⟩)
      · exact .inr (.inr ⟨ordinary μ hF5, ordinary μ hq5⟩)
  have hlt := single_link_real_bound hm hc strict hmass_cases (norm_nonneg d) hd_norm.le
  exact hlt.not_ge hc_le

/-- Helper: `Lead V (m x * m y * u x y) (mass x * mass y * d)`. -/
private lemma pair_estimate (hv : underC V) (hm : 0 < μ) {x y : I} {d : ℂ}
    (hd : Lead V (u x y) d) :
    Estimate V (Cut.pair (m μ) u x y) (mass μ x * mass μ y * ‖d‖) := by
  refine ⟨((mass μ x * mass μ y : ℝ) : ℂ) * d, ?_, ?_⟩
  · rw [Cut.pair, m_eq_realK, m_eq_realK, ← map_mul,
      show realK (mass μ x * mass μ y) * u x y -
          constC (((mass μ x * mass μ y : ℝ) : ℂ) * d) =
          realK (mass μ x * mass μ y) * (u x y - constC d) by
        change realK (mass μ x * mass μ y) * u x y -
            realK (mass μ x * mass μ y) * constC d = _; ring,
      map_mul, realK_pos_unit hv (mul_pos (mass_pos hm x) (mass_pos hm y)).ne', one_mul]
    exact hd
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mass_pos hm x) (mass_pos hm y))]

/-- Helper: `triple_link_general_bound` for `4c-i` (allows `E₁ ≠ E₂`). -/
private lemma triple_link_gen_bound {mB mC mE₁ mE₂ L : ℝ} (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (hcases : (mB = μ ∧ mC = 1 ∧ mE₁ = 1 ∧ mE₂ = 1 ∧ L = 4) ∨
              (mB = 1 ∧ mC = μ ∧ mE₁ = 1 ∧ mE₂ = 1 ∧ L = 4) ∨
              (mB = 1 ∧ mC = 1 ∧ (mE₁ = μ ∨ mE₁ = 1) ∧ (mE₂ = μ ∨ mE₂ = 1) ∧ L = μ + 3))
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (h1 : x₁ ^ 3 ≤ L / ((5 + μ) * mE₁))
    (h2 : x₂ ^ 3 ≤ L / ((5 + μ) * mE₂))
    (h3 : x₃ ^ 3 ≤ 1 / (mB + mC)) :
    mB * mE₁ * x₁ + mC * mE₂ * x₂ + mB * mC * x₃ < c := by
  have hmp : 0 < μ := zero_lt_one.trans_le hm
  obtain ⟨t, tp, ht⟩ := positive_cube_root hmp
  obtain ⟨r, rp, hr⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 4)
  have ht2_gt1 : 1 ≤ t ^ 2 := by
    have ht1 : 1 ≤ t := (pow_le_pow_iff_left₀ zero_le_one tp.le (by decide : 3 ≠ 0)).mp
      (by rw [one_pow, ht]; exact hm)
    nlinarith
  have hMpos : 0 < 5 + μ := by linarith
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, hE1, hE2, rfl⟩
  · exact triple_link_real_bound hm hc strict (by ring) (.inl ⟨rfl, rfl, rfl, rfl⟩)
      hx₁ hx₂ hx₃ h1 h2 h3
  · exact triple_link_real_bound hm hc strict (by ring) (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
      hx₁ hx₂ hx₃ h1 h2 h3
  · have hb (mE x : ℝ) (hE : mE = μ ∨ mE = 1) (hx : 0 ≤ x)
        (hxc : x ^ 3 ≤ (μ + 3) / ((5 + μ) * mE)) : 1 * mE * x ≤ t ^ 2 := by
      rcases hE with rfl | rfl
      · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, show (t ^ 2) ^ 3 = mE ^ 2 by
            rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ht], one_pow, one_mul]
        calc mE ^ 3 * x ^ 3 ≤ mE ^ 3 * ((mE + 3) / ((5 + mE) * mE)) :=
              mul_le_mul_of_nonneg_left hxc (by positivity)
          _ = mE ^ 2 * ((mE + 3) / (5 + mE)) := by field_simp
          _ ≤ mE ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMpos).mpr (by linarith)) (by positivity)
          _ = mE ^ 2 := mul_one _
      · have hle1 : 1 * 1 * x ≤ 1 := by
          apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
          simp only [one_mul, one_pow]
          exact hxc.trans ((div_le_one (by positivity)).mpr (by linarith))
        linarith
    have hb3 : 1 * 1 * x₃ ≤ 1 := by
      apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).mp
      simp only [one_mul, one_pow]
      exact h3.trans ((div_le_one (by norm_num)).mpr (by norm_num))
    have hr1 : 1 < r := (pow_lt_pow_iff_left₀ zero_le_one rp.le (by decide : 3 ≠ 0)).mp
      (by rw [one_pow, hr]; norm_num)
    have hsum : 1 * mE₁ * x₁ + 1 * mE₂ * x₂ + 1 * 1 * x₃ ≤ (2 + r) * t ^ 2 := by
      nlinarith [hb mE₁ x₁ hE1 hx₁ h1, hb mE₂ x₂ hE2 hx₂ h2]
    exact hsum.trans_lt (cbrt_gap_bound hmp hc strict tp ht rp hr)

/-- Helper: `mass` classification for 2 outsiders `B, C` and `U = {B, C}ᶜ`. -/
private lemma mass_split_two {B C E : I} (BC : B ≠ C) (BE : B ≠ E) (CE : C ≠ E) :
    let L := ∑ p ∈ (({B, C} : Finset I)ᶜ), mass μ p
    (mass μ B = μ ∧ mass μ C = 1 ∧ mass μ E = 1 ∧ L = 4) ∨
    (mass μ B = 1 ∧ mass μ C = μ ∧ mass μ E = 1 ∧ L = 4) ∨
    (mass μ B = 1 ∧ mass μ C = 1 ∧ mass μ E = μ ∧ L = μ + 3) ∨
    (mass μ B = 1 ∧ mass μ C = 1 ∧ mass μ E = 1 ∧ L = μ + 3) := by
  intro L
  have hsum : mass μ B + mass μ C + L = 5 + μ := by
    have h := Finset.sum_add_sum_compl ({B, C} : Finset I) (mass μ)
    rw [Finset.sum_pair BC, sum_mass] at h; exact h
  by_cases hB5 : B = 5
  · exact .inl ⟨by rw [hB5, Disk.last_mass],
      ordinary μ fun h => BC (hB5.trans h.symm),
      ordinary μ fun h => BE (hB5.trans h.symm),
      by have mB : mass μ B = μ := by rw [hB5, Disk.last_mass]
         have mC : mass μ C = 1 := ordinary μ fun h => BC (hB5.trans h.symm)
         linarith⟩
  by_cases hC5 : C = 5
  · exact .inr (.inl ⟨ordinary μ hB5,
      by rw [hC5, Disk.last_mass],
      ordinary μ fun h => CE (hC5.trans h.symm),
      by have mB : mass μ B = 1 := ordinary μ hB5
         have mC : mass μ C = μ := by rw [hC5, Disk.last_mass]
         linarith⟩)
  by_cases hE5 : E = 5
  · exact .inr (.inr (.inl ⟨ordinary μ hB5, ordinary μ hC5,
      by rw [hE5, Disk.last_mass],
      by have mB : mass μ B = 1 := ordinary μ hB5
         have mC : mass μ C = 1 := ordinary μ hC5
         linarith⟩))
  · exact .inr (.inr (.inr ⟨ordinary μ hB5, ordinary μ hC5, ordinary μ hE5,
      by have mB : mass μ B = 1 := ordinary μ hB5
         have mC : mass μ C = 1 := ordinary μ hC5
         linarith⟩))

/-- Helper: `mass` classification for `B, C` and distinct `E₁, E₂ ∉ {B, C}`. -/
private lemma mass_split_two_ext {B C E₁ E₂ : I} (BC : B ≠ C)
    (BE₁ : B ≠ E₁) (CE₁ : C ≠ E₁) (BE₂ : B ≠ E₂) (CE₂ : C ≠ E₂) :
    let L := ∑ p ∈ (({B, C} : Finset I)ᶜ), mass μ p
    (mass μ B = μ ∧ mass μ C = 1 ∧ mass μ E₁ = 1 ∧ mass μ E₂ = 1 ∧ L = 4) ∨
    (mass μ B = 1 ∧ mass μ C = μ ∧ mass μ E₁ = 1 ∧ mass μ E₂ = 1 ∧ L = 4) ∨
    (mass μ B = 1 ∧ mass μ C = 1 ∧ (mass μ E₁ = μ ∨ mass μ E₁ = 1) ∧
      (mass μ E₂ = μ ∨ mass μ E₂ = 1) ∧ L = μ + 3) := by
  intro L
  have hsum : mass μ B + mass μ C + L = 5 + μ := by
    have h := Finset.sum_add_sum_compl ({B, C} : Finset I) (mass μ)
    rw [Finset.sum_pair BC, sum_mass] at h; exact h
  by_cases hB5 : B = 5
  · have mB : mass μ B = μ := by rw [hB5, Disk.last_mass]
    have mC : mass μ C = 1 := ordinary μ fun h => BC (hB5.trans h.symm)
    exact .inl ⟨mB, mC, ordinary μ fun h => BE₁ (hB5.trans h.symm),
      ordinary μ fun h => BE₂ (hB5.trans h.symm), by linarith⟩
  by_cases hC5 : C = 5
  · have mB : mass μ B = 1 := ordinary μ hB5
    have mC : mass μ C = μ := by rw [hC5, Disk.last_mass]
    exact .inr (.inl ⟨mB, mC, ordinary μ fun h => CE₁ (hC5.trans h.symm),
      ordinary μ fun h => CE₂ (hC5.trans h.symm), by linarith⟩)
  · have mB : mass μ B = 1 := ordinary μ hB5
    have mC : mass μ C = 1 := ordinary μ hC5
    have hE₁ : mass μ E₁ = μ ∨ mass μ E₁ = 1 := by
      by_cases h : E₁ = 5
      · exact .inl (by rw [h, Disk.last_mass])
      · exact .inr (ordinary μ h)
    have hE₂ : mass μ E₂ = μ ∨ mass μ E₂ = 1 := by
      by_cases h : E₂ = 5
      · exact .inl (by rw [h, Disk.last_mass])
      · exact .inr (ordinary μ h)
    exact .inr (.inr ⟨mB, mC, hE₁, hE₂, by linarith⟩)

/-- Helper: `small_inv` variant when `V(z p - z q) = a` and `V(w p - w q) = b`. -/
private lemma u_lt_one_of_ab (H : Window μ c u z w V a b) {p q : I}
    (dz : a ≤ V.valuation (z p - z q)) (dw : b ≤ V.valuation (w p - w q)) :
    V.valuation (u p q) < 1 :=
  small_inv H dz dw

set_option maxHeartbeats 1600000 in
/-- Main theorem: no active group `U` of size `≥ 4` can exist for `1 ≤ μ`. -/
theorem large_active_group_impossible_ge_one
    (hm : 1 ≤ μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (H : Window μ c u z w V a b)
    (G₁ : Global V z a) (G₂ : Global V w b)
    {D : V.ValueGroup} (D_ge : a * b ≤ D)
    {U : Finset I} (hU4 : 4 ≤ U.card)
    {r₀ : I} (hr₀ : r₀ ∈ U)
    (hz_close : ∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹)
    (hw_sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b)
    (hU_top : ∀ p ∈ U, V.valuation (z p) = a)
    (hU_z_fib : ∀ q ∉ U, V.valuation (z q - z r₀) < a →
      (D ^ 2 * b)⁻¹ < V.valuation (z q - z r₀)) :
    False := by
  have hmp : 0 < μ := zero_lt_one.trans_le hm
  have hab_gt1 : 1 < a * b := window_ab_gt1 H
  have hD_gt1 : 1 < D := hab_gt1.trans_le D_ge
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt1
  have hainv_lt_b : a⁻¹ < b := window_ainv_lt_b H
  have hbinv_lt_a : b⁻¹ < a := window_binv_lt_a H
  let δ : V.ValueGroup := (D ^ 2 * b)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (mul_pos (pow_pos hD_pos 2) H.bp)
  have hδb_lt1 : δ * b < 1 := by
    have : δ * b = (D ^ 2)⁻¹ := by
      dsimp only [δ]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
    rw [this]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hD_gt1 (by decide))
  have hδ_lt_binv : δ < b⁻¹ :=
    lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact hδb_lt1) H.bp.le
  have hδ_lt_a : δ < a := hδ_lt_binv.trans hbinv_lt_a
  have hzr₀ : V.valuation (z r₀) = a := hU_top r₀ hr₀
  -- Helper: `U` internal energy `< 1` whenever external `w`-forces at `p ∈ U \ {e}` are `≤ b`
  -- (ignoring `e` by taking `z₀ = z e`!).
  have hU_energy_of (e : I) (he : e ∈ U)
      (hext : ∀ p ∈ U, p ≠ e → ∀ q ∉ U, V.valuation (force u w p q) ≤ b) :
      V.valuation (sectionEnergy μ u U U) < 1 := by
    apply work_bound_at H.E H.hm H.hv U (z e)
    intro p hp
    by_cases pe : p = e
    · subst p; simp
    have hdz : V.valuation (z p - z e) ≤ δ := hz_close p hp e he
    have hrow : V.valuation (∑ q ∈ U, m μ q * force u w p q) ≤ b := by
      have hid := cut_identity H.E.swap U p
      rw [show ∑ q ∈ U, m μ q * force u w p q = w p - outsideForce μ u w U p by
        linear_combination hid]
      apply V.valuation.map_sub_le (G₂ p)
      apply V.valuation.map_sum_le; intro q hq
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact hext p hp pe q (Finset.mem_compl.mp hq)
    exact (mul_le_mul' hdz hrow).trans_lt hδb_lt1
  -- Helper: at most one label in `U` has `V(w p) < b`.
  have hU_uniq_small_w {p q : I} (hp : p ∈ U) (hq : q ∈ U)
      (wp : V.valuation (w p) < b) (wq : V.valuation (w q) < b) : p = q := by
    by_contra ne
    exact (V.valuation.map_sub_lt wp wq).ne (hw_sep p hp q hq ne)
  -- Helper: `∀ p ∈ U, q ∉ U, V(z q - z r₀) = a → V(z q - z p) = a`.
  have hz_far_all {q : I} (hq : V.valuation (z q - z r₀) = a) {p : I} (hp : p ∈ U) :
      V.valuation (z q - z p) = a := by
    rw [show z q - z p = (z q - z r₀) + (z r₀ - z p) by ring]
    exact (V.valuation.map_add_eq_of_lt_left
      ((hz_close r₀ hr₀ p hp).trans_lt (hδ_lt_a.trans_eq hq.symm))).trans hq
  -- Helper: `V(z q - z r₀) = a ∧ V(w q) < b` implies for all `p ∈ U` with `V(w p) = b`:
  -- `V(u q p) < 1`, `V(force u z q p) < a`, `V(force u w q p) < b`.
  have hcross_small {q p : I} (hzq : V.valuation (z q - z r₀) = a)
      (hwq : V.valuation (w q) < b) (hp : p ∈ U) (hwp : V.valuation (w p) = b) :
      V.valuation (u q p) < 1 ∧ V.valuation (force u z q p) < a ∧
      V.valuation (force u w q p) < b := by
    have dz := hz_far_all hzq hp
    have dw : V.valuation (w q - w p) = b :=
      (V.valuation.map_sub_eq_of_lt_right (hwq.trans_eq hwp.symm)).trans hwp
    have hu := u_lt_one_of_ab H dz.ge dw.ge
    refine ⟨hu, ?_, ?_⟩
    · rw [force, map_mul, map_pow, dz]
      exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu (by decide))
    · rw [force, map_mul, map_pow, dw]
      exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu (by decide))
  -- Case split on `U.card ∈ {4, 5, 6}`
  have hU_le6 : U.card ≤ 6 := by
    simpa using Finset.card_le_univ U
  have hcases : U.card = 6 ∨ U.card = 5 ∨ U.card = 4 := by omega
  rcases hcases with h6 | h5 | h4
  · -- `U.card = 6`: `U = univ`, contradicts `∑ m * z = 0`!
    have huniv : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using h6)
    have hsm : V.valuation (∑ p ∈ U, m μ p * (z p - z r₀)) < a := by
      apply smallSum H.ap; intro p hp
      rw [map_mul, mval H.hv H.hm, one_mul]; exact (hz_close p hp r₀ hr₀).trans_lt hδ_lt_a
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, huniv, H.E.left.1, zero_sub,
      V.valuation.map_neg, map_mul, mass_unit H.hm H.hv Finset.univ_nonempty, one_mul, hzr₀] at hsm
    exact lt_irrefl _ hsm
  · -- Subcase 4a: `|U| = 5`, `Uᶜ = {F}`
    obtain ⟨F, hF_eq⟩ := Finset.card_eq_one.mp (show Uᶜ.card = 1 by rw [Finset.card_compl, h5]; decide)
    have hU_eq : U = Finset.univ.erase F := by
      ext t; constructor
      · intro ht; exact Finset.mem_erase.mpr ⟨fun e => by
          have : t ∈ Uᶜ := by rw [hF_eq]; simp [e]
          exact Finset.mem_compl.mp this ht, Finset.mem_univ t⟩
      · intro ht; exact Finset.notMem_compl.mp (by rw [hF_eq]; simp [(Finset.mem_erase.mp ht).1])
    have hF_not : F ∉ U := by rw [hU_eq]; simp
    have hsumU : ∑ p ∈ U, mass μ p = 5 + μ - mass μ F := by rw [hU_eq]; exact mass_sum_erase F
    have hMU_pos : 0 < 5 + μ - mass μ F := by
      have : mass μ F ≤ μ := by unfold mass; split_ifs <;> linarith
      linarith
    -- `V(z F - z r₀) = a` (else `∑ m z` has val `a`)
    have hF_z : V.valuation (z F - z r₀) = a := by
      by_contra hne
      have hlt : V.valuation (z F - z r₀) < a :=
        (V.valuation.map_sub_le (G₁ F) hzr₀.le).lt_of_ne hne
      have hsm : V.valuation (∑ p : I, m μ p * (z p - z r₀)) < a := by
        apply smallSum H.ap; intro p _
        rw [map_mul, mval H.hv H.hm, one_mul]
        by_cases pF : p = F
        · exact pF ▸ hlt
        · exact (hz_close p (by rw [hU_eq]; simp [pF]) r₀ hr₀).trans_lt hδ_lt_a
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, H.E.left.1, zero_sub,
        V.valuation.map_neg, map_mul, mass_unit H.hm H.hv Finset.univ_nonempty, one_mul, hzr₀] at hsm
      exact lt_irrefl _ hsm
    -- `V(w F) < b` via `E.virial` (`∑ m z w = c`, `V ≤ 1 < a * b`)
    have hF_w : V.valuation (w F) < b := by
      have hv1 : V.valuation (∑ p : I, m μ p * z p * w p) ≤ 1 := by
        have e : ∑ p : I, m μ p * z p * w p = constC c := by
          simpa only [mul_assoc] using H.E.virial
        rw [e]; exact (V.valuation_le_one_iff _).mpr (H.hv c)
      have hv_lt : V.valuation (∑ p : I, m μ p * z p * w p) < a * b := hv1.trans_lt hab_gt1
      have hcorr : V.valuation (∑ p ∈ U, m μ p * (z p - z r₀) * w p) < a * b := by
        apply smallSum (mul_pos H.ap H.bp); intro p hp
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (mul_le_mul' (hz_close p hp r₀ hr₀) (G₂ p)).trans_lt
          (hδb_lt1.trans hab_gt1)
      have hsub := V.valuation.map_sub_lt hv_lt hcorr
      have hcen_w : ∑ p ∈ U, m μ p * w p = -(m μ F * w F) := by
        have h := Finset.sum_add_sum_compl U (fun p => m μ p * w p)
        rw [hF_eq, Finset.sum_singleton, H.E.right.1] at h
        exact eq_neg_of_add_eq_zero_left h
      have hid : (∑ p : I, m μ p * z p * w p) - ∑ p ∈ U, m μ p * (z p - z r₀) * w p =
          m μ F * (z F - z r₀) * w F := by
        rw [← Finset.sum_erase_add Finset.univ (fun p => m μ p * z p * w p) (Finset.mem_univ F),
          ← hU_eq]
        have : (∑ p ∈ U, m μ p * z p * w p) - ∑ p ∈ U, m μ p * (z p - z r₀) * w p =
            z r₀ * ∑ p ∈ U, m μ p * w p := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        linear_combination this + z r₀ * hcen_w
      rw [hid, map_mul, map_mul, mval H.hv H.hm, one_mul, hF_z] at hsub
      exact lt_of_mul_lt_mul_left hsub H.ap.le
    -- `F`'s `z`-row has valuation `a`, so some `q ∈ U` has `V(w q) < b` (unique!)
    have hzF_val : V.valuation (z F) = a := by
      have htot := H.E.left.1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ F), ← hU_eq] at htot
      have hap : V.valuation ((∑ p ∈ U, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀) < a := by
        have eq : (∑ p ∈ U, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀ =
            ∑ p ∈ U, m μ p * (z p - z r₀) := by
          rw [← hsumU, ← sum_m_eq_realK, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [eq]; apply smallSum H.ap; intro p hp
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (hz_close p hp r₀ hr₀).trans_lt hδ_lt_a
      have h1 : V.valuation (realK (5 + μ - mass μ F) * z r₀) = a := by
        rw [map_mul, realK_pos_unit H.hv hMU_pos.ne', one_mul, hzr₀]
      have heq : m μ F * z F = -(∑ p ∈ U, m μ p * z p) := eq_neg_of_add_eq_zero_right htot
      have hf := congrArg V.valuation heq
      rw [V.valuation.map_neg, map_mul, mval H.hv H.hm, one_mul] at hf
      rw [hf]
      have hsum_v : V.valuation (∑ p ∈ U, m μ p * z p) = a := by
        have := V.valuation.map_add_eq_of_lt_right (hap.trans_eq h1.symm)
        rwa [sub_add_cancel, h1] at this
      exact hsum_v
    obtain ⟨q, hqF, hfq⟩ := row_exists_big H.E H.hm H.hv H.ap hzF_val.ge
    have hqU : q ∈ U := by rw [hU_eq]; exact Finset.mem_erase.mpr ⟨hqF, Finset.mem_univ q⟩
    have hwq_lt : V.valuation (w q) < b := by
      by_contra! ge
      have wq := (G₂ q).antisymm ge
      exact (hcross_small hF_z hF_w hqU wq).2.1.not_ge hfq
    have hU_en : V.valuation (sectionEnergy μ u U U) < 1 :=
      hU_energy_of q hqU fun p hp pq r hr => by
        have rF : r = F := Finset.mem_singleton.mp (by rw [← hF_eq]; exact Finset.mem_compl.mpr hr)
        subst r
        have hwp : V.valuation (w p) = b :=
          (G₂ p).antisymm (le_of_not_gt fun lt => pq (hU_uniq_small_w hp hqU lt hwq_lt))
        rw [force_flip H.E.swap V F p]
        exact (hcross_small hF_z hF_w hp hwp).2.2.le
    exact single_link_impossible hm hc strict H hqF (hU_eq ▸ hU_en)
      (fun p hp => (hz_close p (hU_eq.symm ▸ hp) r₀ hr₀).trans_lt hδ_lt_a) hzr₀
      (fun p hp pq => by
        have hpU : p ∈ U := hU_eq.symm ▸ hp
        have hwp : V.valuation (w p) = b :=
          (G₂ p).antisymm (le_of_not_gt fun lt => pq (hU_uniq_small_w hpU hqU lt hwq_lt))
        exact (hcross_small hF_z hF_w hpU hwp).1)
  · -- Subcase 4b / 4c: `|U| = 4`, `Uᶜ = {x, y}`
    obtain ⟨x, y, xy, hcompl⟩ := Finset.card_eq_two.mp
      (show Uᶜ.card = 2 by rw [Finset.card_compl, h4]; decide)
    have ox : x ∉ U := Finset.mem_compl.mp (by rw [hcompl]; simp)
    have oy : y ∉ U := Finset.mem_compl.mp (by rw [hcompl]; simp)
    have mem_or (t : I) : t ∈ U ∨ t = x ∨ t = y := by
      by_cases ht : t ∈ U
      · exact .inl ht
      · have : t ∈ Uᶜ := Finset.mem_compl.mpr ht
        rw [hcompl] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact .inr this
    -- Not both `x, y` can be in the `z`-fibre of `U` (else `∑ m z` has val `a`)
    have hnot_both : ¬(V.valuation (z x - z r₀) < a ∧ V.valuation (z y - z r₀) < a) := by
      rintro ⟨hx, hy⟩
      have hsm : V.valuation (∑ p : I, m μ p * (z p - z r₀)) < a := by
        apply smallSum H.ap; intro p _
        rw [map_mul, mval H.hv H.hm, one_mul]
        rcases mem_or p with hp | rfl | rfl
        · exact (hz_close p hp r₀ hr₀).trans_lt hδ_lt_a
        · exact hx
        · exact hy
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, H.E.left.1, zero_sub,
        V.valuation.map_neg, map_mul, mass_unit H.hm H.hv Finset.univ_nonempty, one_mul, hzr₀] at hsm
      exact lt_irrefl _ hsm
    -- Helper for Subcase 4b: `B` in `z`-fibre, `F` outside `z`-fibre
    have case_4b {B F : I} (BF : B ≠ F) (hB_out : B ∉ U) (hF_out : F ∉ U)
        (hcompl' : Uᶜ = {B, F}) (hB_in : V.valuation (z B - z r₀) < a)
        (hF_out_z : V.valuation (z F - z r₀) = a) : False := by
      have mem_BF (t : I) : t ∈ U ∨ t = B ∨ t = F := by
        by_cases ht : t ∈ U
        · exact .inl ht
        · have : t ∈ Uᶜ := Finset.mem_compl.mpr ht
          rw [hcompl'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact .inr this
      let S : Finset I := insert B U
      have hS_eq : S = Finset.univ.erase F := by
        ext t; simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (rfl | ht)
          · exact BF
          · exact fun h => hF_out (h ▸ ht)
        · intro tF; rcases mem_BF t with ht | rfl | rfl
          · exact .inr ht
          · exact .inl rfl
          · exact (tF rfl).elim
      let s : V.ValueGroup := V.valuation (z B - z r₀)
      have hδ_lt_s : δ < s := hU_z_fib B hB_out hB_in
      have hs_pos : 0 < s := hδ_pos.trans hδ_lt_s
      have hS_cl : ∀ p ∈ S, V.valuation (z p - z r₀) ≤ s := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hpU
        · exact le_rfl
        · exact (hz_close p hpU r₀ hr₀).trans hδ_lt_s.le
      have hBp_z (p : I) (hp : p ∈ U) : V.valuation (z B - z p) = s := by
        rw [show z B - z p = (z B - z r₀) + (z r₀ - z p) by ring]
        exact V.valuation.map_add_eq_of_lt_left ((hz_close r₀ hr₀ p hp).trans_lt hδ_lt_s)
      have hzB : V.valuation (z B) = a := by
        rw [show z B = (z B - z r₀) + z r₀ by ring]
        exact (V.valuation.map_add_eq_of_lt_right (hB_in.trans_eq hzr₀.symm)).trans hzr₀
      have hFp_z (p : I) (hp : p ∈ S) : V.valuation (z F - z p) = a := by
        rw [show z F - z p = (z F - z r₀) + (z r₀ - z p) by ring]
        have hlt : V.valuation (z r₀ - z p) < V.valuation (z F - z r₀) := by
          rw [V.valuation.map_sub_swap]; exact ((hS_cl p hp).trans_lt hB_in).trans_eq hF_out_z.symm
        exact (V.valuation.map_add_eq_of_lt_left hlt).trans hF_out_z
      have hsumS : ∑ p ∈ S, mass μ p = 5 + μ - mass μ F := by rw [hS_eq]; exact mass_sum_erase F
      have hMS_pos : 0 < 5 + μ - mass μ F := by
        have : mass μ F ≤ μ := by unfold mass; split_ifs <;> linarith
        linarith
      have hF_z_val : V.valuation (z F) = a := by
        have htot := H.E.left.1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ F), ← hS_eq] at htot
        have hap : V.valuation ((∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀) < a := by
          have eq : (∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀ =
              ∑ p ∈ S, m μ p * (z p - z r₀) := by
            rw [← hsumS, ← sum_m_eq_realK, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [eq]; apply smallSum H.ap; intro p hp
          rw [map_mul, mval H.hv H.hm, one_mul]; exact (hS_cl p hp).trans_lt hB_in
        have h1 : V.valuation (realK (5 + μ - mass μ F) * z r₀) = a := by
          rw [map_mul, realK_pos_unit H.hv hMS_pos.ne', one_mul, hzr₀]
        have hsum_v : V.valuation (∑ p ∈ S, m μ p * z p) = a := by
          have := V.valuation.map_add_eq_of_lt_right (hap.trans_eq h1.symm)
          rwa [sub_add_cancel, h1] at this
        have heq := congrArg V.valuation (eq_neg_of_add_eq_zero_right htot)
        rw [V.valuation.map_neg, map_mul, mval H.hv H.hm, one_mul] at heq
        exact heq.trans hsum_v
      have hF_w : V.valuation (w F) < b := by
        have hv_lt : V.valuation (∑ p : I, m μ p * z p * w p) < a * b := by
          have e : ∑ p : I, m μ p * z p * w p = constC c := by
            simpa only [mul_assoc] using H.E.virial
          rw [e]; exact ((V.valuation_le_one_iff _).mpr (H.hv c)).trans_lt hab_gt1
        have hcorr : V.valuation (∑ p ∈ S, m μ p * (z p - z r₀) * w p) < a * b := by
          apply smallSum (mul_pos H.ap H.bp); intro p hp
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
            ((hS_cl p hp).trans_lt hB_in) (G₂ p) zero_le H.bp
        have hsub := V.valuation.map_sub_lt hv_lt hcorr
        have hcen_w : ∑ p ∈ S, m μ p * w p = -(m μ F * w F) := by
          have h := Finset.sum_erase_add Finset.univ (fun p => m μ p * w p) (Finset.mem_univ F)
          rw [← hS_eq, H.E.right.1] at h
          exact eq_neg_of_add_eq_zero_left h
        have hid : (∑ p : I, m μ p * z p * w p) - ∑ p ∈ S, m μ p * (z p - z r₀) * w p =
            m μ F * (z F - z r₀) * w F := by
          rw [← Finset.sum_erase_add Finset.univ (fun p => m μ p * z p * w p) (Finset.mem_univ F),
            ← hS_eq]
          have : (∑ p ∈ S, m μ p * z p * w p) - ∑ p ∈ S, m μ p * (z p - z r₀) * w p =
              z r₀ * ∑ p ∈ S, m μ p * w p := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring
          linear_combination this + z r₀ * hcen_w
        rw [hid, map_mul, map_mul, mval H.hv H.hm, one_mul, hF_out_z] at hsub
        exact lt_of_mul_lt_mul_left hsub H.ap.le
      have hF_cross_w_lt {p : I} (hp : p ∈ S) (hwp : V.valuation (w p) = b) :
          V.valuation (u F p) < 1 ∧ V.valuation (force u z F p) < a ∧
          V.valuation (force u w F p) < b := by
        have dz := hFp_z p hp
        have dw : V.valuation (w F - w p) = b :=
          (V.valuation.map_sub_eq_of_lt_right (hF_w.trans_eq hwp.symm)).trans hwp
        have hu := u_lt_one_of_ab H dz.ge dw.ge
        refine ⟨hu, ?_, ?_⟩
        · rw [force, map_mul, map_pow, dz]
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu (by decide))
        · rw [force, map_mul, map_pow, dw]
          exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu (by decide))
      by_cases hall_b : ∀ E ∈ U, V.valuation (w B - w E) = b
      · -- Subcase 4b-i: `B` separated from all of `U` in `w`
        have hS_uniq {p q : I} (hp : p ∈ S) (hq : q ∈ S)
            (wp : V.valuation (w p) < b) (wq : V.valuation (w q) < b) : p = q := by
          rcases Finset.mem_insert.mp hp with rfl | hpU <;>
            rcases Finset.mem_insert.mp hq with rfl | hqU
          · rfl
          · exact ((V.valuation.map_sub_lt wp wq).ne (hall_b q hqU)).elim
          · exact ((V.valuation.map_sub_lt wp wq).ne ((V.valuation.map_sub_swap ..).trans (hall_b p hpU))).elim
          · exact hU_uniq_small_w hpU hqU wp wq
        obtain ⟨q, hqF, hfq⟩ := row_exists_big H.E H.hm H.hv H.ap hF_z_val.ge
        have hqS : q ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hqF, Finset.mem_univ q⟩
        have hwq_lt : V.valuation (w q) < b := by
          by_contra! ge
          exact (hF_cross_w_lt hqS ((G₂ q).antisymm ge)).2.1.not_ge hfq
        -- Bound `V(u F q) ≤ 1` from `F`'s `z`-row (all other `p ∈ S` have `V(u F p) < 1`)
        have huFq_le1 : V.valuation (u F q) ≤ 1 := by
          by_contra! gt1
          have pk : a < V.valuation (force u z F q) := by
            rw [force, map_mul, map_pow, hFp_z q hqS]
            exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ gt1 (by decide))
          exact row_no_solo H.E H.hm H.hv (hF_z_val.trans_lt pk) fun p pF pq => by
            have hpS : p ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨pF, Finset.mem_univ p⟩
            have hwp : V.valuation (w p) = b :=
              (G₂ p).antisymm (le_of_not_gt fun lt => pq (hS_uniq hpS hqS lt hwq_lt))
            exact (hF_cross_w_lt hpS hwp).2.1.trans pk
        have hfw_Fq_lt : V.valuation (force u w F q) < b := by
          have m := force_mul_gap (V := V) H.E hqF.symm
          rw [H.E.symm F q] at m
          have hdz_q := hFp_z q hqS
          have hdw_le : V.valuation (w F - w q) ≤ a⁻¹ := by
            have met := Cancellation.metric H.E V hqF.symm; rw [hdz_q] at met
            apply le_of_mul_le_mul_left _ H.ap
            rw [mul_inv_cancel₀ H.ap.ne', ← met]
            have hu_ge : 1 ≤ V.valuation (u F q) := by
              rw [force, map_mul, map_pow, hdz_q] at hfq
              exact (pow_le_pow_iff_left₀ zero_le_one zero_le (by decide : 3 ≠ 0)).mp
                (le_of_mul_le_mul_right (by rwa [one_pow, one_mul]) H.ap)
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left H.ap.le (one_le_pow₀ hu_ge)) zero_le
          rw [force, map_mul, map_pow]
          exact ((mul_le_mul' (pow_le_pow_left₀ zero_le huFq_le1 3) hdw_le).trans_eq
            (by rw [one_pow, one_mul])).trans_lt hainv_lt_b
        have hS_ext_w_le {p : I} (hp : p ∈ S) : V.valuation (force u w p F) ≤ b := by
          rw [force_flip H.E.swap V F p]
          by_cases pq : p = q
          · exact pq ▸ hfw_Fq_lt.le
          · have hwp : V.valuation (w p) = b :=
              (G₂ p).antisymm (le_of_not_gt fun lt => pq (hS_uniq hp hqS lt hwq_lt))
            exact (hF_cross_w_lt hp hwp).2.2.le
        by_cases hs_lt : s < b⁻¹
        · -- `s < b⁻¹`: entire `S` has energy `< 1`!
          have hsb_lt1 : s * b < 1 :=
            (mul_lt_mul_of_pos_right hs_lt H.bp).trans_eq (inv_mul_cancel₀ H.bp.ne')
          have hS_en : V.valuation (sectionEnergy μ u S S) < 1 := by
            apply work_bound_at H.E H.hm H.hv S (z r₀)
            intro p hp
            have hid := cut_identity H.E.swap S p
            have hrow : V.valuation (∑ t ∈ S, m μ t * force u w p t) ≤ b := by
              rw [show ∑ t ∈ S, m μ t * force u w p t = w p - outsideForce μ u w S p by
                linear_combination hid]
              apply V.valuation.map_sub_le (G₂ p)
              have hcF : Sᶜ = {F} := by rw [hS_eq]; ext t; simp
              rw [outsideForce, hcF, Finset.sum_singleton, map_mul, mval H.hv H.hm, one_mul]
              exact hS_ext_w_le hp
            exact (mul_le_mul' (hS_cl p hp) hrow).trans_lt hsb_lt1
          exact single_link_impossible hm hc strict H hqF (hS_eq ▸ hS_en)
            (fun p hp => (hS_cl p (hS_eq.symm ▸ hp)).trans_lt hB_in) hzr₀
            (fun p hp pq => by
              have hpS : p ∈ S := hS_eq.symm ▸ hp
              have hwp : V.valuation (w p) = b :=
                (G₂ p).antisymm (le_of_not_gt fun lt => pq (hS_uniq hpS hqS lt hwq_lt))
              exact (hF_cross_w_lt hpS hwp).1)
        · -- `b⁻¹ ≤ s`: `U` energy `< 1`, `q = B`, `{B} × U` energy `< 1`!
          push Not at hs_lt
          have hsb_ge1 : 1 ≤ s * b := by
            calc (1 : V.ValueGroup) = b⁻¹ * b := (inv_mul_cancel₀ H.bp.ne').symm
              _ ≤ s * b := mul_le_mul_of_nonneg_right hs_lt H.bp.le
          have huBp_le1 {p : I} (hp : p ∈ U) : V.valuation (u B p) ≤ 1 := by
            have bp_ne : B ≠ p := fun h => hB_out (h ▸ hp)
            have met := Cancellation.metric H.E V bp_ne
            rw [hBp_z p hp, hall_b p hp] at met
            by_contra! gt1
            have h1 : 1 < V.valuation (u B p) ^ 2 * (s * b) := by
              calc (1 : V.ValueGroup) = 1 * 1 := (one_mul 1).symm
                _ < V.valuation (u B p) ^ 2 * (s * b) :=
                    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
                      (one_lt_pow₀ gt1 (by decide)) hsb_ge1 zero_le (zero_lt_one.trans_le hsb_ge1)
            rw [← mul_assoc, met] at h1; exact lt_irrefl _ h1
          have hfz_Bp_lt {p : I} (hp : p ∈ U) : V.valuation (force u z B p) < a := by
            rw [force, map_mul, map_pow, hBp_z p hp]
            exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (huBp_le1 hp))).trans_lt hB_in
          have hfw_Bp_le {p : I} (hp : p ∈ U) : V.valuation (force u w B p) ≤ b := by
            rw [force, map_mul, map_pow, hall_b p hp]
            exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (huBp_le1 hp))
          have hq_eq_B : q = B := by
            by_contra qB
            have hfz_BF : V.valuation (force u z B F) < a := by
              rw [force_flip H.E V F B]
              have hB_wb : V.valuation (w B) = b :=
                (G₂ B).antisymm (le_of_not_gt fun lt => qB (hS_uniq hqS (Finset.mem_insert_self B U) hwq_lt lt))
              exact (hF_cross_w_lt (Finset.mem_insert_self B U) hB_wb).2.1
            have bad : V.valuation (z B) < a := by
              have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
              rw [← L.row B]; apply smallSum H.ap; intro p _
              rw [map_mul, mval H.hv H.hm, one_mul]
              rcases mem_BF p with hp | hpB | hpF
              · exact hfz_Bp_lt hp
              · rw [hpB, force, sub_self, mul_zero, map_zero]; exact H.ap
              · rw [hpF]; exact hfz_BF
            exact bad.ne hzB
          subst q
          have hU_en : V.valuation (sectionEnergy μ u U U) < 1 :=
            hU_energy_of r₀ hr₀ fun p hp _ t ht => by
              have ht' : t = B ∨ t = F := by
                have := Finset.mem_compl.mpr ht
                rw [hcompl'] at this; simpa only [Finset.mem_insert, Finset.mem_singleton] using this
              rcases ht' with htB | htF
              · rw [htB, force_flip H.E.swap V B p]; exact hfw_Bp_le hp
              · rw [htF]; exact hS_ext_w_le (Finset.mem_insert_of_mem hp)
          -- Show `V(sectionEnergy {B} U) < 1`
          have hBU_lt1 : V.valuation (sectionEnergy μ u ({B} : Finset I) U) < 1 := by
            by_cases hs_gt : b⁻¹ < s
            · apply smallSum one_pos; intro p hp
              rw [Finset.mem_singleton.mp hp]
              apply smallSum one_pos; intro t ht
              rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
              have bt_ne : B ≠ t := fun h => hB_out (h ▸ ht)
              have met := Cancellation.metric H.E V bt_ne
              rw [hBp_z t ht, hall_b t ht] at met
              have hsb_gt1 : 1 < s * b := by
                have := mul_lt_mul_of_pos_right hs_gt H.bp
                rwa [inv_mul_cancel₀ H.bp.ne'] at this
              by_contra! ge
              have h1 : 1 < V.valuation (u B t) ^ 2 * (s * b) := by
                have hpos : 0 < V.valuation (u B t) ^ 2 := zero_lt_one.trans_le (one_le_pow₀ ge)
                calc (1 : V.ValueGroup) = 1 * 1 := (one_mul 1).symm
                  _ < V.valuation (u B t) ^ 2 * (s * b) :=
                      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (one_le_pow₀ ge) hsb_gt1 zero_le hpos
              rw [← mul_assoc, met] at h1; exact lt_irrefl _ h1
            · have hs_eq : s = b⁻¹ := le_antisymm (le_of_not_gt hs_gt) hs_lt
              -- Multiply `B`'s `w`-row by `m B * (z B - z r₀)` (`V = s = b⁻¹`).
              have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
              have hsum_eq : ∑ t ∈ U, m μ t * force u w B t = w B - m μ F * force u w B F := by
                have h := L.row B
                rw [← Finset.sum_add_sum_compl U (fun t => m μ t * force u w B t),
                  hcompl', Finset.sum_pair BF] at h
                simp only [force, sub_self, mul_zero, zero_add] at h
                change ∑ t ∈ U, m μ t * (u B t ^ 3 * (w B - w t)) = w B - m μ F * (u B F ^ 3 * (w B - w F))
                linear_combination h
              have hid : sectionEnergy μ u ({B} : Finset I) U =
                  m μ B * (z B - z r₀) * (w B - m μ F * force u w B F) +
                  ∑ t ∈ U, m μ B * m μ t * (z r₀ - z t) * force u w B t := by
                rw [sectionEnergy, Finset.sum_singleton, ← hsum_eq, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun t ht => ?_
                have bt_ne : B ≠ t := fun h => hB_out (h ▸ ht)
                rw [Cut.pair]
                have hd : u B t = force u w B t * (z B - z t) := by
                  have hdist := H.E.dist B t bt_ne
                  unfold force; linear_combination -u B t * hdist
                rw [hd]; ring
              rw [hid]
              apply V.valuation.map_add_lt
              · rw [map_mul, map_mul, mval H.hv H.hm, one_mul, show V.valuation (z B - z r₀) = b⁻¹ from hs_eq]
                have hwB_lt : V.valuation (w B) < b := hwq_lt
                have hfwBF_lt : V.valuation (force u w B F) < b := by
                  rw [force_flip H.E.swap V F B]; exact hfw_Fq_lt
                have hfwBF_m : V.valuation (m μ F * force u w B F) < b := by
                  rw [map_mul, mval H.hv H.hm, one_mul]; exact hfwBF_lt
                have hsub := V.valuation.map_sub_lt hwB_lt hfwBF_m
                exact (mul_lt_mul_of_pos_left hsub (inv_pos.mpr H.bp)).trans_eq
                  (inv_mul_cancel₀ H.bp.ne')
              · apply smallSum one_pos; intro t ht
                rw [map_mul, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
                exact (mul_le_mul' (hz_close r₀ hr₀ t ht) (hfw_Bp_le ht)).trans_lt hδb_lt1
          have hS_en : V.valuation (sectionEnergy μ u S S) < 1 := by
            rw [energy_insert H.E hB_out]
            exact V.valuation.map_add_lt hU_en
              (by rw [map_mul, val_two H.hv, one_mul]; exact hBU_lt1)
          exact single_link_impossible hm hc strict H hqF (hS_eq ▸ hS_en)
            (fun p hp => (hS_cl p (hS_eq.symm ▸ hp)).trans_lt hB_in) hzr₀
            (fun p hp pB => by
              have hpS : p ∈ S := hS_eq.symm ▸ hp
              have hwp : V.valuation (w p) = b :=
                (G₂ p).antisymm (le_of_not_gt fun lt => pB (hS_uniq hpS hqS lt hwq_lt))
              exact (hF_cross_w_lt hpS hwp).1)
      · -- Subcase 4b-ii: `∃ E ∈ U, V(w B - w E) < b`
        push Not at hall_b
        obtain ⟨E, hEU, hBE_ne⟩ := hall_b
        have hBE_lt : V.valuation (w B - w E) < b :=
          (V.valuation.map_sub_le (G₂ B) (G₂ E)).lt_of_ne hBE_ne
        let l : V.ValueGroup := V.valuation (w B - w E)
        have hBE : B ≠ E := fun h => hB_out (h ▸ hEU)
        have hl_pos : 0 < l := Cancellation.gap_pos H.E.swap V hBE
        have hBp_w {p : I} (hp : p ∈ U) (pE : p ≠ E) : V.valuation (w B - w p) = b := by
          rw [show w B - w p = (w B - w E) + (w E - w p) by ring]
          exact (V.valuation.map_add_eq_of_lt_right
            (hBE_lt.trans_eq (hw_sep E hEU p hp pE.symm).symm)).trans (hw_sep E hEU p hp pE.symm)
        -- `u(B, E) > u(B, p)` and `f_z(B, E) > f_z(B, p)`, `f_w(B, E) > f_w(B, p)` for `p ∈ U \ {E}`
        have hBE_dom {p : I} (hp : p ∈ U) (pE : p ≠ E) :
            V.valuation (u B p) < V.valuation (u B E) ∧
            V.valuation (force u z B p) < V.valuation (force u z B E) ∧
            V.valuation (force u w B p) < V.valuation (force u w B E) := by
          have bp_ne : B ≠ p := fun h => hB_out (h ▸ hp)
          have mE := Cancellation.metric H.E V hBE; rw [hBp_z E hEU] at mE
          have mp := Cancellation.metric H.E V bp_ne; rw [hBp_z p hp, hBp_w hp pE] at mp
          have hu_lt : V.valuation (u B p) < V.valuation (u B E) := by
            by_contra! le
            have := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le).trans_lt
              (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hBE_lt hs_pos)
                (pow_pos (V.valuation.pos_iff.mpr (by
                  intro e; have := H.E.dist B p bp_ne; rw [e] at this; norm_num at this)) 2))
            rw [← mul_assoc (V.valuation (u B E) ^ 2), mE,
              show V.valuation (u B p) ^ 2 * (s * b) = V.valuation (u B p) ^ 2 * s * b by rw [mul_assoc],
              mp] at this
            exact lt_irrefl _ this
          have hfz_lt : V.valuation (force u z B p) < V.valuation (force u z B E) := by
            rw [force, force, map_mul, map_mul, map_pow, map_pow, hBp_z p hp, hBp_z E hEU]
            exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hu_lt zero_le (by decide)) hs_pos
          have hfw_lt : V.valuation (force u w B p) < V.valuation (force u w B E) := by
            apply lt_of_mul_lt_mul_right _ hs_pos.le
            have m1 := force_mul_gap (V := V) H.E.swap bp_ne; rw [hBp_z p hp] at m1
            have m2 := force_mul_gap (V := V) H.E.swap hBE; rw [hBp_z E hEU] at m2
            rwa [m1, m2]
          exact ⟨hu_lt, hfz_lt, hfw_lt⟩
        -- If `V(w B) = b`, then either all of `S` has `V(w) = b` (contradicting `F`'s `z`-row),
        -- or a unique `p ∈ U \ {E}` has `V(w p) < b` (forcing `V(u B E) > 1` as unique peak of `2c`).
        have hwB_lt : V.valuation (w B) < b := by
          by_contra! ge
          have hwB := (G₂ B).antisymm ge
          have hwE : V.valuation (w E) = b := fibre_value hwB (fibre_iff.mpr (by rwa [V.valuation.map_sub_swap]))
          by_cases hex : ∃ p ∈ U, V.valuation (w p) < b
          · obtain ⟨p, hpU, hwp_lt⟩ := hex
            have hpE : p ≠ E := fun h => hwp_lt.ne (h ▸ hwE)
            have hwq_b (q : I) (hq : q ∈ U) (qp : q ≠ p) : V.valuation (w q) = b :=
              (G₂ q).antisymm (le_of_not_gt fun lt => qp (hU_uniq_small_w hq hpU lt hwp_lt))
            have hfw_BF_lt : V.valuation (force u w B F) < b := by
              rw [force_flip H.E.swap V F B]
              exact (hF_cross_w_lt (Finset.mem_insert_self B U) hwB).2.2
            have hfw_BE_eq : V.valuation (force u w B E) = b := by
              have hge_b : b ≤ V.valuation (force u w B E) := by
                by_contra! hlt_b
                have bad : V.valuation (w B) < b := by
                  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
                  rw [← L.row B]; apply smallSum H.bp; intro q _
                  rw [map_mul, mval H.hv H.hm, one_mul]
                  rcases mem_BF q with hqU | rfl | rfl
                  · by_cases qE : q = E
                    · exact qE ▸ hlt_b
                    · exact (hBE_dom hqU qE).2.2.trans hlt_b
                  · rw [force, sub_self, mul_zero, map_zero]; exact H.bp
                  · exact hfw_BF_lt
                exact bad.ne hwB
              refine hge_b.antisymm' (le_of_not_gt fun hgt_b => ?_)
              refine row_no_solo H.E.swap H.hm H.hv (hwB.trans_lt hgt_b) fun q qB qE => ?_
              rcases mem_BF q with hqU | rfl | rfl
              · exact (hBE_dom hqU qE).2.2
              · exact (qB rfl).elim
              · exact hfw_BF_lt.trans hgt_b
            have huBE_gt1 : 1 < V.valuation (u B E) := by
              rw [force, map_mul, map_pow] at hfw_BE_eq
              have hpow : 1 < V.valuation (u B E) ^ 3 := by
                by_contra! hle
                exact ((mul_le_of_le_one_left hl_pos.le hle).trans_lt hBE_lt).ne hfw_BE_eq
              by_contra! hle
              exact hpow.not_ge (pow_le_one₀ zero_le hle)
            have huBp_lt1 : V.valuation (u B p) < 1 := by
              have hlt := (hBE_dom hpU hpE).2.2.trans_eq hfw_BE_eq
              rw [force, map_mul, map_pow, hBp_w hpU hpE] at hlt
              have hpow : V.valuation (u B p) ^ 3 < 1 :=
                lt_of_mul_lt_mul_right (by rwa [one_mul]) H.bp.le
              by_contra! hge1
              exact hpow.not_ge (one_le_pow₀ hge1)
            have hs_gt_binv : b⁻¹ < s := by
              have bp_ne : B ≠ p := fun h => hB_out (h ▸ hpU)
              have mp := Cancellation.metric H.E V bp_ne
              rw [hBp_z p hpU, hBp_w hpU hpE] at mp
              have hu2_lt1 : V.valuation (u B p) ^ 2 < 1 := pow_lt_one₀ zero_le huBp_lt1 (by decide)
              have hsb_gt1 : 1 < s * b := by
                by_contra! hle
                have h1 : V.valuation (u B p) ^ 2 * (s * b) < 1 := by
                  calc V.valuation (u B p) ^ 2 * (s * b)
                      ≤ V.valuation (u B p) ^ 2 * 1 := mul_le_mul_of_nonneg_left hle zero_le
                    _ = V.valuation (u B p) ^ 2 := mul_one _
                    _ < 1 := hu2_lt1
                rw [← mul_assoc, mp] at h1; exact lt_irrefl _ h1
              exact lt_of_mul_lt_mul_right (by rwa [inv_mul_cancel₀ H.bp.ne']) H.bp.le
            have huBq_lt1 (q : I) (hq : q ∈ U) (qE : q ≠ E) : V.valuation (u B q) < 1 := by
              have bq_ne : B ≠ q := fun h => hB_out (h ▸ hq)
              have mq := Cancellation.metric H.E V bq_ne
              rw [hBp_z q hq, hBp_w hq qE] at mq
              have hsb_gt1 : 1 < s * b := by
                have := mul_lt_mul_of_pos_right hs_gt_binv H.bp
                rwa [inv_mul_cancel₀ H.bp.ne'] at this
              by_contra! hge1
              have h1 : 1 < V.valuation (u B q) ^ 2 * (s * b) := by
                have hpos : 0 < V.valuation (u B q) ^ 2 := zero_lt_one.trans_le (one_le_pow₀ hge1)
                calc (1 : V.ValueGroup) = 1 * 1 := (one_mul 1).symm
                  _ < V.valuation (u B q) ^ 2 * (s * b) :=
                      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (one_le_pow₀ hge1) hsb_gt1 zero_le hpos
              rw [← mul_assoc, mq] at h1; exact lt_irrefl _ h1
            have hfw_Bq_lt (q : I) (hq : q ∈ U) (qE : q ≠ E) : V.valuation (force u w B q) < b := by
              rw [force, map_mul, map_pow, hBp_w hq qE]
              exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le (huBq_lt1 q hq qE) (by decide))
            have huFp_le1 : V.valuation (u F p) ≤ 1 := by
              by_contra! hgt1
              have hpk : a < V.valuation (force u z F p) := by
                rw [force, map_mul, map_pow, hFp_z p (Finset.mem_insert_of_mem hpU)]
                exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hgt1 (by decide))
              refine row_no_solo H.E H.hm H.hv (hF_z_val.trans_lt hpk) fun q qF qp => ?_
              have hqS : q ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨qF, Finset.mem_univ q⟩
              have hwq : V.valuation (w q) = b := by
                rcases Finset.mem_insert.mp hqS with rfl | hqU
                · exact hwB
                · exact hwq_b q hqU qp
              exact (hF_cross_w_lt hqS hwq).2.1.trans hpk
            have hfw_pF_lt : V.valuation (force u w p F) < b := by
              rw [force_flip H.E.swap V F p, force, map_mul, map_pow]
              exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le huFp_le1)).trans_lt
                (V.valuation.map_sub_lt hF_w hwp_lt)
            have hU_en : V.valuation (sectionEnergy μ u U U) < 1 :=
              hU_energy_of E hEU fun q hq qE t ht => by
                have ht' : t = B ∨ t = F := by
                  have := Finset.mem_compl.mpr ht
                  rw [hcompl'] at this; simpa only [Finset.mem_insert, Finset.mem_singleton] using this
                rcases ht' with htB | htF
                · rw [htB, force_flip H.E.swap V B q]; exact (hfw_Bq_lt q hq qE).le
                · rw [htF]
                  by_cases qp : q = p
                  · exact qp ▸ hfw_pF_lt.le
                  · rw [force_flip H.E.swap V F q]
                    exact (hF_cross_w_lt (Finset.mem_insert_of_mem hq) (hwq_b q hq qp)).2.2.le
            have hBF_en : V.valuation (sectionEnergy μ u ({B, F} : Finset I) ({B, F} : Finset I)) < 1 := by
              rw [sectionEnergy_pair H.E BF, map_mul, val_two H.hv, one_mul,
                Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm B F]
              exact (hF_cross_w_lt (Finset.mem_insert_self B U) hwB).1
            have hcr_rest : V.valuation (sectionEnergy μ u U ({B, F} : Finset I) -
                Cut.pair (m μ) u E B) ≤ 1 := by
              have hrew : sectionEnergy μ u U ({B, F} : Finset I) - Cut.pair (m μ) u E B =
                  (∑ q ∈ U.erase E, Cut.pair (m μ) u q B) + ∑ q ∈ U, Cut.pair (m μ) u q F := by
                rw [sectionEnergy]
                simp_rw [Finset.sum_pair BF]
                rw [Finset.sum_add_distrib, ← Finset.sum_erase_add U (fun q => Cut.pair (m μ) u q B) hEU]
                ring
              rw [hrew]
              apply V.valuation.map_add_le
              · apply V.valuation.map_sum_le; intro q hq
                rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm q B]
                exact (huBq_lt1 q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1).le
              · apply V.valuation.map_sum_le; intro q hq
                rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm q F]
                by_cases qp : q = p
                · exact qp ▸ huFp_le1
                · exact (hF_cross_w_lt (Finset.mem_insert_of_mem hq) (hwq_b q hq qp)).1.le
            have hpart := energy_partition H.E hcompl'
            have hpeak_v : V.valuation (2 * Cut.pair (m μ) u E B) = V.valuation (u B E) := by
              rw [map_mul, val_two H.hv, one_mul, Cut.pair, map_mul, map_mul,
                mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm E B]
            have hrest_le1 : V.valuation (sectionEnergy μ u U U +
                sectionEnergy μ u ({B, F} : Finset I) ({B, F} : Finset I) +
                2 * (sectionEnergy μ u U ({B, F} : Finset I) - Cut.pair (m μ) u E B)) ≤ 1 := by
              apply V.valuation.map_add_le
              · exact V.valuation.map_add_le hU_en.le hBF_en.le
              · rw [map_mul, val_two H.hv, one_mul]; exact hcr_rest
            have hsum_v : V.valuation (realK (2 * c)) = V.valuation (u B E) := by
              have hrew : realK (2 * c) =
                  (sectionEnergy μ u U U +
                    sectionEnergy μ u ({B, F} : Finset I) ({B, F} : Finset I) +
                    2 * (sectionEnergy μ u U ({B, F} : Finset I) - Cut.pair (m μ) u E B)) +
                  2 * Cut.pair (m μ) u E B := by linear_combination -hpart
              rw [hrew]
              have hlt' : V.valuation (sectionEnergy μ u U U +
                  sectionEnergy μ u ({B, F} : Finset I) ({B, F} : Finset I) +
                  2 * (sectionEnergy μ u U ({B, F} : Finset I) - Cut.pair (m μ) u E B)) <
                  V.valuation (2 * Cut.pair (m μ) u E B) :=
                hrest_le1.trans_lt (huBE_gt1.trans_eq hpeak_v.symm)
              exact (V.valuation.map_add_eq_of_lt_right hlt').trans hpeak_v
            exact (huBE_gt1.trans_eq hsum_v.symm).ne (realK_pos_unit H.hv (by linarith : 2 * c ≠ 0)).symm
          · push Not at hex
            have hwall : ∀ p ∈ S, V.valuation (w p) = b := fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hpU
              · exact hwB
              · exact (G₂ p).antisymm (hex p hpU)
            have bad : V.valuation (z F) < a := by
              have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
              rw [← L.row F]; apply smallSum H.ap; intro p _
              by_cases pF : p = F
              · rw [pF, force, sub_self, mul_zero, mul_zero, map_zero]; exact H.ap
              · have hpS : p ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨pF, Finset.mem_univ p⟩
                rw [map_mul, mval H.hv H.hm, one_mul]
                exact (hF_cross_w_lt hpS (hwall p hpS)).2.1
            exact bad.ne hF_z_val
        have hwE_lt : V.valuation (w E) < b := by
          rw [show w E = w B - (w B - w E) by ring]; exact V.valuation.map_sub_lt hwB_lt hBE_lt
        have hw_other (p : I) (hp : p ∈ U) (pE : p ≠ E) : V.valuation (w p) = b :=
          (G₂ p).antisymm (le_of_not_gt fun lt => pE (hU_uniq_small_w hp hEU lt hwE_lt))
        -- Show `V(u B F) ≤ 1` and `V(u E F) ≤ 1`
        have hu_F_le1 : V.valuation (u B F) ≤ 1 ∧ V.valuation (u E F) ≤ 1 := by
          by_contra! hbad
          let d := max (V.valuation (u B F)) (V.valuation (u E F))
          have hd_gt1 : 1 < d := by
            by_cases h1 : 1 < V.valuation (u B F)
            · exact h1.trans_le (le_max_left ..)
            · exact (hbad (le_of_not_gt h1)).trans_le (le_max_right ..)
          have hd_pos : 0 < d := zero_lt_one.trans hd_gt1
          have hpk : a < d ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hd_gt1 (by decide))
          have hF_low (p : I) (pF : p ≠ F) (pB : p ≠ B) (pE : p ≠ E) :
              V.valuation (force u z F p) < d ^ 3 * a := by
            have hpU : p ∈ U := by rcases mem_BF p with h | h | h; exact h; exact (pB h).elim; exact (pF h).elim
            exact (hF_cross_w_lt (Finset.mem_insert_of_mem hpU) (hw_other p hpU pE)).2.1.trans hpk
          have hd_eq : V.valuation (u B F) = d ∧ V.valuation (u E F) = d := by
            rcases max_choice (V.valuation (u B F)) (V.valuation (u E F)) with h | h
            · have hBF' : V.valuation (u B F) = d := h.symm
              have hfBF : V.valuation (force u z F B) = d ^ 3 * a := by
                rw [force, map_mul, map_pow, H.E.symm F B, hBF', hFp_z B (Finset.mem_insert_self B U)]
              have hfEF := row_two_balance H.E H.hm H.hv (k := E) hBE (hF_z_val.trans_lt hpk) hfBF hF_low
              rw [force, map_mul, map_pow, H.E.symm F E, hFp_z E (Finset.mem_insert_of_mem hEU)] at hfEF
              exact ⟨hBF', (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hfEF)⟩
            · have hEF' : V.valuation (u E F) = d := h.symm
              have hfEF : V.valuation (force u z F E) = d ^ 3 * a := by
                rw [force, map_mul, map_pow, H.E.symm F E, hEF', hFp_z E (Finset.mem_insert_of_mem hEU)]
              have hfBF := row_two_balance H.E H.hm H.hv (k := B) hBE.symm (hF_z_val.trans_lt hpk) hfEF
                (fun p pF pE pB => hF_low p pF pB pE)
              rw [force, map_mul, map_pow, H.E.symm F B, hFp_z B (Finset.mem_insert_self B U)] at hfBF
              exact ⟨(pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hfBF), hEF'⟩
          have mBF := Cancellation.metric H.E V BF
          rw [(V.valuation.map_sub_swap ..).trans (hFp_z B (Finset.mem_insert_self B U)), hd_eq.1] at mBF
          have mEF := Cancellation.metric H.E V (show E ≠ F from fun h => hF_out (h ▸ hEU))
          rw [(V.valuation.map_sub_swap ..).trans (hFp_z E (Finset.mem_insert_of_mem hEU)), hd_eq.2] at mEF
          have hl_le : l ≤ (d ^ 2 * a)⁻¹ := by
            have h1 : V.valuation (w B - w F) = (d ^ 2 * a)⁻¹ :=
              eq_inv_of_mul_eq_one_right mBF
            have h2 : V.valuation (w E - w F) = (d ^ 2 * a)⁻¹ :=
              eq_inv_of_mul_eq_one_right mEF
            dsimp only [l]; rw [show w B - w E = (w B - w F) - (w E - w F) by ring]
            exact V.valuation.map_sub_le h1.le h2.le
          have huBE_gt_d : d < V.valuation (u B E) := by
            have mBE := Cancellation.metric H.E V hBE; rw [hBp_z E hEU] at mBE
            by_contra! le
            have h1 : V.valuation (u B E) ^ 2 * (s * l) < d ^ 2 * (a * (d ^ 2 * a)⁻¹) :=
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le).trans_lt
                (mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hB_in hl_le zero_le (inv_pos.mpr (mul_pos (pow_pos hd_pos 2) H.ap)))
                  (pow_pos hd_pos 2))
            have h2 : d ^ 2 * (a * (d ^ 2 * a)⁻¹) = 1 := by
              rw [← mul_assoc, mul_inv_cancel₀ (mul_pos (pow_pos hd_pos 2) H.ap).ne']
            rw [← mul_assoc, mBE, h2] at h1; exact lt_irrefl _ h1
          have hfzBE_gt : d ^ 3 * a < V.valuation (force u z B E) := by
            have m1 := force_mul_gap (V := V) H.E hBE
            apply lt_of_mul_lt_mul_right _ hl_pos.le
            rw [m1]
            calc d ^ 3 * a * l ≤ d ^ 3 * a * (d ^ 2 * a)⁻¹ :=
                  mul_le_mul_of_nonneg_left hl_le zero_le
              _ = d * (d ^ 2 * a * (d ^ 2 * a)⁻¹) := by rw [pow_succ' d 2]; simp only [mul_assoc]
              _ = d := by rw [mul_inv_cancel₀ (mul_pos (pow_pos hd_pos 2) H.ap).ne', mul_one]
              _ < V.valuation (u B E) := huBE_gt_d
          have hfzBF_eq : V.valuation (force u z B F) = d ^ 3 * a := by
            rw [force, map_mul, map_pow, hd_eq.1,
              (V.valuation.map_sub_swap ..).trans (hFp_z B (Finset.mem_insert_self B U))]
          exact row_no_solo H.E H.hm H.hv ((hzB.trans_lt hpk).trans hfzBE_gt) fun p pB pE => by
            rcases mem_BF p with hpU | rfl | rfl
            · exact (hBE_dom hpU pE).2.1
            · exact (pB rfl).elim
            · exact hfzBF_eq.trans_lt hfzBE_gt
        -- Now `V(u B F) ≤ 1` and `V(u E F) ≤ 1`, hence `V(force u w B F) ≤ a⁻¹ < b` and `V(force u w E F) ≤ a⁻¹ < b`!
        have hfw_F_lt {x : I} (hx : x ∈ S) (hux : V.valuation (u x F) ≤ 1) :
            V.valuation (force u w x F) < b := by
          have xF : x ≠ F := fun h => by
            rw [h] at hx
            rcases Finset.mem_insert.mp hx with hFB | hFU
            · exact BF hFB.symm
            · exact hF_out hFU
          have met := Cancellation.metric H.E V xF; rw [(V.valuation.map_sub_swap ..).trans (hFp_z x hx)] at met
          have hfz_le : V.valuation (force u z x F) ≤ a := by
            rw [force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans (hFp_z x hx)]
            exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hux)
          have m1 := force_mul_gap (V := V) H.E.swap xF; rw [(V.valuation.map_sub_swap ..).trans (hFp_z x hx)] at m1
          have hle : V.valuation (force u w x F) ≤ a⁻¹ := by
            apply le_of_mul_le_mul_right _ H.ap
            rw [inv_mul_cancel₀ H.ap.ne', m1]; exact hux
          exact hle.trans_lt hainv_lt_b
        have hfw_BF_lt := hfw_F_lt (Finset.mem_insert_self B U) hu_F_le1.1
        have hfw_EF_lt := hfw_F_lt (Finset.mem_insert_of_mem hEU) hu_F_le1.2
        -- On `B`'s `w`-row, `V(force u w B E) < b` (else `E` is solo above all `p ∈ U \ {E}` and `F`!)
        have hfw_BE_lt : V.valuation (force u w B E) < b := by
          by_contra! ge
          exact row_no_solo H.E.swap H.hm H.hv (hwB_lt.trans_le ge) fun p pB pE => by
            rcases mem_BF p with hpU | rfl | rfl
            · exact (hBE_dom hpU pE).2.2
            · exact (pB rfl).elim
            · exact hfw_BF_lt.trans_le ge
        have hfw_Bp_lt {p : I} (hp : p ∈ U) : V.valuation (force u w B p) < b := by
          by_cases pE : p = E
          · exact pE ▸ hfw_BE_lt
          · exact (hBE_dom hp pE).2.2.trans hfw_BE_lt
        have hU_en : V.valuation (sectionEnergy μ u U U) < 1 :=
          hU_energy_of r₀ hr₀ fun p hp _ t ht => by
            have ht' : t = B ∨ t = F := by
              have := Finset.mem_compl.mpr ht
              rw [hcompl'] at this; simpa only [Finset.mem_insert, Finset.mem_singleton] using this
            rcases ht' with htB | htF
            · rw [htB, force_flip H.E.swap V B p]; exact (hfw_Bp_lt hp).le
            · rw [htF]
              by_cases pE : p = E
              · exact pE ▸ hfw_EF_lt.le
              · rw [force_flip H.E.swap V F p]; exact (hF_cross_w_lt (Finset.mem_insert_of_mem hp) (hw_other p hp pE)).2.2.le
        -- Deduce `V(u B E) ≤ 1` from energy `V(2c) = 1`!
        have huBE_le1 : V.valuation (u B E) ≤ 1 := by
          have h2c : V.valuation (realK (2 * c)) = 1 := realK_pos_unit H.hv (by linarith)
          have hsplit := energy_split_triple H.E hcompl' BF hEU
          have hcr : V.valuation (sectionEnergy μ u (U.erase E) ({B, F} : Finset I)) < 1 := by
            apply smallSum one_pos; intro p hp
            have hpU := Finset.mem_of_mem_erase hp
            have pE := (Finset.mem_erase.mp hp).1
            rw [Finset.sum_pair BF]
            apply V.valuation.map_add_lt
            · rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
              have huBp_lt : V.valuation (u B p) < 1 := by
                have hf := hfw_Bp_lt hpU; rw [force, map_mul, map_pow, hBp_w hpU pE] at hf
                exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
                  (lt_of_mul_lt_mul_right (hf.trans_eq (by rw [one_pow, one_mul] : b = 1 ^ 3 * b)) H.bp.le)
              rw [H.E.symm p B]; exact huBp_lt
            · rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm p F]
              exact (hF_cross_w_lt (Finset.mem_insert_of_mem hpU) (hw_other p hpU pE)).1
          have hT_le : V.valuation (sectionEnergy μ u ({B, F, E} : Finset I) ({B, F, E} : Finset I)) ≤ 1 := by
            have h := congrArg V.valuation (show sectionEnergy μ u ({B, F, E} : Finset I) ({B, F, E} : Finset I) =
                realK (2 * c) - (sectionEnergy μ u U U + 2 * sectionEnergy μ u (U.erase E) ({B, F} : Finset I)) by
              linear_combination hsplit)
            rw [h]
            exact V.valuation.map_sub_le h2c.le
              (V.valuation.map_add_le hU_en.le (by rw [map_mul, val_two H.hv, one_mul]; exact hcr.le))
          have hT_eq : sectionEnergy μ u ({B, F, E} : Finset I) ({B, F, E} : Finset I) =
              2 * (Cut.pair (m μ) u B E + Cut.pair (m μ) u B F + Cut.pair (m μ) u E F) := by
            have hEF : E ≠ F := fun h => hF_out (by rwa [← h])
            have hB_not : B ∉ ({F, E} : Finset I) := by simp [BF, hBE]
            rw [sectionEnergy, Finset.sum_insert hB_not, Finset.sum_pair hEF.symm]
            simp_rw [Finset.sum_insert hB_not, Finset.sum_pair hEF.symm]
            have hd1 : Cut.pair (m μ) u B B = 0 := by simp [Cut.pair, H.E.diag]
            have hd2 : Cut.pair (m μ) u F F = 0 := by simp [Cut.pair, H.E.diag]
            have hd3 : Cut.pair (m μ) u E E = 0 := by simp [Cut.pair, H.E.diag]
            rw [hd1, hd2, hd3, cut_pair_sym H.E F B, cut_pair_sym H.E E B, cut_pair_sym H.E E F]
            ring
          rw [hT_eq, map_mul, val_two H.hv, one_mul] at hT_le
          have hpBF : V.valuation (Cut.pair (m μ) u B F) ≤ 1 := by
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hu_F_le1.1
          have hpEF : V.valuation (Cut.pair (m μ) u E F) ≤ 1 := by
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact hu_F_le1.2
          have hpair_le := V.valuation.map_sub_le hT_le (V.valuation.map_add_le hpBF hpEF)
          rw [show Cut.pair (m μ) u B E + Cut.pair (m μ) u B F + Cut.pair (m μ) u E F -
              (Cut.pair (m μ) u B F + Cut.pair (m μ) u E F) = Cut.pair (m μ) u B E by ring,
            Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul] at hpair_le
          exact hpair_le
        -- Now `B`'s `z`-row gives `u(B, F)^3 ≈ 1 / M`, and `F`'s `z`-row gives `m E * u(E, F)^3 ≈ (M - m F - m B) / M > 0`!
        have hfz_Bp_lt {p : I} (hp : p ∈ U) : V.valuation (force u z B p) < a := by
          by_cases pE : p = E
          · subst p; rw [force, map_mul, map_pow, hBp_z E hEU]
            exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le huBE_le1)).trans_lt hB_in
          · exact (hBE_dom hp pE).2.1.trans (by
              rw [force, map_mul, map_pow, hBp_z E hEU]
              exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le huBE_le1)).trans_lt hB_in)
        have hfzBF_val : V.valuation (force u z B F) = a := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row B
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ F)] at h
          have hsm : V.valuation (∑ p ∈ Finset.univ.erase F, m μ p * force u z B p) < a := by
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            rcases mem_BF p with hpU | rfl | rfl
            · exact hfz_Bp_lt hpU
            · rw [force, sub_self, mul_zero, map_zero]; exact H.ap
            · exact ((Finset.mem_erase.mp hp).1 rfl).elim
          have heq := congrArg V.valuation (show m μ F * force u z B F =
              z B - ∑ p ∈ Finset.univ.erase F, m μ p * force u z B p by linear_combination h)
          rw [V.valuation.map_sub_eq_of_lt_left (hsm.trans_eq hzB.symm), hzB,
            map_mul, mval H.hv H.hm, one_mul] at heq
          exact heq
        have huBF_val : V.valuation (u B F) = 1 := by
          rw [force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans (hFp_z B (Finset.mem_insert_self B U))] at hfzBF_val
          exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
            (mul_right_cancel₀ H.ap.ne' (hfzBF_val.trans (by rw [one_pow, one_mul])))
        -- `Lead V (u B F ^ 3) (1 / M)`
        have hM_pos : 0 < 5 + μ := by linarith
        have hcen_S : V.valuation (m μ F * z F + realK (5 + μ - mass μ F) * z r₀) < a := by
          have htot := H.E.left.1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ F), ← hS_eq] at htot
          have hap : V.valuation ((∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀) < a := by
            have eq : (∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀ =
                ∑ p ∈ S, m μ p * (z p - z r₀) := by
              rw [← hsumS, ← sum_m_eq_realK, Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun p _ => by ring
            rw [eq]; apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]; exact (hS_cl p hp).trans_lt hB_in
          rw [show m μ F * z F + realK (5 + μ - mass μ F) * z r₀ =
              -((∑ p ∈ S, m μ p * z p) - realK (5 + μ - mass μ F) * z r₀) by linear_combination htot,
            V.valuation.map_neg]
          exact hap
        have hlead_zF : Lead V (z F / z r₀) (-((5 + μ - mass μ F) / mass μ F : ℝ) : ℂ) := by
          have hzr₀_nz : z r₀ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzr₀.symm)
          unfold Lead
          have hmul := hcen_S
          rw [show m μ F * z F + realK (5 + μ - mass μ F) * z r₀ =
              m μ F * z r₀ * (z F / z r₀ - constC (-((5 + μ - mass μ F) / mass μ F : ℝ) : ℂ)) by
            have hmF_nz : m μ F ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (mval H.hv H.hm F).symm)
            have hc_eq : m μ F * constC (-((5 + μ - mass μ F) / mass μ F : ℝ) : ℂ) =
                -realK (5 + μ - mass μ F) := by
              rw [m_eq_realK]; change constC ((mass μ F : ℝ) : ℂ) * _ = -constC ((5 + μ - mass μ F : ℝ) : ℂ)
              rw [← map_mul, ← map_neg]; congr 1; push_cast
              have : (mass μ F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm F).ne'
              field_simp
            have hz0_nz : z r₀ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzr₀.symm)
            field_simp [hz0_nz]
            linear_combination z r₀ * hc_eq,
            map_mul, map_mul, mval H.hv H.hm, one_mul, hzr₀] at hmul
          exact lt_of_mul_lt_mul_left (by rwa [mul_one]) H.ap.le
        have hlead_zB : Lead V (z B / z r₀) 1 := by
          unfold Lead; rw [map_one, show z B / z r₀ - 1 = (z B - z r₀) / z r₀ by
            field_simp [V.valuation.pos_iff.mp (H.ap.trans_eq hzr₀.symm)],
            V.valuation.map_div, hzr₀, div_lt_one₀ H.ap]; exact hB_in
        have hlead_zE : Lead V (z E / z r₀) 1 := by
          unfold Lead; rw [map_one, show z E / z r₀ - 1 = (z E - z r₀) / z r₀ by
            field_simp [V.valuation.pos_iff.mp (H.ap.trans_eq hzr₀.symm)],
            V.valuation.map_div, hzr₀, div_lt_one₀ H.ap]; exact (hz_close E hEU r₀ hr₀).trans_lt hδ_lt_a
        have hlead_gap : Lead V ((z F - z r₀) / z r₀) (-((5 + μ) / mass μ F : ℝ) : ℂ) := by
          rw [sub_div, div_self (V.valuation.pos_iff.mp (H.ap.trans_eq hzr₀.symm))]
          convert hlead_zF.add (Lead.exact_value V (-1 : ℂ)) using 1
          · rw [map_neg, map_one]; ring
          · have : (mass μ F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm F).ne'
            push_cast; field_simp [this]; ring
        have huBF_lead : Lead V (u B F ^ 3) ((1 / (5 + μ) : ℝ) : ℂ) := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row B
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ F)] at h
          have hsm : V.valuation (m μ F * force u z B F - z B) < a := by
            rw [show m μ F * force u z B F - z B =
                -(∑ p ∈ Finset.univ.erase F, m μ p * force u z B p) by linear_combination h,
              V.valuation.map_neg]
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            rcases mem_BF p with hpU | rfl | rfl
            · exact hfz_Bp_lt hpU
            · rw [force, sub_self, mul_zero, map_zero]; exact H.ap
            · exact ((Finset.mem_erase.mp hp).1 rfl).elim
          have hlead_eq : Lead V (m μ F * u B F ^ 3 * ((z B - z F) / z r₀) - z B / z r₀) 0 := by
            apply Lead.zero
            rw [show m μ F * u B F ^ 3 * ((z B - z F) / z r₀) - z B / z r₀ =
                (m μ F * force u z B F - z B) / z r₀ by unfold force; ring,
              V.valuation.map_div, hzr₀, div_lt_one₀ H.ap]; exact hsm
          have hgapBF : Lead V ((z B - z F) / z r₀) (((5 + μ) / mass μ F : ℝ) : ℂ) := by
            rw [sub_div]; convert hlead_zB.add (show Lead V (-(z F / z r₀)) _ by
              unfold Lead at hlead_zF ⊢
              rw [show -(z F / z r₀) - constC (-(-((5 + μ - mass μ F) / mass μ F : ℝ) : ℂ)) =
                -(z F / z r₀ - constC (-((5 + μ - mass μ F) / mass μ F : ℝ) : ℂ)) by simp [map_neg]; ring,
                V.valuation.map_neg]; exact hlead_zF) using 1
            · ring
            · have : (mass μ F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm F).ne'
              push_cast; field_simp [this]; ring
          have hprod : Lead V (m μ F * u B F ^ 3 * ((z B - z F) / z r₀)) 1 := by
            have := hlead_eq.add hlead_zB; simpa only [sub_add_cancel, zero_add] using this
          have hdiv := hprod.div ((Lead.exact_value V (mass μ F : ℂ)).mul hgapBF H.hv) H.hv
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mass_pos H.hm F).ne')
              (Complex.ofReal_ne_zero.mpr (div_pos hM_pos (mass_pos H.hm F)).ne'))
          have hlhs : m μ F * u B F ^ 3 * ((z B - z F) / z r₀) / (constC (mass μ F : ℂ) * ((z B - z F) / z r₀)) =
              u B F ^ 3 := by
            have hm_eq : constC (mass μ F : ℂ) = m μ F := rfl
            rw [hm_eq]
            have h1 : m μ F ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (mval H.hv H.hm F).symm)
            have hdz_nz : z B - z F ≠ 0 := V.valuation.pos_iff.mp
              (H.ap.trans_eq ((V.valuation.map_sub_swap ..).trans (hFp_z B (Finset.mem_insert_self B U))).symm)
            have hz0_nz : z r₀ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzr₀.symm)
            field_simp [h1, hdz_nz, hz0_nz]
          have hrhs : (1 : ℂ) / ((mass μ F : ℂ) * (((5 + μ) / mass μ F : ℝ) : ℂ)) =
              ((1 / (5 + μ) : ℝ) : ℂ) := by
            have : (mass μ F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm F).ne'
            push_cast; field_simp
          rwa [hlhs, hrhs] at hdiv
        -- `F`'s `z`-row gives `m E * u(E, F)^3 ≈ (5 + μ - mass F - mass B) / (5 + μ) > 0`, so `V(u E F) = 1`!
        have huEF_val : V.valuation (u E F) = 1 := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row F
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ B),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hBE.symm, Finset.mem_univ E⟩)] at h
          have hsm : V.valuation ((m μ B * force u z F B + m μ E * force u z F E) - z F) < a := by
            rw [show (m μ B * force u z F B + m μ E * force u z F E) - z F =
                -(∑ p ∈ (Finset.univ.erase B).erase E, m μ p * force u z F p) by linear_combination h,
              V.valuation.map_neg]
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            have pE := (Finset.mem_erase.mp hp).1
            have pB := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            rcases mem_BF p with hpU | rfl | rfl
            · exact (hF_cross_w_lt (Finset.mem_insert_of_mem hpU) (hw_other p hpU pE)).2.1
            · exact (pB rfl).elim
            · rw [force, sub_self, mul_zero, map_zero]; exact H.ap
          have hdiff_sm (x : I) (hx : x ∈ S) (hux : V.valuation (u x F) ≤ 1) :
              V.valuation (force u z F x - u x F ^ 3 * (z F - z r₀)) < a := by
            rw [force, H.E.symm F x, show u x F ^ 3 * (z F - z x) - u x F ^ 3 * (z F - z r₀) =
                u x F ^ 3 * (z r₀ - z x) by ring, map_mul, map_pow, V.valuation.map_sub_swap]
            exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hux)).trans_lt
              ((hS_cl x hx).trans_lt hB_in)
          have hlead_sum : Lead V ((m μ B * u B F ^ 3 + m μ E * u E F ^ 3) * ((z F - z r₀) / z r₀) - z F / z r₀) 0 := by
            apply Lead.zero
            rw [show (m μ B * u B F ^ 3 + m μ E * u E F ^ 3) * ((z F - z r₀) / z r₀) - z F / z r₀ =
                ((m μ B * force u z F B + m μ E * force u z F E) - z F -
                  m μ B * (force u z F B - u B F ^ 3 * (z F - z r₀)) -
                  m μ E * (force u z F E - u E F ^ 3 * (z F - z r₀))) / z r₀ by ring,
              V.valuation.map_div, hzr₀, div_lt_one₀ H.ap]
            exact V.valuation.map_sub_lt
              (V.valuation.map_sub_lt hsm
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hdiff_sm B (Finset.mem_insert_self B U) hu_F_le1.1))
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hdiff_sm E (Finset.mem_insert_of_mem hEU) hu_F_le1.2)
          have hprod : Lead V ((m μ B * u B F ^ 3 + m μ E * u E F ^ 3) * ((z F - z r₀) / z r₀))
              (-((5 + μ - mass μ F) / mass μ F : ℝ) : ℂ) := by
            have := hlead_sum.add hlead_zF; simpa only [sub_add_cancel, zero_add] using this
          have hne_c : (-((5 + μ) / mass μ F : ℝ) : ℂ) ≠ 0 :=
            neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (div_pos hM_pos (mass_pos H.hm F)).ne')
          have hcoef := hprod.div hlead_gap H.hv hne_c
          have hgl_nz : (z F - z r₀) / z r₀ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq
            (hlead_gap.unit H.hv hne_c).symm)
          rw [mul_div_cancel_right₀ _ hgl_nz] at hcoef
          have hrem_ne : ((5 + μ - mass μ F - mass μ B) / (5 + μ) : ℝ) ≠ 0 := by
            have hmass_le : mass μ F + mass μ B ≤ μ + 1 := by
              by_cases hF5 : F = 5
              · rw [hF5, Disk.last_mass, ordinary μ fun h => BF (h.trans hF5.symm)]
              · by_cases hB5 : B = 5
                · rw [ordinary μ hF5, hB5, Disk.last_mass]; linarith
                · rw [ordinary μ hF5, ordinary μ hB5]; linarith
            exact (div_pos (by linarith) hM_pos).ne'
          have hBterm : Lead V (m μ B * u B F ^ 3) ((mass μ B / (5 + μ) : ℝ) : ℂ) := by
            convert (Lead.exact_value V (mass μ B : ℂ)).mul huBF_lead H.hv using 1
            · change m μ B * u B F ^ 3 = m μ B * u B F ^ 3; rfl
            · push_cast; ring
          have hEterm : Lead V (m μ E * u E F ^ 3) (((5 + μ - mass μ F - mass μ B) / (5 + μ) : ℝ) : ℂ) := by
            have hsub := hcoef.add (show Lead V (-(m μ B * u B F ^ 3)) _ by
              unfold Lead at hBterm ⊢
              rw [show -(m μ B * u B F ^ 3) - constC (-((mass μ B / (5 + μ) : ℝ) : ℂ)) =
                -(m μ B * u B F ^ 3 - constC ((mass μ B / (5 + μ) : ℝ) : ℂ)) by rw [map_neg]; ring,
                V.valuation.map_neg]; exact hBterm)
            convert hsub using 1
            · ring
            · have : (mass μ F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm F).ne'
              have : (5 + μ : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
              push_cast; field_simp; ring
          have hu := hEterm.unit H.hv (Complex.ofReal_ne_zero.mpr hrem_ne)
          rw [map_mul, mval H.hv H.hm, one_mul, map_pow] at hu
          exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rwa [one_pow])
        -- Both `w`-gaps to `F` equal `a⁻¹`, so `l = V(w B - w E) ≤ a⁻¹`, contradicting `metric` on `(B, E)`!
        have hwBF : V.valuation (w B - w F) = a⁻¹ := by
          have met := Cancellation.metric H.E V BF
          rw [(V.valuation.map_sub_swap ..).trans (hFp_z B (Finset.mem_insert_self B U)), huBF_val, one_pow, one_mul] at met
          exact eq_inv_of_mul_eq_one_right met
        have hwEF : V.valuation (w E - w F) = a⁻¹ := by
          have met := Cancellation.metric H.E V (show E ≠ F from fun h => hF_out (h ▸ hEU))
          rw [(V.valuation.map_sub_swap ..).trans (hFp_z E (Finset.mem_insert_of_mem hEU)), huEF_val, one_pow, one_mul] at met
          exact eq_inv_of_mul_eq_one_right met
        have hl_le : l ≤ a⁻¹ := by
          dsimp only [l]; rw [show w B - w E = (w B - w F) - (w E - w F) by ring]
          exact V.valuation.map_sub_le hwBF.le hwEF.le
        have mBE := Cancellation.metric H.E V hBE; rw [hBp_z E hEU] at mBE
        have hlt : V.valuation (u B E) ^ 2 * (s * l) < 1 := by
          calc V.valuation (u B E) ^ 2 * (s * l)
              ≤ 1 ^ 2 * (s * a⁻¹) := mul_le_mul (pow_le_pow_left₀ zero_le huBE_le1 2)
                  (mul_le_mul_of_nonneg_left hl_le hs_pos.le) zero_le (pow_nonneg zero_le_one 2)
            _ = s * a⁻¹ := by rw [one_pow, one_mul]
            _ < a * a⁻¹ := mul_lt_mul_of_pos_right hB_in (inv_pos.mpr H.ap)
            _ = 1 := mul_inv_cancel₀ H.ap.ne'
        rw [← mul_assoc, mBE] at hlt; exact lt_irrefl _ hlt
    -- Dispatch Subcase 4b vs Subcase 4c
    by_cases hx_in : V.valuation (z x - z r₀) < a
    · have hy_out : V.valuation (z y - z r₀) = a :=
        (V.valuation.map_sub_le (G₁ y) hzr₀.le).lt_or_eq.resolve_left fun lt => hnot_both ⟨hx_in, lt⟩
      exact case_4b xy ox oy hcompl hx_in hy_out
    by_cases hy_in : V.valuation (z y - z r₀) < a
    · have hx_out : V.valuation (z x - z r₀) = a :=
        (V.valuation.map_sub_le (G₁ x) hzr₀.le).lt_or_eq.resolve_left fun lt => hnot_both ⟨lt, hy_in⟩
      exact case_4b xy.symm oy ox (by rw [hcompl, Finset.pair_comm]) hy_in hx_out
    -- Subcase 4c: both `B := x`, `C := y` outside `z`-fibre of `U`!
    let B := x; let C := y
    have hB_z : V.valuation (z B - z r₀) = a :=
      (V.valuation.map_sub_le (G₁ B) hzr₀.le).antisymm (le_of_not_gt hx_in)
    have hC_z : V.valuation (z C - z r₀) = a :=
      (V.valuation.map_sub_le (G₁ C) hzr₀.le).antisymm (le_of_not_gt hy_in)
    have hB_far (p : I) (hp : p ∈ U) : V.valuation (z B - z p) = a := hz_far_all hB_z hp
    have hC_far (p : I) (hp : p ∈ U) : V.valuation (z C - z p) = a := hz_far_all hC_z hp
    let L_mass : ℝ := ∑ p ∈ U, mass μ p
    have hL_eq : L_mass = ∑ p ∈ (({B, C} : Finset I)ᶜ), mass μ p := by
      rw [← hcompl, compl_compl]
    have hML : mass μ B + mass μ C + L_mass = 5 + μ := by
      have h := Finset.sum_add_sum_compl U (mass μ)
      rw [hcompl, Finset.sum_pair xy, sum_mass] at h; linarith
    have hL_pos : 0 < L_mass := Finset.sum_pos (fun p _ => mass_pos H.hm p) ⟨r₀, hr₀⟩
    have hM_pos : 0 < 5 + μ := by linarith
    have hcen_z : V.valuation (m μ B * z B + m μ C * z C + realK L_mass * z r₀) < a := by
      have htot := H.E.left.1
      rw [← Finset.sum_add_sum_compl U (fun p => m μ p * z p), hcompl, Finset.sum_pair xy] at htot
      have hap : V.valuation ((∑ p ∈ U, m μ p * z p) - realK L_mass * z r₀) < a := by
        have eq : (∑ p ∈ U, m μ p * z p) - realK L_mass * z r₀ =
            ∑ p ∈ U, m μ p * (z p - z r₀) := by
          rw [show realK L_mass = ∑ p ∈ U, m μ p from (sum_m_eq_realK U).symm,
            Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [eq]; apply smallSum H.ap; intro p hp
        rw [map_mul, mval H.hv H.hm, one_mul]; exact (hz_close p hp r₀ hr₀).trans_lt hδ_lt_a
      rw [show m μ B * z B + m μ C * z C + realK L_mass * z r₀ =
          -((∑ p ∈ U, m μ p * z p) - realK L_mass * z r₀) by linear_combination htot,
        V.valuation.map_neg]
      exact hap
    have hvir_BC : V.valuation (m μ B * (z B - z r₀) * w B + m μ C * (z C - z r₀) * w C) < a * b := by
      have hv_lt : V.valuation (∑ p : I, m μ p * z p * w p) < a * b := by
        have e : ∑ p : I, m μ p * z p * w p = constC c := by
          simpa only [mul_assoc] using H.E.virial
        rw [e]; exact ((V.valuation_le_one_iff _).mpr (H.hv c)).trans_lt hab_gt1
      have hcorr : V.valuation (∑ p ∈ U, m μ p * (z p - z r₀) * w p) < a * b := by
        apply smallSum (mul_pos H.ap H.bp); intro p hp
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (mul_le_mul' (hz_close p hp r₀ hr₀) (G₂ p)).trans_lt (hδb_lt1.trans hab_gt1)
      have hcen_w : ∑ p ∈ U, m μ p * w p = -(m μ B * w B + m μ C * w C) := by
        have h := Finset.sum_add_sum_compl U (fun p => m μ p * w p)
        rw [hcompl, Finset.sum_pair xy, H.E.right.1] at h
        exact eq_neg_of_add_eq_zero_left h
      have hid : (∑ p : I, m μ p * z p * w p) - ∑ p ∈ U, m μ p * (z p - z r₀) * w p =
          m μ B * (z B - z r₀) * w B + m μ C * (z C - z r₀) * w C := by
        rw [← Finset.sum_add_sum_compl U (fun p => m μ p * z p * w p), hcompl, Finset.sum_pair xy]
        have : (∑ p ∈ U, m μ p * z p * w p) - ∑ p ∈ U, m μ p * (z p - z r₀) * w p =
            z r₀ * ∑ p ∈ U, m μ p * w p := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        linear_combination this + z r₀ * hcen_w
      rw [← hid]; exact V.valuation.map_sub_lt hv_lt hcorr
    by_cases hBC_w : V.valuation (w B - w C) = b
    · -- Subcase 4c-i: `V(w B - w C) = b`
      have hcross_BC {X : I} (hXz : V.valuation (z X - z r₀) = a) (p : I) (hp : p ∈ U)
          (hfar : V.valuation (w X - w p) = b) :
          V.valuation (u X p) < 1 ∧ V.valuation (force u z X p) < a ∧
          V.valuation (force u w X p) < b := by
        have dz := hz_far_all hXz hp
        have hu := u_lt_one_of_ab H dz.ge hfar.ge
        refine ⟨hu, ?_, ?_⟩
        · rw [force, map_mul, map_pow, dz]
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu (by decide))
        · rw [force, map_mul, map_pow, hfar]
          exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hu (by decide))
      -- `K₁, K₂` bounce kills `V(u B C) > 1`
      have huBC_le1 : V.valuation (u B C) ≤ 1 := by
        by_contra! gt1
        let K₂ := V.valuation (u B C)
        have K₂_pos : 0 < K₂ := zero_lt_one.trans gt1
        have hfw_BC : V.valuation (force u w B C) = K₂ ^ 3 * b := by
          rw [force, map_mul, map_pow, hBC_w]
        have hpk_w : b < K₂ ^ 3 * b := lt_mul_of_one_lt_left H.bp (one_lt_pow₀ gt1 (by decide))
        -- Must have some `E₁ ∈ U` with `V(w B - w E₁) < b`, else `C` is solo on `B`'s `w`-row!
        have ex_E1 : ∃ E₁ ∈ U, V.valuation (w B - w E₁) < b := by
          by_contra! no
          exact row_no_solo H.E.swap H.hm H.hv ((G₂ B).trans_lt (hpk_w.trans_eq hfw_BC.symm)) fun p pB pC => by
            rcases mem_or p with hpU | rfl | rfl
            · have dw := (V.valuation.map_sub_le (G₂ B) (G₂ p)).antisymm (no p hpU)
              exact (hcross_BC hB_z p hpU dw).2.2.trans (hpk_w.trans_eq hfw_BC.symm)
            · exact (pB rfl).elim
            · exact (pC rfl).elim
        obtain ⟨E₁, hE₁U, hBE₁_w⟩ := ex_E1
        have hE₁_uniq {p : I} (hp : p ∈ U) (pE₁ : p ≠ E₁) : V.valuation (w B - w p) = b := by
          rw [show w B - w p = (w B - w E₁) + (w E₁ - w p) by ring]
          exact (V.valuation.map_add_eq_of_lt_right
            (hBE₁_w.trans_eq (hw_sep E₁ hE₁U p hp pE₁.symm).symm)).trans (hw_sep E₁ hE₁U p hp pE₁.symm)
        have hfw_BE₁ : V.valuation (force u w B E₁) = K₂ ^ 3 * b :=
          row_two_balance H.E.swap H.hm H.hv (fun h : C = E₁ => oy (by change C ∈ U; rw [h]; exact hE₁U))
            ((G₂ B).trans_lt hpk_w) hfw_BC fun p pB pC pE₁ => by
              rcases mem_or p with hpU | rfl | rfl
              · exact (hcross_BC hB_z p hpU (hE₁_uniq hpU pE₁)).2.2.trans hpk_w
              · exact (pB rfl).elim
              · exact (pC rfl).elim
        let K₁ := V.valuation (u B E₁)
        have hK₁_eq : K₁ = K₂ ^ 3 * (a * b) := by
          have m := force_mul_gap (V := V) H.E.swap (i := B) (j := E₁)
            (fun h => ox (by change B ∈ U; rw [h]; exact hE₁U))
          rw [hB_far E₁ hE₁U, hfw_BE₁, mul_assoc, mul_comm b a] at m; exact m.symm
        have hK₁_gt_K₂ : K₂ < K₁ := by
          rw [hK₁_eq]
          exact (lt_mul_of_one_lt_right (pow_pos K₂_pos 3) hab_gt1).trans_le'
            (by rw [pow_succ' K₂ 2]; exact le_mul_of_one_le_right K₂_pos.le (one_le_pow₀ gt1.le))
        have hK₁_gt1 : 1 < K₁ := gt1.trans hK₁_gt_K₂
        have hfz_BE₁ : V.valuation (force u z B E₁) = K₁ ^ 3 * a := by
          rw [force, map_mul, map_pow, hB_far E₁ hE₁U]
        have hfz_BC_lt : V.valuation (force u z B C) < K₁ ^ 3 * a := by
          have m := force_mul_gap (V := V) H.E xy; rw [hBC_w] at m
          have h1 : V.valuation (force u z B C) = K₂ * b⁻¹ :=
            mul_right_cancel₀ H.bp.ne' (by rw [m, mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one])
          rw [h1]
          apply lt_of_mul_lt_mul_right _ H.bp.le
          rw [mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]
          calc K₂ < K₁ := hK₁_gt_K₂
            _ = K₁ * 1 := (mul_one K₁).symm
            _ < K₁ * (K₁ ^ 2 * (a * b)) := mul_lt_mul_of_pos_left
                ((one_mul (1 : V.ValueGroup)).symm.trans_lt
                  (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (one_le_pow₀ hK₁_gt1.le) hab_gt1 zero_le
                    (pow_pos (zero_lt_one.trans hK₁_gt1) 2)))
                (zero_lt_one.trans hK₁_gt1)
            _ = K₁ ^ 3 * a * b := by rw [pow_succ' K₁ 2]; simp only [mul_assoc]
        exact row_no_solo H.E H.hm H.hv
          ((G₁ B).trans_lt ((lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hK₁_gt1 (by decide))).trans_eq hfz_BE₁.symm))
          fun p pB pE₁ => by
            rcases mem_or p with hpU | rfl | rfl
            · exact ((hcross_BC hB_z p hpU (hE₁_uniq hpU pE₁)).2.1.trans
                (lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hK₁_gt1 (by decide)))).trans_eq hfz_BE₁.symm
            · exact (pB rfl).elim
            · exact hfz_BC_lt.trans_eq hfz_BE₁.symm
      -- Now `V(u B p) ≤ 1` and `V(u C p) ≤ 1` for all `p ∈ U`!
      have hu_all_le1 {X Y : I} (XY : X ≠ Y) (hXo : X ∉ U) (hYo : Y ∉ U)
          (hcompl' : Uᶜ = {X, Y}) (hXz : V.valuation (z X - z r₀) = a)
          (hXY_w : V.valuation (w X - w Y) = b) (huXY : V.valuation (u X Y) ≤ 1)
          {p : I} (hp : p ∈ U) : V.valuation (u X p) ≤ 1 := by
        by_contra! gt1
        have hpk : a < V.valuation (force u z X p) := by
          rw [force, map_mul, map_pow, hz_far_all hXz hp]
          exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ gt1 (by decide))
        have hw_lt : V.valuation (w X - w p) < b := by
          by_contra! ge
          have dw := (V.valuation.map_sub_le (G₂ X) (G₂ p)).antisymm ge
          exact gt1.not_ge (u_lt_one_of_ab H (hz_far_all hXz hp).ge dw.ge).le
        have hother_w {t : I} (ht : t ∈ U) (tp : t ≠ p) : V.valuation (w X - w t) = b := by
          rw [show w X - w t = (w X - w p) + (w p - w t) by ring]
          exact (V.valuation.map_add_eq_of_lt_right
            (hw_lt.trans_eq (hw_sep p hp t ht tp.symm).symm)).trans (hw_sep p hp t ht tp.symm)
        have hfz_XY : V.valuation (force u z X Y) ≤ a := by
          rw [force, map_mul, map_pow]
          exact mul_le_mul' (pow_le_one₀ zero_le huXY) (V.valuation.map_sub_le (G₁ X) (G₁ Y)) |>.trans_eq (one_mul a)
        exact row_no_solo H.E H.hm H.hv ((G₁ X).trans_lt hpk) fun t tX tp => by
          have ht' : t ∈ U ∨ t = X ∨ t = Y := by
            by_cases h : t ∈ U; · exact .inl h
            · have := Finset.mem_compl.mpr h; rw [hcompl'] at this
              exact .inr (by simpa only [Finset.mem_insert, Finset.mem_singleton] using this)
          rcases ht' with htU | rfl | rfl
          · exact (hcross_BC hXz t htU (hother_w htU tp)).2.1.trans hpk
          · exact (tX rfl).elim
          · exact hfz_XY.trans_lt hpk
      have hU_en : V.valuation (sectionEnergy μ u U U) < 1 :=
        hU_energy_of r₀ hr₀ fun p hp _ t ht => by
          have ht' : t = B ∨ t = C := by
            have := Finset.mem_compl.mpr ht; rw [hcompl] at this
            simpa only [Finset.mem_insert, Finset.mem_singleton] using this
          rcases ht' with rfl | rfl
          · rw [force_flip H.E.swap V B p, force, map_mul, map_pow]
            exact mul_le_mul' (pow_le_one₀ zero_le (hu_all_le1 xy ox oy hcompl hB_z hBC_w huBC_le1 hp))
              (V.valuation.map_sub_le (G₂ B) (G₂ p)) |>.trans_eq (one_mul b)
          · rw [force_flip H.E.swap V C p, force, map_mul, map_pow]
            exact mul_le_mul' (pow_le_one₀ zero_le (hu_all_le1 xy.symm oy ox (by rw [hcompl, Finset.pair_comm])
              hC_z ((V.valuation.map_sub_swap ..).trans hBC_w) (by rwa [H.E.symm]) hp))
              (V.valuation.map_sub_le (G₂ C) (G₂ p)) |>.trans_eq (one_mul b)
      -- Each of `B, C` has at most one `w`-match in `U`, and all `w`-forces from `U` to `B, C` are `< b`!
      have hfw_to_U_lt {X Y : I} (XY : X ≠ Y) (hXo : X ∉ U) (hYo : Y ∉ U)
          (hcompl' : Uᶜ = {X, Y}) (hXz : V.valuation (z X - z r₀) = a)
          (hXY_w : V.valuation (w X - w Y) = b) (huXY : V.valuation (u X Y) ≤ 1)
          {p : I} (hp : p ∈ U) : V.valuation (force u w X p) < b := by
        by_cases hwp : V.valuation (w X - w p) = b
        · exact (hcross_BC hXz p hp hwp).2.2
        · have hlt : V.valuation (w X - w p) < b :=
            (V.valuation.map_sub_le (G₂ X) (G₂ p)).lt_of_ne hwp
          rw [force, map_mul, map_pow]
          exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le
            (hu_all_le1 XY hXo hYo hcompl' hXz hXY_w huXY hp))).trans_lt hlt
      -- Summing `B` and `C`'s `w`-rows gives `V(m B w B + m C w C) < b`, hence `V(w B) = V(w C) = b`!
      have hwsum_BC : V.valuation (m μ B * w B + m μ C * w C) < b := by
        have hcc := center_cut H.E.swap ({B, C} : Finset I)
        rw [Finset.sum_pair xy] at hcc
        rw [hcc, Finset.sum_pair xy]
        apply V.valuation.map_add_lt
        · rw [map_mul, mval H.hv H.hm, one_mul, outsideForce,
            show ({B, C} : Finset I)ᶜ = U by rw [← hcompl, compl_compl]]
          apply smallSum H.bp; intro p hp
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact hfw_to_U_lt xy ox oy hcompl hB_z hBC_w huBC_le1 hp
        · rw [map_mul, mval H.hv H.hm, one_mul, outsideForce,
            show ({B, C} : Finset I)ᶜ = U by rw [← hcompl, compl_compl]]
          apply smallSum H.bp; intro p hp
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact hfw_to_U_lt xy.symm oy ox (by rw [hcompl, Finset.pair_comm])
            hC_z ((V.valuation.map_sub_swap ..).trans hBC_w) (by rwa [H.E.symm]) hp
      have hBC_w_eq : V.valuation (w B) = b ∧ V.valuation (w C) = b := by
        have h1 : V.valuation (w B) = b ∨ V.valuation (w C) = b := by
          by_contra! hno
          have hB_lt : V.valuation (w B) < b := (G₂ B).lt_of_ne hno.1
          have hC_lt : V.valuation (w C) < b := (G₂ C).lt_of_ne hno.2
          exact (V.valuation.map_sub_lt hB_lt hC_lt).ne hBC_w
        rcases h1 with hwB | hwC
        · have hb1 : V.valuation (m μ B * w B) = b := by rw [map_mul, mval H.hv H.hm, one_mul, hwB]
          have h := V.valuation.map_sub_eq_of_lt_right (hwsum_BC.trans_eq hb1.symm)
          rw [add_sub_cancel_left, map_mul, mval H.hv H.hm, one_mul] at h
          exact ⟨hwB, h.trans hb1⟩
        · have hc1 : V.valuation (m μ C * w C) = b := by rw [map_mul, mval H.hv H.hm, one_mul, hwC]
          have h := V.valuation.map_sub_eq_of_lt_right (hwsum_BC.trans_eq hc1.symm)
          rw [add_sub_cancel_right, map_mul, mval H.hv H.hm, one_mul] at h
          exact ⟨h.trans hc1, hwC⟩
      -- `B`'s `w`-row gives `Lead V (u B C ^ 3) (1 / (m B + m C))`, hence `V(u B C) = 1` and `V(z B - z C) < a`!
      have huBC_lead : Lead V (u B C ^ 3) ((1 / (mass μ B + mass μ C) : ℝ) : ℂ) := by
        have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have h := L.row B
        rw [← Finset.sum_add_sum_compl U (fun p => m μ p * force u w B p),
          hcompl, Finset.sum_pair xy] at h
        simp only [force] at h
        have hsm : V.valuation (m μ C * force u w B C - w B) < b := by
          rw [show m μ C * force u w B C - w B =
              -(∑ p ∈ U, m μ p * force u w B p) by
            change m μ C * (u B C ^ 3 * (w B - w C)) - w B =
              -(∑ p ∈ U, m μ p * (u B p ^ 3 * (w B - w p)))
            linear_combination h, V.valuation.map_neg]
          apply smallSum H.bp; intro p hp
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact hfw_to_U_lt xy ox oy hcompl hB_z hBC_w huBC_le1 hp
        have hgap : Lead V ((w B - w C) / w B) (((mass μ B + mass μ C) / mass μ C : ℝ) : ℂ) := by
          have hwB_nz : w B ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hBC_w_eq.1.symm)
          unfold Lead
          have hmul : V.valuation (m μ C * w B * ((w B - w C) / w B -
              constC (((mass μ B + mass μ C) / mass μ C : ℝ) : ℂ))) < b := by
            have hc_eq : m μ C * constC (((mass μ B + mass μ C) / mass μ C : ℝ) : ℂ) =
                realK (mass μ B + mass μ C) := by
              rw [m_eq_realK]; change constC _ * _ = constC _; rw [← map_mul]; congr 1
              simp only [Complex.ofRealHom_eq_coe]; push_cast
              have : (mass μ C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm C).ne'
              field_simp [this]
            rw [show m μ C * w B * ((w B - w C) / w B -
                constC (((mass μ B + mass μ C) / mass μ C : ℝ) : ℂ)) =
                -(m μ B * w B + m μ C * w C) by
              field_simp [hwB_nz]
              have hsum_m : realK (mass μ B + mass μ C) = m μ B + m μ C := by
                rw [m_eq_realK, m_eq_realK, ← map_add]
              linear_combination -w B * (hc_eq.trans hsum_m), V.valuation.map_neg]
            exact hwsum_BC
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul, hBC_w_eq.1] at hmul
          exact lt_of_mul_lt_mul_left (by rwa [mul_one]) H.bp.le
        have hprod : Lead V (m μ C * u B C ^ 3 * ((w B - w C) / w B)) 1 := by
          have hwB_nz : w B ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hBC_w_eq.1.symm)
          unfold Lead
          rw [map_one, show m μ C * u B C ^ 3 * ((w B - w C) / w B) - 1 =
              (m μ C * force u w B C - w B) / w B by
              unfold force; rw [eq_div_iff hwB_nz, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hwB_nz, mul_assoc],
            V.valuation.map_div, hBC_w_eq.1, div_lt_one₀ H.bp]
          exact hsm
        have hdiv := hprod.div ((Lead.exact_value V (mass μ C : ℂ)).mul hgap H.hv) H.hv
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mass_pos H.hm C).ne')
            (Complex.ofReal_ne_zero.mpr (div_pos (add_pos (mass_pos H.hm B) (mass_pos H.hm C))
              (mass_pos H.hm C)).ne'))
        have h1 : m μ C ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (mval H.hv H.hm C).symm)
        have h2 : (w B - w C) / w B ≠ 0 :=
          div_ne_zero (V.valuation.pos_iff.mp (H.bp.trans_eq hBC_w.symm))
            (V.valuation.pos_iff.mp (H.bp.trans_eq hBC_w_eq.1.symm))
        have hlhs : m μ C * u B C ^ 3 * ((w B - w C) / w B) / (constC (mass μ C : ℂ) * ((w B - w C) / w B)) = u B C ^ 3 := by
          change m μ C * u B C ^ 3 * ((w B - w C) / w B) / (m μ C * ((w B - w C) / w B)) = u B C ^ 3
          have hdw_nz : w B - w C ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hBC_w.symm)
          have hwB_nz : w B ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hBC_w_eq.1.symm)
          field_simp [h1, hdw_nz, hwB_nz]
        rw [hlhs] at hdiv
        convert hdiv using 1
        have : (mass μ C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm C).ne'
        push_cast; field_simp
      have huBC_val : V.valuation (u B C) = 1 := by
        have h := huBC_lead.unit H.hv (Complex.ofReal_ne_zero.mpr
          (div_pos one_pos (add_pos (mass_pos H.hm B) (mass_pos H.hm C))).ne')
        rw [map_pow] at h
        exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rwa [one_pow])
      have hBC_z_lt : V.valuation (z B - z C) < a := by
        have met := Cancellation.metric H.E V xy; rw [hBC_w, huBC_val, one_pow, one_mul] at met
        exact (eq_inv_of_mul_eq_one_left met).trans_lt hbinv_lt_a
      -- Deduce `V(z B) = a`, `V(z C) = a`, and unique `w`-matches `E₁, E₂ ∈ U` with `m Eᵢ u^3 ≈ L / M`!
      have hBC_z_eq : V.valuation (z B) = a := by
        have h1 : V.valuation (realK (mass μ B + mass μ C) * z B) = a := by
          have : V.valuation (realK L_mass * z r₀) = a := by
            rw [map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hzr₀]
          have hsub : V.valuation (realK (mass μ B + mass μ C) * z B + realK L_mass * z r₀) < a := by
            rw [show realK (mass μ B + mass μ C) * z B + realK L_mass * z r₀ =
                (m μ B * z B + m μ C * z C + realK L_mass * z r₀) + m μ C * (z B - z C) by
              rw [m_eq_realK, m_eq_realK, map_add]; ring]
            exact V.valuation.map_add_lt hcen_z
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hBC_z_lt)
          have h := V.valuation.map_sub_eq_of_lt_right (hsub.trans_eq this.symm)
          rwa [add_sub_cancel_right, this] at h
        rwa [map_mul, realK_pos_unit H.hv (add_pos (mass_pos H.hm B) (mass_pos H.hm C)).ne', one_mul] at h1
      have hlink_of {X Y : I} (XY : X ≠ Y) (hXo : X ∉ U) (hYo : Y ∉ U)
          (hcompl' : Uᶜ = {X, Y}) (hXz : V.valuation (z X - z r₀) = a)
          (hXz_v : V.valuation (z X) = a) (hXY_w : V.valuation (w X - w Y) = b)
          (hXY_z : V.valuation (z X - z Y) < a) (huXY : V.valuation (u X Y) ≤ 1) :
          ∃ E ∈ U, (∀ p ∈ U, p ≠ E → V.valuation (u X p) < 1) ∧
            Lead V (u X E ^ 3) ((L_mass / ((5 + μ) * mass μ E) : ℝ) : ℂ) := by
        have hfz_XY : V.valuation (force u z X Y) < a := by
          rw [force, map_mul, map_pow]
          exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le huXY)).trans_lt hXY_z
        obtain ⟨E, hEX, hfXE⟩ := row_exists_big H.E H.hm H.hv H.ap hXz_v.ge
        have hEU : E ∈ U := by
          by_contra hE
          have := Finset.mem_compl.mpr hE; rw [hcompl'] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact hEX rfl
          · exact hfz_XY.not_ge hfXE
        have hXE_w_lt : V.valuation (w X - w E) < b := by
          by_contra! ge
          exact (hcross_BC hXz E hEU ((V.valuation.map_sub_le (G₂ X) (G₂ E)).antisymm ge)).2.1.not_ge hfXE
        have hother_p {p : I} (hp : p ∈ U) (pE : p ≠ E) : V.valuation (w X - w p) = b := by
          rw [show w X - w p = (w X - w E) + (w E - w p) by ring]
          exact (V.valuation.map_add_eq_of_lt_right
            (hXE_w_lt.trans_eq (hw_sep E hEU p hp pE.symm).symm)).trans (hw_sep E hEU p hp pE.symm)
        have hother_u (p : I) (hp : p ∈ U) (pE : p ≠ E) : V.valuation (u X p) < 1 :=
          (hcross_BC hXz p hp (hother_p hp pE)).1
        have hrow_sm : V.valuation (m μ E * force u z X E - z X) < a := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row X
          rw [← Finset.sum_add_sum_compl U (fun p => m μ p * force u z X p),
            hcompl', Finset.sum_pair XY, ← Finset.sum_erase_add _ _ hEU] at h
          simp only [force, sub_self, mul_zero, zero_add] at h
          rw [show m μ E * force u z X E - z X =
              -(m μ Y * force u z X Y + ∑ p ∈ U.erase E, m μ p * force u z X p) by
            change m μ E * (u X E ^ 3 * (z X - z E)) - z X =
              -(m μ Y * (u X Y ^ 3 * (z X - z Y)) + ∑ p ∈ U.erase E, m μ p * (u X p ^ 3 * (z X - z p)))
            linear_combination h, V.valuation.map_neg]
          apply V.valuation.map_add_lt
          · rw [map_mul, mval H.hv H.hm, one_mul]; exact hfz_XY
          · apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hcross_BC hXz p (Finset.mem_of_mem_erase hp)
              (hother_p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1)).2.1
        have hgap : Lead V ((z X - z E) / z X) (((5 + μ) / L_mass : ℝ) : ℂ) := by
          have h1 : V.valuation (realK (mass μ X + mass μ Y) * z X + realK L_mass * z E) < a := by
            have hcen' : V.valuation (realK (mass μ X + mass μ Y) * z X + realK L_mass * z r₀) < a := by
              have hpair_eq : m μ X * z X + m μ Y * z Y = m μ B * z B + m μ C * z C := by
                have := Finset.sum_pair (f := fun t => m μ t * z t) XY
                have h2 := Finset.sum_pair (f := fun t => m μ t * z t) xy
                rw [← this, ← hcompl', hcompl, h2]
              rw [show realK (mass μ X + mass μ Y) * z X + realK L_mass * z r₀ =
                  (m μ B * z B + m μ C * z C + realK L_mass * z r₀) + m μ Y * (z X - z Y) by
                rw [← hpair_eq, m_eq_realK, m_eq_realK, map_add]; ring]
              exact V.valuation.map_add_lt hcen_z
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hXY_z)
            rw [show realK (mass μ X + mass μ Y) * z X + realK L_mass * z E =
                (realK (mass μ X + mass μ Y) * z X + realK L_mass * z r₀) -
                realK L_mass * (z r₀ - z E) by ring]
            exact V.valuation.map_sub_lt hcen'
              (by rw [map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul]
                  exact (hz_close r₀ hr₀ E hEU).trans_lt hδ_lt_a)
          have hX_sum : mass μ X + mass μ Y + L_mass = 5 + μ := by
            have := Finset.sum_add_sum_compl U (mass μ)
            rw [hcompl', Finset.sum_pair XY, sum_mass] at this; linarith
          have hx_nz : z X ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hXz_v.symm)
          unfold Lead
          have hmul : V.valuation (realK L_mass * z X *
              ((z X - z E) / z X - constC (((5 + μ) / L_mass : ℝ) : ℂ))) < a := by
            have hc_eq : realK L_mass * constC (((5 + μ) / L_mass : ℝ) : ℂ) = realK (5 + μ) := by
              change constC _ * _ = constC _; rw [← map_mul]; congr 1
              simp only [Complex.ofRealHom_eq_coe]; push_cast
              have : (L_mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
              field_simp [this]
            rw [show realK L_mass * z X *
                ((z X - z E) / z X - constC (((5 + μ) / L_mass : ℝ) : ℂ)) =
                -(realK (mass μ X + mass μ Y) * z X + realK L_mass * z E) by
              field_simp [hx_nz]
              have hs' : realK (mass μ X + mass μ Y) + realK L_mass = realK (5 + μ) := by
                rw [← map_add]; congr 1
              linear_combination -z X * (hc_eq.trans hs'.symm), V.valuation.map_neg]
            exact h1
          rw [map_mul, map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hXz_v] at hmul
          exact lt_of_mul_lt_mul_left (by rwa [mul_one]) H.ap.le
        have hprod : Lead V (m μ E * u X E ^ 3 * ((z X - z E) / z X)) 1 := by
          have hx_nz : z X ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hXz_v.symm)
          unfold Lead
          rw [map_one, show m μ E * u X E ^ 3 * ((z X - z E) / z X) - 1 =
              (m μ E * force u z X E - z X) / z X by
              unfold force; rw [eq_div_iff hx_nz, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hx_nz, mul_assoc],
            V.valuation.map_div, hXz_v, div_lt_one₀ H.ap]; exact hrow_sm
        have hdiv := hprod.div ((Lead.exact_value V (mass μ E : ℂ)).mul hgap H.hv) H.hv
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mass_pos H.hm E).ne')
            (Complex.ofReal_ne_zero.mpr (div_pos hM_pos hL_pos).ne'))
        have h1 : m μ E ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (mval H.hv H.hm E).symm)
        have h2 : (z X - z E) / z X ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq
          (hgap.unit H.hv (Complex.ofReal_ne_zero.mpr (div_pos hM_pos hL_pos).ne')).symm)
        have hlhs : m μ E * u X E ^ 3 * ((z X - z E) / z X) / (constC (mass μ E : ℂ) * ((z X - z E) / z X)) = u X E ^ 3 := by
          change m μ E * u X E ^ 3 * ((z X - z E) / z X) / (m μ E * ((z X - z E) / z X)) = u X E ^ 3
          have hdz_nz : z X - z E ≠ 0 := (div_ne_zero_iff.mp h2).1
          have hx_nz : z X ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hXz_v.symm)
          field_simp [h1, hdz_nz, hx_nz]
        rw [hlhs] at hdiv
        refine ⟨E, hEU, hother_u, ?_⟩
        convert hdiv using 1
        have : (mass μ E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm E).ne'
        push_cast; field_simp
      obtain ⟨E₁, hE₁U, hother₁, hlead₁⟩ := hlink_of xy ox oy hcompl hB_z hBC_z_eq hBC_w hBC_z_lt huBC_le1
      have hCz_v : V.valuation (z C) = a := by
        rw [show z C = z B - (z B - z C) by ring]
        exact (V.valuation.map_sub_eq_of_lt_left (hBC_z_lt.trans_eq hBC_z_eq.symm)).trans hBC_z_eq
      obtain ⟨E₂, hE₂U, hother₂, hlead₂⟩ := hlink_of xy.symm oy ox (by rw [hcompl, Finset.pair_comm])
        hC_z hCz_v ((V.valuation.map_sub_swap ..).trans hBC_w)
        ((V.valuation.map_sub_swap ..).trans_lt hBC_z_lt) (by rwa [H.E.symm])
      obtain ⟨d₁, hd₁, hld₁⟩ := hlead₁.root3
      obtain ⟨d₂, hd₂, hld₂⟩ := hlead₂.root3
      obtain ⟨d₃, hd₃, hld₃⟩ := huBC_lead.root3
      have hd₁_n : ‖d₁‖ ^ 3 = L_mass / ((5 + μ) * mass μ E₁) := by
        rw [← norm_pow, hd₁, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hL_pos (mul_pos hM_pos (mass_pos H.hm E₁)))]
      have hd₂_n : ‖d₂‖ ^ 3 = L_mass / ((5 + μ) * mass μ E₂) := by
        rw [← norm_pow, hd₂, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hL_pos (mul_pos hM_pos (mass_pos H.hm E₂)))]
      have hd₃_n : ‖d₃‖ ^ 3 = 1 / (mass μ B + mass μ C) := by
        rw [← norm_pow, hd₃, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (add_pos (mass_pos H.hm B) (mass_pos H.hm C)))]
      have htot_est : Estimate V (realK (2 * c))
          (2 * (mass μ B * mass μ E₁ * ‖d₁‖ + mass μ C * mass μ E₂ * ‖d₂‖ +
                mass μ B * mass μ C * ‖d₃‖)) := by
        have hpart := energy_partition H.E hcompl
        rw [← hpart]
        have hcr_B : Estimate V (∑ p ∈ U, Cut.pair (m μ) u B p) (mass μ B * mass μ E₁ * ‖d₁‖) := by
          let f : I → ℝ := fun p => if p = E₁ then mass μ B * mass μ E₁ * ‖d₁‖ else 0
          rw [show mass μ B * mass μ E₁ * ‖d₁‖ = ∑ p ∈ U, f p by simp [f, hE₁U]]
          apply Estimate.sum; intro p hp
          by_cases pe : p = E₁
          · subst p; simp only [f, if_true]; exact pair_estimate H.hv H.hm hld₁
          · simp only [f, if_neg pe]; apply Estimate.small
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
            exact hother₁ p hp pe
        have hcr_C : Estimate V (∑ p ∈ U, Cut.pair (m μ) u C p) (mass μ C * mass μ E₂ * ‖d₂‖) := by
          let f : I → ℝ := fun p => if p = E₂ then mass μ C * mass μ E₂ * ‖d₂‖ else 0
          rw [show mass μ C * mass μ E₂ * ‖d₂‖ = ∑ p ∈ U, f p by simp [f, hE₂U]]
          apply Estimate.sum; intro p hp
          by_cases pe : p = E₂
          · subst p; simp only [f, if_true]; exact pair_estimate H.hv H.hm hld₂
          · simp only [f, if_neg pe]; apply Estimate.small
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
            exact hother₂ p hp pe
        have hcr_sum : Estimate V (sectionEnergy μ u U ({B, C} : Finset I))
            (mass μ B * mass μ E₁ * ‖d₁‖ + mass μ C * mass μ E₂ * ‖d₂‖) := by
          have : sectionEnergy μ u U ({B, C} : Finset I) =
              ∑ p ∈ U, Cut.pair (m μ) u B p + ∑ p ∈ U, Cut.pair (m μ) u C p := by
            rw [sectionEnergy, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_pair xy, cut_pair_sym H.E p B, cut_pair_sym H.E p C]
          rw [this]; exact hcr_B.add hcr_C
        have hBC_est : Estimate V (sectionEnergy μ u ({B, C} : Finset I) ({B, C} : Finset I))
            (2 * (mass μ B * mass μ C * ‖d₃‖)) := by
          have : sectionEnergy μ u ({B, C} : Finset I) ({B, C} : Finset I) =
              2 * Cut.pair (m μ) u B C := by
            rw [sectionEnergy, Finset.sum_pair xy, Finset.sum_pair xy, Finset.sum_pair xy]
            have hd1 : Cut.pair (m μ) u B B = 0 := by simp [Cut.pair, H.E.diag]
            have hd2 : Cut.pair (m μ) u C C = 0 := by simp [Cut.pair, H.E.diag]
            rw [hd1, hd2, zero_add, add_zero, cut_pair_sym H.E C B]; ring
          have h2eq : (2 : K) = realK 2 := by
            change (2 : K) = constC ((2 : ℝ) : ℂ); rw [Complex.ofReal_ofNat, map_ofNat]
          rw [this, h2eq]
          exact (pair_estimate H.hv H.hm hld₃).scale H.hv (by norm_num)
        have hcr2 : Estimate V (sectionEnergy μ u U ({B, C} : Finset I) +
            sectionEnergy μ u U ({B, C} : Finset I))
            (2 * (mass μ B * mass μ E₁ * ‖d₁‖ + mass μ C * mass μ E₂ * ‖d₂‖)) := by
          simpa only [two_mul] using hcr_sum.add hcr_sum
        have := ((Estimate.small hU_en).add hBC_est).add hcr2
        convert this using 1; ring
      have hc_le : c ≤ mass μ B * mass μ E₁ * ‖d₁‖ + mass μ C * mass μ E₂ * ‖d₂‖ +
          mass μ B * mass μ C * ‖d₃‖ := by linarith [Estimate.bound H.hv htot_est]
      have hms := mass_split_two_ext (μ := μ) xy
        (fun h => ox (h ▸ hE₁U)) (fun h => oy (h ▸ hE₁U))
        (fun h => ox (h ▸ hE₂U)) (fun h => oy (h ▸ hE₂U))
      rw [← hL_eq] at hms
      exact (triple_link_gen_bound hm hc strict hms (norm_nonneg d₁) (norm_nonneg d₂) (norm_nonneg d₃)
        hd₁_n.le hd₂_n.le hd₃_n.le).not_ge hc_le
    · -- Subcase 4c-ii: `V(w B - w C) < b`
      have hBC_w_lt : V.valuation (w B - w C) < b :=
        (V.valuation.map_sub_le (G₂ B) (G₂ C)).lt_of_ne hBC_w
      have hw_common_lt : V.valuation (w B) < b ∧ V.valuation (w C) < b := by
        have hv' : V.valuation ((m μ B * (z B - z r₀) + m μ C * (z C - z r₀)) * w B) < a * b := by
          rw [show (m μ B * (z B - z r₀) + m μ C * (z C - z r₀)) * w B =
              (m μ B * (z B - z r₀) * w B + m μ C * (z C - z r₀) * w C) +
              m μ C * (z C - z r₀) * (w B - w C) by ring]
          exact V.valuation.map_add_lt hvir_BC
            (by rw [map_mul, map_mul, mval H.hv H.hm, one_mul, hC_z]
                exact mul_lt_mul_of_pos_left hBC_w_lt H.ap)
        have hcoef : V.valuation (m μ B * (z B - z r₀) + m μ C * (z C - z r₀)) = a := by
          have h1 : V.valuation (realK (5 + μ) * z r₀) = a := by
            rw [map_mul, realK_pos_unit H.hv hM_pos.ne', one_mul, hzr₀]
          have hsub : V.valuation ((m μ B * (z B - z r₀) + m μ C * (z C - z r₀)) + realK (5 + μ) * z r₀) < a := by
            rw [show (m μ B * (z B - z r₀) + m μ C * (z C - z r₀)) + realK (5 + μ) * z r₀ =
                m μ B * z B + m μ C * z C + realK L_mass * z r₀ by
              rw [m_eq_realK, m_eq_realK]
              have : realK (5 + μ) - realK (mass μ B) - realK (mass μ C) = realK L_mass := by
                rw [← map_sub, ← map_sub]; congr 1; linarith
              linear_combination z r₀ * this]
            exact hcen_z
          have h := V.valuation.map_sub_eq_of_lt_right (hsub.trans_eq h1.symm)
          rwa [add_sub_cancel_right, h1] at h
        rw [map_mul, hcoef] at hv'
        have hwB_lt := lt_of_mul_lt_mul_left hv' H.ap.le
        exact ⟨hwB_lt, by rw [show w C = w B - (w B - w C) by ring]; exact V.valuation.map_sub_lt hwB_lt hBC_w_lt⟩
      -- Must have some `E ∈ U` with `V(w B - w E) < b` (else `m B z B + m C z C < a`, contradicting `-L z r₀`!)
      have ex_E : ∃ E ∈ U, V.valuation (w B - w E) < b := by
        by_contra! no
        have hcross_lt {X : I} (hXz : V.valuation (z X - z r₀) = a) (hXw : V.valuation (w X) < b)
            (p : I) (hp : p ∈ U) (hwp : V.valuation (w p) = b) : V.valuation (force u z X p) < a :=
          (hcross_small hXz hXw hp hwp).2.1
        have hwp_all (p : I) (hp : p ∈ U) : V.valuation (w p) = b :=
          (G₂ p).antisymm (le_of_not_gt fun lt => (V.valuation.map_sub_lt hw_common_lt.1 lt).ne
            ((V.valuation.map_sub_le (G₂ B) (G₂ p)).antisymm (no p hp)))
        have hsum_z_BC : V.valuation (m μ B * z B + m μ C * z C) < a := by
          have hcc := center_cut H.E ({B, C} : Finset I)
          rw [Finset.sum_pair xy] at hcc
          rw [hcc, Finset.sum_pair xy]
          apply V.valuation.map_add_lt
          · rw [map_mul, mval H.hv H.hm, one_mul, outsideForce,
              show ({B, C} : Finset I)ᶜ = U by rw [← hcompl, compl_compl]]
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact hcross_lt hB_z hw_common_lt.1 p hp (hwp_all p hp)
          · rw [map_mul, mval H.hv H.hm, one_mul, outsideForce,
              show ({B, C} : Finset I)ᶜ = U by rw [← hcompl, compl_compl]]
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact hcross_lt hC_z hw_common_lt.2 p hp (hwp_all p hp)
        have hbad := V.valuation.map_sub_lt hcen_z hsum_z_BC
        rw [add_sub_cancel_left, map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hzr₀] at hbad
        exact lt_irrefl _ hbad
      obtain ⟨E, hEU, hBE_w_lt⟩ := ex_E
      have BE : B ≠ E := fun h => ox (by change B ∈ U; rw [h]; exact hEU)
      have CE : C ≠ E := fun h => oy (by change C ∈ U; rw [h]; exact hEU)
      have hCE_w_lt : V.valuation (w C - w E) < b := by
        rw [show w C - w E = (w B - w E) - (w B - w C) by ring]
        exact V.valuation.map_sub_lt hBE_w_lt hBC_w_lt
      have hwE_lt : V.valuation (w E) < b := by
        rw [show w E = w B - (w B - w E) by ring]; exact V.valuation.map_sub_lt hw_common_lt.1 hBE_w_lt
      have hw_other (p : I) (hp : p ∈ U) (pE : p ≠ E) : V.valuation (w p) = b :=
        (G₂ p).antisymm (le_of_not_gt fun lt => pE (hU_uniq_small_w hp hEU lt hwE_lt))
      have hT_ext_z (X : I) (hXz : V.valuation (z X - z r₀) = a) (hXw : V.valuation (w X) < b)
          (p : I) (hp : p ∈ U) (pE : p ≠ E) :
          V.valuation (u X p) < 1 ∧ V.valuation (force u z X p) < a ∧ V.valuation (force u w X p) < b :=
        hcross_small hXz hXw hp (hw_other p hp pE)
      have hT_eq_exp : sectionEnergy μ u ({B, C, E} : Finset I) ({B, C, E} : Finset I) =
          2 * (Cut.pair (m μ) u B C + Cut.pair (m μ) u B E + Cut.pair (m μ) u C E) := by
        have hBC_not : B ∉ ({C, E} : Finset I) := by
          rw [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h); exact xy h; exact BE h
        rw [sectionEnergy, Finset.sum_insert hBC_not, Finset.sum_pair CE]
        simp_rw [Finset.sum_insert hBC_not, Finset.sum_pair CE]
        have hd1 : Cut.pair (m μ) u B B = 0 := by simp [Cut.pair, H.E.diag]
        have hd2 : Cut.pair (m μ) u C C = 0 := by simp [Cut.pair, H.E.diag]
        have hd3 : Cut.pair (m μ) u E E = 0 := by simp [Cut.pair, H.E.diag]
        rw [hd1, hd2, hd3, cut_pair_sym H.E C B, cut_pair_sym H.E E B, cut_pair_sym H.E E C]; ring
      have hcr_T_lt1 (hu_BE : V.valuation (u B E) ≤ 1) (hu_CE : V.valuation (u C E) ≤ 1) :
          V.valuation (sectionEnergy μ u U U) < 1 :=
        hU_energy_of E hEU fun p hp pE t ht => by
          have ht' : t = B ∨ t = C := by
            have := Finset.mem_compl.mpr ht; rw [hcompl] at this
            simpa only [Finset.mem_insert, Finset.mem_singleton] using this
          rcases ht' with rfl | rfl
          · rw [force_flip H.E.swap V B p]; exact (hT_ext_z B hB_z hw_common_lt.1 p hp pE).2.2.le
          · rw [force_flip H.E.swap V C p]; exact (hT_ext_z C hC_z hw_common_lt.2 p hp pE).2.2.le
      have hcr_out_lt1 : V.valuation (sectionEnergy μ u (U.erase E) ({B, C} : Finset I)) < 1 := by
        apply smallSum one_pos; intro p hp
        have hpU := Finset.mem_of_mem_erase hp
        have pE := (Finset.mem_erase.mp hp).1
        rw [Finset.sum_pair xy]
        apply V.valuation.map_add_lt
        · rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm p B]
          exact (hT_ext_z B hB_z hw_common_lt.1 p hpU pE).1
        · rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, H.E.symm p C]
          exact (hT_ext_z C hC_z hw_common_lt.2 p hpU pE).1
      -- Helper: `T`'s `z`-force on `(X, Y)` for `X, Y ∈ {B, C, E}`
      by_cases hBC_z : V.valuation (z B - z C) < a
      · -- `X = Y`: `big_double_impossible` kills `Mz > a`, then energy kills `u(B,C) > 1`, contradicts `metric` on `(B,C)`!
        have hMz_le : V.valuation (force u z B E) ≤ a ∧ V.valuation (force u z C E) ≤ a ∧
            V.valuation (force u z B C) ≤ a := by
          let Mz := max (V.valuation (force u z B E))
            (max (V.valuation (force u z C E)) (V.valuation (force u z B C)))
          suffices hM : Mz ≤ a by
            exact ⟨(le_max_left ..).trans hM,
              ((le_max_left ..).trans (le_max_right ..)).trans hM,
              ((le_max_right ..).trans (le_max_right ..)).trans hM⟩
          by_contra! hgt
          have hlow (X : I) (hXz : V.valuation (z X - z r₀) = a) (hXw : V.valuation (w X) < b)
              (p : I) (hpU : p ∈ U) (pE : p ≠ E) : V.valuation (force u z X p) < Mz :=
            (hT_ext_z X hXz hXw p hpU pE).2.1.trans hgt
          have hall_eq : V.valuation (force u z B E) = Mz ∧
              V.valuation (force u z C E) = Mz ∧ V.valuation (force u z B C) = Mz := by
            rcases max_choice (V.valuation (force u z B E))
                (max (V.valuation (force u z C E)) (V.valuation (force u z B C))) with h | h
            · have hBE' : V.valuation (force u z B E) = Mz := h.symm
              have hBC' := row_two_balance H.E H.hm H.hv CE.symm ((G₁ B).trans_lt hgt) hBE'
                fun p pB pE pC => by
                  rcases mem_or p with hpU | rfl | rfl
                  · exact hlow B hB_z hw_common_lt.1 p hpU pE
                  · exact (pB rfl).elim
                  · exact (pC rfl).elim
              have hCE' := row_two_balance H.E H.hm H.hv BE ((G₁ C).trans_lt hgt)
                ((force_flip H.E V B C).trans hBC') fun p pC pB pE => by
                  rcases mem_or p with hpU | rfl | rfl
                  · exact hlow C hC_z hw_common_lt.2 p hpU pE
                  · exact (pB rfl).elim
                  · exact (pC rfl).elim
              exact ⟨hBE', hCE', hBC'⟩
            · rcases max_choice (V.valuation (force u z C E)) (V.valuation (force u z B C)) with h' | h'
              · have hCE' : V.valuation (force u z C E) = Mz := h'.symm.trans h.symm
                have hCB' := row_two_balance H.E H.hm H.hv BE.symm ((G₁ C).trans_lt hgt) hCE'
                  fun p pC pE pB => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow C hC_z hw_common_lt.2 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                have hBC' : V.valuation (force u z B C) = Mz := (force_flip H.E V C B).trans hCB'
                have hBE' := row_two_balance H.E H.hm H.hv CE ((G₁ B).trans_lt hgt) hBC'
                  fun p pB pC pE => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow B hB_z hw_common_lt.1 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                exact ⟨hBE', hCE', hBC'⟩
              · have hBC' : V.valuation (force u z B C) = Mz := h'.symm.trans h.symm
                have hBE' := row_two_balance H.E H.hm H.hv CE ((G₁ B).trans_lt hgt) hBC'
                  fun p pB pC pE => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow B hB_z hw_common_lt.1 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                have hCE' := row_two_balance H.E H.hm H.hv BE ((G₁ C).trans_lt hgt)
                  ((force_flip H.E V B C).trans hBC') fun p pC pB pE => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow C hC_z hw_common_lt.2 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                exact ⟨hBE', hCE', hBC'⟩
          exact big_double_impossible H.E xy BE CE
            (hall_eq.2.2.trans hall_eq.1.symm)
            (((force_flip H.E V B C).trans hall_eq.2.2).trans hall_eq.2.1.symm)
            hBC_z (hB_far E hEU)
        have huBE_le1 : V.valuation (u B E) ≤ 1 := u_le_of_fz_le (hB_far E hEU) H.ap (by simpa only [one_pow, one_mul] using hMz_le.1)
        have huCE_le1 : V.valuation (u C E) ≤ 1 := u_le_of_fz_le (hC_far E hEU) H.ap (by simpa only [one_pow, one_mul] using hMz_le.2.1)
        have hU_en := hcr_T_lt1 huBE_le1 huCE_le1
        have h2c : V.valuation (realK (2 * c)) = 1 := realK_pos_unit H.hv (by linarith)
        have hsplit := energy_split_triple H.E hcompl xy hEU
        have hT_le : V.valuation (sectionEnergy μ u ({B, C, E} : Finset I) ({B, C, E} : Finset I)) ≤ 1 := by
          rw [show sectionEnergy μ u ({B, C, E} : Finset I) ({B, C, E} : Finset I) =
              realK (2 * c) - (sectionEnergy μ u U U + 2 * sectionEnergy μ u (U.erase E) ({B, C} : Finset I)) by
            linear_combination hsplit]
          exact V.valuation.map_sub_le h2c.le
            (V.valuation.map_add_le hU_en.le (by rw [map_mul, val_two H.hv, one_mul]; exact hcr_out_lt1.le))
        rw [hT_eq_exp, map_mul, val_two H.hv, one_mul] at hT_le
        have huBC_le1 : V.valuation (u B C) ≤ 1 := by
          have hpBE : V.valuation (Cut.pair (m μ) u B E) ≤ 1 := by
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact huBE_le1
          have hpCE : V.valuation (Cut.pair (m μ) u C E) ≤ 1 := by
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact huCE_le1
          have hp := V.valuation.map_sub_le hT_le (V.valuation.map_add_le hpBE hpCE)
          rw [show Cut.pair (m μ) u B C + Cut.pair (m μ) u B E + Cut.pair (m μ) u C E -
              (Cut.pair (m μ) u B E + Cut.pair (m μ) u C E) = Cut.pair (m μ) u B C by ring,
            Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul] at hp
          exact hp
        have hzB_v : V.valuation (z B) = a := by
          have h1 : V.valuation (realK (mass μ B + mass μ C) * z B + realK L_mass * z r₀) < a := by
            rw [show realK (mass μ B + mass μ C) * z B + realK L_mass * z r₀ =
                (m μ B * z B + m μ C * z C + realK L_mass * z r₀) + m μ C * (z B - z C) by
              rw [m_eq_realK, m_eq_realK, map_add]; ring]
            exact V.valuation.map_add_lt hcen_z
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hBC_z)
          have h2 : V.valuation (realK L_mass * z r₀) = a := by
            rw [map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hzr₀]
          have h := V.valuation.map_sub_eq_of_lt_right (h1.trans_eq h2.symm)
          rw [add_sub_cancel_right, h2, map_mul,
            realK_pos_unit H.hv (add_pos (mass_pos H.hm B) (mass_pos H.hm C)).ne', one_mul] at h
          exact h
        have hzC_v : V.valuation (z C) = a := by
          rw [show z C = z B - (z B - z C) by ring]
          exact (V.valuation.map_sub_eq_of_lt_left (hBC_z.trans_eq hzB_v.symm)).trans hzB_v
        have hu_eq_one {X Y : I} (XY : X ≠ Y) (XE : X ≠ E) (hXz : V.valuation (z X - z r₀) = a)
            (hXv : V.valuation (z X) = a) (hXw : V.valuation (w X) < b)
            (hXY_z : V.valuation (z X - z Y) < a) (huXY : V.valuation (u X Y) ≤ 1)
            (hXY_or : Y = B ∨ Y = C) (hX_or : X = B ∨ X = C) : V.valuation (u X E) = 1 := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row X
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ E)] at h
          have hsm : V.valuation (∑ p ∈ Finset.univ.erase E, m μ p * force u z X p) < a := by
            apply smallSum H.ap; intro p hp
            have pE := (Finset.mem_erase.mp hp).1
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases pX : p = X
            · rw [pX, force, sub_self, mul_zero, map_zero]; exact H.ap
            by_cases pY : p = Y
            · subst p; rw [force, map_mul, map_pow]
              exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le huXY)).trans_lt hXY_z
            · have hpU : p ∈ U := by
                rcases mem_or p with h | hpB | hpC
                · exact h
                · rcases hX_or with hXB | hXC
                  · exact (pX (hpB.trans hXB.symm)).elim
                  · rcases hXY_or with hYB | hYC
                    · exact (pY (hpB.trans hYB.symm)).elim
                    · exact (XY (hXC.trans hYC.symm)).elim
                · rcases hX_or with hXB | hXC
                  · rcases hXY_or with hYB | hYC
                    · exact (XY (hXB.trans hYB.symm)).elim
                    · exact (pY (hpC.trans hYC.symm)).elim
                  · exact (pX (hpC.trans hXC.symm)).elim
              exact (hT_ext_z X hXz hXw p hpU pE).2.1
          have heq := congrArg V.valuation (show m μ E * force u z X E =
              z X - ∑ p ∈ Finset.univ.erase E, m μ p * force u z X p by linear_combination h)
          rw [V.valuation.map_sub_eq_of_lt_left (hsm.trans_eq hXv.symm), hXv,
            map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow, hz_far_all hXz hEU] at heq
          exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
            (mul_right_cancel₀ H.ap.ne' (heq.trans (by rw [one_pow, one_mul])))
        have huBE_1 := hu_eq_one xy BE hB_z hzB_v hw_common_lt.1 hBC_z huBC_le1 (.inr rfl) (.inl rfl)
        have huCE_1 := hu_eq_one xy.symm CE hC_z hzC_v hw_common_lt.2
          ((V.valuation.map_sub_swap ..).trans_lt hBC_z) (by rwa [H.E.symm]) (.inl rfl) (.inr rfl)
        have hwBE : V.valuation (w B - w E) = a⁻¹ := by
          have met := Cancellation.metric H.E V BE; rw [hB_far E hEU, huBE_1, one_pow, one_mul] at met
          exact eq_inv_of_mul_eq_one_right met
        have hwCE : V.valuation (w C - w E) = a⁻¹ := by
          have met := Cancellation.metric H.E V CE; rw [hC_far E hEU, huCE_1, one_pow, one_mul] at met
          exact eq_inv_of_mul_eq_one_right met
        have hwBC_le : V.valuation (w B - w C) ≤ a⁻¹ := by
          rw [show w B - w C = (w B - w E) - (w C - w E) by ring]
          exact V.valuation.map_sub_le hwBE.le hwCE.le
        have met := Cancellation.metric H.E V xy
        have hbad : V.valuation (u B C) ^ 2 * (V.valuation (z B - z C) * V.valuation (w B - w C)) < 1 := by
          calc V.valuation (u B C) ^ 2 * (V.valuation (z B - z C) * V.valuation (w B - w C))
              ≤ 1 ^ 2 * (V.valuation (z B - z C) * a⁻¹) :=
                mul_le_mul (pow_le_pow_left₀ zero_le huBC_le1 2)
                  (mul_le_mul_of_nonneg_left hwBC_le zero_le) zero_le (pow_nonneg zero_le_one 2)
            _ = V.valuation (z B - z C) * a⁻¹ := by rw [one_pow, one_mul]
            _ < a * a⁻¹ := mul_lt_mul_of_pos_right hBC_z (inv_pos.mpr H.ap)
            _ = 1 := mul_inv_cancel₀ H.ap.ne'
        rw [← mul_assoc, met] at hbad; exact lt_irrefl _ hbad
      · -- `X ≠ Y`: `V(z B - z C) = a`!
        have hBC_z_eq : V.valuation (z B - z C) = a :=
          (V.valuation.map_sub_le (G₁ B) (G₁ C)).antisymm (le_of_not_gt hBC_z)
        have h2c : V.valuation (realK (2 * c)) = 1 := realK_pos_unit H.hv (by linarith)
        have hsplit := energy_split_triple H.E hcompl xy hEU
        -- First rule out `max(u_BE, u_CE, u_BC) > 1`!
        have huT_le1 : V.valuation (u B E) ≤ 1 ∧ V.valuation (u C E) ≤ 1 ∧
            V.valuation (u B C) ≤ 1 := by
          let K₀ := max (V.valuation (u B E)) (max (V.valuation (u C E)) (V.valuation (u B C)))
          suffices hK : K₀ ≤ 1 by
            exact ⟨(le_max_left ..).trans hK,
              ((le_max_left ..).trans (le_max_right ..)).trans hK,
              ((le_max_right ..).trans (le_max_right ..)).trans hK⟩
          by_contra! hgt1
          have hK_pos : 0 < K₀ := zero_lt_one.trans hgt1
          have hpk : a < K₀ ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hgt1 (by decide))
          have hlow (X : I) (hXz : V.valuation (z X - z r₀) = a) (hXw : V.valuation (w X) < b)
              (p : I) (hpU : p ∈ U) (pE : p ≠ E) : V.valuation (force u z X p) < K₀ ^ 3 * a :=
            (hT_ext_z X hXz hXw p hpU pE).2.1.trans hpk
          have hall_K : V.valuation (u B E) = K₀ ∧ V.valuation (u C E) = K₀ ∧
              V.valuation (u B C) = K₀ := by
            rcases max_choice (V.valuation (u B E))
                (max (V.valuation (u C E)) (V.valuation (u B C))) with h | h
            · have h1 : V.valuation (u B E) = K₀ := h.symm
              have hf1 : V.valuation (force u z B E) = K₀ ^ 3 * a := by
                rw [force, map_mul, map_pow, h1, hB_far E hEU]
              have hf3 := row_two_balance H.E H.hm H.hv CE.symm ((G₁ B).trans_lt hpk) hf1
                fun p pB pE pC => by
                  rcases mem_or p with hpU | rfl | rfl
                  · exact hlow B hB_z hw_common_lt.1 p hpU pE
                  · exact (pB rfl).elim
                  · exact (pC rfl).elim
              have hf2 := row_two_balance H.E H.hm H.hv BE ((G₁ C).trans_lt hpk)
                ((force_flip H.E V B C).trans hf3) fun p pC pB pE => by
                  rcases mem_or p with hpU | hpB | hpC
                  · exact hlow C hC_z hw_common_lt.2 p hpU pE
                  · exact (pB hpB).elim
                  · exact (pC hpC).elim
              rw [force, map_mul, map_pow, hBC_z_eq] at hf3
              rw [force, map_mul, map_pow, hC_far E hEU] at hf2
              exact ⟨h1, (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hf2),
                (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hf3)⟩
            · rcases max_choice (V.valuation (u C E)) (V.valuation (u B C)) with h' | h'
              · have h2 : V.valuation (u C E) = K₀ := h'.symm.trans h.symm
                have hf2 : V.valuation (force u z C E) = K₀ ^ 3 * a := by
                  rw [force, map_mul, map_pow, h2, hC_far E hEU]
                have hf3 := row_two_balance H.E H.hm H.hv BE.symm ((G₁ C).trans_lt hpk) hf2
                  fun p pC pE pB => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow C hC_z hw_common_lt.2 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                have hf1 := row_two_balance H.E H.hm H.hv CE ((G₁ B).trans_lt hpk)
                  ((force_flip H.E V C B).trans hf3) fun p pB pC pE => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow B hB_z hw_common_lt.1 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                rw [force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans hBC_z_eq] at hf3
                rw [force, map_mul, map_pow, hB_far E hEU] at hf1
                have huBC_eq : V.valuation (u B C) = K₀ := by
                  rw [H.E.symm B C]
                  exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hf3)
                exact ⟨(pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hf1),
                  h2, huBC_eq⟩
              · have h3 : V.valuation (u B C) = K₀ := h'.symm.trans h.symm
                have hf3 : V.valuation (force u z B C) = K₀ ^ 3 * a := by
                  rw [force, map_mul, map_pow, h3, hBC_z_eq]
                have hf1 := row_two_balance H.E H.hm H.hv CE ((G₁ B).trans_lt hpk) hf3
                  fun p pB pC pE => by
                    rcases mem_or p with hpU | rfl | rfl
                    · exact hlow B hB_z hw_common_lt.1 p hpU pE
                    · exact (pB rfl).elim
                    · exact (pC rfl).elim
                have hf2 := row_two_balance H.E H.hm H.hv BE ((G₁ C).trans_lt hpk)
                  ((force_flip H.E V B C).trans hf3) fun p pC pB pE => by
                    rcases mem_or p with hpU | hpB | hpC
                    · exact hlow C hC_z hw_common_lt.2 p hpU pE
                    · exact (pB hpB).elim
                    · exact (pC hpC).elim
                rw [force, map_mul, map_pow, hB_far E hEU] at hf1
                rw [force, map_mul, map_pow, hC_far E hEU] at hf2
                exact ⟨(pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hf1),
                  (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hf2), h3⟩
          -- All 3 `w`-gaps in `T` equal `(K₀^2 * a)⁻¹`, so `V(sectionEnergy T T) < 1` via `work_bound_at`!
          have hT_en : V.valuation (sectionEnergy μ u ({B, C, E} : Finset I) ({B, C, E} : Finset I)) < 1 := by
            let δT := (K₀ ^ 2 * a)⁻¹
            have hδT_a : δT * a < 1 := by
              have : δT * a = (K₀ ^ 2)⁻¹ := by
                dsimp only [δT]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ H.ap.ne', mul_one]
              rw [this]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgt1 (by decide))
            apply work_bound_at H.E.swap H.hm H.hv ({B, C, E} : Finset I) (w E)
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · have dw : V.valuation (w B - w E) = δT := by
                have met := Cancellation.metric H.E V BE; rw [hB_far E hEU, hall_K.1] at met
                exact eq_inv_of_mul_eq_one_right met
              have hid := cut_identity H.E ({B, C, E} : Finset I) B
              have hrow : V.valuation (∑ q ∈ ({B, C, E} : Finset I), m μ q * force u z B q) ≤ a := by
                rw [show ∑ q ∈ ({B, C, E} : Finset I), m μ q * force u z B q =
                    z B - outsideForce μ u z ({B, C, E} : Finset I) B by linear_combination hid]
                apply V.valuation.map_sub_le (G₁ B)
                apply V.valuation.map_sum_le; intro q hq
                rw [map_mul, mval H.hv H.hm, one_mul]
                have hq_not := Finset.mem_compl.mp hq
                rcases mem_or q with hqU | rfl | rfl
                · exact (hT_ext_z B hB_z hw_common_lt.1 q hqU (fun e => hq_not (by simp [e]))).2.1.le
                · exact (hq_not (Finset.mem_insert_self B _)).elim
                · exact (hq_not (Finset.mem_insert_of_mem (Finset.mem_insert_self C _))).elim
              rw [dw]; exact (mul_le_mul_of_nonneg_left hrow zero_le).trans_lt hδT_a
            · have dw : V.valuation (w C - w E) = δT := by
                have met := Cancellation.metric H.E V CE; rw [hC_far E hEU, hall_K.2.1] at met
                exact eq_inv_of_mul_eq_one_right met
              have hid := cut_identity H.E ({B, C, E} : Finset I) C
              have hrow : V.valuation (∑ q ∈ ({B, C, E} : Finset I), m μ q * force u z C q) ≤ a := by
                rw [show ∑ q ∈ ({B, C, E} : Finset I), m μ q * force u z C q =
                    z C - outsideForce μ u z ({B, C, E} : Finset I) C by linear_combination hid]
                apply V.valuation.map_sub_le (G₁ C)
                apply V.valuation.map_sum_le; intro q hq
                rw [map_mul, mval H.hv H.hm, one_mul]
                have hq_not := Finset.mem_compl.mp hq
                rcases mem_or q with hqU | rfl | rfl
                · exact (hT_ext_z C hC_z hw_common_lt.2 q hqU (fun e => hq_not (by simp [e]))).2.1.le
                · exact (hq_not (Finset.mem_insert_self B _)).elim
                · exact (hq_not (Finset.mem_insert_of_mem (Finset.mem_insert_self C _))).elim
              rw [dw]; exact (mul_le_mul_of_nonneg_left hrow zero_le).trans_lt hδT_a
            · simp
          have hU_en : V.valuation (sectionEnergy μ u U U) < 1 :=
            hU_energy_of E hEU fun p hp pE t ht => by
              have ht' : t = B ∨ t = C := by
                have := Finset.mem_compl.mpr ht; rw [hcompl] at this
                simpa only [Finset.mem_insert, Finset.mem_singleton] using this
              rcases ht' with rfl | rfl
              · rw [force_flip H.E.swap V B p]; exact (hT_ext_z B hB_z hw_common_lt.1 p hp pE).2.2.le
              · rw [force_flip H.E.swap V C p]; exact (hT_ext_z C hC_z hw_common_lt.2 p hp pE).2.2.le
          have hbad : V.valuation (realK (2 * c)) < 1 := by
            rw [← hsplit]
            exact V.valuation.map_add_lt (V.valuation.map_add_lt hU_en hT_en)
              (by rw [map_mul, val_two H.hv, one_mul]; exact hcr_out_lt1)
          exact hbad.ne h2c
        have hU_en := hcr_T_lt1 huT_le1.1 huT_le1.2.1
        -- Helper: if only `(X, E)` has `V(u) = 1` (so `V(u Y E) < 1` and `V(u X Y) < 1`),
        -- single link `(X, E)` gives `m E * u(X, E)^3 ≈ L / (L + m X)`, contradicting `single_link_real_bound`!
        have kill_lone_link {X Y : I} (XY : X ≠ Y) (XE : X ≠ E) (YE : Y ≠ E)
            (hXz : V.valuation (z X - z r₀) = a) (hYz : V.valuation (z Y - z r₀) = a)
            (hXw : V.valuation (w X) < b) (hYw : V.valuation (w Y) < b)
            (hXY_z : V.valuation (z X - z Y) = a)
            (hcompl' : Uᶜ = {X, Y})
            (huXE : V.valuation (u X E) ≤ 1)
            (huYE : V.valuation (u Y E) < 1) (huXY : V.valuation (u X Y) < 1) : False := by
          have hzY_lt : V.valuation (z Y) < a := by
            have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
            rw [← L.row Y]; apply smallSum H.ap; intro p _
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases pY : p = Y; · rw [pY, force, sub_self, mul_zero, map_zero]; exact H.ap
            by_cases pX : p = X
            · subst p; rw [force, map_mul, map_pow, H.E.symm Y X, (V.valuation.map_sub_swap ..).trans hXY_z]
              exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le huXY (by decide))
            by_cases pE : p = E
            · subst p; rw [force, map_mul, map_pow, hz_far_all hYz hEU]
              exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le huYE (by decide))
            · have hpU : p ∈ U := by
                by_contra h; have := Finset.mem_compl.mpr h; rw [hcompl'] at this
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                exact this.elim pX pY
              exact (hT_ext_z Y hYz hYw p hpU pE).2.1
          have hpair_eq : m μ X * z X + m μ Y * z Y = m μ B * z B + m μ C * z C := by
            rw [← Finset.sum_pair (f := fun t => m μ t * z t) XY, ← hcompl', hcompl, Finset.sum_pair xy]
          have hcen_X : V.valuation (m μ X * z X + realK L_mass * z r₀) < a := by
            rw [show m μ X * z X + realK L_mass * z r₀ =
                (m μ B * z B + m μ C * z C + realK L_mass * z r₀) - m μ Y * z Y by
              rw [← hpair_eq]; ring]
            exact V.valuation.map_sub_lt hcen_z
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hzY_lt)
          have hzX_v : V.valuation (z X) = a := by
            have h1 : V.valuation (realK L_mass * z r₀) = a := by
              rw [map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hzr₀]
            have h := V.valuation.map_sub_eq_of_lt_right (hcen_X.trans_eq h1.symm)
            rw [add_sub_cancel_right, h1, map_mul, mval H.hv H.hm, one_mul] at h
            exact h
          have hgap : Lead V ((z X - z E) / z X) (((L_mass + mass μ X) / L_mass : ℝ) : ℂ) := by
            have h1 : V.valuation (m μ X * z X + realK L_mass * z E) < a := by
              rw [show m μ X * z X + realK L_mass * z E =
                  (m μ X * z X + realK L_mass * z r₀) - realK L_mass * (z r₀ - z E) by ring]
              exact V.valuation.map_sub_lt hcen_X
                (by rw [map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul]
                    exact (hz_close r₀ hr₀ E hEU).trans_lt hδ_lt_a)
            have hx_nz : z X ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzX_v.symm)
            unfold Lead
            have hmul : V.valuation (realK L_mass * z X *
                ((z X - z E) / z X - constC (((L_mass + mass μ X) / L_mass : ℝ) : ℂ))) < a := by
              have hc_eq : realK L_mass * constC (((L_mass + mass μ X) / L_mass : ℝ) : ℂ) =
                  realK (L_mass + mass μ X) := by
                change constC _ * _ = constC _; rw [← map_mul]; congr 1
                simp only [Complex.ofRealHom_eq_coe]; push_cast
                have : (L_mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
                field_simp [this]
              rw [show realK L_mass * z X *
                  ((z X - z E) / z X - constC (((L_mass + mass μ X) / L_mass : ℝ) : ℂ)) =
                  -(m μ X * z X + realK L_mass * z E) by
                field_simp [hx_nz]
                have hs' : realK L_mass + m μ X = realK (L_mass + mass μ X) := by
                  rw [m_eq_realK, ← map_add]
                linear_combination -z X * (hc_eq.trans hs'.symm), V.valuation.map_neg]
              exact h1
            rw [map_mul, map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hzX_v] at hmul
            exact lt_of_mul_lt_mul_left (by rwa [mul_one]) H.ap.le
          have hrow_sm : V.valuation (m μ E * force u z X E - z X) < a := by
            have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
            have h := L.row X
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ E)] at h
            rw [show m μ E * force u z X E - z X =
                -(∑ p ∈ Finset.univ.erase E, m μ p * force u z X p) by linear_combination h,
              V.valuation.map_neg]
            apply smallSum H.ap; intro p hp
            have pE := (Finset.mem_erase.mp hp).1
            rw [map_mul, mval H.hv H.hm, one_mul]
            by_cases pX : p = X; · rw [pX, force, sub_self, mul_zero, map_zero]; exact H.ap
            by_cases pY : p = Y
            · subst p; rw [force, map_mul, map_pow, hXY_z]
              exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le huXY (by decide))
            · have hpU : p ∈ U := by
                by_contra h'; have := Finset.mem_compl.mpr h'; rw [hcompl'] at this
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                exact this.elim pX pY
              exact (hT_ext_z X hXz hXw p hpU pE).2.1
          have hprod : Lead V (m μ E * u X E ^ 3 * ((z X - z E) / z X)) 1 := by
            have hx_nz : z X ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzX_v.symm)
            unfold Lead
            rw [map_one, show m μ E * u X E ^ 3 * ((z X - z E) / z X) - 1 =
                (m μ E * force u z X E - z X) / z X by
                unfold force; rw [eq_div_iff hx_nz, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hx_nz, mul_assoc],
              V.valuation.map_div, hzX_v, div_lt_one₀ H.ap]; exact hrow_sm
          have hdiv := hprod.div ((Lead.exact_value V (mass μ E : ℂ)).mul hgap H.hv) H.hv
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mass_pos H.hm E).ne')
              (Complex.ofReal_ne_zero.mpr (div_pos (add_pos hL_pos (mass_pos H.hm X)) hL_pos).ne'))
          have h1 : m μ E ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (mval H.hv H.hm E).symm)
          have h2 : (z X - z E) / z X ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq
            (hgap.unit H.hv (Complex.ofReal_ne_zero.mpr (div_pos (add_pos hL_pos (mass_pos H.hm X)) hL_pos).ne')).symm)
          have hlhs : m μ E * u X E ^ 3 * ((z X - z E) / z X) /
              (constC (mass μ E : ℂ) * ((z X - z E) / z X)) = u X E ^ 3 := by
            change m μ E * u X E ^ 3 * ((z X - z E) / z X) / (m μ E * ((z X - z E) / z X)) = u X E ^ 3
            have hdz_nz : z X - z E ≠ 0 := (div_ne_zero_iff.mp h2).1
            have hx_nz : z X ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzX_v.symm)
            field_simp [h1, hdz_nz, hx_nz]
          rw [hlhs] at hdiv
          have hu_cube : Lead V (u X E ^ 3) ((L_mass / ((L_mass + mass μ X) * mass μ E) : ℝ) : ℂ) := by
            convert hdiv using 1
            have : (mass μ E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos H.hm E).ne'
            have : (L_mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
            push_cast; field_simp
          obtain ⟨d, hd, hld⟩ := hu_cube.root3
          have hdn : ‖d‖ ^ 3 = L_mass / ((L_mass + mass μ X) * mass μ E) := by
            rw [← norm_pow, hd, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos hL_pos (mul_pos (add_pos hL_pos (mass_pos H.hm X)) (mass_pos H.hm E)))]
          have hX_sum : mass μ X + mass μ Y + L_mass = 5 + μ := by
            have := Finset.sum_add_sum_compl U (mass μ)
            rw [hcompl', Finset.sum_pair XY, sum_mass] at this; linarith
          have hdn_le : ‖d‖ ^ 3 ≤ (5 + μ - mass μ X) / ((5 + μ) * mass μ E) := by
            rw [hdn]
            have hmY_pos := mass_pos H.hm Y; have hmX_pos := mass_pos H.hm X; have hmE_pos := mass_pos H.hm E
            rw [div_le_div_iff₀ (mul_pos (add_pos hL_pos hmX_pos) hmE_pos) (mul_pos hM_pos hmE_pos)]
            have hdiff : (5 + μ - mass μ X) * ((L_mass + mass μ X) * mass μ E) -
                L_mass * ((5 + μ) * mass μ E) = mass μ X * mass μ Y * mass μ E := by
              linear_combination -(mass μ E * mass μ X) * hX_sum
            linarith [mul_pos (mul_pos hmX_pos hmY_pos) hmE_pos]
          have hT_est : Estimate V (sectionEnergy μ u ({B, C, E} : Finset I) ({B, C, E} : Finset I))
              (2 * (mass μ X * mass μ E * ‖d‖)) := by
            have hT_perm : ({B, C, E} : Finset I) = {X, Y, E} := by
              have hpair : ({B, C} : Finset I) = {X, Y} := by rw [← hcompl, hcompl']
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              have := Finset.ext_iff.mp hpair t
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact ⟨fun h => h.elim (fun h1 => (this.mp (.inl h1)).elim .inl (.inr ∘ .inl))
                  (fun h1 => h1.elim (fun h2 => (this.mp (.inr h2)).elim .inl (.inr ∘ .inl)) (.inr ∘ .inr)),
                fun h => h.elim (fun h1 => (this.mpr (.inl h1)).elim .inl (.inr ∘ .inl))
                  (fun h1 => h1.elim (fun h2 => (this.mpr (.inr h2)).elim .inl (.inr ∘ .inl)) (.inr ∘ .inr))⟩
            have hX_not : X ∉ ({Y, E} : Finset I) := by simp [XY, XE]
            rw [hT_perm, sectionEnergy, Finset.sum_insert hX_not, Finset.sum_pair YE]
            simp_rw [Finset.sum_insert hX_not, Finset.sum_pair YE]
            have hd1 : Cut.pair (m μ) u X X = 0 := by simp [Cut.pair, H.E.diag]
            have hd2 : Cut.pair (m μ) u Y Y = 0 := by simp [Cut.pair, H.E.diag]
            have hd3 : Cut.pair (m μ) u E E = 0 := by simp [Cut.pair, H.E.diag]
            rw [hd1, hd2, hd3, cut_pair_sym H.E Y X, cut_pair_sym H.E E X, cut_pair_sym H.E E Y]
            rw [show (0 + (Cut.pair (m μ) u X Y + Cut.pair (m μ) u X E)) +
                ((Cut.pair (m μ) u X Y + (0 + Cut.pair (m μ) u Y E)) +
                 (Cut.pair (m μ) u X E + (Cut.pair (m μ) u Y E + 0))) =
                2 * (Cut.pair (m μ) u X E + (Cut.pair (m μ) u X Y + Cut.pair (m μ) u Y E)) by ring,
              show (2 : K) = realK 2 from (map_ofNat realK 2).symm]
            refine ((pair_estimate H.hv H.hm hld).add
              (Estimate.small (V.valuation.map_add_lt
                (by rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact huXY)
                (by rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact huYE)))
              |>.mono (by linarith)).scale H.hv (by norm_num)
          have htot_est : Estimate V (realK (2 * c)) (2 * (mass μ X * mass μ E * ‖d‖)) := by
            rw [← hsplit]
            have h2 := ((Estimate.small hU_en).add hT_est).add
              ((Estimate.small hcr_out_lt1).scale H.hv (by norm_num : (0 : ℝ) ≤ 2))
            rw [map_ofNat] at h2
            exact h2.mono (by linarith)
          have hc_le : c ≤ mass μ X * mass μ E * ‖d‖ := by linarith [Estimate.bound H.hv htot_est]
          have hmc : mass μ X = μ ∧ mass μ E = 1 ∨ mass μ X = 1 ∧ mass μ E = μ ∨
              mass μ X = 1 ∧ mass μ E = 1 := by
            by_cases hX5 : X = 5
            · exact .inl ⟨by rw [hX5, Disk.last_mass], ordinary μ fun h => XE (hX5.trans h.symm)⟩
            · by_cases hE5 : E = 5
              · exact .inr (.inl ⟨ordinary μ hX5, by rw [hE5, Disk.last_mass]⟩)
              · exact .inr (.inr ⟨ordinary μ hX5, ordinary μ hE5⟩)
          exact (single_link_real_bound hm hc strict hmc (norm_nonneg d) hdn_le).not_ge hc_le
        -- Check whether all 3 edges in `T` have `V(u) = 1`!
        by_cases hBE_lt : V.valuation (u B E) < 1
        · by_cases hCE_lt : V.valuation (u C E) < 1
          · -- Only `(B, C)` could be `= 1`: `m B z B + m C z C < a` contradicts `-L z r₀`!
            have hsum_BC : V.valuation (m μ B * z B + m μ C * z C) < a := by
              have hcc := center_cut H.E ({B, C} : Finset I)
              rw [Finset.sum_pair xy] at hcc
              rw [hcc, Finset.sum_pair xy]
              have hU_sm (X : I) (hXz : V.valuation (z X - z r₀) = a) (hXw : V.valuation (w X) < b)
                  (huXE : V.valuation (u X E) < 1) : V.valuation (outsideForce μ u z ({B, C} : Finset I) X) < a := by
                rw [outsideForce, show ({B, C} : Finset I)ᶜ = U by rw [← hcompl, compl_compl]]
                apply smallSum H.ap; intro p hp
                rw [map_mul, mval H.hv H.hm, one_mul]
                by_cases pE : p = E
                · subst p; rw [force, map_mul, map_pow, hz_far_all hXz hEU]
                  exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le huXE (by decide))
                · exact (hT_ext_z X hXz hXw p hp pE).2.1
              exact V.valuation.map_add_lt
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hU_sm B hB_z hw_common_lt.1 hBE_lt)
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hU_sm C hC_z hw_common_lt.2 hCE_lt)
            have hbad := V.valuation.map_sub_lt hcen_z hsum_BC
            rw [add_sub_cancel_left, map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul, hzr₀] at hbad
            exact lt_irrefl _ hbad
          · have hCE_1 : V.valuation (u C E) = 1 := huT_le1.2.1.antisymm (le_of_not_gt hCE_lt)
            by_cases hBC_lt : V.valuation (u B C) < 1
            · exact kill_lone_link xy.symm CE BE hC_z hB_z hw_common_lt.2 hw_common_lt.1
                ((V.valuation.map_sub_swap ..).trans hBC_z_eq) (by rw [hcompl, Finset.pair_comm])
                huT_le1.2.1 hBE_lt (by rwa [H.E.symm])
            · have hBC_1 : V.valuation (u B C) = 1 := huT_le1.2.2.antisymm (le_of_not_gt hBC_lt)
              have hwCE : V.valuation (w C - w E) = a⁻¹ :=
                eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V CE; rwa [hC_far E hEU, hCE_1, one_pow, one_mul] at m)
              have hwBC : V.valuation (w B - w C) = a⁻¹ :=
                eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V xy; rwa [hBC_z_eq, hBC_1, one_pow, one_mul] at m)
              have hwBE_le : V.valuation (w B - w E) ≤ a⁻¹ := by
                rw [show w B - w E = (w B - w C) + (w C - w E) by ring]
                exact V.valuation.map_add_le hwBC.le hwCE.le
              have hge : 1 ≤ V.valuation (u B E) := by
                have m := Cancellation.metric H.E V BE; rw [hB_far E hEU] at m
                by_contra! lt1
                have : V.valuation (u B E) ^ 2 * (a * V.valuation (w B - w E)) < 1 :=
                  calc V.valuation (u B E) ^ 2 * (a * V.valuation (w B - w E))
                      ≤ V.valuation (u B E) ^ 2 * (a * a⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwBE_le H.ap.le) zero_le
                    _ = V.valuation (u B E) ^ 2 := by rw [mul_inv_cancel₀ H.ap.ne', mul_one]
                    _ < 1 := pow_lt_one₀ zero_le lt1 (by decide)
                rw [← mul_assoc, m] at this; exact lt_irrefl _ this
              exact hBE_lt.not_ge hge
        have hBE_1 : V.valuation (u B E) = 1 := huT_le1.1.antisymm (le_of_not_gt hBE_lt)
        have hCE_BC_1 : V.valuation (u C E) = 1 ∧ V.valuation (u B C) = 1 := by
          by_cases hCE_lt : V.valuation (u C E) < 1
          · by_cases hBC_lt : V.valuation (u B C) < 1
            · exact (kill_lone_link xy BE CE hB_z hC_z hw_common_lt.1 hw_common_lt.2
                hBC_z_eq hcompl huT_le1.1 hCE_lt hBC_lt).elim
            · have hBC_1 : V.valuation (u B C) = 1 := huT_le1.2.2.antisymm (le_of_not_gt hBC_lt)
              have hwBE : V.valuation (w B - w E) = a⁻¹ :=
                eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V BE; rwa [hB_far E hEU, hBE_1, one_pow, one_mul] at m)
              have hwBC : V.valuation (w B - w C) = a⁻¹ :=
                eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V xy; rwa [hBC_z_eq, hBC_1, one_pow, one_mul] at m)
              have hwCE_le : V.valuation (w C - w E) ≤ a⁻¹ := by
                rw [show w C - w E = (w B - w E) - (w B - w C) by ring]
                exact V.valuation.map_sub_le hwBE.le hwBC.le
              exfalso; apply hCE_lt.not_ge
              have m := Cancellation.metric H.E V CE; rw [hC_far E hEU] at m
              by_contra! lt1
              have : V.valuation (u C E) ^ 2 * (a * V.valuation (w C - w E)) < 1 :=
                calc V.valuation (u C E) ^ 2 * (a * V.valuation (w C - w E))
                    ≤ V.valuation (u C E) ^ 2 * (a * a⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwCE_le H.ap.le) zero_le
                  _ = V.valuation (u C E) ^ 2 := by rw [mul_inv_cancel₀ H.ap.ne', mul_one]
                  _ < 1 := pow_lt_one₀ zero_le lt1 (by decide)
              rw [← mul_assoc, m] at this; exact lt_irrefl _ this
          · have hCE_1 : V.valuation (u C E) = 1 := huT_le1.2.1.antisymm (le_of_not_gt hCE_lt)
            have hwBE : V.valuation (w B - w E) = a⁻¹ :=
              eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V BE; rwa [hB_far E hEU, hBE_1, one_pow, one_mul] at m)
            have hwCE : V.valuation (w C - w E) = a⁻¹ :=
              eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V CE; rwa [hC_far E hEU, hCE_1, one_pow, one_mul] at m)
            have hwBC_le : V.valuation (w B - w C) ≤ a⁻¹ := by
              rw [show w B - w C = (w B - w E) - (w C - w E) by ring]
              exact V.valuation.map_sub_le hwBE.le hwCE.le
            have hBC_1 : V.valuation (u B C) = 1 := by
              apply huT_le1.2.2.antisymm
              have m := Cancellation.metric H.E V xy; rw [hBC_z_eq] at m
              by_contra! lt1
              have : V.valuation (u B C) ^ 2 * (a * V.valuation (w B - w C)) < 1 :=
                calc V.valuation (u B C) ^ 2 * (a * V.valuation (w B - w C))
                    ≤ V.valuation (u B C) ^ 2 * (a * a⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwBC_le H.ap.le) zero_le
                  _ = V.valuation (u B C) ^ 2 := by rw [mul_inv_cancel₀ H.ap.ne', mul_one]
                  _ < 1 := pow_lt_one₀ zero_le lt1 (by decide)
              rw [← mul_assoc, m] at this; exact lt_irrefl _ this
            exact ⟨hCE_1, hBC_1⟩
        -- FINAL CASE: all three edges in `T = {B, C, E}` have `V(u) = 1`, all three `w`-gaps `= a⁻¹`!
        have hwBE : V.valuation (w B - w E) = a⁻¹ :=
          eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V BE; rwa [hB_far E hEU, hBE_1, one_pow, one_mul] at m)
        have hwCE : V.valuation (w C - w E) = a⁻¹ :=
          eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V CE; rwa [hC_far E hEU, hCE_BC_1.1, one_pow, one_mul] at m)
        have hwBC : V.valuation (w B - w C) = a⁻¹ :=
          eq_inv_of_mul_eq_one_right (by have m := Cancellation.metric H.E V xy; rwa [hBC_z_eq, hCE_BC_1.2, one_pow, one_mul] at m)
        -- Also `V(w B), V(w C), V(w E) ≤ a⁻¹` (from `B`'s `w`-row!)
        have hfw_to_U_lt_ainv (X : I) (hXz : V.valuation (z X - z r₀) = a) (hXw : V.valuation (w X) < b)
            (p : I) (hpU : p ∈ U) (pE : p ≠ E) : V.valuation (force u w X p) < a⁻¹ := by
          have Xp : X ≠ p := fun h => by
            have := hz_close p hpU r₀ hr₀; rw [← h] at this; exact (this.trans_lt hδ_lt_a).ne hXz
          have m1 := force_mul_gap (V := V) H.E.swap Xp; rw [hz_far_all hXz hpU] at m1
          apply lt_of_mul_lt_mul_right _ H.ap.le
          rw [inv_mul_cancel₀ H.ap.ne', m1]
          exact (hT_ext_z X hXz hXw p hpU pE).1
        have hwB_le : V.valuation (w B) ≤ a⁻¹ := by
          have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
          rw [← L.row B]; apply V.valuation.map_sum_le; intro p _
          rw [map_mul, mval H.hv H.hm, one_mul]
          rcases mem_or p with hpU | rfl | rfl
          · by_cases pE : p = E
            · subst p; rw [force, map_mul, map_pow, hBE_1, one_pow, one_mul, hwBE]
            · exact (hfw_to_U_lt_ainv B hB_z hw_common_lt.1 p hpU pE).le
          · rw [force, sub_self, mul_zero, map_zero]; exact le_of_lt (inv_pos.mpr H.ap)
          · rw [force, map_mul, map_pow, hCE_BC_1.2, one_pow, one_mul, hwBC]
        have hwE_le : V.valuation (w E) ≤ a⁻¹ := by
          rw [show w E = w B - (w B - w E) by ring]; exact V.valuation.map_sub_le hwB_le hwBE.le
        -- Lift all quantities to `ResidueField V`, then specialize a finitely generated `ℂ`-subalgebra to `ℂ`!
        have hzE_v : V.valuation (z E) = a := hU_top E hEU
        have hzE_nz : z E ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hzE_v.symm)
        let RF := IsLocalRing.ResidueField V
        let fC : ℂ →+* RF := baseMap H.hv
        let mkV (t : K) (ht : V.valuation t ≤ 1) : V := ⟨t, (V.valuation_le_one_iff t).mp ht⟩
        let rv (t : K) (ht : V.valuation t ≤ 1) : RF := IsLocalRing.residue V (mkV t ht)
        have hrv_m (i : I) : rv (m μ i) (le_of_eq (mval H.hv H.hm i)) = fC (mass μ i : ℂ) := by
          apply congrArg (IsLocalRing.residue V)
          exact Subtype.ext rfl
        have hrv_realK (r : ℝ) : rv (realK r) ((V.valuation_le_one_iff _).mpr (H.hv (r : ℂ))) = fC (r : ℂ) := rfl
        have hrv_zero (t : K) (ht : V.valuation t ≤ 1) (hlt : V.valuation t < 1) : rv t ht = 0 :=
          (res_zero (mkV t ht)).mpr hlt
        have hrv_ne (t : K) (heq : V.valuation t = 1) : rv t heq.le ≠ 0 := fun h0 =>
          ((res_zero (mkV t heq.le)).mp h0).ne heq
        have hX_le : V.valuation ((z B - z E) / z E) ≤ 1 := by rw [V.valuation.map_div, hB_far E hEU, hzE_v, div_self H.ap.ne']
        have hY_le : V.valuation ((z C - z E) / z E) ≤ 1 := by rw [V.valuation.map_div, hC_far E hEU, hzE_v, div_self H.ap.ne']
        have hv1_le : V.valuation ((w B - w E) * z E) ≤ 1 := by rw [map_mul, hwBE, hzE_v, inv_mul_cancel₀ H.ap.ne']
        have hv2_le : V.valuation ((w C - w E) * z E) ≤ 1 := by rw [map_mul, hwCE, hzE_v, inv_mul_cancel₀ H.ap.ne']
        have hv0_le : V.valuation (w E * z E) ≤ 1 := by
          rw [map_mul, hzE_v]; exact (mul_le_mul_of_nonneg_right hwE_le H.ap.le).trans_eq (inv_mul_cancel₀ H.ap.ne')
        let rX : RF := rv ((z B - z E) / z E) hX_le
        let rY : RF := rv ((z C - z E) / z E) hY_le
        let rv₁ : RF := rv ((w B - w E) * z E) hv1_le
        let rv₂ : RF := rv ((w C - w E) * z E) hv2_le
        let rv₀ : RF := rv (w E * z E) hv0_le
        let ruBE : RF := rv (u B E) huT_le1.1
        let ruCE : RF := rv (u C E) huT_le1.2.1
        let ruBC : RF := rv (u B C) huT_le1.2.2
        have hrX_ne : rX ≠ 0 := hrv_ne _ (by rw [V.valuation.map_div, hB_far E hEU, hzE_v, div_self H.ap.ne'])
        have hrY_ne : rY ≠ 0 := hrv_ne _ (by rw [V.valuation.map_div, hC_far E hEU, hzE_v, div_self H.ap.ne'])
        have hrv₁_ne : rv₁ ≠ 0 := hrv_ne _ (by rw [map_mul, hwBE, hzE_v, inv_mul_cancel₀ H.ap.ne'])
        have hrv₂_ne : rv₂ ≠ 0 := hrv_ne _ (by rw [map_mul, hwCE, hzE_v, inv_mul_cancel₀ H.ap.ne'])
        have hrXY_ne : rX - rY ≠ 0 := by
          have heq : rX - rY = rv ((z B - z C) / z E) (by rw [V.valuation.map_div, hBC_z_eq, hzE_v, div_self H.ap.ne']) := by
            change IsLocalRing.residue V _ - IsLocalRing.residue V _ = IsLocalRing.residue V _
            rw [← map_sub]; congr 1; apply Subtype.ext
            change (z B - z E) / z E - (z C - z E) / z E = (z B - z C) / z E
            rw [← sub_div]; ring
          rw [heq]; exact hrv_ne _ (by rw [V.valuation.map_div, hBC_z_eq, hzE_v, div_self H.ap.ne'])
        -- Real mass abbreviations
        let aM := mass μ B; let bM := mass μ C; let eM := mass μ E; let MM := 5 + μ
        have haM_pos : 0 < aM := mass_pos H.hm B
        have hbM_pos : 0 < bM := mass_pos H.hm C
        have heM_pos : 0 < eM := mass_pos H.hm E
        -- Centering, row, energy, and metric equations in `RF`
        have r_cent : fC (aM : ℂ) * rX + fC (bM : ℂ) * rY + fC (MM : ℂ) = 0 := by
          have h1 : V.valuation (m μ B * z B + m μ C * z C + realK L_mass * z E) < a := by
            rw [show m μ B * z B + m μ C * z C + realK L_mass * z E =
                (m μ B * z B + m μ C * z C + realK L_mass * z r₀) - realK L_mass * (z r₀ - z E) by ring]
            exact V.valuation.map_sub_lt hcen_z
              (by rw [map_mul, realK_pos_unit H.hv hL_pos.ne', one_mul]
                  exact (hz_close r₀ hr₀ E hEU).trans_lt hδ_lt_a)
          have hlt : V.valuation (m μ B * ((z B - z E) / z E) + m μ C * ((z C - z E) / z E) + realK MM) < 1 := by
            rw [show m μ B * ((z B - z E) / z E) + m μ C * ((z C - z E) / z E) + realK MM =
                (m μ B * z B + m μ C * z C + realK L_mass * z E) / z E by
              have : realK MM - m μ B - m μ C = realK L_mass := by
                rw [m_eq_realK, m_eq_realK, ← map_sub, ← map_sub]; congr 1; linarith
              field_simp; linear_combination z E * this,
              V.valuation.map_div, hzE_v, div_lt_one₀ H.ap]; exact h1
          have h0 := hrv_zero _ hlt.le hlt
          rw [← h0, ← hrv_m B, ← hrv_m C, ← hrv_realK MM]
          simp only [rX, rY, rv, ← map_mul, ← map_add]
          congr 1
        have r_zrow_B : fC (eM : ℂ) * ruBE ^ 3 * rX + fC (bM : ℂ) * ruBC ^ 3 * (rX - rY) = rX + 1 := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row B
          rw [← Finset.sum_add_sum_compl U (fun p => m μ p * force u z B p),
            hcompl, Finset.sum_pair xy, ← Finset.sum_erase_add _ _ hEU] at h
          simp only [force] at h
          have hlt : V.valuation (m μ E * u B E ^ 3 * ((z B - z E) / z E) +
              m μ C * u B C ^ 3 * ((z B - z E) / z E - (z C - z E) / z E) - ((z B - z E) / z E + 1)) < 1 := by
            rw [show m μ E * u B E ^ 3 * ((z B - z E) / z E) +
                m μ C * u B C ^ 3 * ((z B - z E) / z E - (z C - z E) / z E) - ((z B - z E) / z E + 1) =
                -(∑ p ∈ U.erase E, m μ p * force u z B p) / z E by
              change ∑ p ∈ U.erase E, m μ p * force u z B p + m μ E * (u B E ^ 3 * (z B - z E)) +
                (m μ B * (u B B ^ 3 * (z B - z B)) + m μ C * (u B C ^ 3 * (z B - z C))) = z B at h
              simp only [sub_self, mul_zero, zero_add] at h
              field_simp [hzE_nz]; linear_combination h,
              V.valuation.map_div, V.valuation.map_neg, hzE_v, div_lt_one₀ H.ap]
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hT_ext_z B hB_z hw_common_lt.1 p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1).2.1
          apply eq_of_sub_eq_zero; rw [← hrv_zero _ hlt.le hlt, ← hrv_m E, ← hrv_m C]
          simp only [rX, rY, ruBE, ruBC, rv, ← map_one (IsLocalRing.residue V), ← map_pow, ← map_mul, ← map_add, ← map_sub]
          congr 1
        have r_zrow_C : fC (eM : ℂ) * ruCE ^ 3 * rY + fC (aM : ℂ) * ruBC ^ 3 * (rY - rX) = rY + 1 := by
          have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
          have h := L.row C
          rw [← Finset.sum_add_sum_compl U (fun p => m μ p * force u z C p),
            hcompl, Finset.sum_pair xy, ← Finset.sum_erase_add _ _ hEU] at h
          simp only [force] at h
          have hlt : V.valuation (m μ E * u C E ^ 3 * ((z C - z E) / z E) +
              m μ B * u B C ^ 3 * ((z C - z E) / z E - (z B - z E) / z E) - ((z C - z E) / z E + 1)) < 1 := by
            rw [show m μ E * u C E ^ 3 * ((z C - z E) / z E) +
                m μ B * u B C ^ 3 * ((z C - z E) / z E - (z B - z E) / z E) - ((z C - z E) / z E + 1) =
                -(∑ p ∈ U.erase E, m μ p * force u z C p) / z E by
              change ∑ p ∈ U.erase E, m μ p * force u z C p + m μ E * (u C E ^ 3 * (z C - z E)) +
                (m μ B * (u C B ^ 3 * (z C - z B)) + m μ C * (u C C ^ 3 * (z C - z C))) = z C at h
              simp only [sub_self, mul_zero, add_zero] at h
              rw [H.E.symm C B] at h; field_simp [hzE_nz]; linear_combination h,
              V.valuation.map_div, V.valuation.map_neg, hzE_v, div_lt_one₀ H.ap]
            apply smallSum H.ap; intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact (hT_ext_z C hC_z hw_common_lt.2 p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1).2.1
          apply eq_of_sub_eq_zero; rw [← hrv_zero _ hlt.le hlt, ← hrv_m E, ← hrv_m B]
          simp only [rX, rY, ruCE, ruBC, rv, ← map_one (IsLocalRing.residue V), ← map_pow, ← map_mul, ← map_add, ← map_sub]
          congr 1
        have r_wrow_B : fC (eM : ℂ) * ruBE ^ 3 * rv₁ + fC (bM : ℂ) * ruBC ^ 3 * (rv₁ - rv₂) = rv₁ + rv₀ := by
          have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
          have h := L.row B
          rw [← Finset.sum_add_sum_compl U (fun p => m μ p * force u w B p),
            hcompl, Finset.sum_pair xy, ← Finset.sum_erase_add _ _ hEU] at h
          simp only [force] at h
          have hlt : V.valuation ((m μ E * u B E ^ 3 * ((w B - w E) * z E) +
              m μ C * u B C ^ 3 * ((w B - w E) * z E - (w C - w E) * z E)) -
              ((w B - w E) * z E + w E * z E)) < 1 := by
            rw [show (m μ E * u B E ^ 3 * ((w B - w E) * z E) +
                m μ C * u B C ^ 3 * ((w B - w E) * z E - (w C - w E) * z E)) -
                ((w B - w E) * z E + w E * z E) =
                -(∑ p ∈ U.erase E, m μ p * force u w B p) * z E by
              change ∑ p ∈ U.erase E, m μ p * force u w B p + m μ E * (u B E ^ 3 * (w B - w E)) +
                (m μ B * (u B B ^ 3 * (w B - w B)) + m μ C * (u B C ^ 3 * (w B - w C))) = w B at h
              simp only [sub_self, mul_zero, zero_add] at h
              linear_combination z E * h,
              map_mul, V.valuation.map_neg, hzE_v]
            apply lt_of_mul_lt_mul_right _ (inv_pos.mpr H.ap).le
            rw [mul_assoc, mul_inv_cancel₀ H.ap.ne', mul_one, one_mul]
            apply smallSum (inv_pos.mpr H.ap); intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact hfw_to_U_lt_ainv B hB_z hw_common_lt.1 p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1
          apply eq_of_sub_eq_zero; rw [← hrv_zero _ hlt.le hlt, ← hrv_m E, ← hrv_m C]
          simp only [rv₁, rv₂, rv₀, ruBE, ruBC, rv, ← map_pow, ← map_mul, ← map_add, ← map_sub]
          congr 1
        have r_wrow_C : fC (eM : ℂ) * ruCE ^ 3 * rv₂ + fC (aM : ℂ) * ruBC ^ 3 * (rv₂ - rv₁) = rv₂ + rv₀ := by
          have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
          have h := L.row C
          rw [← Finset.sum_add_sum_compl U (fun p => m μ p * force u w C p),
            hcompl, Finset.sum_pair xy, ← Finset.sum_erase_add _ _ hEU] at h
          simp only [force] at h
          have hlt : V.valuation ((m μ E * u C E ^ 3 * ((w C - w E) * z E) +
              m μ B * u B C ^ 3 * ((w C - w E) * z E - (w B - w E) * z E)) -
              ((w C - w E) * z E + w E * z E)) < 1 := by
            rw [show (m μ E * u C E ^ 3 * ((w C - w E) * z E) +
                m μ B * u B C ^ 3 * ((w C - w E) * z E - (w B - w E) * z E)) -
                ((w C - w E) * z E + w E * z E) =
                -(∑ p ∈ U.erase E, m μ p * force u w C p) * z E by
              change ∑ p ∈ U.erase E, m μ p * force u w C p + m μ E * (u C E ^ 3 * (w C - w E)) +
                (m μ B * (u C B ^ 3 * (w C - w B)) + m μ C * (u C C ^ 3 * (w C - w C))) = w C at h
              simp only [sub_self, mul_zero, add_zero] at h
              rw [H.E.symm C B] at h; linear_combination z E * h,
              map_mul, V.valuation.map_neg, hzE_v]
            apply lt_of_mul_lt_mul_right _ (inv_pos.mpr H.ap).le
            rw [mul_assoc, mul_inv_cancel₀ H.ap.ne', mul_one, one_mul]
            apply smallSum (inv_pos.mpr H.ap); intro p hp
            rw [map_mul, mval H.hv H.hm, one_mul]
            exact hfw_to_U_lt_ainv C hC_z hw_common_lt.2 p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1
          apply eq_of_sub_eq_zero; rw [← hrv_zero _ hlt.le hlt, ← hrv_m E, ← hrv_m B]
          simp only [rv₁, rv₂, rv₀, ruCE, ruBC, rv, ← map_pow, ← map_mul, ← map_add, ← map_sub]
          congr 1
        have r_energy : fC (aM : ℂ) * fC (bM : ℂ) * ruBC + fC (aM : ℂ) * fC (eM : ℂ) * ruBE +
            fC (bM : ℂ) * fC (eM : ℂ) * ruCE = fC (c : ℂ) := by
          have hlt : V.valuation (2 * (Cut.pair (m μ) u B C + Cut.pair (m μ) u B E + Cut.pair (m μ) u C E) -
              realK (2 * c)) < 1 := by
            rw [← hT_eq_exp, show sectionEnergy μ u ({B, C, E} : Finset I) ({B, C, E} : Finset I) - realK (2 * c) =
                -(sectionEnergy μ u U U + 2 * sectionEnergy μ u (U.erase E) ({B, C} : Finset I)) by
              linear_combination hsplit, V.valuation.map_neg]
            exact V.valuation.map_add_lt hU_en (by rw [map_mul, val_two H.hv, one_mul]; exact hcr_out_lt1)
          have h2 : fC (2 : ℂ) * (fC (aM : ℂ) * fC (bM : ℂ) * ruBC + fC (aM : ℂ) * fC (eM : ℂ) * ruBE +
              fC (bM : ℂ) * fC (eM : ℂ) * ruCE) = fC (2 : ℂ) * fC (c : ℂ) := by
            apply eq_of_sub_eq_zero
            have hfc : fC (2 : ℂ) * fC (c : ℂ) = fC ((2 * c : ℝ) : ℂ) := by
              rw [← map_mul]; congr 1; push_cast; rfl
            rw [hfc, ← hrv_zero _ hlt.le hlt, ← hrv_m B, ← hrv_m C, ← hrv_m E, ← hrv_realK (2 * c)]
            have hf2 : fC (2 : ℂ) = IsLocalRing.residue V ⟨2, (V.valuation_le_one_iff 2).mp (val_two H.hv).le⟩ := by
              change IsLocalRing.residue V ⟨constC 2, _⟩ = _; congr 1
            rw [hf2]
            simp only [ruBC, ruBE, ruCE, rv, Cut.pair, ← map_mul, ← map_add, ← map_sub]
            congr 1
          have hf2_ne : fC (2 : ℂ) ≠ 0 := fun e => by
            have : (2 : ℂ) = 0 := fC.injective (by simpa [map_ofNat, map_zero] using e)
            norm_num at this
          exact mul_left_cancel₀ hf2_ne h2
        have r_met_BE : ruBE ^ 2 * (rX * rv₁) = 1 := by
          have h1 : u B E ^ 2 * (((z B - z E) / z E) * ((w B - w E) * z E)) = 1 := by
            have : ((z B - z E) / z E) * ((w B - w E) * z E) = (z B - z E) * (w B - w E) := by field_simp
            rw [this]; simpa only [mul_assoc] using H.E.dist B E BE
          simp only [ruBE, rX, rv₁, rv, ← map_pow, ← map_mul, ← map_one (IsLocalRing.residue V)]
          congr 1; exact Subtype.ext h1
        have r_met_CE : ruCE ^ 2 * (rY * rv₂) = 1 := by
          have h1 : u C E ^ 2 * (((z C - z E) / z E) * ((w C - w E) * z E)) = 1 := by
            have : ((z C - z E) / z E) * ((w C - w E) * z E) = (z C - z E) * (w C - w E) := by field_simp
            rw [this]; simpa only [mul_assoc] using H.E.dist C E CE
          simp only [ruCE, rY, rv₂, rv, ← map_pow, ← map_mul, ← map_one (IsLocalRing.residue V)]
          congr 1; exact Subtype.ext h1
        have r_met_BC : ruBC ^ 2 * ((rX - rY) * (rv₁ - rv₂)) = 1 := by
          have h1 : u B C ^ 2 * ((((z B - z E) / z E) - ((z C - z E) / z E)) *
              (((w B - w E) * z E) - ((w C - w E) * z E))) = 1 := by
            have : (((z B - z E) / z E) - ((z C - z E) / z E)) *
                (((w B - w E) * z E) - ((w C - w E) * z E)) = (z B - z C) * (w B - w C) := by
              field_simp; ring
            rw [this]; simpa only [mul_assoc] using H.E.dist B C xy
          simp only [ruBC, rX, rY, rv₁, rv₂, rv, ← map_pow, ← map_mul, ← map_sub,
            ← map_one (IsLocalRing.residue V)]
          congr 1; exact Subtype.ext h1
        -- Specialize the finitely generated `ℂ`-subalgebra of `RF` to `ℂ` via Nullstellensatz!
        let : Algebra ℂ RF := fC.toAlgebra
        let genSet : Set RF := {rX, rY, rv₁, rv₂, rv₀, ruBE, ruCE, ruBC, rX⁻¹, rY⁻¹, rv₁⁻¹, rv₂⁻¹, (rX - rY)⁻¹}
        have hgenFin : genSet.Finite := by simp [genSet]
        let R := Algebra.adjoin ℂ genSet
        have : Algebra.FiniteType ℂ R := Algebra.FiniteType.adjoin_of_finite hgenFin
        obtain ⟨P, hP⟩ := Ideal.exists_maximal R
        let := Ideal.Quotient.field P
        have := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ P)
        let ψ := (IsAlgClosed.lift (M := ℂ) (R := ℂ) (S := R ⧸ P)).comp (Ideal.Quotient.mkₐ ℂ P)
        let el (x : RF) (hx : x ∈ genSet) : R := ⟨x, Algebra.subset_adjoin hx⟩
        let cX : ℂ := ψ (el rX (by simp [genSet]))
        let cY : ℂ := ψ (el rY (by simp [genSet]))
        let cv₁ : ℂ := ψ (el rv₁ (by simp [genSet]))
        let cv₂ : ℂ := ψ (el rv₂ (by simp [genSet]))
        let cv₀ : ℂ := ψ (el rv₀ (by simp [genSet]))
        let cuBE : ℂ := ψ (el ruBE (by simp [genSet]))
        let cuCE : ℂ := ψ (el ruCE (by simp [genSet]))
        let cuBC : ℂ := ψ (el ruBC (by simp [genSet]))
        have hψ_fC (z : ℂ) : ψ (algebraMap ℂ R z) = z := ψ.commutes z
        have hR_inj : Function.Injective R.val.toRingHom := fun _ _ h => Subtype.ext h
        have hnz_of (x : RF) (hx : x ∈ genSet) (hxi : x⁻¹ ∈ genSet) (hne : x ≠ 0) :
            ψ (el x hx) ≠ 0 := by
          have h1 : el x hx * el x⁻¹ hxi = 1 := hR_inj (by change x * x⁻¹ = 1; exact mul_inv_cancel₀ hne)
          have := congrArg ψ h1
          rw [map_mul, map_one] at this
          exact left_ne_zero_of_mul_eq_one this
        have hcX_ne : cX ≠ 0 := hnz_of rX (by simp [genSet]) (by simp [genSet]) hrX_ne
        have hcY_ne : cY ≠ 0 := hnz_of rY (by simp [genSet]) (by simp [genSet]) hrY_ne
        have hcv₁_ne : cv₁ ≠ 0 := hnz_of rv₁ (by simp [genSet]) (by simp [genSet]) hrv₁_ne
        have hcv₂_ne : cv₂ ≠ 0 := hnz_of rv₂ (by simp [genSet]) (by simp [genSet]) hrv₂_ne
        have hXY_ne : cX ≠ cY := sub_ne_zero.mp <| by
          have h1 : (el rX (by simp [genSet]) - el rY (by simp [genSet])) *
              el (rX - rY)⁻¹ (by simp [genSet]) = 1 :=
            hR_inj (by change (rX - rY) * (rX - rY)⁻¹ = 1; exact mul_inv_cancel₀ hrXY_ne)
          have := congrArg ψ h1
          rw [map_mul, map_sub, map_one] at this
          exact left_ne_zero_of_mul_eq_one this
        have hcent_c : (aM : ℂ) * cX + (bM : ℂ) * cY + (MM : ℂ) = 0 := by
          have h1 : algebraMap ℂ R (aM : ℂ) * el rX (by simp [genSet]) +
              algebraMap ℂ R (bM : ℂ) * el rY (by simp [genSet]) + algebraMap ℂ R (MM : ℂ) = 0 :=
            hR_inj (by change fC (aM : ℂ) * rX + fC (bM : ℂ) * rY + fC (MM : ℂ) = 0; exact r_cent)
          simpa only [map_add, map_mul, map_zero, hψ_fC] using congrArg ψ h1
        have hzrow_B : (eM : ℂ) * cuBE ^ 3 * cX + (bM : ℂ) * cuBC ^ 3 * (cX - cY) = cX + 1 := by
          have h1 : algebraMap ℂ R (eM : ℂ) * el ruBE (by simp [genSet]) ^ 3 * el rX (by simp [genSet]) +
              algebraMap ℂ R (bM : ℂ) * el ruBC (by simp [genSet]) ^ 3 *
                (el rX (by simp [genSet]) - el rY (by simp [genSet])) = el rX (by simp [genSet]) + 1 :=
            hR_inj (by change fC (eM : ℂ) * ruBE ^ 3 * rX + fC (bM : ℂ) * ruBC ^ 3 * (rX - rY) = rX + 1; exact r_zrow_B)
          simpa only [map_add, map_sub, map_mul, map_pow, map_one, hψ_fC] using congrArg ψ h1
        have hzrow_C : (eM : ℂ) * cuCE ^ 3 * cY + (aM : ℂ) * cuBC ^ 3 * (cY - cX) = cY + 1 := by
          have h1 : algebraMap ℂ R (eM : ℂ) * el ruCE (by simp [genSet]) ^ 3 * el rY (by simp [genSet]) +
              algebraMap ℂ R (aM : ℂ) * el ruBC (by simp [genSet]) ^ 3 *
                (el rY (by simp [genSet]) - el rX (by simp [genSet])) = el rY (by simp [genSet]) + 1 :=
            hR_inj (by change fC (eM : ℂ) * ruCE ^ 3 * rY + fC (aM : ℂ) * ruBC ^ 3 * (rY - rX) = rY + 1; exact r_zrow_C)
          simpa only [map_add, map_sub, map_mul, map_pow, map_one, hψ_fC] using congrArg ψ h1
        have hwrow_B : (eM : ℂ) * cuBE ^ 3 * cv₁ + (bM : ℂ) * cuBC ^ 3 * (cv₁ - cv₂) = cv₁ + cv₀ := by
          have h1 : algebraMap ℂ R (eM : ℂ) * el ruBE (by simp [genSet]) ^ 3 * el rv₁ (by simp [genSet]) +
              algebraMap ℂ R (bM : ℂ) * el ruBC (by simp [genSet]) ^ 3 *
                (el rv₁ (by simp [genSet]) - el rv₂ (by simp [genSet])) =
              el rv₁ (by simp [genSet]) + el rv₀ (by simp [genSet]) :=
            hR_inj (by change fC (eM : ℂ) * ruBE ^ 3 * rv₁ + fC (bM : ℂ) * ruBC ^ 3 * (rv₁ - rv₂) = rv₁ + rv₀; exact r_wrow_B)
          simpa only [map_add, map_sub, map_mul, map_pow, hψ_fC] using congrArg ψ h1
        have hwrow_C : (eM : ℂ) * cuCE ^ 3 * cv₂ + (aM : ℂ) * cuBC ^ 3 * (cv₂ - cv₁) = cv₂ + cv₀ := by
          have h1 : algebraMap ℂ R (eM : ℂ) * el ruCE (by simp [genSet]) ^ 3 * el rv₂ (by simp [genSet]) +
              algebraMap ℂ R (aM : ℂ) * el ruBC (by simp [genSet]) ^ 3 *
                (el rv₂ (by simp [genSet]) - el rv₁ (by simp [genSet])) =
              el rv₂ (by simp [genSet]) + el rv₀ (by simp [genSet]) :=
            hR_inj (by change fC (eM : ℂ) * ruCE ^ 3 * rv₂ + fC (aM : ℂ) * ruBC ^ 3 * (rv₂ - rv₁) = rv₂ + rv₀; exact r_wrow_C)
          simpa only [map_add, map_sub, map_mul, map_pow, hψ_fC] using congrArg ψ h1
        have henergy_c : (aM : ℂ) * (bM : ℂ) * cuBC + (aM : ℂ) * (eM : ℂ) * cuBE +
            (bM : ℂ) * (eM : ℂ) * cuCE = (c : ℂ) := by
          have h1 : algebraMap ℂ R (aM : ℂ) * algebraMap ℂ R (bM : ℂ) * el ruBC (by simp [genSet]) +
              algebraMap ℂ R (aM : ℂ) * algebraMap ℂ R (eM : ℂ) * el ruBE (by simp [genSet]) +
              algebraMap ℂ R (bM : ℂ) * algebraMap ℂ R (eM : ℂ) * el ruCE (by simp [genSet]) =
              algebraMap ℂ R (c : ℂ) :=
            hR_inj (by
              change fC (aM : ℂ) * fC (bM : ℂ) * ruBC + fC (aM : ℂ) * fC (eM : ℂ) * ruBE +
                fC (bM : ℂ) * fC (eM : ℂ) * ruCE = fC (c : ℂ); exact r_energy)
          simpa only [map_add, map_mul, hψ_fC] using congrArg ψ h1
        have hmet_BE : cuBE ^ 2 * (cX * cv₁) = 1 := by
          have h1 : el ruBE (by simp [genSet]) ^ 2 * (el rX (by simp [genSet]) * el rv₁ (by simp [genSet])) = 1 :=
            hR_inj (by change ruBE ^ 2 * (rX * rv₁) = 1; exact r_met_BE)
          simpa only [map_mul, map_pow, map_one] using congrArg ψ h1
        have hmet_CE : cuCE ^ 2 * (cY * cv₂) = 1 := by
          have h1 : el ruCE (by simp [genSet]) ^ 2 * (el rY (by simp [genSet]) * el rv₂ (by simp [genSet])) = 1 :=
            hR_inj (by change ruCE ^ 2 * (rY * rv₂) = 1; exact r_met_CE)
          simpa only [map_mul, map_pow, map_one] using congrArg ψ h1
        have hmet_BC : cuBC ^ 2 * ((cX - cY) * (cv₁ - cv₂)) = 1 := by
          have h1 : el ruBC (by simp [genSet]) ^ 2 *
              ((el rX (by simp [genSet]) - el rY (by simp [genSet])) *
               (el rv₁ (by simp [genSet]) - el rv₂ (by simp [genSet]))) = 1 :=
            hR_inj (by change ruBC ^ 2 * ((rX - rY) * (rv₁ - rv₂)) = 1; exact r_met_BC)
          simpa only [map_sub, map_mul, map_pow, map_one] using congrArg ψ h1
        -- Split on linear independence of `(cX, cY)` and `(cv₁, cv₂)`!
        by_cases hind : cX * cv₂ ≠ cY * cv₁
        · -- INDEPENDENT: `(T - 1)` has rank ≤ 1 with range `ℂ·(1, 1)`, so `eM * cuBE^3 = eM * cuCE^3 = L / M`, `cuBC^3 = 1 / M`!
          have hdet : ((eM : ℂ) * cuBE ^ 3 + (bM : ℂ) * cuBC ^ 3 - 1) *
              ((eM : ℂ) * cuCE ^ 3 + (aM : ℂ) * cuBC ^ 3 - 1) -
              ((bM : ℂ) * cuBC ^ 3) * ((aM : ℂ) * cuBC ^ 3) = 0 := by
            let α := (eM : ℂ) * cuBE ^ 3 + (bM : ℂ) * cuBC ^ 3 - 1
            let β := -((bM : ℂ) * cuBC ^ 3)
            let γ := -((aM : ℂ) * cuBC ^ 3)
            let δ' := (eM : ℂ) * cuCE ^ 3 + (aM : ℂ) * cuBC ^ 3 - 1
            have eq1 : α * cX + β * cY = 1 := by linear_combination hzrow_B
            have eq2 : γ * cX + δ' * cY = 1 := by linear_combination hzrow_C
            have eq3 : α * cv₁ + β * cv₂ = cv₀ := by linear_combination hwrow_B
            have eq4 : γ * cv₁ + δ' * cv₂ = cv₀ := by linear_combination hwrow_C
            have hker1 : α * (cv₁ - cv₀ * cX) + β * (cv₂ - cv₀ * cY) = 0 := by
              linear_combination eq3 - cv₀ * eq1
            have hker2 : γ * (cv₁ - cv₀ * cX) + δ' * (cv₂ - cv₀ * cY) = 0 := by
              linear_combination eq4 - cv₀ * eq2
            have hnz : cv₁ - cv₀ * cX ≠ 0 ∨ cv₂ - cv₀ * cY ≠ 0 := by
              by_contra! h0
              exact hind (by linear_combination cX * h0.2 - cY * h0.1)
            rcases hnz with h1 | h2
            · have := (α * δ' - β * γ) * (cv₁ - cv₀ * cX)
              have h0 : (α * δ' - β * γ) * (cv₁ - cv₀ * cX) = 0 := by
                linear_combination δ' * hker1 - β * hker2
              linear_combination (mul_eq_zero.mp h0).resolve_right h1
            · have h0 : (α * δ' - β * γ) * (cv₂ - cv₀ * cY) = 0 := by
                linear_combination α * hker2 - γ * hker1
              linear_combination (mul_eq_zero.mp h0).resolve_right h2
          -- Since `S (cX, cY) = (1, 1)` and `det S = 0`, `S (1, 0)` and `S (0, 1)` have equal entries!
          have heq_row : (eM : ℂ) * cuBE ^ 3 = (eM : ℂ) * cuCE ^ 3 := by
            let α := (eM : ℂ) * cuBE ^ 3 + (bM : ℂ) * cuBC ^ 3 - 1
            let β := -((bM : ℂ) * cuBC ^ 3)
            let γ := -((aM : ℂ) * cuBC ^ 3)
            let δ' := (eM : ℂ) * cuCE ^ 3 + (aM : ℂ) * cuBC ^ 3 - 1
            have eq1 : α * cX + β * cY = 1 := by linear_combination hzrow_B
            have eq2 : γ * cX + δ' * cY = 1 := by linear_combination hzrow_C
            have hdet' : α * δ' - β * γ = 0 := by linear_combination hdet
            have hdb : δ' - β = 0 := by linear_combination -(δ' * eq1 - β * eq2 - cX * hdet')
            have hag : α - γ = 0 := by linear_combination -(α * eq2 - γ * eq1 - cY * hdet')
            linear_combination hag - hdb
          have hlam_sum : (eM : ℂ) * cuBE ^ 3 + ((aM : ℂ) + (bM : ℂ)) * cuBC ^ 3 = 1 := by
            let α := (eM : ℂ) * cuBE ^ 3 + (bM : ℂ) * cuBC ^ 3 - 1
            let β := -((bM : ℂ) * cuBC ^ 3)
            let γ := -((aM : ℂ) * cuBC ^ 3)
            let δ' := (eM : ℂ) * cuCE ^ 3 + (aM : ℂ) * cuBC ^ 3 - 1
            have eq1 : α * cX + β * cY = 1 := by linear_combination hzrow_B
            have eq2 : γ * cX + δ' * cY = 1 := by linear_combination hzrow_C
            have hdet' : α * δ' - β * γ = 0 := by linear_combination hdet
            have hag : α - γ = 0 := by linear_combination -(α * eq2 - γ * eq1 - cY * hdet')
            linear_combination hag
          have hlam_val : (eM : ℂ) * cuBE ^ 3 = ((L_mass / MM : ℝ) : ℂ) := by
            have hMM_ne : (MM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
            have h1 : ((eM : ℂ) * cuBE ^ 3 - 1) * ((aM : ℂ) * cX + (bM : ℂ) * cY) = (aM : ℂ) + (bM : ℂ) := by
              linear_combination (aM : ℂ) * hzrow_B + (bM : ℂ) * hzrow_C +
                (bM : ℂ) * cY * heq_row
            have h2 : (aM : ℂ) * cX + (bM : ℂ) * cY = -(MM : ℂ) := by linear_combination hcent_c
            rw [h2] at h1
            have hL_c : (L_mass : ℂ) = (MM : ℂ) - (aM : ℂ) - (bM : ℂ) := by
              exact_mod_cast (show L_mass = MM - aM - bM by linarith)
            push_cast; field_simp; linear_combination -h1 - hL_c
          have hbc_val : cuBC ^ 3 = ((1 / MM : ℝ) : ℂ) := by
            have hMM_ne : (MM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
            have hab_ne : (aM : ℂ) + (bM : ℂ) ≠ 0 := by
              exact_mod_cast (add_pos haM_pos hbM_pos).ne'
            have hL_c : (L_mass : ℂ) = (MM : ℂ) - (aM : ℂ) - (bM : ℂ) := by
              exact_mod_cast (show L_mass = MM - aM - bM by linarith)
            have h1 : ((aM : ℂ) + (bM : ℂ)) * cuBC ^ 3 = ((aM : ℂ) + (bM : ℂ)) / (MM : ℂ) := by
              rw [hlam_val] at hlam_sum
              push_cast at hlam_sum
              have h2 : (L_mass : ℂ) + ((aM : ℂ) + (bM : ℂ)) * cuBC ^ 3 * (MM : ℂ) = (MM : ℂ) := by
                have := congrArg (· * (MM : ℂ)) hlam_sum
                rw [add_mul, div_mul_cancel₀ _ hMM_ne, one_mul] at this
                exact this
              rw [eq_div_iff hMM_ne]
              linear_combination h2 - hL_c
            push_cast
            exact mul_left_cancel₀ hab_ne (by simpa only [mul_one_div] using h1)
          have hc_le : c ≤ aM * eM * ‖cuBE‖ + bM * eM * ‖cuCE‖ + aM * bM * ‖cuBC‖ := by
            have h := congrArg (‖·‖) henergy_c
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h
            calc c = ‖(aM : ℂ) * (bM : ℂ) * cuBC + (aM : ℂ) * (eM : ℂ) * cuBE +
                    (bM : ℂ) * (eM : ℂ) * cuCE‖ := h.symm
              _ ≤ ‖(aM : ℂ) * (bM : ℂ) * cuBC + (aM : ℂ) * (eM : ℂ) * cuBE‖ +
                    ‖(bM : ℂ) * (eM : ℂ) * cuCE‖ := norm_add_le _ _
              _ ≤ (‖(aM : ℂ) * (bM : ℂ) * cuBC‖ + ‖(aM : ℂ) * (eM : ℂ) * cuBE‖) +
                    ‖(bM : ℂ) * (eM : ℂ) * cuCE‖ := by gcongr; exact norm_add_le _ _
              _ = aM * eM * ‖cuBE‖ + bM * eM * ‖cuCE‖ + aM * bM * ‖cuBC‖ := by
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_pos haM_pos, abs_of_pos hbM_pos, abs_of_pos heM_pos]; ring
          have hMM_pos : 0 < MM := hM_pos
          have hnBE : ‖cuBE‖ ^ 3 ≤ L_mass / ((5 + μ) * eM) := by
            have h := congrArg (‖·‖) hlam_val
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos heM_pos, abs_of_pos (div_pos hL_pos hMM_pos)] at h
            have heq : ‖cuBE‖ ^ 3 = L_mass / ((5 + μ) * eM) := by
              rw [show (5 + μ) * eM = MM * eM by rfl, ← div_div, ← h,
                mul_div_cancel_left₀ _ heM_pos.ne']
            exact heq.le
          have hnCE : ‖cuCE‖ ^ 3 ≤ L_mass / ((5 + μ) * eM) := by
            have h := congrArg (‖·‖) (heq_row.symm.trans hlam_val)
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos heM_pos, abs_of_pos (div_pos hL_pos hMM_pos)] at h
            have heq : ‖cuCE‖ ^ 3 = L_mass / ((5 + μ) * eM) := by
              rw [show (5 + μ) * eM = MM * eM by rfl, ← div_div, ← h,
                mul_div_cancel_left₀ _ heM_pos.ne']
            exact heq.le
          have hnBC : ‖cuBC‖ ^ 3 ≤ 1 / (aM + bM) := by
            have h := congrArg (‖·‖) hbc_val
            simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos hMM_pos)] at h
            rw [h]
            exact div_le_div_of_nonneg_left zero_le_one (add_pos haM_pos hbM_pos)
              (by change mass μ B + mass μ C ≤ 5 + μ; linarith)
          have hms := mass_split_two (μ := μ) xy BE CE
          rw [← hL_eq] at hms
          exact (triple_link_real_bound hm hc strict hML hms
            (norm_nonneg cuBE) (norm_nonneg cuCE) (norm_nonneg cuBC) hnBE hnCE hnBC).not_ge hc_le
        · -- DEPENDENT: `cv₁ = k * cX`, `cv₂ = k * cY` with `k ≠ 0`; lift to `heavy_projection_impossible`!
          push Not at hind
          let k : ℂ := cv₁ / cX
          have hk_ne : k ≠ 0 := div_ne_zero hcv₁_ne hcX_ne
          have hcv₁_eq : cv₁ = k * cX := (div_mul_cancel₀ cv₁ hcX_ne).symm
          have hcv₂_eq : cv₂ = k * cY := by
            dsimp only [k]; field_simp [hcX_ne]; linear_combination hind
          obtain ⟨sqk, hsqk⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
          -- Metric relations in `ℂ` are already proved as `hmet_BE`, `hmet_CE`, `hmet_BC`.
          let ξ : Fin 3 → ℂ := ![sqk * (cX + 1), sqk * (cY + 1), sqk]
          let uu : Fin 3 → Fin 3 → ℂ := fun p q =>
            match p, q with
            | 0, 1 => cuBC | 1, 0 => cuBC
            | 0, 2 => cuBE | 2, 0 => cuBE
            | 1, 2 => cuCE | 2, 1 => cuCE
            | _, _ => 0
          have hmean_ξ : (aM : ℂ) * ξ 0 + (bM : ℂ) * ξ 1 + (L_mass : ℂ) * ξ 2 = 0 := by
            simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hL_c : (L_mass : ℂ) = (MM : ℂ) - (aM : ℂ) - (bM : ℂ) := by
              exact_mod_cast (show L_mass = MM - aM - bM by linarith)
            linear_combination sqk * hcent_c + sqk * hL_c
          have hmet_ξ (p q : Fin 3) (pq : p ≠ q) : uu p q ^ 2 * (ξ p - ξ q) ^ 2 = 1 := by
            fin_cases p <;> fin_cases q
            · exact (pq rfl).elim
            · change cuBC ^ 2 * (sqk * (cX + 1) - sqk * (cY + 1)) ^ 2 = 1
              rw [hcv₁_eq, hcv₂_eq] at hmet_BC
              linear_combination hmet_BC + cuBC ^ 2 * (cX - cY) ^ 2 * hsqk
            · change cuBE ^ 2 * (sqk * (cX + 1) - sqk) ^ 2 = 1
              rw [hcv₁_eq] at hmet_BE
              linear_combination hmet_BE + cuBE ^ 2 * cX ^ 2 * hsqk
            · change cuBC ^ 2 * (sqk * (cY + 1) - sqk * (cX + 1)) ^ 2 = 1
              rw [hcv₁_eq, hcv₂_eq] at hmet_BC
              linear_combination hmet_BC + cuBC ^ 2 * (cX - cY) ^ 2 * hsqk
            · exact (pq rfl).elim
            · change cuCE ^ 2 * (sqk * (cY + 1) - sqk) ^ 2 = 1
              rw [hcv₂_eq] at hmet_CE
              linear_combination hmet_CE + cuCE ^ 2 * cY ^ 2 * hsqk
            · change cuBE ^ 2 * (sqk - sqk * (cX + 1)) ^ 2 = 1
              rw [hcv₁_eq] at hmet_BE
              linear_combination hmet_BE + cuBE ^ 2 * cX ^ 2 * hsqk
            · change cuCE ^ 2 * (sqk - sqk * (cY + 1)) ^ 2 = 1
              rw [hcv₂_eq] at hmet_CE
              linear_combination hmet_CE + cuCE ^ 2 * cY ^ 2 * hsqk
            · exact (pq rfl).elim
          have hrow_ξ (p : Fin 3) :
              (![aM, bM, L_mass] p : ℂ) * ξ p =
                ∑ q ∈ Finset.univ.erase p,
                  (![aM, bM, eM] p * ![aM, bM, eM] q : ℂ) * uu p q ^ 3 * (ξ p - ξ q) := by
            fin_cases p
            · change (aM : ℂ) * ξ 0 = ∑ q ∈ Finset.univ.erase (0 : Fin 3),
                (![aM, bM, eM] 0 * ![aM, bM, eM] q : ℂ) * uu 0 q ^ 3 * (ξ 0 - ξ q)
              rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide)]
              simp only [ξ, uu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              linear_combination -(aM : ℂ) * sqk * hzrow_B
            · change (bM : ℂ) * ξ 1 = ∑ q ∈ Finset.univ.erase (1 : Fin 3),
                (![aM, bM, eM] 1 * ![aM, bM, eM] q : ℂ) * uu 1 q ^ 3 * (ξ 1 - ξ q)
              rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.sum_pair (by decide)]
              simp only [ξ, uu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              linear_combination -(bM : ℂ) * sqk * hzrow_C
            · change (L_mass : ℂ) * ξ 2 = ∑ q ∈ Finset.univ.erase (2 : Fin 3),
                (![aM, bM, eM] 2 * ![aM, bM, eM] q : ℂ) * uu 2 q ^ 3 * (ξ 2 - ξ q)
              rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.sum_pair (by decide)]
              have hmξ := hmean_ξ
              simp only [ξ, uu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmξ ⊢
              linear_combination hmξ + (aM : ℂ) * sqk * hzrow_B + (bM : ℂ) * sqk * hzrow_C
          have hsq_ξ : (aM : ℂ) * ξ 0 ^ 2 + (bM : ℂ) * ξ 1 ^ 2 + (L_mass : ℂ) * ξ 2 ^ 2 = (c : ℂ) := by
            have r0 := hrow_ξ 0; have r1 := hrow_ξ 1; have r2 := hrow_ξ 2
            rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide)] at r0
            rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.sum_pair (by decide)] at r1
            rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.sum_pair (by decide)] at r2
            simp only [uu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r0 r1 r2
            have m01 := hmet_ξ 0 1 (by decide)
            have m02 := hmet_ξ 0 2 (by decide)
            have m12 := hmet_ξ 1 2 (by decide)
            simp only [uu] at m01 m02 m12
            linear_combination ξ 0 * r0 + ξ 1 * r1 + ξ 2 * r2 +
              (aM : ℂ) * (bM : ℂ) * cuBC * m01 + (aM : ℂ) * (eM : ℂ) * cuBE * m02 +
              (bM : ℂ) * (eM : ℂ) * cuCE * m12 + henergy_c
          have hms := mass_split_two (μ := μ) xy BE CE
          rw [← hL_eq] at hms
          exact heavy_projection_impossible hm hc strict aM bM eM L_mass hms
            ξ uu hmean_ξ hsq_ξ hmet_ξ (fun p q => by fin_cases p <;> fin_cases q <;> rfl) hrow_ξ

/-- Backwards-compatible specialization of `large_active_group_impossible_ge_one` for `1 < μ`. -/
theorem large_active_group_impossible
    (hm : 1 < μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (H : Window μ c u z w V a b)
    (G₁ : Global V z a) (G₂ : Global V w b)
    {D : V.ValueGroup} (D_ge : a * b ≤ D)
    {U : Finset I} (hU4 : 4 ≤ U.card)
    {r₀ : I} (hr₀ : r₀ ∈ U)
    (hz_close : ∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹)
    (hw_sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b)
    (hU_top : ∀ p ∈ U, V.valuation (z p) = a)
    (hU_z_fib : ∀ q ∉ U, V.valuation (z q - z r₀) < a →
      (D ^ 2 * b)⁻¹ < V.valuation (z q - z r₀)) :
    False :=
  large_active_group_impossible_ge_one hm.le hc strict H G₁ G₂ D_ge hU4 hr₀ hz_close hw_sep hU_top hU_z_fib

end
end Six.Radial
#print axioms Six.Radial.large_active_group_impossible_ge_one
#print axioms Six.Radial.large_active_group_impossible

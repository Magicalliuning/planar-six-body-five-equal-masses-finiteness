import TripleMass
/-! Internal potential energy control for the non-global four-label box
S = box V z w a b with Sᶜ = {e₁, e₂}, V(z l) < a, and V(z s) = a on S \ {l}.
Covers both disjuncts of `singleton_low_triple_vanishes`:
- When V(u e₁ e₂) = V(u e₁ l) = V(u e₂ l) = d > 1, proves V(z e₁), V(z e₂), V(z l) < b⁻¹
  and then V(sectionEnergy S S) < 1 (contradicting V(realK (2 * c)) = 1).
- When V(u e₁ e₂), V(u e₁ l), V(u e₂ l) ≤ 1, either yields a direct contradiction
  (when b⁻¹ ≤ V(z l)) or proves V(sectionEnergy S S) < 1 (feeding into
  `outer_triple_impossible`). -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S : Finset I} {i j k l : I} {a b d δ : V.ValueGroup}

private lemma force_z_mul_w (E : Equations μ c u z w) (ij : i ≠ j) :
    V.valuation (force u z i j) * V.valuation (w i - w j) = V.valuation (u i j) := by
  have m := Cancellation.metric E V ij
  rw [force, map_mul, map_pow, pow_succ' (V.valuation (u i j)) 2]
  calc
    V.valuation (u i j) * V.valuation (u i j) ^ 2 * V.valuation (z i - z j) *
        V.valuation (w i - w j)
        = V.valuation (u i j) * (V.valuation (u i j) ^ 2 * V.valuation (z i - z j) *
            V.valuation (w i - w j)) := by ac_rfl
    _ = V.valuation (u i j) := by rw [m, mul_one]

private lemma force_sq_val (E : Equations μ c u z w) (ij : i ≠ j) :
    V.valuation (force u z i j) ^ 2 *
      (V.valuation (z i - z j) * V.valuation (w i - w j) ^ 3) = 1 := by
  have m := Cancellation.metric E V ij
  rw [force, map_mul, map_pow, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul]
  have e : (V.valuation (u i j) ^ 2) ^ 3 * V.valuation (z i - z j) ^ 2 *
      (V.valuation (z i - z j) * V.valuation (w i - w j) ^ 3) =
      (V.valuation (u i j) ^ 2 * V.valuation (z i - z j) * V.valuation (w i - w j)) ^ 3 := by
    simp only [mul_pow, ← pow_mul, pow_succ]
    ac_rfl
  rw [e, m, one_pow]

private lemma close_pair_w_gt (E : Equations μ c u z w)
    (ij : i ≠ j) (ik : i ≠ k)
    (dz_lt : V.valuation (z i - z j) < a) (dz_eq : V.valuation (z i - z k) = a)
    (dw_eq : V.valuation (w i - w j) = V.valuation (w i - w k)) :
    V.valuation (force u w i k) < V.valuation (force u w i j) := by
  have sq1 := force_sq_val (V := V) E.swap ij
  have sq2 := force_sq_val (V := V) E.swap ik
  rw [dw_eq] at sq1
  rw [dz_eq] at sq2
  have dwp : 0 < V.valuation (w i - w k) := Cancellation.gap_pos E.swap V ik
  have fk_pos : 0 < V.valuation (force u w i k) := by
    apply pos_of_ne_zero
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at sq2
    exact zero_ne_one sq2
  have dlt : V.valuation (w i - w k) * V.valuation (z i - z j) ^ 3 <
      V.valuation (w i - w k) * a ^ 3 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ dz_lt zero_le (by decide : 3 ≠ 0)) dwp
  by_contra! le
  have h3 : V.valuation (force u w i j) ^ 2 *
      (V.valuation (w i - w k) * V.valuation (z i - z j) ^ 3) ≤
      V.valuation (force u w i k) ^ 2 *
      (V.valuation (w i - w k) * V.valuation (z i - z j) ^ 3) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le
  have h4 : V.valuation (force u w i k) ^ 2 *
      (V.valuation (w i - w k) * V.valuation (z i - z j) ^ 3) <
      V.valuation (force u w i k) ^ 2 * (V.valuation (w i - w k) * a ^ 3) :=
    mul_lt_mul_of_pos_left dlt (pow_pos fk_pos 2)
  rw [sq1] at h3
  rw [sq2] at h4
  exact (h3.trans_lt h4).false

private lemma internal_no_solo (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {S : Finset I} (hj : j ∈ S)
    (hnet : V.valuation (z i - outsideForce μ u z S i) < V.valuation (force u z i j))
    (hlow : ∀ t ∈ S, t ≠ i → t ≠ j → V.valuation (force u z i t) < V.valuation (force u z i j)) :
    False := by
  have bp : 0 < V.valuation (force u z i j) := lt_of_le_of_lt zero_le hnet
  have hid := cut_identity E S i
  rw [← Finset.sum_erase_add _ _ hj] at hid
  have sm : V.valuation (∑ t ∈ S.erase j, m μ t * force u z i t) < V.valuation (force u z i j) := by
    apply smallSum bp; intro t ht
    rw [map_mul, mval hv hm, one_mul]
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact bp
    · exact hlow t (Finset.mem_of_mem_erase ht) ti (Finset.mem_erase.mp ht).1
  have lhs := V.valuation.map_sub_lt hnet sm
  rw [show (z i - outsideForce μ u z S i) - ∑ t ∈ S.erase j, m μ t * force u z i t =
      m μ j * force u z i j by linear_combination -hid,
    map_mul, mval hv hm, one_mul] at lhs
  exact lt_irrefl _ lhs

private lemma internal_exists_big (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {S : Finset I} {M : V.ValueGroup} (Mp : 0 < M)
    (hnet : M ≤ V.valuation (z i - outsideForce μ u z S i)) :
    ∃ j ∈ S, j ≠ i ∧ M ≤ V.valuation (force u z i j) := by
  by_contra! none
  have hid := cut_identity E S i
  have sm : V.valuation (∑ t ∈ S, m μ t * force u z i t) < M := by
    apply smallSum Mp; intro t ht
    rw [map_mul, mval hv hm, one_mul]
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact Mp
    · exact none t ht ti
  rw [eq_sub_of_add_eq hid] at sm
  exact sm.not_ge hnet

private lemma internal_two_balance (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {S : Finset I} {M : V.ValueGroup} (hj : j ∈ S) (hk : k ∈ S) (jk : j ≠ k)
    (hnet : V.valuation (z i - outsideForce μ u z S i) < M)
    (hpeak : V.valuation (force u z i j) = M)
    (hlow : ∀ t ∈ S, t ≠ i → t ≠ j → t ≠ k → V.valuation (force u z i t) < M) :
    V.valuation (force u z i k) = M := by
  have Mp : 0 < M := lt_of_le_of_lt zero_le hnet
  have hid := cut_identity E S i
  rw [← Finset.sum_erase_add _ _ hj,
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨jk.symm, hk⟩)] at hid
  have sm : V.valuation (∑ t ∈ (S.erase j).erase k, m μ t * force u z i t) < M := by
    apply smallSum Mp; intro t ht
    rw [map_mul, mval hv hm, one_mul]
    have tk : t ≠ k := (Finset.mem_erase.mp ht).1
    have tmem := Finset.mem_erase.mp (Finset.mem_erase.mp ht).2
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact Mp
    · exact hlow t tmem.2 ti tmem.1 tk
  have fj : V.valuation (m μ j * force u z i j) = M := by
    rw [map_mul, mval hv hm, one_mul, hpeak]
  have eq : m μ k * force u z i k =
      ((z i - outsideForce μ u z S i) - ∑ t ∈ (S.erase j).erase k, m μ t * force u z i t) -
      m μ j * force u z i j := by linear_combination hid
  have fv := congrArg V.valuation eq
  rw [V.valuation.map_sub_eq_of_lt_right ((V.valuation.map_sub_lt hnet sm).trans_eq fj.symm),
    fj, map_mul, mval hv hm, one_mul] at fv
  exact fv

private lemma internal_pair_cancel (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {S : Finset I} {M : V.ValueGroup} (hj : j ∈ S) (hk : k ∈ S) (jk : j ≠ k)
    (hnet : V.valuation (z i - outsideForce μ u z S i) < M)
    (hlow : ∀ t ∈ S, t ≠ i → t ≠ j → t ≠ k → V.valuation (force u z i t) < M) :
    V.valuation (m μ j * force u z i j + m μ k * force u z i k) < M := by
  have Mp : 0 < M := lt_of_le_of_lt zero_le hnet
  have hid := cut_identity E S i
  rw [← Finset.sum_erase_add _ _ hj,
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨jk.symm, hk⟩)] at hid
  have sm : V.valuation (∑ t ∈ (S.erase j).erase k, m μ t * force u z i t) < M := by
    apply smallSum Mp; intro t ht
    rw [map_mul, mval hv hm, one_mul]
    have tk : t ≠ k := (Finset.mem_erase.mp ht).1
    have tmem := Finset.mem_erase.mp (Finset.mem_erase.mp ht).2
    by_cases ti : t = i
    · rw [ti, force, sub_self, mul_zero, map_zero]; exact Mp
    · exact hlow t tmem.2 ti tmem.1 tk
  rw [show m μ j * force u z i j + m μ k * force u z i k =
      (z i - outsideForce μ u z S i) - ∑ t ∈ (S.erase j).erase k, m μ t * force u z i t by
        linear_combination hid]
  exact V.valuation.map_sub_lt hnet sm

private lemma inv_eq_of_metric (E : Equations μ c u z w) (ij : i ≠ j)
    (dz : V.valuation (z i - z j) = a) (dw : V.valuation (w i - w j) = δ)
    (hm : d ^ 2 * a * δ = 1) (ap : 0 < a) (δp : 0 < δ) :
    V.valuation (u i j) = d := by
  have m := Cancellation.metric E V ij
  rw [dz, dw] at m
  have e : V.valuation (u i j) ^ 2 = d ^ 2 :=
    mul_right_cancel₀ (mul_pos ap δp).ne' (by rw [← mul_assoc, ← mul_assoc]; exact m.trans hm.symm)
  exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp e

private lemma inv_ge_of_metric (E : Equations μ c u z w) (ij : i ≠ j)
    (dz : V.valuation (z i - z j) = a) (dw : V.valuation (w i - w j) ≤ δ)
    (hm : d ^ 2 * a * δ = 1) (ap : 0 < a) (δp : 0 < δ) :
    d ≤ V.valuation (u i j) := by
  have m := Cancellation.metric E V ij
  rw [dz] at m
  by_contra! lt
  have hlt : V.valuation (u i j) ^ 2 * a * V.valuation (w i - w j) < d ^ 2 * a * δ :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (by decide : 2 ≠ 0)) ap)
      dw zero_le δp
  rw [m, hm] at hlt
  exact lt_irrefl _ hlt

private lemma inv_lt_of_metric (E : Equations μ c u z w) (ij : i ≠ j)
    (dz : V.valuation (z i - z j) = a) (dw : δ < V.valuation (w i - w j))
    (hm : d ^ 2 * a * δ = 1) (ap : 0 < a) (dp : 0 < d) :
    V.valuation (u i j) < d := by
  have m := Cancellation.metric E V ij
  rw [dz] at m
  by_contra! ge
  have hlt : d ^ 2 * a * δ < V.valuation (u i j) ^ 2 * a * V.valuation (w i - w j) :=
    (mul_lt_mul_of_pos_left dw (mul_pos (pow_pos dp 2) ap)).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le ge 2) ap.le) zero_le)
  rw [m, hm] at hlt
  exact lt_irrefl _ hlt

private lemma dw_eq_of_metric (E : Equations μ c u z w) (ij : i ≠ j)
    (dz : V.valuation (z i - z j) = a) (du : V.valuation (u i j) = d)
    (hm : d ^ 2 * a * δ = 1) (ap : 0 < a) (dp : 0 < d) :
    V.valuation (w i - w j) = δ := by
  have m := Cancellation.metric E V ij
  rw [dz, du] at m
  exact mul_left_cancel₀ (mul_pos (pow_pos dp 2) ap).ne' (m.trans hm.symm)

private lemma four_ball_sum_small_forces_far (hm : 0 < μ) (hv : underC V) (_bp : 0 < b)
    {p q r s : I} (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (hbd : ∀ t ∈ ({p, q, r, s} : Finset I), V.valuation (w t) ≤ b)
    (hmax : ∃ t ∈ ({p, q, r, s} : Finset I), V.valuation (w t) = b)
    (wq : V.valuation (w q - w p) < b) (wr : V.valuation (w r - w p) < b)
    (hsum : V.valuation (∑ t ∈ ({p, q, r, s} : Finset I), m μ t * w t) < b) :
    V.valuation (w p) = b ∧ V.valuation (w q) = b ∧ V.valuation (w r) = b ∧
      V.valuation (w s) = b ∧ V.valuation (w s - w p) = b := by
  have hsum_exp : m μ p * w p + m μ q * w q + m μ r * w r + m μ s * w s =
      ∑ t ∈ ({p, q, r, s} : Finset I), m μ t * w t := by
    rw [Finset.sum_insert (by simp [pq, pr, ps]),
      Finset.sum_insert (by simp [qr, qs]), Finset.sum_pair rs]
    ring
  rw [← hsum_exp] at hsum
  have wp : V.valuation (w p) = b := by
    apply (hbd p (by simp)).antisymm
    by_contra! wp_lt
    have wq_lt : V.valuation (w q) < b := by
      rw [show w q = (w q - w p) + w p by ring]; exact V.valuation.map_add_lt wq wp_lt
    have wr_lt : V.valuation (w r) < b := by
      rw [show w r = (w r - w p) + w p by ring]; exact V.valuation.map_add_lt wr wp_lt
    have ws_eq : V.valuation (w s) = b := by
      obtain ⟨t, ht, htb⟩ := hmax
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (wp_lt.ne htb).elim
      · exact (wq_lt.ne htb).elim
      · exact (wr_lt.ne htb).elim
      · exact htb
    have h3 : V.valuation (m μ p * w p + m μ q * w q + m μ r * w r) < b :=
      V.valuation.map_add_lt
        (V.valuation.map_add_lt
          (by rw [map_mul, mval hv hm, one_mul]; exact wp_lt)
          (by rw [map_mul, mval hv hm, one_mul]; exact wq_lt))
        (by rw [map_mul, mval hv hm, one_mul]; exact wr_lt)
    have h4 := V.valuation.map_sub_lt hsum h3
    rw [add_sub_cancel_left, map_mul, mval hv hm, one_mul, ws_eq] at h4
    exact lt_irrefl _ h4
  have wq_eq : V.valuation (w q) = b := fibre_value wp (fibre_iff.mpr wq)
  have wr_eq : V.valuation (w r) = b := fibre_value wp (fibre_iff.mpr wr)
  have hdiff3 : V.valuation (m μ q * (w q - w p) + m μ r * (w r - w p)) < b :=
    V.valuation.map_add_lt
      (by rw [map_mul, mval hv hm, one_mul]; exact wq)
      (by rw [map_mul, mval hv hm, one_mul]; exact wr)
  have hpair_lt : V.valuation ((m μ p + m μ q + m μ r) * w p + m μ s * w s) < b := by
    have := V.valuation.map_sub_lt hsum hdiff3
    convert this using 2; ring
  have m3_u : V.valuation (m μ p + m μ q + m μ r) = 1 := by
    have := mass_unit (S := {p, q, r}) hm hv (by simp)
    rw [Finset.sum_insert (by simp [pq, pr]), Finset.sum_pair qr] at this
    rwa [← add_assoc] at this
  have m3p : V.valuation ((m μ p + m μ q + m μ r) * w p) = b := by
    rw [map_mul, m3_u, one_mul, wp]
  have ws_eq : V.valuation (w s) = b := by
    have h := V.valuation.map_sub_eq_of_lt_right (hpair_lt.trans_eq m3p.symm)
    rw [add_sub_cancel_left, m3p, map_mul, mval hv hm, one_mul] at h
    exact h
  have m4_u : V.valuation (m μ p + m μ q + m μ r + m μ s) = 1 := by
    have := mass_unit (S := {p, q, r, s}) hm hv (by simp)
    rw [Finset.sum_insert (by simp [pq, pr, ps]),
      Finset.sum_insert (by simp [qr, qs]), Finset.sum_pair rs] at this
    convert this using 2; ring
  have m4p : V.valuation ((m μ p + m μ q + m μ r + m μ s) * w p) = b := by
    rw [map_mul, m4_u, one_mul, wp]
  have gap : V.valuation (w s - w p) = b := by
    have h := V.valuation.map_sub_eq_of_lt_left (hpair_lt.trans_eq m4p.symm)
    rw [m4p, show (m μ p + m μ q + m μ r + m μ s) * w p -
        ((m μ p + m μ q + m μ r) * w p + m μ s * w s) = m μ s * (w p - w s) by ring,
      map_mul, mval hv hm, one_mul, V.valuation.map_sub_swap] at h
    exact h
  exact ⟨wp, wq_eq, wr_eq, ws_eq, gap⟩

/-- Zero-force triple lemma: if three labels share inverse scale `d`, `z`-gap `a`,
and `w`-gap `δ`, and their pairwise internal forces cancel below `d^3 * a` and
`d^3 * δ` at two vertices, then `μ = 1/4`, label `5` belongs to the triple, and
its `z`-coordinate is the leading midpoint of the other two. -/
private lemma zero_force_triple_midpoint (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (ap : 0 < a) (dp : 0 < d) (δp : 0 < δ)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (uij : V.valuation (u i j) = d) (uik : V.valuation (u i k) = d) (ujk : V.valuation (u j k) = d)
    (zij : V.valuation (z i - z j) = a) (zik : V.valuation (z i - z k) = a)
    (zjk : V.valuation (z j - z k) = a)
    (wij : V.valuation (w i - w j) = δ) (_wik : V.valuation (w i - w k) = δ)
    (_wjk : V.valuation (w j - w k) = δ)
    (fzi : V.valuation (m μ j * force u z i j + m μ k * force u z i k) < d ^ 3 * a)
    (fzj : V.valuation (m μ i * force u z j i + m μ k * force u z j k) < d ^ 3 * a)
    (fwi : V.valuation (m μ j * force u w i j + m μ k * force u w i k) < d ^ 3 * δ) :
    (mass μ i = 1 ∧ mass μ j = 1 ∧ mass μ k = 1 / 4 ∧ μ = 1 / 4 ∧ k = 5 ∧
      V.valuation (z i + z j - 2 * z k) < a) ∨
    (mass μ j = 1 ∧ mass μ k = 1 ∧ mass μ i = 1 / 4 ∧ μ = 1 / 4 ∧ i = 5 ∧
      V.valuation (z j + z k - 2 * z i) < a) ∨
    (mass μ i = 1 ∧ mass μ k = 1 ∧ mass μ j = 1 / 4 ∧ μ = 1 / 4 ∧ j = 5 ∧
      V.valuation (z i + z k - 2 * z j) < a) := by
  let x := ratioU u i j k
  let y := ratioU u j i k
  let p := frac z i j k
  let q := frac w i j k
  have zn : z i - z j ≠ 0 := V.valuation.pos_iff.mp (ap.trans_eq zij.symm)
  have wn : w i - w j ≠ 0 := V.valuation.pos_iff.mp (δp.trans_eq wij.symm)
  have px : V.valuation x = 1 := by
    rw [show x = u i k / u i j from rfl, V.valuation.map_div, uik, uij, div_self dp.ne']
  have py : V.valuation y = 1 := by
    rw [show y = u j k / u j i from rfl, V.valuation.map_div, ujk, E.symm j i, uij, div_self dp.ne']
  have pp : V.valuation p = 1 := by
    rw [show p = (z i - z k) / (z i - z j) from rfl, V.valuation.map_div, zik, zij, div_self ap.ne']
  have pcomp : frac z j i k = 1 - p := frac_compl zn k
  have qcomp : frac w j i k = 1 - q := frac_compl wn k
  have pp' : V.valuation (1 - p) = 1 := by
    rw [← pcomp, frac, V.valuation.map_div, zjk, (V.valuation.map_sub_swap ..).trans zij,
      div_self ap.ne']
  have met1 : x ^ 2 * (p * q) = 1 := frac_metric E ij ik
  have met2 : y ^ 2 * ((1 - p) * (1 - q)) = 1 := by
    rw [← pcomp, ← qcomp]
    exact frac_metric E ij.symm jk
  have da : 0 < d ^ 3 * a := mul_pos (pow_pos dp 3) ap
  have dδ : 0 < d ^ 3 * δ := mul_pos (pow_pos dp 3) δp
  have fz1 : V.valuation (realK (mass μ j) + realK (mass μ k) * x ^ 3 * p) < 1 := by
    rw [factored E ij k, map_mul, force, map_mul, map_pow, uij, zij] at fzi
    exact lt_of_mul_lt_mul_right (fzi.trans_eq (one_mul _).symm) da.le
  have fz2 : V.valuation (realK (mass μ i) + realK (mass μ k) * y ^ 3 * (1 - p)) < 1 := by
    rw [factored E ij.symm k, pcomp, map_mul, force, map_mul, map_pow, E.symm j i, uij,
      (V.valuation.map_sub_swap ..).trans zij] at fzj
    exact lt_of_mul_lt_mul_right (fzj.trans_eq (one_mul _).symm) da.le
  have fw1 : V.valuation (realK (mass μ j) + realK (mass μ k) * x ^ 3 * q) < 1 := by
    rw [factored E.swap ij k, map_mul, force, map_mul, map_pow, uij, wij] at fwi
    exact lt_of_mul_lt_mul_right (fwi.trans_eq (one_mul _).symm) dδ.le
  have mj_u : V.valuation (realK (mass μ j)) = 1 := by rw [real_mass]; exact mval hv hm j
  have mk_u : V.valuation (realK (mass μ k)) = 1 := by rw [real_mass]; exact mval hv hm k
  have pq_sm : V.valuation (p - q) < 1 := by
    have sub := V.valuation.map_sub_lt fz1 fw1
    rw [show realK (mass μ j) + realK (mass μ k) * x ^ 3 * p -
        (realK (mass μ j) + realK (mass μ k) * x ^ 3 * q) =
        realK (mass μ k) * x ^ 3 * (p - q) by ring,
      map_mul, map_mul, mk_u, map_pow, px, one_pow, one_mul, one_mul] at sub
    exact sub
  have xp_sq : Lead V ((x * p) ^ 2) 1 := by
    rw [Lead, map_one, show (x * p) ^ 2 - 1 = x ^ 2 * p * (p - q) by linear_combination met1,
      map_mul, map_mul, map_pow, px, pp, one_pow, one_mul, one_mul]
    exact pq_sm
  have yp_sq : Lead V ((y * (1 - p)) ^ 2) 1 := by
    rw [Lead, map_one,
      show (y * (1 - p)) ^ 2 - 1 = -(y ^ 2 * (1 - p) * (p - q)) by linear_combination met2,
      V.valuation.map_neg, map_mul, map_mul, map_pow, py, pp', one_pow, one_mul, one_mul]
    exact pq_sm
  obtain ⟨ε₁, hε₁, hl₁⟩ := xp_sq.root2
  obtain ⟨ε₂, hε₂, hl₂⟩ := yp_sq.root2
  have hε₁_cases : ε₁ = 1 ∨ ε₁ = -1 := sq_eq_one_iff.mp hε₁
  have hε₂_cases : ε₂ = 1 ∨ ε₂ = -1 := sq_eq_one_iff.mp hε₂
  have p_sq_sm : V.valuation (realK (mass μ j) * p ^ 2 + realK (mass μ k) * (x * p)) < 1 := by
    rw [show realK (mass μ j) * p ^ 2 + realK (mass μ k) * (x * p) =
        p ^ 2 * (realK (mass μ j) + realK (mass μ k) * x ^ 3 * p) -
        realK (mass μ k) * (x * p) * ((x * p) ^ 2 - 1) by ring]
    refine V.valuation.map_sub_lt ?_ ?_
    · rw [map_mul, map_pow, pp, one_pow, one_mul]; exact fz1
    · rw [map_mul, map_mul, map_mul, mk_u, px, pp, one_mul, one_mul, one_mul]
      simpa only [Lead, map_one] using xp_sq
  have p1_sq_sm : V.valuation (realK (mass μ i) * (1 - p) ^ 2 +
      realK (mass μ k) * (y * (1 - p))) < 1 := by
    rw [show realK (mass μ i) * (1 - p) ^ 2 + realK (mass μ k) * (y * (1 - p)) =
        (1 - p) ^ 2 * (realK (mass μ i) + realK (mass μ k) * y ^ 3 * (1 - p)) -
        realK (mass μ k) * (y * (1 - p)) * ((y * (1 - p)) ^ 2 - 1) by ring]
    refine V.valuation.map_sub_lt ?_ ?_
    · rw [map_mul, map_pow, pp', one_pow, one_mul]; exact fz2
    · rw [map_mul, map_mul, map_mul, mk_u, py, pp', one_mul, one_mul, one_mul]
      simpa only [Lead, map_one] using yp_sq
  have hmj_nz : (mass μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos hm j).ne'
  have hp_sq_lead : Lead V (p ^ 2) (-((mass μ k : ℂ) * ε₁) / (mass μ j : ℂ)) := by
    have hsum : Lead V (realK (mass μ j) * p ^ 2 + realK (mass μ k) * (x * p)) 0 :=
      Lead.zero p_sq_sm
    have hterm : Lead V (realK (mass μ k) * (x * p)) ((mass μ k : ℂ) * ε₁) :=
      (Lead.exact_value V (mass μ k : ℂ)).mul hl₁ hv
    have hmul : Lead V (realK (mass μ j) * p ^ 2) (-((mass μ k : ℂ) * ε₁)) := by
      unfold Lead at hsum hterm ⊢
      have := V.valuation.map_sub_lt hsum hterm
      rw [map_zero, sub_zero] at this
      rw [map_neg, sub_neg_eq_add]
      convert this using 2; ring
    have hj_nz : realK (mass μ j) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq mj_u.symm)
    have hdiv := hmul.div (Lead.exact_value V (mass μ j : ℂ)) hv hmj_nz
    change Lead V (realK (mass μ j) * p ^ 2 / realK (mass μ j)) _ at hdiv
    rwa [mul_div_cancel_left₀ _ hj_nz] at hdiv
  obtain ⟨P, hP2, hP_lead⟩ := hp_sq_lead.root2
  have h1P_lead : Lead V (1 - p) (1 - P) := by
    unfold Lead at hP_lead ⊢
    rw [map_sub constC, map_one constC, show 1 - p - (1 - constC P) = -(p - constC P) by ring,
      V.valuation.map_neg]
    exact hP_lead
  have hEq1 : (mass μ j : ℂ) * P ^ 2 = -((mass μ k : ℂ) * ε₁) := by
    rw [hP2, mul_div_cancel₀ _ hmj_nz]
  have hEq2 : (mass μ i : ℂ) * (1 - P) ^ 2 = -((mass μ k : ℂ) * ε₂) := by
    have lh := ((Lead.exact_value V (mass μ i : ℂ)).mul (h1P_lead.pow hv 2) hv).add
      ((Lead.exact_value V (mass μ k : ℂ)).mul hl₂ hv)
    have := lh.unique (Lead.zero p1_sq_sm) hv
    linear_combination this
  have hP_im : P.im = 0 := by
    have him1 : mass μ j * (2 * P.re * P.im) = 0 := by
      have h := congrArg Complex.im hEq1
      rcases hε₁_cases with rfl | rfl <;>
        (simp [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h;
         rcases h with h0 | h0
         · exact ((mass_pos hm j).ne' h0).elim
         · linear_combination mass μ j * h0)
    have him2 : mass μ i * (2 * (1 - P.re) * (-P.im)) = 0 := by
      have h := congrArg Complex.im hEq2
      rcases hε₂_cases with rfl | rfl <;>
        (simp [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h;
         rcases h with h0 | h0
         · exact ((mass_pos hm i).ne' h0).elim
         · linear_combination mass μ i * h0)
    have h1 := (mul_eq_zero.mp him1).resolve_left (mass_pos hm j).ne'
    have h2 := (mul_eq_zero.mp him2).resolve_left (mass_pos hm i).ne'
    nlinarith only [h1, h2]
  let t : ℝ := P.re
  have hP_eq : P = (t : ℂ) := Complex.ext rfl hP_im
  have hr1 : mass μ j * t ^ 2 = mass μ k := by
    have h := congrArg Complex.re hEq1
    rw [hP_eq] at h
    rcases hε₁_cases with rfl | rfl
    · simp only [mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        Complex.ofReal_re] at h
      nlinarith only [h, mass_pos hm j, mass_pos hm k, sq_nonneg t]
    · simp only [mul_neg, mul_one, neg_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re] at h
      exact h
  have hr2 : mass μ i * (1 - t) ^ 2 = mass μ k := by
    have h := congrArg Complex.re hEq2
    rw [hP_eq] at h
    rcases hε₂_cases with rfl | rfl
    · simp only [mul_one, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re] at h
      nlinarith only [h, mass_pos hm i, mass_pos hm k, sq_nonneg (1 - t)]
    · simp only [mul_neg, mul_one, neg_neg,
        show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
      exact h
  by_cases hi5 : i = 5
  · have mi : mass μ i = μ := by rw [hi5, Disk.last_mass]
    have mj : mass μ j = 1 := ordinary μ fun h => ij (hi5.trans h.symm)
    have mk : mass μ k = 1 := ordinary μ fun h => ik (hi5.trans h.symm)
    rw [mj, mk, one_mul] at hr1; rw [mi, mk] at hr2
    have ht : t = -1 := by
      rcases sq_eq_one_iff.mp hr1 with h | h
      · rw [h] at hr2; norm_num at hr2
      · exact h
    have hμ : μ = 1 / 4 := by rw [ht] at hr2; linarith only [hr2]
    refine .inr (.inl ⟨mj, mk, mi.trans hμ, hμ, hi5, ?_⟩)
    rw [hP_eq, ht] at hP_lead; unfold Lead at hP_lead
    rw [show p = (z i - z k) / (z i - z j) from rfl,
      show constC ((-1 : ℝ) : ℂ) = -1 by push_cast; simp,
      show (z i - z k) / (z i - z j) - (-1) = -(z j + z k - 2 * z i) / (z i - z j) by
        field_simp; ring,
      V.valuation.map_div, V.valuation.map_neg, zij, div_lt_one₀ ap] at hP_lead
    exact hP_lead
  · by_cases hj5 : j = 5
    · have mi : mass μ i = 1 := ordinary μ hi5
      have mj : mass μ j = μ := by rw [hj5, Disk.last_mass]
      have mk : mass μ k = 1 := ordinary μ fun h => jk (hj5.trans h.symm)
      rw [mi, mk, one_mul] at hr2; rw [mj, mk] at hr1
      have ht : t = 2 := by
        rcases sq_eq_one_iff.mp hr2 with h | h
        · have : t = 0 := by linarith only [h]
          rw [this] at hr1; norm_num at hr1
        · linarith only [h]
      have hμ : μ = 1 / 4 := by rw [ht] at hr1; linarith only [hr1]
      refine .inr (.inr ⟨mi, mk, mj.trans hμ, hμ, hj5, ?_⟩)
      rw [hP_eq, ht] at hP_lead; unfold Lead at hP_lead
      rw [show p = (z i - z k) / (z i - z j) from rfl,
        show constC ((2 : ℝ) : ℂ) = 2 by rw [Complex.ofReal_ofNat, map_ofNat],
        show (z i - z k) / (z i - z j) - 2 = -(z i + z k - 2 * z j) / (z i - z j) by
          field_simp; ring,
        V.valuation.map_div, V.valuation.map_neg, zij, div_lt_one₀ ap] at hP_lead
      exact hP_lead
    · by_cases hk5 : k = 5
      · have mi : mass μ i = 1 := ordinary μ hi5
        have mj : mass μ j = 1 := ordinary μ hj5
        have mk : mass μ k = μ := by rw [hk5, Disk.last_mass]
        rw [mj, mk, one_mul] at hr1; rw [mi, mk, one_mul] at hr2
        have ht : t = 1 / 2 := by nlinarith only [hr1, hr2]
        have hμ : μ = 1 / 4 := by rw [ht] at hr1; linarith only [hr1]
        refine .inl ⟨mi, mj, mk.trans hμ, hμ, hk5, ?_⟩
        rw [hP_eq, ht] at hP_lead; unfold Lead at hP_lead
        rw [show p = (z i - z k) / (z i - z j) from rfl,
          show constC ((1 / 2 : ℝ) : ℂ) = (2 : K)⁻¹ by
            rw [one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, map_inv₀, map_ofNat],
          show (z i - z k) / (z i - z j) - (2 : K)⁻¹ = (z i + z j - 2 * z k) / (2 * (z i - z j)) by
            have h2 : (2 : K) ≠ 0 := twice_ne
            field_simp; ring,
          V.valuation.map_div, map_mul, val_two hv, one_mul, zij, div_lt_one₀ ap] at hP_lead
        exact hP_lead
      · exfalso
        have mi : mass μ i = 1 := ordinary μ hi5
        have mj : mass μ j = 1 := ordinary μ hj5
        have mk : mass μ k = 1 := ordinary μ hk5
        rw [mj, mk, one_mul] at hr1; rw [mi, mk, one_mul] at hr2
        nlinarith only [hr1, hr2]

/-- In disjunct 2 of `singleton_low_triple_vanishes`, the midpoint error
estimate on `{e₁, e₂, l}` (without needing `raised`) forces `V(z e₁)`, `V(z e₂)`,
and `V(z l)` strictly below `B⁻¹ < b⁻¹`. -/
lemma outer_triple_high_z_small (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (u1l_eq : V.valuation (u e₁ l) = V.valuation (u e₂ l))
    (u12_eq : V.valuation (u e₁ e₂) = V.valuation (u e₁ l))
    (dgt : 1 < V.valuation (u e₁ l)) :
    V.valuation (z e₁) < b⁻¹ ∧ V.valuation (z e₂) < b⁻¹ ∧ V.valuation (z l) < b⁻¹ := by
  let S := box V z w a b
  let D := V.valuation (u e₁ l)
  have Dpos : 0 < D := zero_lt_one.trans dgt
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun h => out₁ (h ▸ hl)
  have e₂l : e₂ ≠ l := fun h => out₂ (h ▸ hl)
  have wl : V.valuation (w l) ≤ b := (box_mem.mp hl).2
  have g₁l : V.valuation (w e₁ - w l) = B := V.valuation.map_sub_eq_of_lt_left (wl.trans_lt gt₁)
  have g₂l : V.valuation (w e₂ - w l) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wl.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have big : B < D ^ 3 * B := lt_mul_of_one_lt_left Bpos (one_lt_pow₀ dgt (by decide))
  have away {e t : I} (he : e ∉ S) (ht1 : t ≠ e₁) (ht2 : t ≠ e₂) (htl : t ≠ l) :
      V.valuation (force u w e t) < b ∧ V.valuation (force u z e t) < B⁻¹ := by
    have tS : t ∈ S := Finset.notMem_compl.mp (by rw [pair]; simp [ht1, ht2])
    have h := outer_to_top H G he (full t tS htl)
    have hwe : V.valuation (w e) = B := by
      have : e ∈ ({e₁, e₂} : Finset I) := by rw [← pair]; exact Finset.mem_compl.mpr he
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim (fun h => h ▸ rfl) (fun h => h ▸ weq.symm)
    exact ⟨h.2.2.2.1, hwe ▸ h.2.2.2.2⟩
  obtain ⟨m1, m2, ml, _, _⟩ := outer_triple_mass H G pair ne hl dgt u12_eq u1l_eq.symm (by
    intro t t1 t2 tl
    exact ⟨(away out₁ t1 t2 tl).1.trans (gt₁.trans big),
      (away out₂ t1 t2 tl).1.trans (gt₁.trans big)⟩)
  let x := ratioU u e₁ e₂ l
  let y := ratioU u e₂ e₁ l
  let p := frac w e₁ e₂ l
  let q := frac z e₁ e₂ l
  have wn : w e₁ - w e₂ ≠ 0 := V.valuation.pos_iff.mp (Bpos.trans_eq wgap.symm)
  have zn : z e₁ - z e₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V ne)
  have xu : V.valuation x = 1 := by
    rw [show x = u e₁ l / u e₁ e₂ from rfl, V.valuation.map_div, u12_eq, div_self Dpos.ne']
  have yu : V.valuation y = 1 := by
    rw [show y = u e₂ l / u e₂ e₁ from rfl, V.valuation.map_div, H.E.symm e₂ e₁, u12_eq,
      ← u1l_eq, div_self Dpos.ne']
  have pu : V.valuation p = 1 := by
    rw [show p = (w e₁ - w l) / (w e₁ - w e₂) from rfl, V.valuation.map_div, g₁l, wgap,
      div_self Bpos.ne']
  have pcomp : frac w e₂ e₁ l = 1 - p := frac_compl wn l
  have qcomp : frac z e₂ e₁ l = 1 - q := frac_compl zn l
  have pu' : V.valuation (1 - p) = 1 := by
    rw [← pcomp, frac, V.valuation.map_div, g₂l, (V.valuation.map_sub_swap ..).trans wgap,
      div_self Bpos.ne']
  have met1 : x ^ 2 * (p * q) = 1 := frac_metric H.E.swap ne e₁l
  have met2 : y ^ 2 * ((1 - p) * (1 - q)) = 1 := by
    rw [← pcomp, ← qcomp]
    exact frac_metric H.E.swap ne.symm e₂l
  have qu : V.valuation q = 1 := by
    have e := congrArg V.valuation met1
    rw [map_mul, map_pow, xu, one_pow, one_mul, map_mul, pu, one_mul, map_one] at e
    exact e
  have qu' : V.valuation (1 - q) = 1 := by
    have e := congrArg V.valuation met2
    rw [map_mul, map_pow, yu, one_pow, one_mul, map_mul, pu', one_mul, map_one] at e
    exact e
  have wpair : V.valuation (m μ e₁ * w e₁ + m μ e₂ * w e₂) < B := by
    have e := Finset.sum_add_sum_compl S (fun s => m μ s * w s)
    rw [pair, Finset.sum_pair ne, H.E.right.1] at e
    rw [eq_neg_of_add_eq_zero_right e, V.valuation.map_neg]
    refine (V.valuation.map_sum_le fun s hs => ?_).trans_lt gt₁
    rw [map_mul, mval H.hv H.hm, one_mul]
    exact (box_mem.mp hs).2
  have sc : V.valuation ((realK 1 + realK 1) * p - realK 1) < 1 := by
    have h := triple_scalar_small H.hm H.hv Bpos wgap (wl.trans_lt gt₁) wpair
    rwa [m1, m2] at h
  have err1 : Err V D (realK 1 + realK (1 / 4) * x ^ 3 * p) := by
    have h := two_error H.E.swap H.hm H.hv Bpos e₂l fun t t2 tl => by
      by_cases t1 : t = e₁
      · rw [t1, force, sub_self, mul_zero, map_zero]; exact Bpos
      · exact (away out₁ t1 t2 tl).1.trans gt₁
    have le := V.valuation.map_sub_le (le_refl B) h.le
    rw [sub_sub_cancel, factored H.E.swap ne l, m2, ml, map_mul, force, map_mul, map_pow,
      u12_eq, wgap, ← mul_assoc] at le
    exact le_of_mul_le_mul_right (le.trans_eq (one_mul _).symm) Bpos
  have err2 : Err V D (realK 1 + realK (1 / 4) * y ^ 3 * (1 - p)) := by
    have h := two_error H.E.swap H.hm H.hv Bpos e₁l fun t t1 tl => by
      by_cases t2 : t = e₂
      · rw [t2, force, sub_self, mul_zero, map_zero]; exact Bpos
      · exact (away out₂ t1 t2 tl).1.trans gt₁
    have le := V.valuation.map_sub_le weq.symm.le h.le
    rw [sub_sub_cancel, factored H.E.swap ne.symm l, pcomp, m1, ml, map_mul, force, map_mul,
      map_pow, H.E.symm e₂ e₁, u12_eq, (V.valuation.map_sub_swap ..).trans wgap, ← mul_assoc] at le
    exact le_of_mul_le_mul_right (le.trans_eq (one_mul _).symm) Bpos
  have errW : Err V D (realK 1 * realK 1 + realK (1 / 4) * (realK 1 * x + realK 1 * y)) := by
    have eq : realK 1 * realK 1 + realK (1 / 4) * (realK 1 * x + realK 1 * y) =
        realK 1 * (q * (realK 1 + realK (1 / 4) * x ^ 3 * p)) +
        realK 1 * ((1 - q) * (realK 1 + realK (1 / 4) * y ^ 3 * (1 - p))) := by
      linear_combination -realK 1 * realK (1 / 4) * x * met1 -
        realK 1 * realK (1 / 4) * y * met2
    rw [eq]
    exact ((err1.mul qu.le).real H.hv 1).add ((err2.mul qu'.le).real H.hv 1)
  have Hx : V.valuation (realK (1 / 4) * x ^ 3 + (realK 1 + realK 1)) < 1 := by
    have eq := V.valuation.map_add_lt (err1.small dgt) sc
    rw [show realK 1 + realK (1 / 4) * x ^ 3 * p + ((realK 1 + realK 1) * p - realK 1) =
        p * (realK (1 / 4) * x ^ 3 + (realK 1 + realK 1)) by ring, map_mul, pu, one_mul] at eq
    exact eq
  have Hy : V.valuation (realK (1 / 4) * y ^ 3 + (realK 1 + realK 1)) < 1 := by
    have eq := V.valuation.map_sub_lt (err2.small dgt) sc
    rw [show realK 1 + realK (1 / 4) * y ^ 3 * (1 - p) - ((realK 1 + realK 1) * p - realK 1) =
        (1 - p) * (realK (1 / 4) * y ^ 3 + (realK 1 + realK 1)) by ring, map_mul, pu', one_mul] at eq
    exact eq
  obtain ⟨X, xl, xc⟩ := cube_rep H.hv (by norm_num : (0 : ℝ) < 1 / 4) Hx
  obtain ⟨Y, yl, yc⟩ := cube_rep H.hv (by norm_num : (0 : ℝ) < 1 / 4) Hy
  have sumL := ((Lead.exact_value V (1 : ℂ)).mul (Lead.exact_value V (1 : ℂ)) H.hv).add
    ((Lead.exact_value V ((1 / 4 : ℝ) : ℂ)).mul
      (((Lead.exact_value V (1 : ℂ)).mul xl H.hv).add
       ((Lead.exact_value V (1 : ℂ)).mul yl H.hv)) H.hv)
  have seq := sumL.unique (Lead.zero (errW.small dgt)) H.hv
  obtain ⟨_, same⟩ := mass_rule one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 4) xc yc seq
  subst Y
  have hXeq : X = -2 := by push_cast at seq; linear_combination 2 * seq
  have x_lead : Lead V x (-2) := hXeq ▸ xl
  have y_lead : Lead V y (-2) := hXeq ▸ yl
  have nf : Err V D (4 + x ^ 3 * p) := by
    have t := err1.mul (four_val H.hv).le
    rw [mul_add, map_one, mul_one, ← mul_assoc, ← mul_assoc, four_quarter, one_mul] at t
    exact t
  have ng : Err V D (4 + y ^ 3 * (1 - p)) := by
    have t := err2.mul (four_val H.hv).le
    rw [mul_add, map_one, mul_one, ← mul_assoc, ← mul_assoc, four_quarter, one_mul] at t
    exact t
  have ns : Err V D (x + y + 4) := by
    have t := errW.mul (four_val H.hv).le
    rw [map_one, one_mul, one_mul, one_mul, mul_add, mul_one, ← mul_assoc, four_quarter,
      one_mul, add_comm] at t
    exact t
  have punit : V.valuation ((x * y) ^ 2 + 4 * (x * y) + 64) = 1 := by
    have pL := x_lead.mul y_lead H.hv
    have k := ((pL.pow H.hv 2).add ((Lead.exact_value V 4).mul pL H.hv)).add (Lead.exact_value V 64)
    rw [map_ofNat, map_ofNat] at k
    exact k.unit H.hv (by norm_num)
  have prod : Err V D (x * y - 4) := by
    have mul : Err V D ((x * y) ^ 3 + 4 * x ^ 3 + 4 * y ^ 3) := by
      have X3 : V.valuation (x ^ 3) ≤ 1 := by rw [map_pow, xu, one_pow]
      have Y3 : V.valuation (y ^ 3) ≤ 1 := by rw [map_pow, yu, one_pow]
      convert (nf.mul Y3).add (ng.mul X3) using 1
      ring
    have le : V.valuation ((x + y) ^ 2 - 4 * (x + y) + 16 - 3 * (x * y)) ≤ 1 := by
      have sm := V.valuation.map_add_le xu.le yu.le
      apply V.valuation.map_sub_le
      · apply V.valuation.map_add_le
        · apply V.valuation.map_sub_le
          · rw [map_pow]; exact pow_le_one₀ zero_le sm
          · rw [map_mul, four_val H.hv, one_mul]; exact sm
        · exact num_val H.hv 16
      · rw [map_mul, map_mul, xu, yu, one_mul, mul_one]; exact num_val H.hv 3
    apply Err.cancel _ punit
    convert mul.sub ((ns.mul le).mul (four_val H.hv).le) using 1
    ring
  have sqe : Err V D ((x + 2) ^ 2) := by
    convert (ns.mul xu.le).sub prod using 1
    ring
  have small : V.valuation (x + 2) * D < 1 := sqe.root dgt
  have fourth : V.valuation (x ^ 4 - 16) * D < 1 := by
    have le : V.valuation ((x - 2) * (x ^ 2 + 4)) ≤ 1 := by
      rw [map_mul]
      refine mul_le_one₀ ?_ zero_le ?_
      · exact V.valuation.map_sub_le xu.le (num_val H.hv 2)
      · apply V.valuation.map_add_le _ (four_val H.hv).le
        rw [map_pow, xu, one_pow]
    rw [show x ^ 4 - 16 = (x - 2) * (x ^ 2 + 4) * (x + 2) by ring, map_mul, mul_assoc]
    exact (mul_le_of_le_one_left zero_le le).trans_lt small
  have bound : V.valuation (4 * p + x) * D < 1 := by
    have t := (nf.mul (four_val H.hv).le).strong dgt
    have eq : V.valuation (4 * p + x) = V.valuation (x ^ 3 * (4 * p + x)) := by
      rw [map_mul, map_pow, xu, one_pow, one_mul]
    rw [eq, show x ^ 3 * (4 * p + x) = 4 * (4 + x ^ 3 * p) + (x ^ 4 - 16) by ring]
    exact (mul_le_mul_of_nonneg_right (V.valuation.map_add ..) zero_le).trans_lt (by
      rcases le_total (V.valuation (4 * (4 + x ^ 3 * p))) (V.valuation (x ^ 4 - 16)) with l | l
      · rw [max_eq_right l]; exact fourth
      · rw [max_eq_left l]; exact t)
  have qsmall : V.valuation (realK 1 + realK (1 / 4) * x ^ 3 * q) * D < 1 := by
    have id : 4 * p * (realK 1 + realK (1 / 4) * x ^ 3 * q) = 4 * p + x := by
      rw [map_one]
      linear_combination x ^ 3 * p * q * four_quarter + x * met1
    rwa [← id, map_mul, map_mul, four_val H.hv, pu, one_mul, one_mul] at bound
  have pair_z : V.valuation (m μ e₂ * force u z e₁ e₂ + m μ l * force u z e₁ l) < B⁻¹ := by
    rw [factored H.E ne l, m2, ml, map_mul]
    apply lt_of_mul_lt_mul_right _ Bpos.le
    rw [inv_mul_cancel₀ Bpos.ne', mul_assoc, show B = V.valuation (w e₁ - w e₂) from wgap.symm,
      force_z_mul_w (V := V) H.E ne, u12_eq]
    exact qsmall
  have ze1_err := two_error H.E H.hm H.hv (inv_pos.mpr Bpos) e₂l fun t t2 tl => by
    by_cases t1 : t = e₁
    · rw [t1, force, sub_self, mul_zero, map_zero]; exact inv_pos.mpr Bpos
    · exact (away out₁ t1 t2 tl).2
  have ze1 : V.valuation (z e₁) < B⁻¹ := by
    rw [show z e₁ = (z e₁ - (m μ e₂ * force u z e₁ e₂ + m μ l * force u z e₁ l)) +
        (m μ e₂ * force u z e₁ e₂ + m μ l * force u z e₁ l) by ring]
    exact V.valuation.map_add_lt ze1_err pair_z
  have ze12 : V.valuation (z e₁ - z e₂) < B⁻¹ := by
    have m := Cancellation.metric H.E V ne
    rw [u12_eq, wgap] at m
    apply lt_of_mul_lt_mul_right _ Bpos.le
    rw [inv_mul_cancel₀ Bpos.ne']
    have dp : 0 < V.valuation (z e₁ - z e₂) * B := mul_pos (Cancellation.gap_pos H.E V ne) Bpos
    exact (lt_mul_of_one_lt_left dp (one_lt_pow₀ dgt (by decide : 2 ≠ 0))).trans_eq
      (by rw [← mul_assoc]; exact m)
  have ze1l : V.valuation (z e₁ - z l) < B⁻¹ := by
    have m := Cancellation.metric H.E V e₁l
    rw [g₁l] at m
    apply lt_of_mul_lt_mul_right _ Bpos.le
    rw [inv_mul_cancel₀ Bpos.ne']
    have dp : 0 < V.valuation (z e₁ - z l) * B := mul_pos (Cancellation.gap_pos H.E V e₁l) Bpos
    exact (lt_mul_of_one_lt_left dp (one_lt_pow₀ dgt (by decide : 2 ≠ 0))).trans_eq
      (by rw [← mul_assoc]; exact m)
  have ze2 : V.valuation (z e₂) < B⁻¹ := by
    rw [show z e₂ = z e₁ - (z e₁ - z e₂) by ring]
    exact V.valuation.map_sub_lt ze1 ze12
  have zl_lt : V.valuation (z l) < B⁻¹ := by
    rw [show z l = z e₁ - (z e₁ - z l) by ring]
    exact V.valuation.map_sub_lt ze1 ze1l
  have Binv_lt : B⁻¹ < b⁻¹ := inv_strictAnti₀ H.bp gt₁
  exact ⟨ze1.trans Binv_lt, ze2.trans Binv_lt, zl_lt.trans Binv_lt⟩

/-- In disjunct 1 of `singleton_low_triple_vanishes`, both `z e₁` and `z e₂`
have valuation strictly below `b⁻¹`. -/
lemma outer_triple_low_z_bound (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (u12 : V.valuation (u e₁ e₂) ≤ 1) (u1l : V.valuation (u e₁ l) ≤ 1)
    (u2l : V.valuation (u e₂ l) ≤ 1) :
    V.valuation (z e₁) < b⁻¹ ∧ V.valuation (z e₂) < b⁻¹ := by
  let S := box V z w a b
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun h => out₁ (h ▸ hl)
  have e₂l : e₂ ≠ l := fun h => out₂ (h ▸ hl)
  have wl : V.valuation (w l) ≤ b := (box_mem.mp hl).2
  have g₁l : V.valuation (w e₁ - w l) = B := V.valuation.map_sub_eq_of_lt_left (wl.trans_lt gt₁)
  have g₂l : V.valuation (w e₂ - w l) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wl.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have fz_le {x y : I} (xy : x ≠ y) (wxy : V.valuation (w x - w y) = B)
      (uxy : V.valuation (u x y) ≤ 1) : V.valuation (force u z x y) ≤ B⁻¹ := by
    apply le_of_mul_le_mul_right _ Bpos
    rw [inv_mul_cancel₀ Bpos.ne', ← wxy, force_z_mul_w (V := V) H.E xy]
    exact uxy
  have row_le {x y : I} (xout : x ∉ S) (hx : V.valuation (w x) = B) (xy : x ≠ y)
      (xl : x ≠ l) (yl : y ≠ l) (wxy : V.valuation (w x - w y) = B)
      (wxl : V.valuation (w x - w l) = B) (uxy : V.valuation (u x y) ≤ 1)
      (uxl : V.valuation (u x l) ≤ 1) (hx_in : x ∈ ({e₁, e₂} : Finset I))
      (hy_in : y ∈ ({e₁, e₂} : Finset I)) : V.valuation (z x) ≤ B⁻¹ := by
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    rw [← L.row x]
    apply V.valuation.map_sum_le
    intro t _
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases tx : t = x
    · rw [tx, force, sub_self, mul_zero, map_zero]; exact (inv_pos.mpr Bpos).le
    by_cases ty : t = y
    · subst t; exact fz_le xy wxy uxy
    by_cases tl : t = l
    · subst t; exact fz_le xl wxl uxl
    have tS : t ∈ S := Finset.notMem_compl.mp (by
      rw [pair]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in ⊢
      rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
      · exact (xy rfl).elim
      · simp [tx, ty]
      · simp [tx, ty]
      · exact (xy rfl).elim)
    exact (hx ▸ (outer_to_top H G xout (full t tS tl)).2.2.2.2).le
  have Binv_lt : B⁻¹ < b⁻¹ := inv_strictAnti₀ H.bp gt₁
  exact ⟨(row_le out₁ rfl ne e₁l e₂l wgap g₁l u12 u1l (by simp) (by simp)).trans_lt Binv_lt,
    (row_le out₂ weq.symm ne.symm e₂l e₁l ((V.valuation.map_sub_swap ..).trans wgap) g₂l
      (by rwa [H.E.symm]) u2l (by simp) (by simp)).trans_lt Binv_lt⟩

/-- Energy congruence modulo `< 1` for the four-label box when `z e₁`, `z e₂`, `z l`
are strictly below `b⁻¹`. -/
private lemma energy_congr_at (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (ze1 : V.valuation (z e₁) < b⁻¹) (ze2 : V.valuation (z e₂) < b⁻¹)
    (zl_sm : V.valuation (z l) < b⁻¹)
    {w₀ : K} (hw₀ : V.valuation w₀ ≤ b) :
    V.valuation (sectionEnergy μ u (box V z w a b) (box V z w a b) -
      2 * ∑ s ∈ (box V z w a b).erase l, m μ s * (z s - z l) * (w s - w₀)) < 1 := by
  let S := box V z w a b
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have eq : sectionEnergy μ u S S -
      2 * ∑ s ∈ S.erase l, m μ s * (z s - z l) * (w s - w₀) =
      2 * (w₀ * ((∑ s ∈ S, m μ s * z s) - (∑ s ∈ S, m μ s) * z l) -
        ∑ s ∈ S.erase l, m μ s * (z s - z l) * outsideForce μ u w S s) := by
    rw [work_sum H.E S (z l), ← mul_sub]
    congr 1
    have hstep : ∑ s ∈ S, m μ s * (z s - z l) * (∑ t ∈ S, m μ t * force u w s t) =
        ∑ s ∈ S, m μ s * (z s - z l) * (w s - w₀) +
        ∑ s ∈ S, m μ s * (z s - z l) * w₀ -
        ∑ s ∈ S, m μ s * (z s - z l) * outsideForce μ u w S s := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [eq_sub_of_add_eq (cut_identity H.E.swap S s)]; ring
    rw [hstep]
    have hs1 : ∑ s ∈ S, m μ s * (z s - z l) * (w s - w₀) =
        ∑ s ∈ S.erase l, m μ s * (z s - z l) * (w s - w₀) := by
      rw [← Finset.sum_erase_add _ _ hl]; simp [S]
    have hs3 : ∑ s ∈ S, m μ s * (z s - z l) * outsideForce μ u w S s =
        ∑ s ∈ S.erase l, m μ s * (z s - z l) * outsideForce μ u w S s := by
      rw [← Finset.sum_erase_add _ _ hl]; simp [S]
    have hs2 : ∑ s ∈ S, m μ s * (z s - z l) * w₀ =
        w₀ * ((∑ s ∈ S, m μ s * z s) - (∑ s ∈ S, m μ s) * z l) := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hs1, hs2, hs3]; ring
  rw [eq, map_mul, val_two H.hv, one_mul]
  refine V.valuation.map_sub_lt ?_ ?_
  · have hsum_z : V.valuation (∑ s ∈ S, m μ s * z s) < b⁻¹ := by
      have e := Finset.sum_add_sum_compl S (fun s => m μ s * z s)
      rw [pair, Finset.sum_pair ne, H.E.left.1] at e
      rw [eq_neg_of_add_eq_zero_left e, V.valuation.map_neg]
      exact V.valuation.map_add_lt
        (by rw [map_mul, mval H.hv H.hm, one_mul]; exact ze1)
        (by rw [map_mul, mval H.hv H.hm, one_mul]; exact ze2)
    have hzl_term : V.valuation ((∑ s ∈ S, m μ s) * z l) < b⁻¹ := by
      rw [map_mul, mass_unit H.hm H.hv ⟨l, hl⟩, one_mul]; exact zl_sm
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hw₀ zero_le).trans_lt
      ((mul_lt_mul_of_pos_left (V.valuation.map_sub_lt hsum_z hzl_term) H.bp).trans_eq
        (mul_inv_cancel₀ H.bp.ne'))
  · apply smallSum one_pos
    intro s hs
    have hsS := Finset.mem_of_mem_erase hs
    have hsl := (Finset.mem_erase.mp hs).1
    have zs := full s hsS hsl
    have binv_lt_a : b⁻¹ < a :=
      lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le
    have zsl : V.valuation (z s - z l) = a :=
      (V.valuation.map_sub_eq_of_lt_left ((zl_sm.trans binv_lt_a).trans_eq zs.symm)).trans zs
    rw [map_mul, map_mul, mval H.hv H.hm, one_mul, zsl, outsideForce, pair, Finset.sum_pair ne]
    apply (mul_le_mul_of_nonneg_left (V.valuation.map_add ..) zero_le).trans_lt
    have term {e : I} (he : e ∉ S) : a * V.valuation (m μ e * force u w s e) < 1 := by
      rw [map_mul, mval H.hv H.hm, one_mul]
      have h := outer_to_top H G he zs
      have se : s ≠ e := fun f => he (f ▸ hsS)
      have m := force_z_mul_w (V := V) H.E.swap se
      rw [h.1, mul_comm] at m
      exact m.trans_lt h.2.2.1
    rcases le_total (V.valuation (m μ e₁ * force u w s e₁)) (V.valuation (m μ e₂ * force u w s e₂)) with l | l
    · rw [max_eq_right l]; exact term out₂
    · rw [max_eq_left l]; exact term out₁

/-- The 4-body `9/13, 9/17, 1/4` rational impossibility arising in Branch II when
the midpoint label `5` lies in `S' = S \ {l}`. -/
private lemma four_body_ratio_absurd (E : Equations μ c u z w) (_hm : 0 < μ) (hv : underC V)
    {s x y f : I} (sx : s ≠ x) (sy : s ≠ y) (sf : s ≠ f)
    (_fx : f ≠ x) (_fy : f ≠ y) (_xy : x ≠ y)
    (ap : 0 < a) (δp : 0 < δ) (Kp : 0 < d)
    (z_f : V.valuation (z f) = a) (_z_s : V.valuation (z s) = a)
    (z_y : V.valuation (z y) < a)
    (mid : V.valuation (z x + z y - 2 * z f) < a)
    (zsum : V.valuation (m μ x * z x + m μ f * z f + m μ s * z s) < a)
    (mf : mass μ f = 1 / 4) (mx : mass μ x = 1) (my : mass μ y = 1)
    (w_sf : V.valuation (w s - w f) = δ) (w_sx : V.valuation (w s - w x) = δ)
    (w_sy : V.valuation (w s - w y) = δ)
    (w_fy : V.valuation (w f - w y) < δ) (w_xy : V.valuation (w x - w y) < δ)
    (_u_sf : V.valuation (u s f) = d) (_u_sx : V.valuation (u s x) = d)
    (u_sy : V.valuation (u s y) = d)
    (met_d : d ^ 2 * a * δ = 1)
    (row_s : V.valuation (m μ f * force u z s f + m μ x * force u z s x +
      m μ y * force u z s y) < d ^ 3 * a) : False := by
  have zf_nz : z f ≠ 0 := V.valuation.pos_iff.mp (ap.trans_eq z_f.symm)
  have lead_x : Lead V (z x / z f) 2 := by
    unfold Lead
    rw [show constC (2 : ℂ) = 2 by rw [map_ofNat],
      show z x / z f - 2 = ((z x + z y - 2 * z f) - z y) / z f by field_simp; ring,
      V.valuation.map_div, z_f, div_lt_one₀ ap]
    exact V.valuation.map_sub_lt mid z_y
  have lead_y : Lead V (z y / z f) 0 := by
    refine Lead.zero ?_
    rw [V.valuation.map_div, z_f, div_lt_one₀ ap]; exact z_y
  have lead_neg {t : K} {r : ℂ} (ht : Lead V t r) : Lead V (-t) (-r) := by
    unfold Lead at ht ⊢
    rw [map_neg, show -t - -constC r = -(t - constC r) by ring, V.valuation.map_neg]
    exact ht
  have hms : mass μ s = 1 := by
    by_contra h
    have hs5 : s = 5 := by
      by_contra h5; exact h (ordinary μ h5)
    have hf5 : f = 5 := by
      by_contra h5; rw [ordinary μ h5] at mf; norm_num at mf
    exact sf (hs5.trans hf5.symm)
  have lead_s : Lead V (z s / z f) (-9 / 4 : ℂ) := by
    have h4 : (4 : K) ≠ 0 := by rw [← map_ofNat constC 4, map_ne_zero]; norm_num
    rw [← real_mass, ← real_mass, ← real_mass, mx, mf, hms, map_one, one_mul, one_mul] at zsum
    have h1 : V.valuation (z x + realK (1 / 4) * z f + z s - (z x - 2 * z f)) < a :=
      V.valuation.map_sub_lt zsum (by
        rw [show z x - 2 * z f = (z x + z y - 2 * z f) - z y by ring]
        exact V.valuation.map_sub_lt mid z_y)
    have heq : z x + realK (1 / 4) * z f + z s - (z x - 2 * z f) = z s + (9 / 4 : K) * z f := by
      have : realK (1 / 4) = (4 : K)⁻¹ := by
        apply mul_left_cancel₀ h4
        rw [four_quarter, mul_inv_cancel₀ h4]
      rw [this]; field_simp; ring
    rw [heq] at h1
    unfold Lead
    rw [show constC (-9 / 4 : ℂ) = -(9 / 4 : K) by
          rw [neg_div, map_neg, map_div₀, map_ofNat, map_ofNat],
      show z s / z f - -(9 / 4 : K) = (z s + (9 / 4 : K) * z f) / z f by field_simp; ring,
      V.valuation.map_div, z_f, div_lt_one₀ ap]
    exact h1
  have lead_sy : Lead V ((z s - z y) / z f) (-9 / 4 : ℂ) := by
    rw [sub_div]
    convert lead_s.add (lead_neg lead_y) using 1
    · exact sub_eq_add_neg _ _
    · norm_num
  have lead_sf : Lead V ((z s - z f) / z f) (-13 / 4 : ℂ) := by
    rw [sub_div, div_self zf_nz]
    convert lead_s.add (Lead.exact_value V (-1 : ℂ)) using 1
    · rw [map_neg, map_one]; ring
    · norm_num
  have lead_sx : Lead V ((z s - z x) / z f) (-17 / 4 : ℂ) := by
    rw [sub_div]
    convert lead_s.add (lead_neg lead_x) using 1
    · exact sub_eq_add_neg _ _
    · norm_num
  have lead_wfy : Lead V ((w s - w y) / (w s - w f)) 1 := by
    have wnz : w s - w f ≠ 0 := V.valuation.pos_iff.mp (δp.trans_eq w_sf.symm)
    rw [Lead, map_one, show (w s - w y) / (w s - w f) - 1 = (w f - w y) / (w s - w f) by
        field_simp; ring,
      V.valuation.map_div, w_sf, div_lt_one₀ δp]
    exact w_fy
  have lead_wxy : Lead V ((w s - w y) / (w s - w x)) 1 := by
    have wnz : w s - w x ≠ 0 := V.valuation.pos_iff.mp (δp.trans_eq w_sx.symm)
    rw [Lead, map_one, show (w s - w y) / (w s - w x) - 1 = (w x - w y) / (w s - w x) by
        field_simp; ring,
      V.valuation.map_div, w_sx, div_lt_one₀ δp]
    exact w_xy
  have usy_nz : u s y ≠ 0 := V.valuation.pos_iff.mp (Kp.trans_eq u_sy.symm)
  have zsf_nz : z s - z f ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos E V sf)
  have zsx_nz : z s - z x ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos E V sx)
  have wsf_nz : w s - w f ≠ 0 := V.valuation.pos_iff.mp (δp.trans_eq w_sf.symm)
  have wsx_nz : w s - w x ≠ 0 := V.valuation.pos_iff.mp (δp.trans_eq w_sx.symm)
  have sq_f : Lead V ((u s f / u s y) ^ 2) (9 / 13 : ℂ) := by
    have heq : (u s f / u s y) ^ 2 =
        (((z s - z y) / z f) / ((z s - z f) / z f)) * ((w s - w y) / (w s - w f)) := by
      have d1 := E.dist s f sf
      have d2 := E.dist s y sy
      field_simp
      linear_combination d1 - d2
    rw [heq]
    convert (lead_sy.div lead_sf hv (by norm_num)).mul lead_wfy hv using 1
    norm_num
  have sq_x : Lead V ((u s x / u s y) ^ 2) (9 / 17 : ℂ) := by
    have heq : (u s x / u s y) ^ 2 =
        (((z s - z y) / z f) / ((z s - z x) / z f)) * ((w s - w y) / (w s - w x)) := by
      have d1 := E.dist s x sx
      have d2 := E.dist s y sy
      field_simp
      linear_combination d1 - d2
    rw [heq]
    convert (lead_sy.div lead_sx hv (by norm_num)).mul lead_wxy hv using 1
    norm_num
  obtain ⟨X, hX2, hX⟩ := sq_f.root2
  obtain ⟨Y, hY2, hY⟩ := sq_x.root2
  have hsum_sm : V.valuation (realK (1 / 4) * ((u s f / u s y) * ((w s - w y) / (w s - w f))) +
      (u s x / u s y) * ((w s - w y) / (w s - w x)) + 1) < 1 := by
    have heq : (realK (1 / 4) * ((u s f / u s y) * ((w s - w y) / (w s - w f))) +
        (u s x / u s y) * ((w s - w y) / (w s - w x)) + 1) * (u s y / (w s - w y)) =
        m μ f * force u z s f + m μ x * force u z s x + m μ y * force u z s y := by
      have wsy_nz : w s - w y ≠ 0 := V.valuation.pos_iff.mp (δp.trans_eq w_sy.symm)
      have rf : force u z s f = u s f / (w s - w f) := by
        unfold force; field_simp; linear_combination u s f * E.dist s f sf
      have rx : force u z s x = u s x / (w s - w x) := by
        unfold force; field_simp; linear_combination u s x * E.dist s x sx
      have ry : force u z s y = u s y / (w s - w y) := by
        unfold force; field_simp; linear_combination E.dist s y sy
      rw [rf, rx, ry, ← real_mass, ← real_mass, ← real_mass, mf, mx, my, map_one, one_mul, one_mul]
      field_simp
    rw [← heq, map_mul, V.valuation.map_div, u_sy, w_sy] at row_s
    have hmul : V.valuation (realK (1 / 4) * ((u s f / u s y) * ((w s - w y) / (w s - w f))) +
        (u s x / u s y) * ((w s - w y) / (w s - w x)) + 1) * (d * δ⁻¹) < d ^ 3 * a := by
      simpa only [div_eq_mul_inv] using row_s
    apply lt_of_mul_lt_mul_right _ (mul_pos Kp (inv_pos.mpr δp)).le
    rw [one_mul]
    exact hmul.trans_eq (by
      apply mul_right_cancel₀ δp.ne'
      calc
        d ^ 3 * a * δ = d * (d ^ 2 * a * δ) := by rw [pow_succ' d 2]; ac_rfl
        _ = d := by rw [met_d, mul_one]
        _ = d * δ⁻¹ * δ := by rw [mul_assoc, inv_mul_cancel₀ δp.ne', mul_one])
  have hsum_c : (1 / 4 : ℂ) * X + Y + 1 = 0 := by
    have lh := (((Lead.exact_value V ((1 / 4 : ℝ) : ℂ)).mul (hX.mul lead_wfy hv) hv).add
      (hY.mul lead_wxy hv)).add (Lead.one V)
    have := lh.unique (Lead.zero hsum_sm) hv
    push_cast at this
    linear_combination this
  have hYval : Y = (-5255 / (32 * 221) : ℂ) := by
    linear_combination (1 / 32 : ℂ) * (hX2 - 16 * hY2 - 4 * (X - 4 * Y - 4) * hsum_c)
  rw [hYval] at hY2
  norm_num at hY2

set_option maxHeartbeats 1000000 in
/-- Core 4-body energy theorem closing both Branch I (2+1 in `z`) and
Branch II (3 distinct `z`-fibres) for the non-global four-label box `S = box V z w a b`. -/
theorem box_energy_lt_one (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (n : (box V z w a b).card = 4)
    (hl : l ∈ box V z w a b)
    (zl : V.valuation (z l) < a)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a)
    (S_le : V.valuation (sectionEnergy μ u (box V z w a b) (box V z w a b)) ≤ 1)
    (hcase : (V.valuation (z e₁) < b⁻¹ ∧ V.valuation (z e₂) < b⁻¹ ∧ V.valuation (z l) < b⁻¹) ∨
      (V.valuation (∑ s ∈ box V z w a b, m μ s * w s) < b ∧
        ∀ s ∈ box V z w a b, V.valuation (outsideForce μ u w (box V z w a b) s) < b)) :
    V.valuation (sectionEnergy μ u (box V z w a b) (box V z w a b)) < 1 := by
  classical
  let S := box V z w a b
  let S' := S.erase l
  have n' : S'.card = 3 := by rw [Finset.card_erase_of_mem hl, n]
  obtain ⟨weq, gt₁, _, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have Binv_lt_a : B⁻¹ < a := by
    apply lt_of_mul_lt_mul_right _ Bpos.le
    rw [inv_mul_cancel₀ Bpos.ne']
    exact H.large.trans (mul_lt_mul_of_pos_left gt₁ H.ap)
  have ainv_lt_b : a⁻¹ < b := by
    apply lt_of_mul_lt_mul_left _ H.ap.le
    rw [mul_inv_cancel₀ H.ap.ne']; exact H.large
  have Fz_top : ∀ s ∈ S', V.valuation (outsideForce μ u z S s) < a := by
    intro s hs
    have hsS := Finset.mem_of_mem_erase hs
    have zs := full s hsS (Finset.mem_erase.mp hs).1
    rw [outsideForce, pair, Finset.sum_pair ne]
    refine V.valuation.map_add_lt ?_ ?_
    · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V e₁ s]
      exact (outer_to_top H G out₁ zs).2.2.2.2.trans Binv_lt_a
    · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E V e₂ s]
      exact (weq.symm ▸ (outer_to_top H G out₂ zs).2.2.2.2).trans Binv_lt_a
  have Fw_top : ∀ s ∈ S', V.valuation (outsideForce μ u w S s) < b := by
    intro s hs
    have hsS := Finset.mem_of_mem_erase hs
    have zs := full s hsS (Finset.mem_erase.mp hs).1
    rw [outsideForce, pair, Finset.sum_pair ne]
    refine V.valuation.map_add_lt ?_ ?_
    · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V e₁ s]
      exact (outer_to_top H G out₁ zs).2.2.2.1
    · rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V e₂ s]
      exact (outer_to_top H G out₂ zs).2.2.2.1
  have Fz_l : V.valuation (outsideForce μ u z S l) < a := by
    have hsum := center_cut H.E S
    rw [← Finset.sum_erase_add _ _ hl, ← Finset.sum_erase_add _ _ hl] at hsum
    have htot := H.zsum G
    rw [← Finset.sum_erase_add _ _ hl] at htot
    have hrest : V.valuation (∑ s ∈ S', m μ s * outsideForce μ u z S s) < a := by
      apply smallSum H.ap; intro s hs
      rw [map_mul, mval H.hv H.hm, one_mul]; exact Fz_top s hs
    have hsub := V.valuation.map_sub_lt htot hrest
    rw [show (∑ s ∈ S', m μ s * z s + m μ l * z l) -
        ∑ s ∈ S', m μ s * outsideForce μ u z S s = m μ l * outsideForce μ u z S l by
          linear_combination hsum,
      map_mul, mval H.hv H.hm, one_mul] at hsub
    exact hsub
  have Fz_all : ∀ s ∈ S, V.valuation (outsideForce μ u z S s) < a := by
    intro s hs; by_cases sl : s = l
    · exact sl ▸ Fz_l
    · exact Fz_top s (Finset.mem_erase.mpr ⟨sl, hs⟩)
  have wsum_le : V.valuation (∑ s ∈ S, m μ s * w s) ≤ b := by
    apply V.valuation.map_sum_le; intro s hs
    rw [map_mul, mval H.hv H.hm, one_mul]; exact (box_mem.mp hs).2
  have Fw_l : V.valuation (outsideForce μ u w S l) ≤ b := by
    have hsum := center_cut H.E.swap S
    have hsplit : ∑ i ∈ S, m μ i * outsideForce μ u w S i =
        ∑ s ∈ S', m μ s * outsideForce μ u w S s + m μ l * outsideForce μ u w S l :=
      (Finset.sum_erase_add _ _ hl).symm
    rw [hsplit] at hsum
    have hrest : V.valuation (∑ s ∈ S', m μ s * outsideForce μ u w S s) < b := by
      apply smallSum H.bp; intro s hs
      rw [map_mul, mval H.hv H.hm, one_mul]; exact Fw_top s hs
    have hsub := V.valuation.map_sub_le wsum_le hrest.le
    rw [show ∑ s ∈ S, m μ s * w s - ∑ s ∈ S', m μ s * outsideForce μ u w S s =
        m μ l * outsideForce μ u w S l by linear_combination hsum,
      map_mul, mval H.hv H.hm, one_mul] at hsub
    exact hsub
  have Fw_all : ∀ s ∈ S, V.valuation (outsideForce μ u w S s) ≤ b := by
    intro s hs; by_cases sl : s = l
    · exact sl ▸ Fw_l
    · exact (Fw_top s (Finset.mem_erase.mpr ⟨sl, hs⟩)).le
  have znet_le : ∀ s ∈ S, V.valuation (z s - outsideForce μ u z S s) ≤ a := fun s hs =>
    V.valuation.map_sub_le (G s) (Fz_all s hs).le
  have znet_l : V.valuation (z l - outsideForce μ u z S l) < a :=
    V.valuation.map_sub_lt zl Fz_l
  have znet_top : ∀ s ∈ S', V.valuation (z s - outsideForce μ u z S s) = a := fun s hs =>
    (V.valuation.map_sub_eq_of_lt_left ((Fz_top s hs).trans_eq
      (full s (Finset.mem_of_mem_erase hs) (Finset.mem_erase.mp hs).1).symm)).trans
      (full s (Finset.mem_of_mem_erase hs) (Finset.mem_erase.mp hs).1)
  have wnet_le : ∀ s ∈ S, V.valuation (w s - outsideForce μ u w S s) ≤ b := fun s hs =>
    V.valuation.map_sub_le (box_mem.mp hs).2 (Fw_all s hs)
  have wnet_top : ∀ s ∈ S', V.valuation (w s) = b →
      V.valuation (w s - outsideForce μ u w S s) = b := fun s hs ws =>
    (V.valuation.map_sub_eq_of_lt_left ((Fw_top s hs).trans_eq ws.symm)).trans ws
  have wnet_top_lt : ∀ s ∈ S', V.valuation (w s) < b →
      V.valuation (w s - outsideForce μ u w S s) < b := fun s hs ws =>
    V.valuation.map_sub_lt ws (Fw_top s hs)
  have zsum_S' : V.valuation (∑ s ∈ S', m μ s * z s) < a := by
    have htot := H.zsum G
    rw [← Finset.sum_erase_add _ _ hl] at htot
    have hsub := V.valuation.map_sub_lt htot
      (show V.valuation (m μ l * z l) < a by rw [map_mul, mval H.hv H.hm, one_mul]; exact zl)
    rwa [add_sub_cancel_right] at hsub
  obtain ⟨i₀, hi₀⟩ := H.corner
  have hi₀_S : i₀ ∈ S := corner_in hi₀
  have hi₀_z : V.valuation (z i₀) = a := (corner_iff.mp hi₀).1
  have hi₀_w : V.valuation (w i₀) = b := (corner_iff.mp hi₀).2
  have hi₀_S' : i₀ ∈ S' := Finset.mem_erase.mpr ⟨fun h => zl.ne (h ▸ hi₀_z), hi₀_S⟩
  have z_gap_l : ∀ s ∈ S', V.valuation (z s - z l) = a := fun s hs =>
    (V.valuation.map_sub_eq_of_lt_left (zl.trans_eq (full s (Finset.mem_of_mem_erase hs)
      (Finset.mem_erase.mp hs).1).symm)).trans (full s (Finset.mem_of_mem_erase hs)
      (Finset.mem_erase.mp hs).1)
  have card_eq_four {p q r t : I} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (ht : t ∈ S)
      (pq : p ≠ q) (pr : p ≠ r) (pt : p ≠ t) (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) :
      S = {p, q, r, t} :=
    (Finset.eq_of_subset_of_card_le (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by rw [n]; simp [pq, pr, pt, qr, qt, rt])).symm
  -- Split into Branch I (some pair in S' shares z-fibre) and Branch II (all z-gaps in S equal a)
  by_cases hbranch : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → V.valuation (z x - z y) = a
  · -- BRANCH II: all 6 pairwise z-gaps in S equal a
    have zgap_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → V.valuation (z x - z y) = a := by
      intro x hx y hy xy
      by_cases xl : x = l
      · subst x
        rw [V.valuation.map_sub_swap]
        exact z_gap_l y (Finset.mem_erase.mpr ⟨xy.symm, hy⟩)
      by_cases yl : y = l
      · subst y
        exact z_gap_l x (Finset.mem_erase.mpr ⟨xl, hx⟩)
      exact hbranch x (Finset.mem_erase.mpr ⟨xl, hx⟩) y (Finset.mem_erase.mpr ⟨yl, hy⟩) xy
    obtain ⟨j₀, hj₀_S, hj₀_ne, hj₀_f⟩ :=
      internal_exists_big H.E.swap H.hm H.hv H.bp (wnet_top i₀ hi₀_S' hi₀_w).ge
    have hj₀_u : a * b ≤ V.valuation (u i₀ j₀) := by
      have m := force_z_mul_w (V := V) H.E.swap hj₀_ne.symm
      rw [zgap_S i₀ hi₀_S j₀ hj₀_S hj₀_ne.symm] at m
      rw [← m, mul_comm a b]
      exact mul_le_mul_of_nonneg_right hj₀_f H.ap.le
    let P := (S ×ˢ S).filter fun t => t.1 ≠ t.2
    obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ := Finset.exists_max_image P
      (fun t => V.valuation (u t.1 t.2)) ⟨(i₀, j₀),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₀_S, hj₀_S⟩, hj₀_ne.symm⟩⟩
    let M := V.valuation (u p q)
    have hpS : p ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpq_mem).1).1
    have hqS : q ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpq_mem).1).2
    have pq : p ≠ q := (Finset.mem_filter.mp hpq_mem).2
    have M_ge : a * b ≤ M :=
      hj₀_u.trans (hpq_max (i₀, j₀)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₀_S, hj₀_S⟩, hj₀_ne.symm⟩))
    have M_gt1 : 1 < M := H.large.trans_le M_ge
    have Mpos : 0 < M := zero_lt_one.trans M_gt1
    have M_best {x y : I} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) : V.valuation (u x y) ≤ M :=
      hpq_max (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, xy⟩)
    let δ₀ := (M ^ 2 * a)⁻¹
    have δ₀p : 0 < δ₀ := inv_pos.mpr (mul_pos (pow_pos Mpos 2) H.ap)
    have met₀ : M ^ 2 * a * δ₀ = 1 := mul_inv_cancel₀ (mul_pos (pow_pos Mpos 2) H.ap).ne'
    have δ₀_lt_ainv : δ₀ < a⁻¹ := by
      apply lt_of_mul_lt_mul_left _ H.ap.le
      rw [mul_inv_cancel₀ H.ap.ne']
      apply lt_of_mul_lt_mul_left _ (pow_pos Mpos 2).le
      rw [mul_one, ← mul_assoc, met₀]
      exact one_lt_pow₀ M_gt1 (by decide : 2 ≠ 0)
    have δ₀_lt_b : δ₀ < b := δ₀_lt_ainv.trans ainv_lt_b
    have wpq : V.valuation (w p - w q) = δ₀ :=
      dw_eq_of_metric H.E pq (zgap_S p hpS q hqS pq) rfl met₀ H.ap Mpos
    have peak_gt : a < M ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ M_gt1 (by decide))
    -- Pick r ∈ S \ {p, q} attaining M by p's z-row, and s ∈ S \ {p, q, r}
    have ex_r : ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ V.valuation (u p r) = M := by
      by_contra! no
      apply internal_no_solo H.E H.hm H.hv hqS
      · rw [force, map_mul, map_pow, zgap_S p hpS q hqS pq]
        exact (znet_le p hpS).trans_lt peak_gt
      · intro t ht tp tq
        rw [force, map_mul, map_pow, zgap_S p hpS t ht tp.symm,
          force, map_mul, map_pow, zgap_S p hpS q hqS pq]
        exact mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ ((M_best hpS ht tp.symm).lt_of_ne (no t ht tp tq)) zero_le
            (by decide : 3 ≠ 0)) H.ap
    obtain ⟨r, hrS, rp, rq, upr⟩ := ex_r
    have wpr : V.valuation (w p - w r) = δ₀ :=
      dw_eq_of_metric H.E rp.symm (zgap_S p hpS r hrS rp.symm) upr met₀ H.ap Mpos
    have wqr_le : V.valuation (w q - w r) ≤ δ₀ := by
      rw [show w q - w r = (w p - w r) - (w p - w q) by ring]
      exact V.valuation.map_sub_le wpr.le wpq.le
    have uqr : V.valuation (u q r) = M :=
      (M_best hqS hrS rq.symm).antisymm
        (inv_ge_of_metric H.E rq.symm (zgap_S q hqS r hrS rq.symm) wqr_le met₀ H.ap δ₀p)
    have wqr : V.valuation (w q - w r) = δ₀ :=
      dw_eq_of_metric H.E rq.symm (zgap_S q hqS r hrS rq.symm) uqr met₀ H.ap Mpos
    have ex_s : ∃ s ∈ S, s ≠ p ∧ s ≠ q ∧ s ≠ r := by
      by_contra! no
      have sub : S ⊆ ({p, q, r} : Finset I) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases tp : t = p
        · exact .inl tp
        by_cases tq : t = q
        · exact .inr (.inl tq)
        · exact .inr (.inr (no t ht tp tq))
      have := Finset.card_le_card sub
      have h3 : ({p, q, r} : Finset I).card ≤ 3 :=
        (Finset.card_insert_le ..).trans (by
          exact Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
      have nS : S.card = 4 := n
      omega
    obtain ⟨s, hsS, sp, sq, sr⟩ := ex_s
    have S_eq : S = {p, q, r, s} := card_eq_four hpS hqS hrS hsS pq rp.symm sp.symm rq.symm sq.symm sr.symm
    rcases hcase with ⟨hz1, hz2, hzl⟩ | ⟨hwsum, hfw_all⟩
    · -- Case A1 or Case B
      by_cases hws : V.valuation (w s - w p) ≤ δ₀
      · have hcong := energy_congr_at H G pair ne hl full hz1 hz2 hzl (box_mem.mp hpS).2
        have hsum_sm : V.valuation (2 * ∑ t ∈ S', m μ t * (z t - z l) * (w t - w p)) < 1 := by
          rw [map_mul, val_two H.hv, one_mul]
          apply smallSum one_pos; intro t ht
          have htS := Finset.mem_of_mem_erase ht
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul, z_gap_l t ht]
          have hwt : V.valuation (w t - w p) ≤ δ₀ := by
            rw [S_eq] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
            rcases htS with rfl | rfl | rfl | rfl
            · simp
            · rw [V.valuation.map_sub_swap]; exact wpq.le
            · rw [V.valuation.map_sub_swap]; exact wpr.le
            · exact hws
          exact (mul_lt_mul_of_pos_left (hwt.trans_lt δ₀_lt_ainv) H.ap).trans_eq
            (mul_inv_cancel₀ H.ap.ne')
        have h := V.valuation.map_add_lt hcong hsum_sm
        rwa [sub_add_cancel] at h
      · push Not at hws
        by_cases sl : s = l
        · subst s
          have hcong := energy_congr_at H G pair ne hl full hz1 hz2 hzl (box_mem.mp hpS).2
          have hsum_sm : V.valuation (2 * ∑ t ∈ S', m μ t * (z t - z l) * (w t - w p)) < 1 := by
            rw [map_mul, val_two H.hv, one_mul]
            apply smallSum one_pos; intro t ht
            have htS := Finset.mem_of_mem_erase ht
            have htl := (Finset.mem_erase.mp ht).1
            rw [map_mul, map_mul, mval H.hv H.hm, one_mul, z_gap_l t ht]
            have hwt : V.valuation (w t - w p) ≤ δ₀ := by
              rw [S_eq] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · simp
              · rw [V.valuation.map_sub_swap]; exact wpq.le
              · rw [V.valuation.map_sub_swap]; exact wpr.le
              · exact (htl rfl).elim
            exact (mul_lt_mul_of_pos_left (hwt.trans_lt δ₀_lt_ainv) H.ap).trans_eq
              (mul_inv_cancel₀ H.ap.ne')
          have h := V.valuation.map_add_lt hcong hsum_sm
          rwa [sub_add_cancel] at h
        · exfalso
          have hsS' : s ∈ S' := Finset.mem_erase.mpr ⟨sl, hsS⟩
          have hcong := energy_congr_at H G pair ne hl full hz1 hz2 hzl (box_mem.mp hpS).2
          have hrest_sm : V.valuation (2 * ∑ t ∈ S'.erase s,
              m μ t * (z t - z l) * (w t - w p)) < 1 := by
            rw [map_mul, val_two H.hv, one_mul]
            apply smallSum one_pos; intro t ht
            have hts := (Finset.mem_erase.mp ht).1
            have ht' := Finset.mem_of_mem_erase ht
            have htS := Finset.mem_of_mem_erase ht'
            rw [map_mul, map_mul, mval H.hv H.hm, one_mul, z_gap_l t ht']
            have hwt : V.valuation (w t - w p) ≤ δ₀ := by
              rw [S_eq] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · simp
              · rw [V.valuation.map_sub_swap]; exact wpq.le
              · rw [V.valuation.map_sub_swap]; exact wpr.le
              · exact (hts rfl).elim
            exact (mul_lt_mul_of_pos_left (hwt.trans_lt δ₀_lt_ainv) H.ap).trans_eq
              (mul_inv_cancel₀ H.ap.ne')
          have hs_term_le : V.valuation (2 * (m μ s * (z s - z l) * (w s - w p))) ≤ 1 := by
            have heq : 2 * (m μ s * (z s - z l) * (w s - w p)) =
                sectionEnergy μ u S S -
                ((sectionEnergy μ u S S - 2 * ∑ t ∈ S', m μ t * (z t - z l) * (w t - w p)) +
                 2 * ∑ t ∈ S'.erase s, m μ t * (z t - z l) * (w t - w p)) := by
              rw [← Finset.sum_erase_add _ _ hsS']; ring
            rw [heq]
            exact V.valuation.map_sub_le S_le (V.valuation.map_add_lt hcong hrest_sm).le
          rw [map_mul, val_two H.hv, one_mul, map_mul, map_mul, mval H.hv H.hm, one_mul,
            z_gap_l s hsS'] at hs_term_le
          let δ' := V.valuation (w s - w p)
          have hδ'_le : δ' ≤ a⁻¹ := by
            apply le_of_mul_le_mul_left _ H.ap
            rwa [mul_inv_cancel₀ H.ap.ne']
          have hδ'_lt_b : δ' < b := hδ'_le.trans_lt ainv_lt_b
          have hδ'p : 0 < δ' := δ₀p.trans hws
          have wsq : V.valuation (w s - w q) = δ' := by
            rw [show w s - w q = (w s - w p) + (w p - w q) by ring]
            exact V.valuation.map_add_eq_of_lt_left (wpq.trans_lt hws)
          have wsr : V.valuation (w s - w r) = δ' := by
            rw [show w s - w r = (w s - w p) + (w p - w r) by ring]
            exact V.valuation.map_add_eq_of_lt_left (wpr.trans_lt hws)
          let K₀ := V.valuation (u s p)
          have K₀p : 0 < K₀ := Cancellation.inverse_pos H.E V sp
          have metK : K₀ ^ 2 * a * δ' = 1 := by
            have m := Cancellation.metric H.E V sp
            rwa [zgap_S s hsS p hpS sp] at m
          have K₀_lt_M : K₀ < M := inv_lt_of_metric H.E sp (zgap_S s hsS p hpS sp) hws met₀ H.ap Mpos
          have usq : V.valuation (u s q) = K₀ :=
            inv_eq_of_metric H.E sq (zgap_S s hsS q hqS sq) wsq metK H.ap hδ'p
          have usr : V.valuation (u s r) = K₀ :=
            inv_eq_of_metric H.E sr (zgap_S s hsS r hrS sr) wsr metK H.ap hδ'p
          have ws_eq_b : V.valuation (w s) = b := by
            have h0 : V.valuation (w i₀ - w s) < b := by
              rw [S_eq] at hi₀_S; simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_S
              rcases hi₀_S with rfl | rfl | rfl | rfl
              · rw [V.valuation.map_sub_swap]; exact hδ'_lt_b
              · rw [V.valuation.map_sub_swap]; exact wsq.trans_lt hδ'_lt_b
              · rw [V.valuation.map_sub_swap]; exact wsr.trans_lt hδ'_lt_b
              · simpa using H.bp
            exact fibre_value hi₀_w (fibre_iff.mpr (by rwa [V.valuation.map_sub_swap]))
          obtain ⟨t₀, ht₀_S, ht₀_ne, ht₀_f⟩ :=
            internal_exists_big H.E.swap H.hm H.hv H.bp (wnet_top s hsS' ws_eq_b).ge
          have K₀_ge : a * b ≤ K₀ := by
            have ht₀_u : V.valuation (u s t₀) = K₀ := by
              rw [S_eq] at ht₀_S; simp only [Finset.mem_insert, Finset.mem_singleton] at ht₀_S
              rcases ht₀_S with rfl | rfl | rfl | rfl
              · rfl
              · exact usq
              · exact usr
              · exact (ht₀_ne rfl).elim
            have m := force_z_mul_w (V := V) H.E.swap ht₀_ne.symm
            rw [zgap_S s hsS t₀ ht₀_S ht₀_ne.symm, ht₀_u] at m
            rw [← m, mul_comm a b]
            exact mul_le_mul_of_nonneg_right ht₀_f H.ap.le
          have ab_lt_M : a * b < M := K₀_ge.trans_lt K₀_lt_M
          have b_lt_Mδ : b < M ^ 3 * δ₀ := by
            apply lt_of_mul_lt_mul_right _ H.ap.le
            rw [mul_comm b a]
            have : M ^ 3 * δ₀ * a = M := by
              calc M ^ 3 * δ₀ * a = M * (M ^ 2 * a * δ₀) := by rw [pow_succ' M 2]; ac_rfl
                _ = M := by rw [met₀, mul_one]
            exact ab_lt_M.trans_eq this.symm
          have fws_lt {x : I} (hx : x ∈ ({p, q, r} : Finset I)) :
              V.valuation (force u w x s) < M ^ 3 * δ₀ := by
            have hux : V.valuation (u s x) = K₀ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · rfl
              · exact usq
              · exact usr
            have hxS : x ∈ S := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have xne : x ≠ s := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact sp.symm
              · exact sq.symm
              · exact sr.symm
            rw [force_flip H.E.swap V s x]
            apply lt_of_mul_lt_mul_right _ H.ap.le
            have m1 := force_z_mul_w (V := V) H.E.swap xne.symm
            rw [zgap_S s hsS x hxS xne.symm, hux] at m1
            rw [m1]
            have m2 : M ^ 3 * δ₀ * a = M := by
              calc M ^ 3 * δ₀ * a = M * (M ^ 2 * a * δ₀) := by rw [pow_succ' M 2]; ac_rfl
                _ = M := by rw [met₀, mul_one]
            exact K₀_lt_M.trans_eq m2.symm
          have fzs_lt {x : I} (hx : x ∈ ({p, q, r} : Finset I)) :
              V.valuation (force u z x s) < M ^ 3 * a := by
            have hux : V.valuation (u s x) = K₀ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · rfl
              · exact usq
              · exact usr
            have hxS : x ∈ S := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have xne : x ≠ s := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact sp.symm
              · exact sq.symm
              · exact sr.symm
            rw [force, map_mul, map_pow, H.E.symm x s, hux, zgap_S x hxS s hsS xne]
            exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ K₀_lt_M zero_le (by decide : 3 ≠ 0)) H.ap
          have fz_pair {x y w' : I} (hxy_in : ({x, y, w'} : Finset I) = {p, q, r})
              (hxS : x ∈ S) (hyS : y ∈ S) (hwS : w' ∈ S) (yw : y ≠ w') :
              V.valuation (m μ y * force u z x y + m μ w' * force u z x w') < M ^ 3 * a := by
            have hx3 : x ∈ ({p, q, r} : Finset I) := by rw [← hxy_in]; simp
            have hy3 : y ∈ ({p, q, r} : Finset I) := by rw [← hxy_in]; simp
            have hw3 : w' ∈ ({p, q, r} : Finset I) := by rw [← hxy_in]; simp
            refine internal_pair_cancel H.E H.hm H.hv hyS hwS yw
              ((znet_le x hxS).trans_lt peak_gt) fun t ht tx ty tw => ?_
            have hts : t = s := by
              rw [S_eq] at ht
              have ht' : t ∈ ({p, q, r} : Finset I) ∨ t = s := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
                rcases ht with rfl | rfl | rfl | rfl
                · exact .inl (.inl rfl)
                · exact .inl (.inr (.inl rfl))
                · exact .inl (.inr (.inr rfl))
                · exact .inr rfl
              rcases ht' with h3 | hs'
              · rw [← hxy_in] at h3
                simp only [Finset.mem_insert, Finset.mem_singleton] at h3
                rcases h3 with rfl | rfl | rfl <;> contradiction
              · exact hs'
            exact hts ▸ fzs_lt hx3
          have fw_pair {x y w' : I} (hxy_in : ({x, y, w'} : Finset I) = {p, q, r})
              (hxS : x ∈ S) (hyS : y ∈ S) (hwS : w' ∈ S) (yw : y ≠ w') :
              V.valuation (m μ y * force u w x y + m μ w' * force u w x w') < M ^ 3 * δ₀ := by
            have hx3 : x ∈ ({p, q, r} : Finset I) := by rw [← hxy_in]; simp
            refine internal_pair_cancel H.E.swap H.hm H.hv hyS hwS yw
              ((wnet_le x hxS).trans_lt b_lt_Mδ) fun t ht tx ty tw => ?_
            have hts : t = s := by
              rw [S_eq] at ht
              have ht' : t ∈ ({p, q, r} : Finset I) ∨ t = s := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
                rcases ht with rfl | rfl | rfl | rfl
                · exact .inl (.inl rfl)
                · exact .inl (.inr (.inl rfl))
                · exact .inl (.inr (.inr rfl))
                · exact .inr rfl
              rcases ht' with h3 | hs'
              · rw [← hxy_in] at h3
                simp only [Finset.mem_insert, Finset.mem_singleton] at h3
                rcases h3 with rfl | rfl | rfl <;> contradiction
              · exact hs'
            exact hts ▸ fws_lt hx3
          have hmid := zero_force_triple_midpoint H.E H.hm H.hv H.ap Mpos δ₀p pq rp.symm rq.symm
            rfl upr uqr (zgap_S p hpS q hqS pq) (zgap_S p hpS r hrS rp.symm)
            (zgap_S q hqS r hrS rq.symm) wpq wpr wqr
            (fz_pair rfl hpS hqS hrS rq.symm)
            (fz_pair (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm) hqS hpS hrS rp.symm)
            (fw_pair rfl hpS hqS hrS rq.symm)
          -- Helper to refute any permutation {x, y, f} = {p, q, r} with f = 5
          have kill_mid {x y f : I} (heq3 : ({x, y, f} : Finset I) = {p, q, r})
              (xy : x ≠ y) (xf : x ≠ f) (yf : y ≠ f)
              (mx : mass μ x = 1) (my : mass μ y = 1) (mf : mass μ f = 1 / 4) (hf5 : f = 5)
              (mid : V.valuation (z x + z y - 2 * z f) < a) : False := by
            have hx3 : x ∈ ({p, q, r} : Finset I) := by rw [← heq3]; simp
            have hy3 : y ∈ ({p, q, r} : Finset I) := by rw [← heq3]; simp
            have hf3 : f ∈ ({p, q, r} : Finset I) := by rw [← heq3]; simp
            have hmemS {t : I} (ht : t ∈ ({p, q, r} : Finset I)) : t ∈ S := by
              rw [S_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
              rcases ht with rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr (.inl rfl))
            have hne_s {t : I} (ht : t ∈ ({p, q, r} : Finset I)) : s ≠ t := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact sp
              · exact sq
              · exact sr
            have hw_lt {t₁ t₂ : I} (h1 : t₁ ∈ ({p, q, r} : Finset I))
                (h2 : t₂ ∈ ({p, q, r} : Finset I)) : V.valuation (w t₁ - w t₂) < δ' := by
              have hb {t : I} (ht : t ∈ ({p, q, r} : Finset I)) : V.valuation (w t - w p) ≤ δ₀ := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                · simp
                · rw [V.valuation.map_sub_swap]; exact wpq.le
                · rw [V.valuation.map_sub_swap]; exact wpr.le
              rw [show w t₁ - w t₂ = (w t₁ - w p) - (w t₂ - w p) by ring]
              exact (V.valuation.map_sub_le (hb h1) (hb h2)).trans_lt hws
            have hws_eq {t : I} (ht : t ∈ ({p, q, r} : Finset I)) : V.valuation (w s - w t) = δ' := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rfl
              · exact wsq
              · exact wsr
            have hus_eq {t : I} (ht : t ∈ ({p, q, r} : Finset I)) : V.valuation (u s t) = K₀ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rfl
              · exact usq
              · exact usr
            have hS_eq' : S = {x, y, f, s} := by
              have h1 : S = insert s ({p, q, r} : Finset I) := by
                rw [S_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                  fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
              rw [h1, ← heq3]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
            have hl_in3 : l ∈ ({x, y, f} : Finset I) := by
              have hlS : l ∈ S := hl
              rw [hS_eq'] at hlS
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlS ⊢
              rcases hlS with h | h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr h)
              · exact (sl h.symm).elim
            have zrow_s : V.valuation (m μ f * force u z s f + m μ x * force u z s x +
                m μ y * force u z s y) < K₀ ^ 3 * a := by
              have hid' := cut_identity H.E S s
              have hS4 : S = insert s {f, x, y} := by
                rw [hS_eq']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                  fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
              rw [show ∑ t ∈ S, m μ t * force u z s t =
                  ∑ t ∈ insert s ({f, x, y} : Finset I), m μ t * force u z s t by rw [hS4],
                Finset.sum_insert (by simp [hne_s hf3, hne_s hx3, hne_s hy3]),
                Finset.sum_insert (by simp [xf.symm, yf.symm]), Finset.sum_pair xy] at hid'
              have hss : force u z s s = 0 := by simp [force]
              rw [hss, mul_zero, zero_add] at hid'
              have hK_gt1 : 1 < K₀ := H.large.trans_le K₀_ge
              have hKpk : a < K₀ ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ hK_gt1 (by decide))
              rw [show m μ f * force u z s f + m μ x * force u z s x + m μ y * force u z s y =
                  z s - outsideForce μ u z S s by linear_combination hid']
              exact (znet_le s hsS).trans_lt hKpk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl_in3
            rcases hl_in3 with hlx | hly | hlf
            · subst l
              have hS'eq : S' = {y, f, s} := by
                ext t; simp only [S', Finset.mem_erase, hS_eq', Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun ⟨htl, ht⟩ => ht.resolve_left htl,
                  fun ht => ⟨by rcases ht with rfl | rfl | rfl
                                · exact xy.symm
                                · exact xf.symm
                                · exact hne_s hx3, Or.inr ht⟩⟩
              rw [hS'eq, Finset.sum_insert (by simp [yf, (hne_s hy3).symm]),
                Finset.sum_pair (hne_s hf3).symm] at zsum_S'
              exact four_body_ratio_absurd H.E H.hm H.hv (hne_s hy3) (hne_s hx3) (hne_s hf3)
                yf.symm xf.symm xy.symm H.ap hδ'p K₀p
                (full f (hmemS hf3) xf.symm) (full s hsS sl) zl
                (by rwa [add_comm (z y)]) (by rwa [← add_assoc] at zsum_S') mf my mx
                (hws_eq hf3) (hws_eq hy3) (hws_eq hx3) (hw_lt hf3 hx3) (hw_lt hy3 hx3)
                (hus_eq hf3) (hus_eq hy3) (hus_eq hx3) metK
                (by convert zrow_s using 1; ring)
            · subst l
              have hS'eq : S' = {x, f, s} := by
                ext t; simp only [S', Finset.mem_erase, hS_eq', Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun ⟨htl, ht⟩ => by
                  rcases ht with rfl | rfl | rfl | rfl
                  · exact .inl rfl
                  · exact (htl rfl).elim
                  · exact .inr (.inl rfl)
                  · exact .inr (.inr rfl),
                  fun ht => ⟨by rcases ht with rfl | rfl | rfl
                                · exact xy
                                · exact yf.symm
                                · exact hne_s hy3, by
                                  rcases ht with rfl | rfl | rfl <;> simp⟩⟩
              rw [hS'eq, Finset.sum_insert (by simp [xf, (hne_s hx3).symm]),
                Finset.sum_pair (hne_s hf3).symm] at zsum_S'
              exact four_body_ratio_absurd H.E H.hm H.hv (hne_s hx3) (hne_s hy3) (hne_s hf3)
                xf.symm yf.symm xy H.ap hδ'p K₀p
                (full f (hmemS hf3) yf.symm) (full s hsS sl) zl
                mid (by rwa [← add_assoc] at zsum_S') mf mx my
                (hws_eq hf3) (hws_eq hx3) (hws_eq hy3) (hw_lt hf3 hy3) (hw_lt hx3 hy3)
                (hus_eq hf3) (hus_eq hx3) (hus_eq hy3) metK zrow_s
            · subst l
              have hS'eq : S' = {x, y, s} := by
                ext t; simp only [S', Finset.mem_erase, hS_eq', Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun ⟨htl, ht⟩ => by
                  rcases ht with rfl | rfl | rfl | rfl
                  · exact .inl rfl
                  · exact .inr (.inl rfl)
                  · exact (htl rfl).elim
                  · exact .inr (.inr rfl),
                  fun ht => ⟨by rcases ht with rfl | rfl | rfl
                                · exact xf
                                · exact yf
                                · exact hne_s hf3, by
                                  rcases ht with rfl | rfl | rfl <;> simp⟩⟩
              have ms : mass μ s = 1 := ordinary μ fun h => hne_s hf3 (h.trans hf5.symm)
              rw [hS'eq, Finset.sum_insert (by simp [xy, (hne_s hx3).symm]),
                Finset.sum_pair (hne_s hy3).symm,
                ← real_mass, ← real_mass, ← real_mass, mx, my, ms,
                map_one, one_mul, one_mul, one_mul, ← add_assoc] at zsum_S'
              have hxy_sm : V.valuation (z x + z y) < a := by
                have := V.valuation.map_add_lt mid
                  (show V.valuation (2 * z f) < a by rw [map_mul, val_two H.hv, one_mul]; exact zl)
                rwa [sub_add_cancel] at this
              have hzs_sm := V.valuation.map_sub_lt zsum_S' hxy_sm
              rw [add_sub_cancel_left] at hzs_sm
              exact hzs_sm.ne (full s hsS sl)
          rcases hmid with ⟨mp', mq', mr', _, hr5, hm'⟩ | ⟨mq', mr', mp', _, hp5, hm'⟩ |
              ⟨mp', mr', mq', _, hq5, hm'⟩
          · exact kill_mid rfl pq rp.symm rq.symm mp' mq' mr' hr5 hm'
          · exact kill_mid (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
              rq.symm pq.symm rp mq' mr' mp' hp5 hm'
          · exact kill_mid (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
              rp.symm pq rq mp' mr' mq' hq5 hm'
    · -- Case A2: ∑_S m w < b and all outsideForce_w < b -> immediate contradiction!
      exfalso
      have hw_q : V.valuation (w q - w p) < b := (V.valuation.map_sub_swap ..).trans_lt (wpq.trans_lt δ₀_lt_b)
      have hw_r : V.valuation (w r - w p) < b := (V.valuation.map_sub_swap ..).trans_lt (wpr.trans_lt δ₀_lt_b)
      obtain ⟨_, _, _, ws_b, wsp_b⟩ := four_ball_sum_small_forces_far H.hm H.hv H.bp
        pq rp.symm sp.symm rq.symm sq.symm sr.symm
        (fun t ht => by
          have htS : t ∈ S := by rwa [S_eq]
          exact (box_mem.mp htS).2)
        ⟨i₀, S_eq ▸ hi₀_S, hi₀_w⟩ hw_q hw_r (by change V.valuation (∑ s ∈ S, m μ s * w s) < b at hwsum; rwa [S_eq] at hwsum)
      have wsq_b : V.valuation (w s - w q) = b := by
        rw [show w s - w q = (w s - w p) + (w p - w q) by ring]
        exact (V.valuation.map_add_eq_of_lt_left (wpq.trans_lt (δ₀_lt_b.trans_eq wsp_b.symm))).trans wsp_b
      have wsr_b : V.valuation (w s - w r) = b := by
        rw [show w s - w r = (w s - w p) + (w p - w r) by ring]
        exact (V.valuation.map_add_eq_of_lt_left (wpr.trans_lt (δ₀_lt_b.trans_eq wsp_b.symm))).trans wsp_b
      have hnet_s : V.valuation (w s - outsideForce μ u w S s) = b :=
        (V.valuation.map_sub_eq_of_lt_left ((hfw_all s hsS).trans_eq ws_b.symm)).trans ws_b
      obtain ⟨t, htS, hts, hft⟩ := internal_exists_big H.E.swap H.hm H.hv H.bp hnet_s.ge
      have hwt : V.valuation (w s - w t) = b := by
        rw [S_eq] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
        rcases htS with rfl | rfl | rfl | rfl
        · exact wsp_b
        · exact wsq_b
        · exact wsr_b
        · exact (hts rfl).elim
      have hut_lt : V.valuation (u s t) < 1 :=
        small_inv H (zgap_S s hsS t htS hts.symm).ge hwt.ge
      rw [force, map_mul, map_pow, hwt] at hft
      exact (mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le hut_lt (by decide))).not_ge hft
  · -- BRANCH I: S' splits as 2 + 1 in z
    exfalso
    push Not at hbranch
    obtain ⟨a₁, ha₁_S', a₂, ha₂_S', a12, hne_a⟩ := hbranch
    have ha₁_S := Finset.mem_of_mem_erase ha₁_S'
    have ha₂_S := Finset.mem_of_mem_erase ha₂_S'
    have a₁l := (Finset.mem_erase.mp ha₁_S').1
    have a₂l := (Finset.mem_erase.mp ha₂_S').1
    have za₁ : V.valuation (z a₁) = a := full a₁ ha₁_S a₁l
    have za₂ : V.valuation (z a₂) = a := full a₂ ha₂_S a₂l
    have za12 : V.valuation (z a₁ - z a₂) < a :=
      (V.valuation.map_sub_le za₁.le za₂.le).lt_of_ne hne_a
    obtain ⟨a₃, ha₃_S', a31, a32⟩ := choose_third n' ha₁_S' ha₂_S' a12
    have ha₃_S := Finset.mem_of_mem_erase ha₃_S'
    have a₃l := (Finset.mem_erase.mp ha₃_S').1
    have za₃ : V.valuation (z a₃) = a := full a₃ ha₃_S a₃l
    have S'_eq : S' = {a₁, a₂, a₃} :=
      (Finset.eq_of_subset_of_card_le (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
        (by rw [n']; simp [a12, a31.symm, a32.symm])).symm
    have S_eq : S = {a₁, a₂, a₃, l} := card_eq_four ha₁_S ha₂_S ha₃_S hl
      a12 a31.symm a₁l a32.symm a₂l a₃l
    have za13 : V.valuation (z a₁ - z a₃) = a := by
      apply (V.valuation.map_sub_le za₁.le za₃.le).antisymm
      by_contra! lt
      have sm1 : V.valuation (m μ a₂ * (z a₁ - z a₂) + m μ a₃ * (z a₁ - z a₃)) < a :=
        V.valuation.map_add_lt
          (by rw [map_mul, mval H.hv H.hm, one_mul]; exact za12)
          (by rw [map_mul, mval H.hv H.hm, one_mul]; exact lt)
      rw [S'_eq, Finset.sum_insert (by simp [a12, a31.symm]), Finset.sum_pair a32.symm] at zsum_S'
      have bad := V.valuation.map_add_lt sm1 zsum_S'
      rw [show (m μ a₂ * (z a₁ - z a₂) + m μ a₃ * (z a₁ - z a₃)) +
          (m μ a₁ * z a₁ + (m μ a₂ * z a₂ + m μ a₃ * z a₃)) =
          (m μ a₁ + m μ a₂ + m μ a₃) * z a₁ by ring] at bad
      have mu : V.valuation (m μ a₁ + m μ a₂ + m μ a₃) = 1 := by
        have := mass_unit (S := {a₁, a₂, a₃}) H.hm H.hv (by simp)
        rw [Finset.sum_insert (by simp [a12, a31.symm]), Finset.sum_pair a32.symm] at this
        rwa [← add_assoc] at this
      rw [map_mul, mu, one_mul, za₁] at bad
      exact lt_irrefl _ bad
    have za23 : V.valuation (z a₂ - z a₃) = a := by
      rw [show z a₂ - z a₃ = (z a₁ - z a₃) - (z a₁ - z a₂) by ring]
      exact (V.valuation.map_sub_eq_of_lt_left (za12.trans_eq za13.symm)).trans za13
    have za3_all : ∀ t ∈ S, t ≠ a₃ → V.valuation (z a₃ - z t) = a := by
      intro t ht t3; rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (V.valuation.map_sub_swap ..).trans za13
      · exact (V.valuation.map_sub_swap ..).trans za23
      · exact (t3 rfl).elim
      · exact z_gap_l a₃ ha₃_S'
    have za1l : V.valuation (z a₁ - z l) = a := z_gap_l a₁ ha₁_S'
    have za2l : V.valuation (z a₂ - z l) = a := z_gap_l a₂ ha₂_S'
    let M := max (V.valuation (u a₃ a₁)) (max (V.valuation (u a₃ a₂)) (V.valuation (u a₃ l)))
    by_cases hM_le : M ≤ 1
    · -- Branch I.1: all u(a₃, t) ≤ 1 for t ∈ {a₁, a₂, l}
      have u3_le : ∀ t ∈ S, t ≠ a₃ → V.valuation (u a₃ t) ≤ 1 := by
        intro t ht t3; rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact (le_max_left ..).trans hM_le
        · exact ((le_max_left ..).trans (le_max_right ..)).trans hM_le
        · exact (t3 rfl).elim
        · exact ((le_max_right ..).trans (le_max_right ..)).trans hM_le
      have fw3_lt : ∀ t ∈ S, t ≠ a₃ → V.valuation (force u w a₃ t) < b := by
        intro t ht t3
        have m := force_z_mul_w (V := V) H.E.swap t3.symm
        rw [za3_all t ht t3] at m
        have le_ainv : V.valuation (force u w a₃ t) ≤ a⁻¹ := by
          apply le_of_mul_le_mul_right _ H.ap
          rw [inv_mul_cancel₀ H.ap.ne', m]; exact u3_le t ht t3
        exact le_ainv.trans_lt ainv_lt_b
      have wa₃_lt : V.valuation (w a₃) < b := by
        by_contra! ge
        have wa₃_eq := (box_mem.mp ha₃_S).2.antisymm ge
        obtain ⟨t, htS, hta3, hft⟩ :=
          internal_exists_big H.E.swap H.hm H.hv H.bp (wnet_top a₃ ha₃_S' wa₃_eq).ge
        exact hft.not_gt (fw3_lt t htS hta3)
      obtain ⟨t₁, ht₁S, ht₁3, ht₁f⟩ :=
        internal_exists_big H.E H.hm H.hv H.ap (znet_top a₃ ha₃_S').ge
      have ht₁_u : V.valuation (u a₃ t₁) = 1 := by
        apply (u3_le t₁ ht₁S ht₁3).antisymm
        rw [force, map_mul, map_pow, za3_all t₁ ht₁S ht₁3] at ht₁f
        by_contra! lt
        exact ht₁f.not_gt (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le lt (by decide)))
      have wt₁_lt : V.valuation (w t₁) < b := by
        have dw : V.valuation (w a₃ - w t₁) = a⁻¹ :=
          dw_eq_of_metric H.E ht₁3.symm (za3_all t₁ ht₁S ht₁3) ht₁_u (by
            rw [one_pow, one_mul, mul_inv_cancel₀ H.ap.ne']) H.ap one_pos
        rw [show w t₁ = w a₃ - (w a₃ - w t₁) by ring]
        exact V.valuation.map_sub_lt wa₃_lt (dw.trans_lt ainv_lt_b)
      -- Helper to kill Branch I.1 when one of {a₁, a₂} has V(w) = b
      have kill_I1 {b₁ b₂ : I} (b12 : b₁ ≠ b₂) (b13 : b₁ ≠ a₃) (b23 : b₂ ≠ a₃)
          (b1l : b₁ ≠ l) (b2l : b₂ ≠ l)
          (hb1S : b₁ ∈ S) (hb2S : b₂ ∈ S) (hb1S' : b₁ ∈ S') (hb2S' : b₂ ∈ S')
          (zb1 : V.valuation (z b₁) = a) (zb2 : V.valuation (z b₂) = a)
          (zb12 : V.valuation (z b₁ - z b₂) < a)
          (zb13 : V.valuation (z b₁ - z a₃) = a) (zb23 : V.valuation (z b₂ - z a₃) = a)
          (zb1l : V.valuation (z b₁ - z l) = a) (zb2l : V.valuation (z b₂ - z l) = a)
          (wb1 : V.valuation (w b₁) = b)
          (hS4 : S = {b₁, b₂, a₃, l}) : False := by
        have hfb13 : V.valuation (force u w b₁ a₃) < b := by
          rw [force_flip H.E.swap V a₃ b₁]; exact fw3_lt b₁ hb1S b13
        have hfb23 : V.valuation (force u w b₂ a₃) < b := by
          rw [force_flip H.E.swap V a₃ b₂]; exact fw3_lt b₂ hb2S b23
        have hzb13 : V.valuation (force u z b₁ a₃) ≤ a := by
          rw [force, map_mul, map_pow, zb13, H.E.symm b₁ a₃]
          exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (u3_le b₁ hb1S b13))
        have hzb23 : V.valuation (force u z b₂ a₃) ≤ a := by
          rw [force, map_mul, map_pow, zb23, H.E.symm b₂ a₃]
          exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (u3_le b₂ hb2S b23))
        have hzl3 : V.valuation (force u z l a₃) ≤ a := by
          rw [force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans (z_gap_l a₃ ha₃_S'),
            H.E.symm l a₃]
          exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (u3_le l hl a₃l.symm))
        have hfb1l_lt : V.valuation (force u w b₁ l) < b := by
          by_contra! ge
          have hub1l : a * b ≤ V.valuation (u b₁ l) := by
            have m := force_z_mul_w (V := V) H.E.swap b1l
            rw [zb1l] at m; rw [← m, mul_comm a b]
            exact mul_le_mul_of_nonneg_right ge H.ap.le
          have u1l_gt1 : 1 < V.valuation (u b₁ l) := H.large.trans_le hub1l
          have pk : a < V.valuation (force u z b₁ l) := by
            rw [force, map_mul, map_pow, zb1l]
            exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ u1l_gt1 (by decide))
          have hfl2 : V.valuation (force u z l b₂) = V.valuation (force u z l b₁) :=
            internal_two_balance H.E H.hm H.hv hb1S hb2S b12
              (lt_trans znet_l ((force_flip H.E V b₁ l).symm ▸ pk)) rfl fun t ht tl tb1 tb2 => by
                rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (tb1 rfl).elim
                · exact (tb2 rfl).elim
                · exact hzl3.trans_lt ((force_flip H.E V b₁ l).symm ▸ pk)
                · exact (tl rfl).elim
          rw [force_flip H.E V b₁ l, force, map_mul, map_pow,
            force, map_mul, map_pow,
            V.valuation.map_sub_swap (z l) (z b₂), zb2l, zb1l] at hfl2
          have hu2l : V.valuation (u l b₂) = V.valuation (u b₁ l) :=
            (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hfl2)
          have hwb1l : V.valuation (w b₁ - w l) < b := by
            have m := Cancellation.metric H.E V b1l; rw [zb1l] at m
            have : V.valuation (w b₁ - w l) < a⁻¹ := by
              apply lt_of_mul_lt_mul_left _ H.ap.le
              rw [mul_inv_cancel₀ H.ap.ne', ← m]
              have hp : 0 < a * V.valuation (w b₁ - w l) := mul_pos H.ap (Cancellation.gap_pos H.E.swap V b1l)
              rw [mul_assoc]
              exact lt_mul_of_one_lt_left hp (one_lt_pow₀ u1l_gt1 (by decide : 2 ≠ 0))
            exact this.trans ainv_lt_b
          have hwb2l : V.valuation (w b₂ - w l) < b := by
            have m := Cancellation.metric H.E V b2l; rw [zb2l, H.E.symm b₂ l, hu2l] at m
            have : V.valuation (w b₂ - w l) < a⁻¹ := by
              apply lt_of_mul_lt_mul_left _ H.ap.le
              rw [mul_inv_cancel₀ H.ap.ne', ← m]
              have hp : 0 < a * V.valuation (w b₂ - w l) := mul_pos H.ap (Cancellation.gap_pos H.E.swap V b2l)
              rw [mul_assoc]
              exact lt_mul_of_one_lt_left hp (one_lt_pow₀ u1l_gt1 (by decide : 2 ≠ 0))
            exact this.trans ainv_lt_b
          have hwl_b : V.valuation (w l) = b := fibre_value wb1 (fibre_iff.mpr (by rwa [V.valuation.map_sub_swap]))
          have hwb2_b : V.valuation (w b₂) = b := (fibre_value hwl_b (fibre_iff.mpr hwb2l))
          rw [hS4] at ht₁S; simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁S
          rcases ht₁S with rfl | rfl | rfl | rfl
          · exact (wt₁_lt.ne wb1).elim
          · exact (wt₁_lt.ne hwb2_b).elim
          · exact (ht₁3 rfl).elim
          · exact (wt₁_lt.ne hwl_b).elim
        have hfb12 : V.valuation (force u w b₁ b₂) = b := by
          have hnet := wnet_top b₁ hb1S' wb1
          have hid := cut_identity H.E.swap S b₁
          rw [← Finset.sum_erase_add _ _ hb2S] at hid
          have sm : V.valuation (∑ t ∈ S.erase b₂, m μ t * force u w b₁ t) < b := by
            apply smallSum H.bp; intro t ht
            rw [map_mul, mval H.hv H.hm, one_mul]
            have htS := Finset.mem_of_mem_erase ht
            have tb2 := (Finset.mem_erase.mp ht).1
            rw [hS4] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
            rcases htS with rfl | rfl | rfl | rfl
            · simp [force, H.bp]
            · exact (tb2 rfl).elim
            · exact hfb13
            · exact hfb1l_lt
          have eq : m μ b₂ * force u w b₁ b₂ =
              (w b₁ - outsideForce μ u w S b₁) - ∑ t ∈ S.erase b₂, m μ t * force u w b₁ t := by
            linear_combination hid
          have fv := congrArg V.valuation eq
          rw [V.valuation.map_sub_eq_of_lt_left (sm.trans_eq hnet.symm), hnet,
            map_mul, mval H.hv H.hm, one_mul] at fv
          exact fv
        by_cases hwb2 : V.valuation (w b₂) < b
        · have hwb12 : V.valuation (w b₁ - w b₂) = b :=
            (V.valuation.map_sub_eq_of_lt_left (hwb2.trans_eq wb1.symm)).trans wb1
          have hub12 : V.valuation (u b₁ b₂) = 1 := by
            rw [force, map_mul, map_pow, hwb12] at hfb12
            exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
              (mul_right_cancel₀ H.bp.ne' (hfb12.trans (by rw [one_pow, one_mul])))
          have hzb12_f : V.valuation (force u z b₂ b₁) < a := by
            rw [force_flip H.E V b₁ b₂]
            have m := force_z_mul_w (V := V) H.E b12; rw [hwb12, hub12] at m
            exact (eq_inv_of_mul_eq_one_left m).trans_lt
              (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
          have hf2l : V.valuation (force u w b₂ l) = b :=
            internal_two_balance H.E.swap H.hm H.hv hb1S hl b1l
              (wnet_top_lt b₂ hb2S' hwb2) ((force_flip H.E.swap V b₁ b₂).trans hfb12)
              fun t ht tb2 tb1 tl => by
                rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (tb1 rfl).elim
                · exact (tb2 rfl).elim
                · exact hfb23
                · exact (tl rfl).elim
          have hu2l : a * b ≤ V.valuation (u b₂ l) := by
            have m := force_z_mul_w (V := V) H.E.swap b2l; rw [zb2l] at m
            rw [← m, mul_comm a b]; exact mul_le_mul_of_nonneg_right hf2l.ge H.ap.le
          have pk : a < V.valuation (force u z b₂ l) := by
            rw [force, map_mul, map_pow, zb2l]
            exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ (H.large.trans_le hu2l) (by decide))
          exact internal_no_solo H.E H.hm H.hv hl ((znet_top b₂ hb2S').trans_lt pk)
            fun t ht tb2 tl => by
              change t ∈ S at ht; rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact hzb12_f.trans pk
              · exact (tb2 rfl).elim
              · exact hzb23.trans_lt pk
              · exact (tl rfl).elim
        · push Not at hwb2
          have hwb2_eq := (box_mem.mp hb2S).2.antisymm hwb2
          have ht₁_eq_l : t₁ = l := by
            rw [hS4] at ht₁S; simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁S
            rcases ht₁S with rfl | rfl | rfl | rfl
            · exact (wt₁_lt.ne wb1).elim
            · exact (wt₁_lt.ne hwb2_eq).elim
            · exact (ht₁3 rfl).elim
            · rfl
          subst t₁
          have hwb_l_lt : ∀ x ∈ ({b₁, b₂} : Finset I),
              V.valuation (w l - w x) = b ∧ V.valuation (w a₃ - w x) = b := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨(V.valuation.map_sub_eq_of_lt_right (wt₁_lt.trans_eq wb1.symm)).trans wb1,
                (V.valuation.map_sub_eq_of_lt_right (wa₃_lt.trans_eq wb1.symm)).trans wb1⟩
            · exact ⟨(V.valuation.map_sub_eq_of_lt_right (wt₁_lt.trans_eq hwb2_eq.symm)).trans hwb2_eq,
                (V.valuation.map_sub_eq_of_lt_right (wa₃_lt.trans_eq hwb2_eq.symm)).trans hwb2_eq⟩
          have fz_lt {x y : I} (xy : x ≠ y) (dz : V.valuation (z x - z y) = a)
              (dw : V.valuation (w x - w y) = b) : V.valuation (force u z x y) < a := by
            have hu : V.valuation (u x y) < 1 := small_inv H dz.ge dw.ge
            rw [force, map_mul, map_pow, dz]
            exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu (by decide))
          have hf31 : V.valuation (force u z a₃ b₁) < a :=
            fz_lt b13.symm ((V.valuation.map_sub_swap ..).trans zb13) (hwb_l_lt b₁ (by simp)).2
          have hf32 : V.valuation (force u z a₃ b₂) < a :=
            fz_lt b23.symm ((V.valuation.map_sub_swap ..).trans zb23) (hwb_l_lt b₂ (by simp)).2
          have hfl1 : V.valuation (force u z l b₁) < a :=
            fz_lt b1l.symm ((V.valuation.map_sub_swap ..).trans zb1l) (hwb_l_lt b₁ (by simp)).1
          have hfl2 : V.valuation (force u z l b₂) < a :=
            fz_lt b2l.symm ((V.valuation.map_sub_swap ..).trans zb2l) (hwb_l_lt b₂ (by simp)).1
          have hf3l : V.valuation (force u z a₃ l) = a := by
            rw [force, map_mul, map_pow, ht₁_u, one_pow, one_mul, z_gap_l a₃ ha₃_S']
          exact internal_no_solo H.E H.hm H.hv ha₃_S
            (znet_l.trans_eq ((force_flip H.E V a₃ l).trans hf3l).symm)
            fun t ht tl t3 => by
              rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact hfl1.trans_eq ((force_flip H.E V a₃ l).trans hf3l).symm
              · exact hfl2.trans_eq ((force_flip H.E V a₃ l).trans hf3l).symm
              · exact (t3 rfl).elim
              · exact (tl rfl).elim
      rw [S_eq] at hi₀_S; simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_S
      rcases hi₀_S with rfl | rfl | rfl | rfl
      · exact kill_I1 a12 a31.symm a32.symm a₁l a₂l ha₁_S ha₂_S ha₁_S' ha₂_S'
          za₁ za₂ za12 za13 za23 za1l za2l hi₀_w S_eq
      · exact kill_I1 a12.symm a32.symm a31.symm a₂l a₁l ha₂_S ha₁_S ha₂_S' ha₁_S'
          za₂ za₁ (by rwa [V.valuation.map_sub_swap]) za23 za13 za2l za1l hi₀_w
          (by rw [S_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
      · exact wa₃_lt.ne hi₀_w
      · exact zl.ne hi₀_z
    · -- Branch I.2: M > 1
      push Not at hM_le
      have M_gt1 : 1 < M := hM_le
      have Mpos : 0 < M := zero_lt_one.trans M_gt1
      have peak_gt : a < M ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ M_gt1 (by decide))
      let δ₀ := (M ^ 2 * a)⁻¹
      have δ₀p : 0 < δ₀ := inv_pos.mpr (mul_pos (pow_pos Mpos 2) H.ap)
      have met₀ : M ^ 2 * a * δ₀ = 1 := mul_inv_cancel₀ (mul_pos (pow_pos Mpos 2) H.ap).ne'
      have δ₀_lt_ainv : δ₀ < a⁻¹ := by
        apply lt_of_mul_lt_mul_left _ H.ap.le
        rw [mul_inv_cancel₀ H.ap.ne']
        apply lt_of_mul_lt_mul_left _ (pow_pos Mpos 2).le
        rw [mul_one, ← mul_assoc, met₀]
        exact one_lt_pow₀ M_gt1 (by decide : 2 ≠ 0)
      have δ₀_lt_b : δ₀ < b := δ₀_lt_ainv.trans ainv_lt_b
      have u3_le : ∀ t ∈ S, t ≠ a₃ → V.valuation (u a₃ t) ≤ M := by
        intro t ht t3; rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact le_max_left ..
        · exact (le_max_left ..).trans (le_max_right ..)
        · exact (t3 rfl).elim
        · exact (le_max_right ..).trans (le_max_right ..)
      have Mδ_eq : M ^ 3 * δ₀ * a = M := by
        calc M ^ 3 * δ₀ * a = M * (M ^ 2 * a * δ₀) := by rw [pow_succ' M 2]; ac_rfl
          _ = M := by rw [met₀, mul_one]
      have b_le_Mδ : b ≤ M ^ 3 * δ₀ := by
        have hw3_val {t : I} (htS : t ∈ S) (t3 : t ≠ a₃) :
            V.valuation (force u w a₃ t) ≤ M ^ 3 * δ₀ := by
          apply le_of_mul_le_mul_right _ H.ap
          have m := force_z_mul_w (V := V) H.E.swap t3.symm
          rw [za3_all t htS t3] at m
          rw [Mδ_eq, m]
          exact u3_le t htS t3
        by_contra! lt
        -- All w-forces at a₃ are < b, so V(w a₃) < b. Since i₀ ∈ S' has V(w i₀) = b,
        -- every neighbor attaining M has w-gap δ₀ < b, hence V(w) < b.
        have wa₃_lt : V.valuation (w a₃) < b := by
          by_contra! ge
          have := (box_mem.mp ha₃_S).2.antisymm ge
          obtain ⟨t, htS, hta3, hft⟩ :=
            internal_exists_big H.E.swap H.hm H.hv H.bp (wnet_top a₃ ha₃_S' this).ge
          exact hft.not_gt ((hw3_val htS hta3).trans_lt lt)
        -- Two of {a₁, a₂, l} attain M, so at least one of {a₁, a₂} attains M and has V(w) < b.
        have two_M : ∃ x y, x ∈ ({a₁, a₂, l} : Finset I) ∧ y ∈ ({a₁, a₂, l} : Finset I) ∧
            x ≠ y ∧ V.valuation (u a₃ x) = M ∧ V.valuation (u a₃ y) = M := by
          have one_M : ∃ x ∈ ({a₁, a₂, l} : Finset I), V.valuation (u a₃ x) = M := by
            rcases max_choice (V.valuation (u a₃ a₁))
              (max (V.valuation (u a₃ a₂)) (V.valuation (u a₃ l))) with h | h
            · exact ⟨a₁, by simp, h.symm⟩
            · rcases max_choice (V.valuation (u a₃ a₂)) (V.valuation (u a₃ l)) with h' | h'
              · exact ⟨a₂, by simp, h'.symm.trans h.symm⟩
              · exact ⟨l, by simp, h'.symm.trans h.symm⟩
          obtain ⟨x, hx, hux⟩ := one_M
          have hxS : x ∈ S := by
            rw [S_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> simp
          have hx3 : x ≠ a₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact a31.symm
            · exact a32.symm
            · exact a₃l.symm
          by_contra! no
          apply internal_no_solo H.E H.hm H.hv hxS
          · rw [force, map_mul, map_pow, za3_all x hxS hx3, hux]
            exact (znet_le a₃ ha₃_S).trans_lt peak_gt
          · intro t ht t3 tx
            rw [force, map_mul, map_pow, za3_all t ht t3,
              force, map_mul, map_pow, za3_all x hxS hx3, hux]
            have ht3 : t ∈ ({a₁, a₂, l} : Finset I) := by
              rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
              rcases ht with rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact (t3 rfl).elim
              · exact .inr (.inr rfl)
            exact mul_lt_mul_of_pos_right
              (pow_lt_pow_left₀ ((u3_le t ht t3).lt_of_ne (no x t hx ht3 tx.symm hux))
                zero_le (by decide : 3 ≠ 0)) H.ap
        obtain ⟨x, y, hx, hy, xy, hux, huy⟩ := two_M
        -- Check that for any {b₁, b₂} = {a₁, a₂}, if V(w b₁) = b then V(u a₃ b₁) < M
        have b1_small {b₁ b₂ : I} (wb1 : V.valuation (w b₁) = b)
            (hb1S : b₁ ∈ S) (hb2S : b₂ ∈ S) (hb1S' : b₁ ∈ S')
            (b13 : b₁ ≠ a₃) (b23 : b₂ ≠ a₃) (b12 : b₁ ≠ b₂) (b1l : b₁ ≠ l) (b2l : b₂ ≠ l)
            (zb12 : V.valuation (z b₁ - z b₂) < a) (zb13 : V.valuation (z b₁ - z a₃) = a)
            (zb23 : V.valuation (z b₂ - z a₃) = a) (zb1l : V.valuation (z b₁ - z l) = a)
            (zb2l : V.valuation (z b₂ - z l) = a)
            (hS4 : S = {b₁, b₂, a₃, l}) : False := by
          have w13_b : V.valuation (w b₁ - w a₃) = b :=
            (V.valuation.map_sub_eq_of_lt_left (wa₃_lt.trans_eq wb1.symm)).trans wb1
          have hfb13 : V.valuation (force u w b₁ a₃) < b := by
            rw [force_flip H.E.swap V a₃ b₁]; exact (hw3_val hb1S b13).trans_lt lt
          have hwb2_lt : V.valuation (w b₂) < b := by
            by_contra! ge
            have wb2 := (box_mem.mp hb2S).2.antisymm ge
            -- Since two of {b₁, b₂, l} attain M, l attains M, and b₁ or b₂ attains M!
            -- Any z ∈ {b₁, b₂} attaining M has V(w z) < b (contradiction!).
            have hx_lt {z₀ : I} (hz₀ : z₀ = a₁ ∨ z₀ = a₂ ∨ z₀ = l) (huz₀ : V.valuation (u a₃ z₀) = M) :
                V.valuation (w z₀) < b := by
              have hz₀S : z₀ ∈ S := by
                rw [S_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀ ⊢
                rcases hz₀ with rfl | rfl | rfl <;> simp
              have hz₀3 : z₀ ≠ a₃ := by
                rcases hz₀ with rfl | rfl | rfl
                · exact a31.symm
                · exact a32.symm
                · exact a₃l.symm
              have dw : V.valuation (w a₃ - w z₀) = δ₀ :=
                dw_eq_of_metric H.E hz₀3.symm (za3_all z₀ hz₀S hz₀3) huz₀ met₀ H.ap Mpos
              rw [show w z₀ = w a₃ - (w a₃ - w z₀) by ring]
              exact V.valuation.map_sub_lt wa₃_lt (dw.trans_lt δ₀_lt_b)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            have hb1_or_b2 : x = b₁ ∨ x = b₂ ∨ y = b₁ ∨ y = b₂ := by
              have mem_b {t : I} (ht : t = a₁ ∨ t = a₂ ∨ t = l) (htl : t ≠ l) :
                  t = b₁ ∨ t = b₂ := by
                have htS : t ∈ S := by
                  rw [S_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases ht with rfl | rfl | rfl <;> simp
                have ht3 : t ≠ a₃ := by
                  rcases ht with rfl | rfl | rfl
                  · exact a31.symm
                  · exact a32.symm
                  · exact a₃l.symm
                rw [hS4] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
                rcases htS with h | h | h | h
                · exact .inl h
                · exact .inr h
                · exact (ht3 h).elim
                · exact (htl h).elim
              by_cases hxl : x = l
              · exact .inr (.inr (mem_b hy fun h => xy (hxl.trans h.symm)))
              · exact (mem_b hx hxl).imp id .inl
            rcases hb1_or_b2 with rfl | rfl | rfl | rfl
            · exact (hx_lt hx hux).ne wb1
            · exact (hx_lt hx hux).ne wb2
            · exact (hx_lt hy huy).ne wb1
            · exact (hx_lt hy huy).ne wb2
          have hl_M : V.valuation (u a₃ l) = M ∧ V.valuation (u a₃ b₂) = M := by
            have hx_lt {z₀ : I} (hz₀ : z₀ = a₁ ∨ z₀ = a₂ ∨ z₀ = l) (huz₀ : V.valuation (u a₃ z₀) = M) :
                z₀ ≠ b₁ := by
              intro h; subst z₀
              have dw := dw_eq_of_metric H.E b13.symm (za3_all b₁ hb1S b13) huz₀ met₀ H.ap Mpos
              rw [V.valuation.map_sub_swap] at dw
              exact (dw.trans_lt δ₀_lt_b).ne w13_b
            have hx1 := hx_lt (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx) hux
            have hy1 := hx_lt (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy) huy
            have hset : ∀ z₀ ∈ ({a₁, a₂, l} : Finset I), z₀ ≠ b₁ → z₀ = b₂ ∨ z₀ = l := by
              intro z₀ hz₀ hne1
              have hz₀S : z₀ ∈ S := by
                rw [S_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀ ⊢
                rcases hz₀ with rfl | rfl | rfl <;> simp
              have hz₀3 : z₀ ≠ a₃ := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀
                rcases hz₀ with rfl | rfl | rfl
                · exact a31.symm
                · exact a32.symm
                · exact a₃l.symm
              rw [hS4] at hz₀S; simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀S
              rcases hz₀S with h | h | h | h
              · exact (hne1 h).elim
              · exact .inl h
              · exact (hz₀3 h).elim
              · exact .inr h
            rcases hset x hx hx1 with rfl | rfl <;> rcases hset y hy hy1 with rfl | rfl
            · exact (xy rfl).elim
            · exact ⟨huy, hux⟩
            · exact ⟨hux, huy⟩
            · exact (xy rfl).elim
          have hwl_lt : V.valuation (w l) < b := by
            have dw := dw_eq_of_metric H.E a₃l (z_gap_l a₃ ha₃_S') hl_M.1 met₀ H.ap Mpos
            rw [show w l = w a₃ - (w a₃ - w l) by ring]
            exact V.valuation.map_sub_lt wa₃_lt (dw.trans_lt δ₀_lt_b)
          have hwb2_l : V.valuation (w b₂ - w l) ≤ δ₀ := by
            have d1 := dw_eq_of_metric H.E b23.symm (za3_all b₂ hb2S b23) hl_M.2 met₀ H.ap Mpos
            have d2 := dw_eq_of_metric H.E a₃l (z_gap_l a₃ ha₃_S') hl_M.1 met₀ H.ap Mpos
            rw [show w b₂ - w l = (w a₃ - w l) - (w a₃ - w b₂) by ring]
            exact V.valuation.map_sub_le d2.le d1.le
          have hub2l_ge : M ≤ V.valuation (u b₂ l) :=
            inv_ge_of_metric H.E b2l zb2l hwb2_l met₀ H.ap δ₀p
          have hfb1l : V.valuation (force u w b₁ l) < b := by
            rw [force, map_mul, map_pow, (V.valuation.map_sub_eq_of_lt_left (hwl_lt.trans_eq wb1.symm)).trans wb1]
            exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le (small_inv H zb1l.ge
              ((V.valuation.map_sub_eq_of_lt_left (hwl_lt.trans_eq wb1.symm)).trans wb1).ge) (by decide))
          have hfb12 : V.valuation (force u w b₁ b₂) = b := by
            have hnet := wnet_top b₁ hb1S' wb1
            have hid := cut_identity H.E.swap S b₁
            rw [← Finset.sum_erase_add _ _ hb2S] at hid
            have sm : V.valuation (∑ t ∈ S.erase b₂, m μ t * force u w b₁ t) < b := by
              apply smallSum H.bp; intro t ht
              rw [map_mul, mval H.hv H.hm, one_mul]
              have htS := Finset.mem_of_mem_erase ht; have tb2 := (Finset.mem_erase.mp ht).1
              rw [hS4] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · simp [force, H.bp]
              · exact (tb2 rfl).elim
              · exact hfb13
              · exact hfb1l
            have eq : m μ b₂ * force u w b₁ b₂ =
                (w b₁ - outsideForce μ u w S b₁) - ∑ t ∈ S.erase b₂, m μ t * force u w b₁ t := by
              linear_combination hid
            have fv := congrArg V.valuation eq
            rw [V.valuation.map_sub_eq_of_lt_left (sm.trans_eq hnet.symm), hnet,
              map_mul, mval H.hv H.hm, one_mul] at fv
            exact fv
          have hwb12_b : V.valuation (w b₁ - w b₂) = b :=
            (V.valuation.map_sub_eq_of_lt_left (hwb2_lt.trans_eq wb1.symm)).trans wb1
          have hub12 : V.valuation (u b₁ b₂) = 1 := by
            rw [force, map_mul, map_pow, hwb12_b] at hfb12
            exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
              (mul_right_cancel₀ H.bp.ne' (hfb12.trans (by rw [one_pow, one_mul])))
          have hzb12_f : V.valuation (force u z b₂ b₁) < a := by
            rw [force_flip H.E V b₁ b₂]
            have m := force_z_mul_w (V := V) H.E b12; rw [hwb12_b, hub12] at m
            exact (eq_inv_of_mul_eq_one_left m).trans_lt
              (lt_of_mul_lt_mul_right (by rw [inv_mul_cancel₀ H.bp.ne']; exact H.large) H.bp.le)
          -- On b₂'s z-row, u(b₂, l) ≥ M > 1 dominates b₁ (< a), so u(b₂, l) = M.
          have hb2S' : b₂ ∈ S' := Finset.mem_erase.mpr ⟨b2l, hb2S⟩
          have hfb23 : V.valuation (force u w b₂ a₃) < b := by
            rw [force_flip H.E.swap V a₃ b₂]; exact (hw3_val hb2S b23).trans_lt lt
          have hub2l_eq : V.valuation (u b₂ l) = M := by
            apply (le_of_not_gt fun gt => by
              have pk : M ^ 3 * a < V.valuation (force u z b₂ l) := by
                rw [force, map_mul, map_pow, zb2l]
                exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ gt zero_le (by decide : 3 ≠ 0)) H.ap
              exact internal_no_solo H.E H.hm H.hv hl ((znet_top b₂ hb2S').trans_lt (peak_gt.trans pk))
                fun t ht tb2 tl => by
                  change t ∈ S at ht; rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with h | h | h | h
                  · rw [h]; exact hzb12_f.trans (peak_gt.trans pk)
                  · exact (tb2 h).elim
                  · rw [h, force, map_mul, map_pow, zb23, H.E.symm b₂ a₃, hl_M.2]; exact pk
                  · exact (tl h).elim).antisymm hub2l_ge
          exact internal_no_solo H.E.swap H.hm H.hv hb1S
            ((wnet_top_lt b₂ hb2S' hwb2_lt).trans_eq ((force_flip H.E.swap V b₁ b₂).trans hfb12).symm)
            fun t ht tb2 tb1 => by
              rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with h | h | h | h
              · exact (tb1 h).elim
              · exact (tb2 h).elim
              · rw [h]; exact hfb23.trans_eq ((force_flip H.E.swap V b₁ b₂).trans hfb12).symm
              · rw [h, force_flip H.E.swap V b₁ b₂, hfb12]
                have m := force_z_mul_w (V := V) H.E.swap b2l; rw [zb2l, hub2l_eq] at m
                have hle : V.valuation (force u w b₂ l) ≤ M ^ 3 * δ₀ := by
                  apply le_of_mul_le_mul_right _ H.ap; rw [Mδ_eq, m]
                exact hle.trans_lt lt
        rw [S_eq] at hi₀_S; simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_S
        rcases hi₀_S with rfl | rfl | rfl | rfl
        · exact b1_small hi₀_w ha₁_S ha₂_S ha₁_S' a31.symm a32.symm a12 a₁l a₂l
            za12 za13 za23 za1l za2l S_eq
        · exact b1_small hi₀_w ha₂_S ha₁_S ha₂_S' a32.symm a31.symm a12.symm a₂l a₁l
            (by rwa [V.valuation.map_sub_swap]) za23 za13 za2l za1l
            (by rw [S_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
        · exact wa₃_lt.ne hi₀_w
        · exact zl.ne hi₀_z
      have M_ge_ab : a * b ≤ M := by
        have := mul_le_mul_of_nonneg_right b_le_Mδ H.ap.le
        rwa [Mδ_eq, mul_comm b a] at this
      have fw3_eq {t : I} (htS : t ∈ S) (t3 : t ≠ a₃) (hut : V.valuation (u a₃ t) = M) :
          V.valuation (force u w a₃ t) = M ^ 3 * δ₀ := by
        apply mul_right_cancel₀ H.ap.ne'
        rw [Mδ_eq, ← hut, ← force_z_mul_w (V := V) H.E.swap t3.symm, za3_all t htS t3]
      have fw3_lt {t : I} (htS : t ∈ S) (t3 : t ≠ a₃) (hut : V.valuation (u a₃ t) < M) :
          V.valuation (force u w a₃ t) < M ^ 3 * δ₀ := by
        apply lt_of_mul_lt_mul_right _ H.ap.le
        rw [Mδ_eq]
        have m := force_z_mul_w (V := V) H.E.swap t3.symm; rw [za3_all t htS t3] at m
        exact m.trans_lt hut
      -- Helper for I.2a (u a₃ a₁ = u a₃ a₂ = M, u a₃ l < M)
      have kill_I2a (h1 : V.valuation (u a₃ a₁) = M) (h2 : V.valuation (u a₃ a₂) = M)
          (hl_lt : V.valuation (u a₃ l) < M) : False := by
        have w31 := dw_eq_of_metric H.E a31 (za3_all a₁ ha₁_S a31.symm) h1 met₀ H.ap Mpos
        have w32 := dw_eq_of_metric H.E a32 (za3_all a₂ ha₂_S a32.symm) h2 met₀ H.ap Mpos
        have w12_le : V.valuation (w a₁ - w a₂) ≤ δ₀ := by
          rw [show w a₁ - w a₂ = (w a₃ - w a₂) - (w a₃ - w a₁) by ring]
          exact V.valuation.map_sub_le w32.le w31.le
        have hfb12 : M ^ 3 * δ₀ < V.valuation (force u w a₁ a₂) := by
          have m1 := force_sq_val (V := V) H.E.swap a12
          have m2 : (M ^ 3 * δ₀) ^ 2 * (δ₀ * a ^ 3) = 1 := by
            have h1' : (M ^ 3) ^ 2 = M ^ 6 := by rw [← pow_mul]
            have h2' : (M ^ 2) ^ 3 = M ^ 6 := by rw [← pow_mul]
            have h3' : δ₀ ^ 2 * δ₀ = δ₀ ^ 3 := by rw [← pow_succ δ₀ 2]
            calc (M ^ 3 * δ₀) ^ 2 * (δ₀ * a ^ 3)
                = (M ^ 6 * δ₀ ^ 2) * (δ₀ * a ^ 3) := by rw [mul_pow, h1']
              _ = M ^ 6 * (δ₀ ^ 2 * δ₀) * a ^ 3 := by
                  rw [mul_assoc, ← mul_assoc (δ₀ ^ 2), ← mul_assoc]
              _ = M ^ 6 * δ₀ ^ 3 * a ^ 3 := by rw [h3']
              _ = M ^ 6 * a ^ 3 * δ₀ ^ 3 := by
                  rw [mul_assoc, mul_comm (δ₀ ^ 3) (a ^ 3), ← mul_assoc]
              _ = (M ^ 2 * a * δ₀) ^ 3 := by rw [mul_pow, mul_pow, h2']
              _ = 1 := by rw [met₀, one_pow]
          have dlt : V.valuation (w a₁ - w a₂) * V.valuation (z a₁ - z a₂) ^ 3 < δ₀ * a ^ 3 :=
            (mul_le_mul_of_nonneg_right w12_le zero_le).trans_lt
              (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ za12 zero_le (by decide : 3 ≠ 0)) δ₀p)
          by_contra! le
          have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le).trans_lt
            (mul_lt_mul_of_pos_left dlt (pow_pos (mul_pos (pow_pos Mpos 3) δ₀p) 2))
          rw [m1, m2] at h
          exact lt_irrefl _ h
        have hf13 : V.valuation (force u w a₁ a₃) = M ^ 3 * δ₀ := by
          rw [force_flip H.E.swap V a₃ a₁]; exact fw3_eq ha₁_S a31.symm h1
        have hf1l : V.valuation (force u w a₁ l) = V.valuation (force u w a₁ a₂) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with lt | gt
          · exact internal_no_solo H.E.swap H.hm H.hv ha₂_S
              ((wnet_le a₁ ha₁_S).trans_lt (b_le_Mδ.trans_lt hfb12))
              fun t ht t1 t2 => by
                rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (t1 rfl).elim
                · exact (t2 rfl).elim
                · exact hf13.trans_lt hfb12
                · exact lt
          · exact internal_no_solo H.E.swap H.hm H.hv hl
              ((wnet_le a₁ ha₁_S).trans_lt (b_le_Mδ.trans_lt (hfb12.trans gt)))
              fun t ht t1 tl => by
                change t ∈ S at ht; rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (t1 rfl).elim
                · exact gt
                · exact hf13.trans_lt (hfb12.trans gt)
                · exact (tl rfl).elim
        have u1l_gt : M < V.valuation (u a₁ l) := by
          have m := force_z_mul_w (V := V) H.E.swap a₁l; rw [za1l] at m
          have := mul_lt_mul_of_pos_right (hfb12.trans_eq hf1l.symm) H.ap
          rwa [Mδ_eq, m] at this
        have hfl3 : V.valuation (force u w l a₃) < V.valuation (force u w l a₁) := by
          rw [force_flip H.E.swap V a₃ l, force_flip H.E.swap V a₁ l, hf1l]
          exact (fw3_lt hl a₃l.symm hl_lt).trans hfb12
        have hfl2 : V.valuation (force u w l a₂) = V.valuation (force u w l a₁) :=
          internal_two_balance H.E.swap H.hm H.hv ha₁_S ha₂_S a12
            ((wnet_le l hl).trans_lt (b_le_Mδ.trans_lt (hfb12.trans_eq (hf1l.symm.trans (force_flip H.E.swap V a₁ l).symm))))
            rfl fun t ht tl t1 t2 => by
              rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact (t1 rfl).elim
              · exact (t2 rfl).elim
              · exact hfl3
              · exact (tl rfl).elim
        have w1l_lt : V.valuation (w a₁ - w l) < δ₀ := by
          have m := Cancellation.metric H.E V a₁l; rw [za1l] at m
          apply lt_of_mul_lt_mul_left _ (mul_pos (pow_pos Mpos 2) H.ap).le
          rw [met₀, ← m]
          exact mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ u1l_gt zero_le (by decide : 2 ≠ 0)) H.ap)
            (Cancellation.gap_pos H.E.swap V a₁l)
        have w3l : V.valuation (w a₃ - w l) = δ₀ := by
          rw [show w a₃ - w l = (w a₃ - w a₁) + (w a₁ - w l) by ring]
          exact (V.valuation.map_add_eq_of_lt_left (w1l_lt.trans_eq w31.symm)).trans w31
        exact hl_lt.ne (inv_eq_of_metric H.E a₃l (z_gap_l a₃ ha₃_S') w3l met₀ H.ap δ₀p)
      -- Helper for I.2c (u a₃ a₁ = u a₃ a₂ = u a₃ l = M)
      have kill_I2c (h1 : V.valuation (u a₃ a₁) = M) (h2 : V.valuation (u a₃ a₂) = M)
          (h3 : V.valuation (u a₃ l) = M) : False := by
        have w31 := dw_eq_of_metric H.E a31 (za3_all a₁ ha₁_S a31.symm) h1 met₀ H.ap Mpos
        have w32 := dw_eq_of_metric H.E a32 (za3_all a₂ ha₂_S a32.symm) h2 met₀ H.ap Mpos
        have w3l := dw_eq_of_metric H.E a₃l (z_gap_l a₃ ha₃_S') h3 met₀ H.ap Mpos
        let N := max M (max (V.valuation (u a₁ l)) (V.valuation (u a₂ l)))
        have Npos : 0 < N := Mpos.trans_le (le_max_left ..)
        let δN := (N ^ 2 * a)⁻¹
        have δNp : 0 < δN := inv_pos.mpr (mul_pos (pow_pos Npos 2) H.ap)
        have metN : N ^ 2 * a * δN = 1 := mul_inv_cancel₀ (mul_pos (pow_pos Npos 2) H.ap).ne'
        have Nδ_eq : N ^ 3 * δN * a = N := by
          calc N ^ 3 * δN * a = N * (N ^ 2 * a * δN) := by rw [pow_succ' N 2]; ac_rfl
            _ = N := by rw [metN, mul_one]
        have Mδ_le_Nδ : M ^ 3 * δ₀ ≤ N ^ 3 * δN := by
          apply le_of_mul_le_mul_right _ H.ap
          rw [Mδ_eq, Nδ_eq]; exact le_max_left ..
        have w12_le : V.valuation (w a₁ - w a₂) ≤ δN := by
          by_cases hNM : N = M
          · rw [show δN = δ₀ by dsimp only [δN, δ₀]; rw [hNM], show w a₁ - w a₂ = (w a₃ - w a₂) - (w a₃ - w a₁) by ring]
            exact V.valuation.map_sub_le w32.le w31.le
          · have hlt : M < N := (le_max_left ..).lt_of_ne (Ne.symm hNM)
            have h12_eq : V.valuation (u a₁ l) = N ∧ V.valuation (u a₂ l) = N := by
              have hN_or : V.valuation (u a₁ l) = N ∨ V.valuation (u a₂ l) = N := by
                rcases max_choice M (max (V.valuation (u a₁ l)) (V.valuation (u a₂ l))) with h | h
                · exact (hlt.ne h.symm).elim
                · rcases max_choice (V.valuation (u a₁ l)) (V.valuation (u a₂ l)) with h' | h'
                  · exact .inl (h'.symm.trans h.symm)
                  · exact .inr (h'.symm.trans h.symm)
              have step {x y : I} (hxS : x ∈ S) (hyS : y ∈ S) (xy : x ≠ y) (xl : x ≠ l) (yl : y ≠ l)
                  (zx : V.valuation (z x - z l) = a) (zy : V.valuation (z y - z l) = a)
                  (hS4 : S = {x, y, a₃, l}) (hux : V.valuation (u x l) = N) :
                  V.valuation (u y l) = N := by
                have hfxl : V.valuation (force u w l x) = N ^ 3 * δN := by
                  rw [force_flip H.E.swap V x l]
                  apply mul_right_cancel₀ H.ap.ne'
                  rw [Nδ_eq, ← hux, ← force_z_mul_w (V := V) H.E.swap xl, zx]
                have hfl3 : V.valuation (force u w l a₃) < N ^ 3 * δN := by
                  rw [force_flip H.E.swap V a₃ l, fw3_eq hl a₃l.symm h3]
                  apply lt_of_mul_lt_mul_right _ H.ap.le
                  rw [Mδ_eq, Nδ_eq]; exact hlt
                have hfly := internal_two_balance H.E.swap H.hm H.hv hxS hyS xy
                  ((wnet_le l hl).trans_lt (b_le_Mδ.trans_lt (by
                    apply lt_of_mul_lt_mul_right _ H.ap.le; rw [Mδ_eq, Nδ_eq]; exact hlt)))
                  hfxl fun t ht tl tx ty => by
                    rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl | rfl | rfl
                    · exact (tx rfl).elim
                    · exact (ty rfl).elim
                    · exact hfl3
                    · exact (tl rfl).elim
                rw [force_flip H.E.swap V y l] at hfly
                apply mul_right_cancel₀ H.ap.ne'
                rw [← force_z_mul_w (V := V) H.E.swap yl, zy, hfly, Nδ_eq]
              rcases hN_or with h | h
              · exact ⟨h, step ha₁_S ha₂_S a12 a₁l a₂l za1l za2l S_eq h⟩
              · exact ⟨step ha₂_S ha₁_S a12.symm a₂l a₁l za2l za1l
                  (by rw [S_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩) h, h⟩
            have wl1 := dw_eq_of_metric H.E a₁l za1l h12_eq.1 metN H.ap Npos
            have wl2 := dw_eq_of_metric H.E a₂l za2l h12_eq.2 metN H.ap Npos
            rw [show w a₁ - w a₂ = (w a₁ - w l) - (w a₂ - w l) by ring]
            exact V.valuation.map_sub_le wl1.le wl2.le
        have hfb12 : N ^ 3 * δN < V.valuation (force u w a₁ a₂) := by
          have m1 := force_sq_val (V := V) H.E.swap a12
          have m2 : (N ^ 3 * δN) ^ 2 * (δN * a ^ 3) = 1 := by
            have h1' : (N ^ 3) ^ 2 = N ^ 6 := by rw [← pow_mul]
            have h2' : (N ^ 2) ^ 3 = N ^ 6 := by rw [← pow_mul]
            have h3' : δN ^ 2 * δN = δN ^ 3 := by rw [← pow_succ δN 2]
            calc (N ^ 3 * δN) ^ 2 * (δN * a ^ 3)
                = (N ^ 6 * δN ^ 2) * (δN * a ^ 3) := by rw [mul_pow, h1']
              _ = N ^ 6 * (δN ^ 2 * δN) * a ^ 3 := by
                  rw [mul_assoc, ← mul_assoc (δN ^ 2), ← mul_assoc]
              _ = N ^ 6 * δN ^ 3 * a ^ 3 := by rw [h3']
              _ = N ^ 6 * a ^ 3 * δN ^ 3 := by
                  rw [mul_assoc, mul_comm (δN ^ 3) (a ^ 3), ← mul_assoc]
              _ = (N ^ 2 * a * δN) ^ 3 := by rw [mul_pow, mul_pow, h2']
              _ = 1 := by rw [metN, one_pow]
          have dlt : V.valuation (w a₁ - w a₂) * V.valuation (z a₁ - z a₂) ^ 3 < δN * a ^ 3 :=
            (mul_le_mul_of_nonneg_right w12_le zero_le).trans_lt
              (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ za12 zero_le (by decide : 3 ≠ 0)) δNp)
          by_contra! le
          have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le).trans_lt
            (mul_lt_mul_of_pos_left dlt (pow_pos (mul_pos (pow_pos Npos 3) δNp) 2))
          rw [m1, m2] at h
          exact lt_irrefl _ h
        have hf13 : V.valuation (force u w a₁ a₃) ≤ N ^ 3 * δN := by
          rw [force_flip H.E.swap V a₃ a₁, fw3_eq ha₁_S a31.symm h1]; exact Mδ_le_Nδ
        have hf1l : V.valuation (force u w a₁ l) ≤ N ^ 3 * δN := by
          apply le_of_mul_le_mul_right _ H.ap
          rw [Nδ_eq, ← za1l, force_z_mul_w (V := V) H.E.swap a₁l]
          exact (le_max_left ..).trans (le_max_right ..)
        exact internal_no_solo H.E.swap H.hm H.hv ha₂_S
          ((wnet_le a₁ ha₁_S).trans_lt ((b_le_Mδ.trans Mδ_le_Nδ).trans_lt hfb12))
          fun t ht t1 t2 => by
            rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact (t1 rfl).elim
            · exact (t2 rfl).elim
            · exact hf13.trans_lt hfb12
            · exact hf1l.trans_lt hfb12
      -- Helper for I.2b (u a₃ b₁ = u a₃ l = M, u a₃ b₂ < M)
      have kill_I2b {b₁ b₂ : I} (b12 : b₁ ≠ b₂) (b13 : b₁ ≠ a₃) (b23 : b₂ ≠ a₃)
          (b1l : b₁ ≠ l) (b2l : b₂ ≠ l)
          (hb1S : b₁ ∈ S) (hb2S : b₂ ∈ S) (hb1S' : b₁ ∈ S') (hb2S' : b₂ ∈ S')
          (zb1 : V.valuation (z b₁) = a) (zb2 : V.valuation (z b₂) = a)
          (zb12 : V.valuation (z b₁ - z b₂) < a) (zb13 : V.valuation (z b₁ - z a₃) = a)
          (zb23 : V.valuation (z b₂ - z a₃) = a) (zb1l : V.valuation (z b₁ - z l) = a)
          (zb2l : V.valuation (z b₂ - z l) = a)
          (hS4 : S = {b₁, b₂, a₃, l})
          (h1 : V.valuation (u a₃ b₁) = M) (h3 : V.valuation (u a₃ l) = M)
          (h2_lt : V.valuation (u a₃ b₂) < M) : False := by
        have w31 := dw_eq_of_metric H.E b13.symm (za3_all b₁ hb1S b13) h1 met₀ H.ap Mpos
        have w3l := dw_eq_of_metric H.E a₃l (z_gap_l a₃ ha₃_S') h3 met₀ H.ap Mpos
        have w1l_le : V.valuation (w b₁ - w l) ≤ δ₀ := by
          rw [show w b₁ - w l = (w a₃ - w l) - (w a₃ - w b₁) by ring]
          exact V.valuation.map_sub_le w3l.le w31.le
        have hu1l_ge : M ≤ V.valuation (u b₁ l) :=
          inv_ge_of_metric H.E b1l zb1l w1l_le met₀ H.ap δ₀p
        have hu1l_le : V.valuation (u b₁ l) ≤ M := by
          by_contra! gt
          have pk : M ^ 3 * a < V.valuation (force u z l b₁) := by
            rw [force, map_mul, map_pow, H.E.symm l b₁, (V.valuation.map_sub_swap ..).trans zb1l]
            exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ gt zero_le (by decide : 3 ≠ 0)) H.ap
          have hfl3 : V.valuation (force u z l a₃) < V.valuation (force u z l b₁) := by
            rw [force, map_mul, map_pow, H.E.symm l a₃, h3, (V.valuation.map_sub_swap ..).trans (z_gap_l a₃ ha₃_S')]
            exact pk
          have hfl2 := internal_two_balance H.E H.hm H.hv hb1S hb2S b12
            (lt_trans znet_l (peak_gt.trans pk)) rfl fun t ht tl tb1 tb2 => by
              change t ∈ S at ht; rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with h | h | h | h
              · exact (tb1 h).elim
              · exact (tb2 h).elim
              · rw [h]; exact hfl3
              · exact (tl h).elim
          have hu2l_gt : M < V.valuation (u l b₂) := by
            rw [force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans zb2l] at hfl2
            exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
              (lt_of_mul_lt_mul_right (pk.trans_eq hfl2.symm) H.ap.le)
          have wl2_lt : V.valuation (w l - w b₂) < δ₀ := by
            have m := Cancellation.metric H.E V b2l.symm
            rw [(V.valuation.map_sub_swap ..).trans zb2l] at m
            apply lt_of_mul_lt_mul_left _ (mul_pos (pow_pos Mpos 2) H.ap).le
            rw [met₀, ← m]
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hu2l_gt zero_le (by decide : 2 ≠ 0)) H.ap)
              (Cancellation.gap_pos H.E.swap V b2l.symm)
          have w32 : V.valuation (w a₃ - w b₂) = δ₀ := by
            rw [show w a₃ - w b₂ = (w a₃ - w l) + (w l - w b₂) by ring]
            exact (V.valuation.map_add_eq_of_lt_left (wl2_lt.trans_eq w3l.symm)).trans w3l
          exact h2_lt.ne (inv_eq_of_metric H.E b23.symm (za3_all b₂ hb2S b23) w32 met₀ H.ap δ₀p)
        have hu1l_eq : V.valuation (u b₁ l) = M := hu1l_le.antisymm hu1l_ge
        have w1l := dw_eq_of_metric H.E b1l zb1l hu1l_eq met₀ H.ap Mpos
        have w32_gt : δ₀ < V.valuation (w b₂ - w a₃) := by
          by_contra! le
          rw [V.valuation.map_sub_swap] at le
          exact h2_lt.not_ge (inv_ge_of_metric H.E b23.symm (za3_all b₂ hb2S b23) le met₀ H.ap δ₀p)
        let δ' := V.valuation (w b₂ - w a₃)
        have δ'p : 0 < δ' := δ₀p.trans w32_gt
        have w21 : V.valuation (w b₂ - w b₁) = δ' := by
          rw [show w b₂ - w b₁ = (w b₂ - w a₃) + (w a₃ - w b₁) by ring]
          exact V.valuation.map_add_eq_of_lt_left (w31.trans_lt w32_gt)
        have w2l : V.valuation (w b₂ - w l) = δ' := by
          rw [show w b₂ - w l = (w b₂ - w a₃) + (w a₃ - w l) by ring]
          exact V.valuation.map_add_eq_of_lt_left (w3l.trans_lt w32_gt)
        let K₀ := V.valuation (u b₂ a₃)
        have K₀p : 0 < K₀ := Cancellation.inverse_pos H.E V b23
        have K₀_lt_M : K₀ < M := by rwa [H.E.symm] at h2_lt
        have metK : K₀ ^ 2 * a * δ' = 1 := by
          have m := Cancellation.metric H.E V b23; rwa [zb23] at m
        have u2l_eq : V.valuation (u b₂ l) = K₀ := inv_eq_of_metric H.E b2l zb2l w2l metK H.ap δ'p
        have hf23_w : V.valuation (force u w b₂ a₃) = K₀ ^ 3 * δ' := by
          rw [force, map_mul, map_pow]
        have hf2l_w : V.valuation (force u w b₂ l) = K₀ ^ 3 * δ' := by
          rw [force, map_mul, map_pow, u2l_eq, w2l]
        have Kδ_eq : K₀ ^ 3 * δ' * a = K₀ := by
          calc K₀ ^ 3 * δ' * a = K₀ * (K₀ ^ 2 * a * δ') := by rw [pow_succ' K₀ 2]; ac_rfl
            _ = K₀ := by rw [metK, mul_one]
        have Kδ_lt_Mδ : K₀ ^ 3 * δ' < M ^ 3 * δ₀ := by
          apply lt_of_mul_lt_mul_right _ H.ap.le; rw [Kδ_eq, Mδ_eq]; exact K₀_lt_M
        have hf21_w_gt : K₀ ^ 3 * δ' < V.valuation (force u w b₂ b₁) := by
          rw [← hf23_w]
          exact close_pair_w_gt H.E b12.symm b23 ((V.valuation.map_sub_swap ..).trans_lt zb12) zb23 w21
        have hf21_z_lt : V.valuation (force u z b₁ b₂) < M ^ 3 * a := by
          by_contra! ge
          by_cases hgt : M ^ 3 * a < V.valuation (force u z b₁ b₂)
          · have h13 : V.valuation (force u z b₁ a₃) = M ^ 3 * a := by
              rw [force, map_mul, map_pow, H.E.symm b₁ a₃, h1, zb13]
            have h1l : V.valuation (force u z b₁ l) = M ^ 3 * a := by
              rw [force, map_mul, map_pow, hu1l_eq, zb1l]
            exact internal_no_solo H.E H.hm H.hv hb2S ((znet_le b₁ hb1S).trans_lt (peak_gt.trans hgt))
              fun t ht tb1 tb2 => by
                rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (tb1 rfl).elim
                · exact (tb2 rfl).elim
                · exact h13.trans_lt hgt
                · exact h1l.trans_lt hgt
          · have heq : V.valuation (force u z b₂ b₁) = M ^ 3 * a :=
              (force_flip H.E V b₁ b₂).trans (ge.antisymm (le_of_not_gt hgt)).symm
            have h23 : V.valuation (force u z b₂ a₃) < M ^ 3 * a := by
              rw [force, map_mul, map_pow, zb23]
              exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ K₀_lt_M zero_le (by decide : 3 ≠ 0)) H.ap
            have h2l_eq : V.valuation (force u z b₂ l) = M ^ 3 * a :=
              internal_two_balance H.E H.hm H.hv hb1S hl b1l
                ((znet_le b₂ hb2S).trans_lt peak_gt) heq fun t ht tb2 tb1 tl => by
                  rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl | rfl
                  · exact (tb1 rfl).elim
                  · exact (tb2 rfl).elim
                  · exact h23
                  · exact (tl rfl).elim
            rw [force, map_mul, map_pow, u2l_eq, zb2l] at h2l_eq
            exact K₀_lt_M.ne ((pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
              (mul_right_cancel₀ H.ap.ne' h2l_eq))
        have hfl2_z_lt : V.valuation (force u z l b₂) < M ^ 3 * a := by
          rw [force, map_mul, map_pow, H.E.symm l b₂, u2l_eq, (V.valuation.map_sub_swap ..).trans zb2l]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ K₀_lt_M zero_le (by decide : 3 ≠ 0)) H.ap
        -- First rule out b < M ^ 3 * δ₀ via zero_force_triple_midpoint on (a₃, b₁, l)
        have hM_le_ab : M ≤ a * b := by
          by_contra! hgt
          have ab_lt_M : a * b < M := hgt
          have b_lt_Mδ : b < M ^ 3 * δ₀ := by
            apply lt_of_mul_lt_mul_right _ H.ap.le
            rw [mul_comm b a, Mδ_eq]; exact ab_lt_M
          have hf21_w_lt : V.valuation (force u w b₂ b₁) < M ^ 3 * δ₀ := by
            by_contra! ge
            have hle := b_lt_Mδ.trans_le ge
            exact internal_no_solo H.E.swap H.hm H.hv hb1S
              ((wnet_le b₂ hb2S).trans_lt hle) fun t ht tb2 tb1 => by
                rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (tb1 rfl).elim
                · exact (tb2 rfl).elim
                · exact (hf23_w.trans_lt Kδ_lt_Mδ).trans_le ge
                · exact (hf2l_w.trans_lt Kδ_lt_Mδ).trans_le ge
          have fz_t {x y w' : I} (hxS : x ∈ S) (hyS : y ∈ S) (hwS : w' ∈ S) (yw : y ≠ w')
              (hx_ne : x ≠ b₂) (hy_ne : y ≠ b₂) (hw_ne : w' ≠ b₂)
              (hx_f : V.valuation (force u z x b₂) < M ^ 3 * a)
              (hS' : S = {x, y, w', b₂}) :
              V.valuation (m μ y * force u z x y + m μ w' * force u z x w') < M ^ 3 * a :=
            internal_pair_cancel H.E H.hm H.hv hyS hwS yw ((znet_le x hxS).trans_lt peak_gt)
              fun t ht tx ty tw => by
                rw [hS'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (tx rfl).elim
                · exact (ty rfl).elim
                · exact (tw rfl).elim
                · exact hx_f
          have hmid := zero_force_triple_midpoint H.E H.hm H.hv H.ap Mpos δ₀p b13.symm a₃l b1l
            h1 h3 hu1l_eq (za3_all b₁ hb1S b13) (z_gap_l a₃ ha₃_S') zb1l w31 w3l w1l
            (fz_t ha₃_S hb1S hl b1l b23.symm b12 b2l.symm
              (by rw [force, map_mul, map_pow, H.E.symm a₃ b₂, za3_all b₂ hb2S b23]
                  exact mul_lt_mul_of_pos_right
                    (pow_lt_pow_left₀ K₀_lt_M zero_le (by decide : 3 ≠ 0)) H.ap)
              (by rw [hS4]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                    fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩))
            (internal_pair_cancel H.E H.hm H.hv ha₃_S hl a₃l
              ((znet_le b₁ hb1S).trans_lt peak_gt) fun t ht tb1 t3 tl => by
                rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact (tb1 rfl).elim
                · exact hf21_z_lt
                · exact (t3 rfl).elim
                · exact (tl rfl).elim)
            (internal_pair_cancel H.E.swap H.hm H.hv hb1S hl b1l
              ((wnet_le a₃ ha₃_S).trans_lt b_lt_Mδ) fun t ht t3 tb1 tl => by
                rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with h | h | h | h
                · exact (tb1 h).elim
                · rw [h, force_flip H.E.swap V b₂ a₃]; exact hf23_w.trans_lt Kδ_lt_Mδ
                · exact (t3 h).elim
                · exact (tl h).elim)
          have hS'eq : S' = {b₁, b₂, a₃} := by
            ext t; simp only [S', Finset.mem_erase, hS4, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨htl, ht⟩ => by
              rcases ht with rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl)
              · exact (htl rfl).elim,
              fun ht => ⟨by rcases ht with rfl | rfl | rfl
                            · exact b1l
                            · exact b2l
                            · exact a₃l, by
                              rcases ht with rfl | rfl | rfl <;> simp⟩⟩
          rw [hS'eq, Finset.sum_insert (by simp [b12, b13]), Finset.sum_pair b23] at zsum_S'
          have hzb_sm : V.valuation (m μ b₁ * z b₁ + m μ b₂ * z b₁ + m μ a₃ * z a₃) < a := by
            have := V.valuation.map_add_lt zsum_S'
              (show V.valuation (m μ b₂ * (z b₁ - z b₂)) < a by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact zb12)
            convert this using 2; ring
          rcases hmid with ⟨m3', m1', ml', _, hl5, hm'⟩ | ⟨m1', ml', m3', _, h35, hm'⟩ |
              ⟨m3', ml', m1', _, h15, hm'⟩
          · have m2' : mass μ b₂ = 1 := ordinary μ fun h => b2l (h.trans hl5.symm)
            have h13 : V.valuation (z a₃ + z b₁) < a := by
              have := V.valuation.map_add_lt hm'
                (show V.valuation (2 * z l) < a by rw [map_mul, val_two H.hv, one_mul]; exact zl)
              rwa [sub_add_cancel] at this
            rw [← real_mass, ← real_mass, ← real_mass, m1', m2', m3', map_one] at hzb_sm
            simp only [one_mul] at hzb_sm
            have bad := V.valuation.map_sub_lt hzb_sm h13
            rw [show z b₁ + z b₁ + z a₃ - (z a₃ + z b₁) = z b₁ by ring] at bad
            exact bad.ne zb1
          · have h4 : (4 : K) ≠ 0 := by rw [← map_ofNat constC 4, map_ne_zero]; norm_num
            have hq : realK (1 / 4) = (4 : K)⁻¹ := by
              apply mul_left_cancel₀ h4; rw [four_quarter, mul_inv_cancel₀ h4]
            have m2' : mass μ b₂ = 1 := ordinary μ fun h => b23 (h.trans h35.symm)
            have h12 : V.valuation (z b₁ - 2 * z a₃) < a := by
              have := V.valuation.map_sub_lt hm' zl
              rwa [show z b₁ + z l - 2 * z a₃ - z l = z b₁ - 2 * z a₃ by ring] at this
            rw [← real_mass, ← real_mass, ← real_mass, m1', m2', m3', hq, map_one] at hzb_sm
            simp only [one_mul] at hzb_sm
            have bad := V.valuation.map_sub_lt hzb_sm
              (show V.valuation (2 * (z b₁ - 2 * z a₃)) < a by
                rw [map_mul, val_two H.hv, one_mul]; exact h12)
            rw [show z b₁ + z b₁ + (4 : K)⁻¹ * z a₃ - 2 * (z b₁ - 2 * z a₃) =
                (17 / 4 : K) * z a₃ by field_simp; ring,
              map_mul, show (17 / 4 : K) = constC ((17 / 4 : ℝ) : ℂ) by
                rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat, map_div₀, map_ofNat, map_ofNat],
              const_unit H.hv _ (by norm_num), one_mul, za₃] at bad
            exact lt_irrefl _ bad
          · have h4 : (4 : K) ≠ 0 := by rw [← map_ofNat constC 4, map_ne_zero]; norm_num
            have hq : realK (1 / 4) = (4 : K)⁻¹ := by
              apply mul_left_cancel₀ h4; rw [four_quarter, mul_inv_cancel₀ h4]
            have m2' : mass μ b₂ = 1 := ordinary μ fun h => b12.symm (h.trans h15.symm)
            have h31 : V.valuation (z a₃ - 2 * z b₁) < a := by
              have := V.valuation.map_sub_lt hm' zl
              rwa [show z a₃ + z l - 2 * z b₁ - z l = z a₃ - 2 * z b₁ by ring] at this
            rw [← real_mass, ← real_mass, ← real_mass, m1', m2', m3', hq, map_one] at hzb_sm
            simp only [one_mul] at hzb_sm
            have bad := V.valuation.map_sub_lt hzb_sm h31
            rw [show (4 : K)⁻¹ * z b₁ + z b₁ + z a₃ - (z a₃ - 2 * z b₁) =
                (13 / 4 : K) * z b₁ by field_simp; ring,
              map_mul, show (13 / 4 : K) = constC ((13 / 4 : ℝ) : ℂ) by
                rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat, map_div₀, map_ofNat, map_ofNat],
              const_unit H.hv _ (by norm_num), one_mul, zb1] at bad
            exact lt_irrefl _ bad
        have M_eq_ab : M = a * b := hM_le_ab.antisymm M_ge_ab
        have Mδ_eq_b : M ^ 3 * δ₀ = b := by
          apply mul_right_cancel₀ H.ap.ne'
          rw [Mδ_eq, M_eq_ab, mul_comm a b]
        rcases hcase with ⟨hz1, hz2, hzl⟩ | ⟨hwsum, hfw_all⟩
        · -- Case A1 / B with M = a * b: energy_congr_at gives δ' ≤ a⁻¹, then b₂ unbalanced in z!
          have hcong := energy_congr_at H G pair ne hl full hz1 hz2 hzl (box_mem.mp ha₃_S).2
          have hrest_sm : V.valuation (2 * ∑ t ∈ S'.erase b₂,
              m μ t * (z t - z l) * (w t - w a₃)) < 1 := by
            rw [map_mul, val_two H.hv, one_mul]
            apply smallSum one_pos; intro t ht
            have tb2 := (Finset.mem_erase.mp ht).1
            have ht' := Finset.mem_of_mem_erase ht
            have htS := Finset.mem_of_mem_erase ht'
            have tl := (Finset.mem_erase.mp ht').1
            rw [map_mul, map_mul, mval H.hv H.hm, one_mul, z_gap_l t ht']
            have hwt : V.valuation (w t - w a₃) ≤ δ₀ := by
              rw [hS4] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · rw [V.valuation.map_sub_swap]; exact w31.le
              · exact (tb2 rfl).elim
              · simp
              · exact (tl rfl).elim
            exact (mul_lt_mul_of_pos_left (hwt.trans_lt δ₀_lt_ainv) H.ap).trans_eq
              (mul_inv_cancel₀ H.ap.ne')
          have hb2_le : V.valuation (2 * (m μ b₂ * (z b₂ - z l) * (w b₂ - w a₃))) ≤ 1 := by
            have heq : 2 * (m μ b₂ * (z b₂ - z l) * (w b₂ - w a₃)) =
                sectionEnergy μ u S S -
                ((sectionEnergy μ u S S - 2 * ∑ t ∈ S', m μ t * (z t - z l) * (w t - w a₃)) +
                 2 * ∑ t ∈ S'.erase b₂, m μ t * (z t - z l) * (w t - w a₃)) := by
              rw [← Finset.sum_erase_add _ _ hb2S']; ring
            rw [heq]
            exact V.valuation.map_sub_le S_le (V.valuation.map_add_lt hcong hrest_sm).le
          rw [map_mul, val_two H.hv, one_mul, map_mul, map_mul, mval H.hv H.hm, one_mul, zb2l] at hb2_le
          have hδ'_le : δ' ≤ a⁻¹ := by
            apply le_of_mul_le_mul_left _ H.ap
            rwa [mul_inv_cancel₀ H.ap.ne']
          have hδ'_lt_b : δ' < b := hδ'_le.trans_lt ainv_lt_b
          have wb2_b : V.valuation (w b₂) = b := by
            have h0 : V.valuation (w i₀ - w b₂) < b := by
              rw [hS4] at hi₀_S; simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_S
              rcases hi₀_S with rfl | rfl | rfl | rfl
              · rw [V.valuation.map_sub_swap]; exact w21.trans_lt hδ'_lt_b
              · simpa using H.bp
              · rw [V.valuation.map_sub_swap]; exact hδ'_lt_b
              · rw [V.valuation.map_sub_swap]; exact w2l.trans_lt hδ'_lt_b
            exact fibre_value hi₀_w (fibre_iff.mpr (by rwa [V.valuation.map_sub_swap]))
          have hf21_w_eq : V.valuation (force u w b₂ b₁) = b := by
            have hnet := wnet_top b₂ hb2S' wb2_b
            have hid := cut_identity H.E.swap S b₂
            rw [← Finset.sum_erase_add _ _ hb1S] at hid
            have sm : V.valuation (∑ t ∈ S.erase b₁, m μ t * force u w b₂ t) < b := by
              apply smallSum H.bp; intro t ht
              rw [map_mul, mval H.hv H.hm, one_mul]
              have htS := Finset.mem_of_mem_erase ht; have tb1 := (Finset.mem_erase.mp ht).1
              rw [hS4] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · exact (tb1 rfl).elim
              · simp [force, H.bp]
              · exact hf23_w.trans_lt (Kδ_lt_Mδ.trans_eq Mδ_eq_b)
              · exact hf2l_w.trans_lt (Kδ_lt_Mδ.trans_eq Mδ_eq_b)
            have eq : m μ b₁ * force u w b₂ b₁ =
                (w b₂ - outsideForce μ u w S b₂) - ∑ t ∈ S.erase b₁, m μ t * force u w b₂ t := by
              linear_combination hid
            have fv := congrArg V.valuation eq
            rw [V.valuation.map_sub_eq_of_lt_left (sm.trans_eq hnet.symm), hnet,
              map_mul, mval H.hv H.hm, one_mul] at fv
            exact fv
          have hpow : V.valuation (force u z b₂ b₁) ^ 3 * δ' ^ 4 = b := by
            have m := force_z_mul_w (V := V) H.E b12.symm; rw [w21] at m
            calc V.valuation (force u z b₂ b₁) ^ 3 * δ' ^ 4
                = (V.valuation (force u z b₂ b₁) * δ') ^ 3 * δ' := by
                  rw [mul_pow, pow_succ δ' 3]; ac_rfl
              _ = V.valuation (u b₂ b₁) ^ 3 * δ' := by rw [m]
              _ = V.valuation (force u w b₂ b₁) := by rw [force, map_mul, map_pow, w21]
              _ = b := hf21_w_eq
          have hgt_a : a < V.valuation (force u z b₂ b₁) := by
            apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
            apply lt_of_mul_lt_mul_right _ (pow_pos δ'p 4).le
            rw [hpow]
            calc a ^ 3 * δ' ^ 4 ≤ a ^ 3 * (a⁻¹) ^ 4 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hδ'_le 4) zero_le
              _ = (a * a⁻¹) ^ 3 * a⁻¹ := by rw [mul_pow, pow_succ a⁻¹ 3]; ac_rfl
              _ = a⁻¹ := by rw [mul_inv_cancel₀ H.ap.ne', one_pow, one_mul]
              _ < b := ainv_lt_b
          have hgt_K : K₀ ^ 3 * a < V.valuation (force u z b₂ b₁) := by
            apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
            apply lt_of_mul_lt_mul_right _ (pow_pos δ'p 4).le
            rw [hpow]
            calc (K₀ ^ 3 * a) ^ 3 * δ' ^ 4
                = (K₀ ^ 2 * a * δ') ^ 4 * (K₀ * a⁻¹) := by
                  have : a ^ 4 * a⁻¹ = a ^ 3 := by
                    calc a ^ 4 * a⁻¹ = a ^ 3 * (a * a⁻¹) := by rw [pow_succ a 3]; ac_rfl
                      _ = a ^ 3 := by rw [mul_inv_cancel₀ H.ap.ne', mul_one]
                  calc (K₀ ^ 3 * a) ^ 3 * δ' ^ 4 = K₀ ^ 9 * (a ^ 4 * a⁻¹) * δ' ^ 4 := by
                        rw [this, mul_pow, ← pow_mul]
                    _ = (K₀ ^ 2 * a * δ') ^ 4 * (K₀ * a⁻¹) := by
                        simp only [mul_pow, ← pow_mul]
                        rw [show K₀ ^ 9 = K₀ ^ 8 * K₀ by rw [pow_succ K₀ 8]]
                        ac_rfl
              _ = K₀ * a⁻¹ := by rw [metK, one_pow, one_mul]
              _ < M * a⁻¹ := mul_lt_mul_of_pos_right K₀_lt_M (inv_pos.mpr H.ap)
              _ = b := by rw [M_eq_ab, mul_comm a b, mul_assoc, mul_inv_cancel₀ H.ap.ne', mul_one]
          exact internal_no_solo H.E H.hm H.hv hb1S ((znet_le b₂ hb2S).trans_lt hgt_a)
            fun t ht tb2 tb1 => by
              rw [hS4] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact (tb1 rfl).elim
              · exact (tb2 rfl).elim
              · rw [force, map_mul, map_pow, zb23]; exact hgt_K
              · rw [force, map_mul, map_pow, u2l_eq, zb2l]; exact hgt_K
        · -- Case A2 with M = a * b: V(sectionEnergy {a₃, b₁, l}) = a * b > 1!
          have hS_perm : S = {a₃, b₁, l, b₂} := by
            rw [hS4]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
              fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
          have hw_1 : V.valuation (w b₁ - w a₃) < b :=
            (V.valuation.map_sub_swap ..).trans_lt (w31.trans_lt δ₀_lt_b)
          have hw_l : V.valuation (w l - w a₃) < b :=
            (V.valuation.map_sub_swap ..).trans_lt (w3l.trans_lt δ₀_lt_b)
          obtain ⟨w3_b, w1_b, wl_b, w2_b, w23_b⟩ := four_ball_sum_small_forces_far H.hm H.hv H.bp
            b13.symm a₃l b23.symm b1l b12 b2l.symm
            (fun t ht => by
              have htS : t ∈ S := by rwa [hS_perm]
              exact (box_mem.mp htS).2)
            ⟨i₀, hS_perm ▸ hi₀_S, hi₀_w⟩ hw_1 hw_l
            (by change V.valuation (∑ s ∈ S, m μ s * w s) < b at hwsum; rwa [hS_perm] at hwsum)
          have w21_b : V.valuation (w b₂ - w b₁) = b := by
            rw [show w b₂ - w b₁ = (w b₂ - w a₃) - (w b₁ - w a₃) by ring]
            exact (V.valuation.map_sub_eq_of_lt_left (hw_1.trans_eq w23_b.symm)).trans w23_b
          have w2l_b : V.valuation (w b₂ - w l) = b := by
            rw [show w b₂ - w l = (w b₂ - w a₃) - (w l - w a₃) by ring]
            exact (V.valuation.map_sub_eq_of_lt_left (hw_l.trans_eq w23_b.symm)).trans w23_b
          have u23_lt : V.valuation (u b₂ a₃) < 1 := small_inv H zb23.ge w23_b.ge
          have u2l_lt : V.valuation (u b₂ l) < 1 := small_inv H zb2l.ge w2l_b.ge
          have f23_lt : V.valuation (force u w b₂ a₃) < b := by
            rw [force, map_mul, map_pow, w23_b]
            exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le u23_lt (by decide))
          have f2l_lt : V.valuation (force u w b₂ l) < b := by
            rw [force, map_mul, map_pow, w2l_b]
            exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le u2l_lt (by decide))
          have f32_lt : V.valuation (force u w a₃ b₂) < b := by
            rw [force_flip H.E.swap V b₂ a₃]; exact f23_lt
          have hnet2 : V.valuation (w b₂ - outsideForce μ u w S b₂) = b :=
            (V.valuation.map_sub_eq_of_lt_left ((hfw_all b₂ hb2S).trans_eq w2_b.symm)).trans w2_b
          have hf21_b : V.valuation (force u w b₂ b₁) = b := by
            have hid := cut_identity H.E.swap S b₂
            rw [← Finset.sum_erase_add _ _ hb1S] at hid
            have sm : V.valuation (∑ t ∈ S.erase b₁, m μ t * force u w b₂ t) < b := by
              apply smallSum H.bp; intro t ht
              rw [map_mul, mval H.hv H.hm, one_mul]
              have htS := Finset.mem_of_mem_erase ht; have tb1 := (Finset.mem_erase.mp ht).1
              rw [hS4] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · exact (tb1 rfl).elim
              · simp [force, H.bp]
              · exact f23_lt
              · exact f2l_lt
            have eq : m μ b₁ * force u w b₂ b₁ =
                (w b₂ - outsideForce μ u w S b₂) - ∑ t ∈ S.erase b₁, m μ t * force u w b₂ t := by
              linear_combination hid
            have fv := congrArg V.valuation eq
            rw [V.valuation.map_sub_eq_of_lt_left (sm.trans_eq hnet2.symm), hnet2,
              map_mul, mval H.hv H.hm, one_mul] at fv
            exact fv
          have u21_eq : V.valuation (u b₂ b₁) = 1 := by
            rw [force, map_mul, map_pow, w21_b] at hf21_b
            exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
              (mul_right_cancel₀ H.bp.ne' (hf21_b.trans (by rw [one_pow, one_mul])))
          -- Compute V(sectionEnergy T T) = a * b where T = {a₃, b₁, l}
          let T : Finset I := {a₃, b₁, l}
          have hb2T : b₂ ∉ T := by simp [T, b23, b12.symm, b2l]
          have hST : S = insert b₂ T := by
            rw [hS4]; ext t; simp only [T, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
              fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
          have hT_en : sectionEnergy μ u T T =
              2 * (m μ a₃ * (z a₃ - z l) * (∑ t ∈ T, m μ t * force u w a₃ t) +
                m μ b₁ * (z b₁ - z l) * (∑ t ∈ T, m μ t * force u w b₁ t)) := by
            rw [work_sum H.E T (z l), Finset.sum_insert (by simp [b13.symm, a₃l]),
              Finset.sum_pair b1l]
            simp only [sub_self, mul_zero, zero_mul, add_zero]
          have hT3 : V.valuation ((∑ t ∈ T, m μ t * force u w a₃ t) - w a₃) < b := by
            have hid := cut_identity H.E.swap S a₃
            rw [show ∑ t ∈ S, m μ t * force u w a₃ t =
                m μ b₂ * force u w a₃ b₂ + ∑ t ∈ T, m μ t * force u w a₃ t by
                  rw [hST, Finset.sum_insert hb2T]] at hid
            rw [show (∑ t ∈ T, m μ t * force u w a₃ t) - w a₃ =
                -(m μ b₂ * force u w a₃ b₂ + outsideForce μ u w S a₃) by linear_combination hid,
              V.valuation.map_neg]
            exact V.valuation.map_add_lt
              (by rw [map_mul, mval H.hv H.hm, one_mul]; exact f32_lt) (hfw_all a₃ ha₃_S)
          have hT1 : V.valuation (m μ b₁ * (∑ t ∈ T, m μ t * force u w b₁ t) -
              (-(m μ a₃ + m μ l) * w a₃)) < b := by
            have hid1 := cut_identity H.E.swap S b₁
            rw [show ∑ t ∈ S, m μ t * force u w b₁ t =
                m μ b₂ * force u w b₁ b₂ + ∑ t ∈ T, m μ t * force u w b₁ t by
                  rw [hST, Finset.sum_insert hb2T]] at hid1
            have hid2 := cut_identity H.E.swap S b₂
            rw [show ∑ t ∈ S, m μ t * force u w b₂ t =
                m μ a₃ * force u w b₂ a₃ + (m μ b₁ * force u w b₂ b₁ +
                  (m μ l * force u w b₂ l + m μ b₂ * force u w b₂ b₂)) by
                  rw [hS_perm, Finset.sum_insert (by simp [b13.symm, a₃l, b23.symm]),
                    Finset.sum_insert (by simp [b1l, b12]),
                    Finset.sum_pair b2l.symm]] at hid2
            have hss : force u w b₂ b₂ = 0 := by simp [force]
            rw [hss, mul_zero, add_zero] at hid2
            have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
            have hflip := L.flip b₁ b₂
            have h2sm : V.valuation (m μ b₁ * force u w b₂ b₁ - w b₂) < b := by
              rw [show m μ b₁ * force u w b₂ b₁ - w b₂ =
                  -(m μ a₃ * force u w b₂ a₃ + m μ l * force u w b₂ l +
                    outsideForce μ u w S b₂) by linear_combination hid2, V.valuation.map_neg]
              exact V.valuation.map_add_lt
                (V.valuation.map_add_lt
                  (by rw [map_mul, mval H.hv H.hm, one_mul]; exact f23_lt)
                  (by rw [map_mul, mval H.hv H.hm, one_mul]; exact f2l_lt))
                (hfw_all b₂ hb2S)
            have h12_sm : V.valuation (m μ b₁ * (∑ t ∈ T, m μ t * force u w b₁ t) -
                (m μ b₁ * w b₁ + m μ b₂ * w b₂)) < b := by
              rw [show m μ b₁ * (∑ t ∈ T, m μ t * force u w b₁ t) -
                  (m μ b₁ * w b₁ + m μ b₂ * w b₂) =
                  m μ b₂ * (m μ b₁ * force u w b₂ b₁ - w b₂) -
                  m μ b₁ * outsideForce μ u w S b₁ by
                linear_combination m μ b₁ * hid1 - m μ b₁ * m μ b₂ * hflip]
              exact V.valuation.map_sub_lt
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact h2sm)
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hfw_all b₁ hb1S)
            have hw_sum_exp : V.valuation (m μ a₃ * w a₃ + m μ b₁ * w b₁ +
                m μ l * w l + m μ b₂ * w b₂) < b := by
              change V.valuation (∑ s ∈ S, m μ s * w s) < b at hwsum
              rw [hS_perm, Finset.sum_insert (by simp [b13.symm, a₃l, b23.symm]),
                Finset.sum_insert (by simp [b1l, b12]),
                Finset.sum_pair b2l.symm] at hwsum
              convert hwsum using 2; ring
            have hsub := V.valuation.map_add_lt h12_sm hw_sum_exp
            have hsub2 := V.valuation.map_sub_lt hsub
              (show V.valuation (m μ l * (w l - w a₃)) < b by
                rw [map_mul, mval H.hv H.hm, one_mul]; exact hw_l)
            convert hsub2 using 2; ring
          have hT_approx : V.valuation (sectionEnergy μ u T T -
              2 * w a₃ * (m μ a₃ * z a₃ - (m μ a₃ + m μ l) * z b₁)) < a * b := by
            have heq : sectionEnergy μ u T T -
                2 * w a₃ * (m μ a₃ * z a₃ - (m μ a₃ + m μ l) * z b₁) =
                2 * (m μ a₃ * (z a₃ - z l) * ((∑ t ∈ T, m μ t * force u w a₃ t) - w a₃) -
                  m μ a₃ * w a₃ * z l +
                  (z b₁ - z l) * (m μ b₁ * (∑ t ∈ T, m μ t * force u w b₁ t) -
                    (-(m μ a₃ + m μ l) * w a₃)) +
                  (m μ a₃ + m μ l) * w a₃ * z l) := by
              rw [hT_en]; ring
            rw [heq, map_mul, val_two H.hv, one_mul]
            refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt ?_ ?_) ?_) ?_
            · rw [map_mul, map_mul, mval H.hv H.hm, one_mul, z_gap_l a₃ ha₃_S']
              exact mul_lt_mul_of_pos_left hT3 H.ap
            · rw [map_mul, map_mul, mval H.hv H.hm, one_mul, w3_b, mul_comm a b]
              exact mul_lt_mul_of_pos_left zl H.bp
            · rw [map_mul, zb1l]
              exact mul_lt_mul_of_pos_left hT1 H.ap
            · rw [map_mul, map_mul, w3_b, mul_comm a b]
              exact (mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left zero_le
                  (V.valuation.map_add_le (mval H.hv H.hm _).le (mval H.hv H.hm _).le))
                zero_le).trans_lt (mul_lt_mul_of_pos_left zl H.bp)
          have hz_lead_val : V.valuation (m μ a₃ * z a₃ - (m μ a₃ + m μ l) * z b₁) = a := by
            have hzS'_exp : V.valuation (m μ b₁ * z b₁ + m μ b₂ * z b₂ + m μ a₃ * z a₃) < a := by
              have hS'_p : S' = {b₁, b₂, a₃} := by
                ext t; simp only [S', Finset.mem_erase, hS4, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨htl, ht⟩ => by
                  rcases ht with rfl | rfl | rfl | rfl
                  · exact .inl rfl
                  · exact .inr (.inl rfl)
                  · exact .inr (.inr rfl)
                  · exact (htl rfl).elim,
                  fun ht => ⟨by rcases ht with rfl | rfl | rfl
                                · exact b1l
                                · exact b2l
                                · exact a₃l, by
                              rcases ht with rfl | rfl | rfl <;> simp⟩⟩
              rw [hS'_p, Finset.sum_insert (by simp [b12, b13]), Finset.sum_pair b23] at zsum_S'
              convert zsum_S' using 2; ring
            have herr : V.valuation ((m μ b₁ * z b₁ + m μ b₂ * z b₂ + m μ a₃ * z a₃) +
                m μ b₂ * (z b₁ - z b₂)) < a :=
              V.valuation.map_add_lt hzS'_exp
                (by rw [map_mul, mval H.hv H.hm, one_mul]; exact zb12)
            have m4_u : V.valuation (m μ b₁ + m μ b₂ + m μ a₃ + m μ l) = 1 := by
              have := mass_unit (S := S) H.hm H.hv ⟨l, hl⟩
              rw [hS4, Finset.sum_insert (by simp [b12, b13, b1l]),
                Finset.sum_insert (by simp [b23, b2l]), Finset.sum_pair a₃l] at this
              convert this using 2; ring
            have m4z : V.valuation ((m μ b₁ + m μ b₂ + m μ a₃ + m μ l) * z b₁) = a := by
              rw [map_mul, m4_u, one_mul, zb1]
            have heq : m μ a₃ * z a₃ - (m μ a₃ + m μ l) * z b₁ =
                ((m μ b₁ * z b₁ + m μ b₂ * z b₂ + m μ a₃ * z a₃) + m μ b₂ * (z b₁ - z b₂)) -
                (m μ b₁ + m μ b₂ + m μ a₃ + m μ l) * z b₁ := by ring
            rw [heq, V.valuation.map_sub_eq_of_lt_right (herr.trans_eq m4z.symm), m4z]
          have hT_val : V.valuation (sectionEnergy μ u T T) = a * b := by
            have hmain : V.valuation (2 * w a₃ * (m μ a₃ * z a₃ - (m μ a₃ + m μ l) * z b₁)) = a * b := by
              rw [map_mul, map_mul, val_two H.hv, one_mul, w3_b, hz_lead_val, mul_comm]
            have := V.valuation.map_add_eq_of_lt_right (hT_approx.trans_eq hmain.symm)
            rwa [sub_add_cancel, hmain] at this
          have hdiff_le : V.valuation (sectionEnergy μ u S S - sectionEnergy μ u T T) ≤ 1 := by
            have sym (x y : I) : Cut.pair (m μ) u x y = Cut.pair (m μ) u y x := by
              rw [Cut.pair, Cut.pair, H.E.symm x y, mul_comm (m μ x)]
            have hsplit : sectionEnergy μ u S S - sectionEnergy μ u T T =
                2 * ∑ t ∈ T, Cut.pair (m μ) u b₂ t := by
              rw [sectionEnergy, sectionEnergy, hST, Finset.sum_insert hb2T]
              simp_rw [Finset.sum_insert hb2T]
              rw [Finset.sum_add_distrib]
              simp only [Cut.pair, H.E.diag, mul_zero, zero_add]
              have hsw : (∑ t ∈ T, Cut.pair (m μ) u t b₂) = ∑ t ∈ T, Cut.pair (m μ) u b₂ t :=
                Finset.sum_congr rfl fun t _ => sym t b₂
              change (∑ t ∈ T, Cut.pair (m μ) u b₂ t) +
                ((∑ t ∈ T, Cut.pair (m μ) u t b₂) + ∑ x ∈ T, ∑ y ∈ T, Cut.pair (m μ) u x y) -
                ∑ x ∈ T, ∑ y ∈ T, Cut.pair (m μ) u x y =
                2 * ∑ t ∈ T, Cut.pair (m μ) u b₂ t
              rw [hsw]; ring
            rw [hsplit, map_mul, val_two H.hv, one_mul]
            apply V.valuation.map_sum_le; intro t ht
            rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact u23_lt.le
            · exact u21_eq.le
            · exact u2l_lt.le
          have hS_val : V.valuation (sectionEnergy μ u S S) = a * b := by
            have := V.valuation.map_add_eq_of_lt_right
              ((hdiff_le.trans_lt H.large).trans_eq hT_val.symm)
            rwa [sub_add_cancel, hT_val] at this
          exact H.large.not_ge (hS_val ▸ S_le)
      -- Dispatch the 4 cases of (u a₃ a₁, u a₃ a₂, u a₃ l) attaining M
      have two_at_M : (V.valuation (u a₃ a₁) = M ∧ V.valuation (u a₃ a₂) = M) ∨
          (V.valuation (u a₃ a₁) = M ∧ V.valuation (u a₃ l) = M) ∨
          (V.valuation (u a₃ a₂) = M ∧ V.valuation (u a₃ l) = M) := by
        have one_M : V.valuation (u a₃ a₁) = M ∨ V.valuation (u a₃ a₂) = M ∨
            V.valuation (u a₃ l) = M := by
          rcases max_choice (V.valuation (u a₃ a₁))
            (max (V.valuation (u a₃ a₂)) (V.valuation (u a₃ l))) with h | h
          · exact .inl h.symm
          · rcases max_choice (V.valuation (u a₃ a₂)) (V.valuation (u a₃ l)) with h' | h'
            · exact .inr (.inl (h'.symm.trans h.symm))
            · exact .inr (.inr (h'.symm.trans h.symm))
        have other_M {x : I} (hxS : x ∈ S) (hx3 : x ≠ a₃) (hux : V.valuation (u a₃ x) = M) :
            ∃ y ∈ S, y ≠ a₃ ∧ y ≠ x ∧ V.valuation (u a₃ y) = M := by
          by_contra! no
          apply internal_no_solo H.E H.hm H.hv hxS
          · rw [force, map_mul, map_pow, za3_all x hxS hx3, hux]
            exact (znet_le a₃ ha₃_S).trans_lt peak_gt
          · intro t ht t3 tx
            rw [force, map_mul, map_pow, za3_all t ht t3,
              force, map_mul, map_pow, za3_all x hxS hx3, hux]
            exact mul_lt_mul_of_pos_right
              (pow_lt_pow_left₀ ((u3_le t ht t3).lt_of_ne (no t ht t3 tx))
                zero_le (by decide : 3 ≠ 0)) H.ap
        rcases one_M with h1 | h2 | h3
        · obtain ⟨y, hyS, hy3, hy1, huy⟩ := other_M ha₁_S a31.symm h1
          rw [S_eq] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
          rcases hyS with rfl | rfl | rfl | rfl
          · exact (hy1 rfl).elim
          · exact .inl ⟨h1, huy⟩
          · exact (hy3 rfl).elim
          · exact .inr (.inl ⟨h1, huy⟩)
        · obtain ⟨y, hyS, hy3, hy2, huy⟩ := other_M ha₂_S a32.symm h2
          rw [S_eq] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
          rcases hyS with rfl | rfl | rfl | rfl
          · exact .inl ⟨huy, h2⟩
          · exact (hy2 rfl).elim
          · exact (hy3 rfl).elim
          · exact .inr (.inr ⟨h2, huy⟩)
        · obtain ⟨y, hyS, hy3, hyl, huy⟩ := other_M hl a₃l.symm h3
          rw [S_eq] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
          rcases hyS with rfl | rfl | rfl | rfl
          · exact .inr (.inl ⟨huy, h3⟩)
          · exact .inr (.inr ⟨huy, h3⟩)
          · exact (hy3 rfl).elim
          · exact (hyl rfl).elim
      rcases two_at_M with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · rcases (u3_le l hl a₃l.symm).eq_or_lt with h3 | h3
        · exact kill_I2c h1 h2 h3
        · exact kill_I2a h1 h2 h3
      · rcases (u3_le a₂ ha₂_S a32.symm).eq_or_lt with h2 | h2
        · exact kill_I2c h1 h2 h3
        · exact kill_I2b a12 a31.symm a32.symm a₁l a₂l ha₁_S ha₂_S ha₁_S' ha₂_S'
            za₁ za₂ za12 za13 za23 za1l za2l S_eq h1 h3 h2
      · rcases (u3_le a₁ ha₁_S a31.symm).eq_or_lt with h1 | h1
        · exact kill_I2c h1 h2 h3
        · exact kill_I2b a12.symm a32.symm a31.symm a₂l a₁l ha₂_S ha₁_S ha₂_S' ha₁_S'
            za₂ za₁ (by rwa [V.valuation.map_sub_swap]) za23 za13 za2l za1l
            (by rw [S_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩) h2 h3 h1

end
end Six.Radial
#print axioms Six.Radial.outer_triple_high_z_small
#print axioms Six.Radial.outer_triple_low_z_bound
#print axioms Six.Radial.box_energy_lt_one

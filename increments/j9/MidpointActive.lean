import MidpointSection23B
import MidpointSection24
import MidpointSection25
/-! Active-group structure and non-midpoint cancelling triple properties at `μ = 1/4`
(Jandhyala §22, Part IV).

Exports:
* `CancellingTriple.quarter_noncancel_of_not_midpoint`
* `CancellingTriple.quarter_noncollinear_of_not_midpoint`
* `CancellingTriple.quarter_triple_z_forces_prop_of_not_midpoint`
* `midpoint_no_strong_cell_duplicate`
* `midpoint_no_duplicate_in_active`, `midpoint_active_card_ge_three`,
  `midpoint_single_active_per_z_fibre`, `midpoint_active_cancelling_triple`,
  `midpoint_active_size_split`. -/
namespace Six.Radial
open Cut Angle Center Midpoint IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {a b d : V.ValueGroup}

private lemma vg_mul_lt_lA {x y s : V.ValueGroup} (h : y < s) (hx : 0 < x) :
    x * y < x * s := mul_lt_mul_of_pos_left h hx

private lemma vg_mul_lt_rA {x y s : V.ValueGroup} (h : x < y) (hs : 0 < s) :
    x * s < y * s := mul_lt_mul_of_pos_right h hs

private lemma vg_mul_le_lA {x y s : V.ValueGroup} (h : y ≤ s) :
    x * y ≤ x * s := mul_le_mul' le_rfl h

private lemma vg_mul_le_rA {x y s : V.ValueGroup} (h : x ≤ y) :
    x * s ≤ y * s := mul_le_mul' h le_rfl

private lemma realK_unitA (hV : underC V) {x : ℝ} (hx : x ≠ 0) :
    V.valuation (realK x) = 1 :=
  const_unit hV (x : ℂ) (Complex.ofReal_ne_zero.mpr hx)

private lemma card_univ_IA : (Finset.univ : Finset I).card = 6 := by decide
private lemma fintype_card_IA : Fintype.card I = 6 := by decide

/-! ### Part 1: Non-midpoint cancelling triple properties at `μ = 1/4` -/

namespace CancellingTriple

theorem quarter_noncancel_of_not_midpoint {i j k : I}
    (h : CancellingTriple (1 / 4) c V u z w i j k)
    (hno : ¬∃ x y : I, ({i, j, k} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V z w x y) :
    let U₀ := V.valuation (u j k)
    let d₀ := V.valuation (z j - z k)
    V.valuation (zNet (1 / 4) u z i j k) = U₀ ^ 3 * d₀ ∧
    V.valuation (zNet (1 / 4) u z j k i) = U₀ ^ 3 * d₀ ∧
    V.valuation (zNet (1 / 4) u z k i j) = U₀ ^ 3 * d₀ := by
  rcases h.quarter_noncancel_or_midpoint with ⟨hznc, _⟩ | hmid
  · exact hznc
  · exact (hno hmid).elim

theorem quarter_noncollinear_of_not_midpoint {i j k : I}
    (h : CancellingTriple (1 / 4) c V u z w i j k)
    (hno : ¬∃ x y : I, ({i, j, k} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V z w x y) :
    ∃ (D₀ v₀ : ℂ),
      Lead V ((z j - z k) / (z k - z i)) D₀ ∧
      Lead V ((w j - w k) / (w k - w i)) v₀ ∧
      D₀.im ≠ 0 ∧ v₀.im ≠ 0 ∧
      dPoly (mass (1 / 4) j * mass (1 / 4) k) (mass (1 / 4) k * mass (1 / 4) i)
        (mass (1 / 4) i * mass (1 / 4) j) D₀ = 0 ∧
      cyclicPoly (mass (1 / 4) j * mass (1 / 4) k) (mass (1 / 4) k * mass (1 / 4) i)
        (mass (1 / 4) i * mass (1 / 4) j) v₀ = 0 ∧
      (i ≠ 5 ∧ j ≠ 5 ∧ k ≠ 5 → ArgOutsideSixth v₀ ∧ 1 ≤ ‖v₀ - 2‖ ∧ ‖v₀‖ ≤ 6) ∧
      (i ≠ 5 ∧ j ≠ 5 ∧ k = 5 → (1 : ℝ) / 20 ≤ ‖v₀ - 2‖) := by
  obtain ⟨D₀, v₀, _, _, hLd, hLp, _, _, hDp, hvp, hv_def⟩ := h.residue_lifts
  have hv_im : v₀.im ≠ 0 := by
    rcases h.quarter_noncancel_or_midpoint with ⟨_, v₁, hLv₁, hv₁_im, _⟩ | hmid
    · rwa [hLp.unique hLv₁ h.hv]
    · exact (hno hmid).elim
  have hDim : D₀.im ≠ 0 := by
    intro h0
    have hDr : D₀ = (D₀.re : ℂ) := Complex.ext rfl (by simp [h0])
    have hvr : v₀ = (((mass (1 / 4) j / mass (1 / 4) i) ^ 2 / D₀.re ^ 3 : ℝ) : ℂ) := by
      rw [hv_def, hDr]; push_cast; rfl
    exact hv_im (by rw [hvr]; exact Complex.ofReal_im _)
  refine ⟨D₀, v₀, hLd, hLp, hDim, hv_im, hDp, hvp, ?_, ?_⟩
  · rintro ⟨hi5, hj5, hk5⟩
    have emi : mass (1 / 4) i = 1 := ordinary (1 / 4) hi5
    have emj : mass (1 / 4) j = 1 := ordinary (1 / 4) hj5
    have emk : mass (1 / 4) k = 1 := ordinary (1 / 4) hk5
    rw [emi, emj, emk, one_mul] at hvp
    exact ⟨cyclicPoly_arg_outside_sixth one_pos rfl one_pos le_rfl hvp,
      cyclicPoly_dist_two_ge_one one_pos rfl one_pos le_rfl hvp,
      cyclicPoly_light_norm_le_six one_pos hvp⟩
  · rintro ⟨hi5, hj5, hk5⟩
    have emi : mass (1 / 4) i = 1 := ordinary (1 / 4) hi5
    have emj : mass (1 / 4) j = 1 := ordinary (1 / 4) hj5
    have emk : mass (1 / 4) k = 1 / 4 := by rw [hk5]; exact Disk.last_mass (1 / 4)
    rw [emi, emj, emk, one_mul, mul_one, one_mul] at hvp
    exact cyclicPoly_special_dist_two_ge_twentieth h.hm hvp hv_im

theorem quarter_triple_z_forces_prop_of_not_midpoint {i j k : I}
    (h : CancellingTriple (1 / 4) c V u z w i j k)
    (hno : ¬∃ x y : I, ({i, j, k} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V z w x y) :
    let cF := u k i ^ 3 * (z k - z i)
    let cw := w k - w i
    ∃ (gi gj gk pi pj pk : V) (lam : ResidueField V) (r₁₂ r₂₃ r₃₁ : ℂ),
      (gi : K) = zNet (1 / 4) u z i j k / cF ∧
      (gj : K) = zNet (1 / 4) u z j k i / cF ∧
      (gk : K) = zNet (1 / 4) u z k i j / cF ∧
      (pi : K) = (w j - w k) / cw ∧
      (pj : K) = (w k - w i) / cw ∧
      (pk : K) = (w i - w j) / cw ∧
      residue V gi ≠ 0 ∧ residue V gj ≠ 0 ∧ residue V gk ≠ 0 ∧
      residue V pi ≠ 0 ∧ residue V pj ≠ 0 ∧ residue V pk ≠ 0 ∧
      lam ≠ 0 ∧
      baseMap h.hv (mass (1 / 4) i : ℂ) * residue V gi = lam * residue V pi ∧
      baseMap h.hv (mass (1 / 4) j : ℂ) * residue V gj = lam * residue V pj ∧
      baseMap h.hv (mass (1 / 4) k : ℂ) * residue V gk = lam * residue V pk ∧
      r₁₂.im ≠ 0 ∧ r₂₃.im ≠ 0 ∧ r₃₁.im ≠ 0 ∧
      Lead V ((m (1 / 4) i * zNet (1 / 4) u z i j k) / (m (1 / 4) j * zNet (1 / 4) u z j k i)) r₁₂ ∧
      Lead V ((m (1 / 4) j * zNet (1 / 4) u z j k i) / (m (1 / 4) k * zNet (1 / 4) u z k i j)) r₂₃ ∧
      Lead V ((m (1 / 4) k * zNet (1 / 4) u z k i j) / (m (1 / 4) i * zNet (1 / 4) u z i j k)) r₃₁ := by
  have hs := h.scales
  have hznc := h.quarter_noncancel_of_not_midpoint hno
  set U₀ := V.valuation (u j k)
  set e₀ := V.valuation (w j - w k)
  set d₀ := V.valuation (z j - z k)
  have hup : 0 < U₀ := hs.1
  have hep : 0 < e₀ := hs.2.1
  have hdp : 0 < d₀ := hs.2.2.1
  have hu_ki : V.valuation (u k i) = U₀ := hs.2.2.2.1
  have hu_ij : V.valuation (u i j) = U₀ := hs.2.2.2.2.1
  have hw_ki : V.valuation (w k - w i) = e₀ := hs.2.2.2.2.2.1
  have hw_ij : V.valuation (w i - w j) = e₀ := hs.2.2.2.2.2.2.1
  have hz_ki : V.valuation (z k - z i) = d₀ := hs.2.2.2.2.2.2.2.1
  have hZ_scale : V.valuation (u k i ^ 3 * (z k - z i)) = U₀ ^ 3 * d₀ := by
    rw [map_mul, map_pow, hu_ki, hz_ki]
  have hZ_pos : 0 < U₀ ^ 3 * d₀ := mul_pos (pow_pos hup 3) hdp
  have hwki_ne : w k - w i ≠ 0 := V.valuation.pos_iff.mp (hep.trans_eq hw_ki.symm)
  let cF := u k i ^ 3 * (z k - z i)
  let cw := w k - w i
  let mkV (x : K) (hx : V.valuation x ≤ 1) : V := ⟨x, (V.valuation_le_one_iff _).mp hx⟩
  let gi : V := mkV (zNet (1 / 4) u z i j k / cF) (by rw [V.valuation.map_div, hznc.1, hZ_scale, div_self hZ_pos.ne'])
  let gj : V := mkV (zNet (1 / 4) u z j k i / cF) (by rw [V.valuation.map_div, hznc.2.1, hZ_scale, div_self hZ_pos.ne'])
  let gk : V := mkV (zNet (1 / 4) u z k i j / cF) (by rw [V.valuation.map_div, hznc.2.2, hZ_scale, div_self hZ_pos.ne'])
  let pi : V := mkV ((w j - w k) / cw) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  let pj : V := mkV ((w k - w i) / cw) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  let pk : V := mkV ((w i - w j) / cw) (by rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
  have hunit_res : ∀ (x : V), V.valuation (x : K) = 1 → residue V x ≠ 0 := fun x hx h0 =>
    ((res_zero x).mp h0).ne hx
  have hgi_ne : residue V gi ≠ 0 := hunit_res gi (by show V.valuation (zNet (1 / 4) u z i j k / cF) = 1; rw [V.valuation.map_div, hznc.1, hZ_scale, div_self hZ_pos.ne'])
  have hgj_ne : residue V gj ≠ 0 := hunit_res gj (by show V.valuation (zNet (1 / 4) u z j k i / cF) = 1; rw [V.valuation.map_div, hznc.2.1, hZ_scale, div_self hZ_pos.ne'])
  have hgk_ne : residue V gk ≠ 0 := hunit_res gk (by show V.valuation (zNet (1 / 4) u z k i j / cF) = 1; rw [V.valuation.map_div, hznc.2.2, hZ_scale, div_self hZ_pos.ne'])
  have hpi_ne : residue V pi ≠ 0 := hunit_res pi (by show V.valuation ((w j - w k) / cw) = 1; rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  have hpj_ne : residue V pj ≠ 0 := hunit_res pj (by show V.valuation ((w k - w i) / cw) = 1; rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
  have hpk_ne : residue V pk ≠ 0 := hunit_res pk (by show V.valuation ((w i - w j) / cw) = 1; rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
  let M₁ : V := ⟨m (1 / 4) i, h.hv _⟩
  let M₂ : V := ⟨m (1 / 4) j, h.hv _⟩
  let M₃ : V := ⟨m (1 / 4) k, h.hv _⟩
  have hmi : 0 < mass (1 / 4) i := mass_pos_of_pos h.hm i
  have hmj : 0 < mass (1 / 4) j := mass_pos_of_pos h.hm j
  have hmk : 0 < mass (1 / 4) k := mass_pos_of_pos h.hm k
  have hM₂_ne : residue V M₂ ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr hmj.ne')
  have hmom : M₁ * gi + M₂ * gj + M₃ * gk = 0 := Subtype.ext (by
    change m (1 / 4) i * (zNet (1 / 4) u z i j k / cF) + m (1 / 4) j * (zNet (1 / 4) u z j k i / cF) +
      m (1 / 4) k * (zNet (1 / 4) u z k i j / cF) = 0
    have L : Laws (m (1 / 4)) z w u := cut_laws h.E (Equiv.refl _)
    unfold zNet
    rw [L.flip j i, L.flip k i, L.flip k j]; ring)
  have hmom_res : residue V M₁ * residue V gi + residue V M₂ * residue V gj +
      residue V M₃ * residue V gk = 0 := by
    simpa only [map_add, map_mul, map_zero] using congrArg (residue V) hmom
  have hP_sum : residue V pi + residue V pj + residue V pk = 0 := by
    have hV : pi + pj + pk = 0 := Subtype.ext (by
      change (w j - w k) / cw + (w k - w i) / cw + (w i - w j) / cw = 0
      field_simp; ring)
    simpa only [map_add, map_zero] using congrArg (residue V) hV
  have hwork_exact : m (1 / 4) i * zNet (1 / 4) u z i j k * (w i - w k) +
      m (1 / 4) j * zNet (1 / 4) u z j k i * (w j - w k) =
      m (1 / 4) i * m (1 / 4) j * u i j + m (1 / 4) j * m (1 / 4) k * u j k + m (1 / 4) k * m (1 / 4) i * u k i := by
    have L : Laws (m (1 / 4)) z w u := cut_laws h.E (Equiv.refl _)
    unfold zNet
    have w_ij := L.work i j h.ij
    have w_ik := L.work i k h.ik
    have w_jk := L.work j k h.jk
    rw [L.flip j i, h.E.symm k i]
    linear_combination m (1 / 4) i * m (1 / 4) j * w_ij + m (1 / 4) i * m (1 / 4) k * w_ik + m (1 / 4) j * m (1 / 4) k * w_jk
  have hwork_res : residue V M₁ * residue V gi * (-residue V pj) +
      residue V M₂ * residue V gj * residue V pi = 0 := by
    have hV : residue V (M₁ * gi * (-pj) + M₂ * gj * pi) = 0 := by
      rw [res_zero]
      change V.valuation (m (1 / 4) i * (zNet (1 / 4) u z i j k / cF) * (-((w k - w i) / cw)) +
        m (1 / 4) j * (zNet (1 / 4) u z j k i / cF) * ((w j - w k) / cw)) < 1
      have hrew : m (1 / 4) i * (zNet (1 / 4) u z i j k / cF) * (-((w k - w i) / cw)) +
          m (1 / 4) j * (zNet (1 / 4) u z j k i / cF) * ((w j - w k) / cw) =
          (m (1 / 4) i * zNet (1 / 4) u z i j k * (w i - w k) +
            m (1 / 4) j * zNet (1 / 4) u z j k i * (w j - w k)) / (cF * cw) := by
        field_simp; ring
      rw [hrew, hwork_exact]
      have hmet : u k i ^ 2 * (z k - z i) * (w k - w i) = 1 := by
        simpa only [mul_assoc] using h.E.dist k i h.ik.symm
      have hden : cF * cw = u k i := by unfold cF cw; linear_combination u k i * hmet
      rw [hden]
      have huki_ne : u k i ≠ 0 := V.valuation.pos_iff.mp (hup.trans_eq hu_ki.symm)
      have hzki_ne : z k - z i ≠ 0 := V.valuation.pos_iff.mp (hdp.trans_eq hz_ki.symm)
      have hscaled : (m (1 / 4) i * m (1 / 4) j * u i j + m (1 / 4) j * m (1 / 4) k * u j k + m (1 / 4) k * m (1 / 4) i * u k i) / u k i =
          m (1 / 4) i * m (1 / 4) j * (u i j / u k i) + m (1 / 4) j * m (1 / 4) k * (u j k / u k i) + m (1 / 4) k * m (1 / 4) i := by
        field_simp [huki_ne]
      rw [hscaled]
      let u₁ : V := mkV (u j k / u k i) (by rw [V.valuation.map_div, hu_ki, div_self hup.ne'])
      let u₃ : V := mkV (u i j / u k i) (by rw [V.valuation.map_div, hu_ij, hu_ki, div_self hup.ne'])
      let d₁ : V := mkV ((z j - z k) / (z k - z i)) (by rw [V.valuation.map_div, hz_ki, div_self hdp.ne'])
      let d₃ : V := mkV ((z i - z j) / (z k - z i)) (by rw [V.valuation.map_div, hs.2.2.2.2.2.2.2.2.1, hz_ki, div_self hdp.ne'])
      let p₁ : V := mkV ((w j - w k) / cw) (by rw [V.valuation.map_div, hw_ki, div_self hep.ne'])
      let p₃ : V := mkV ((w i - w j) / cw) (by rw [V.valuation.map_div, hw_ij, hw_ki, div_self hep.ne'])
      have hD_sum : residue V d₁ + 1 + residue V d₃ = 0 := by
        have hV' : d₁ + 1 + d₃ = 0 := Subtype.ext (by
          change (z j - z k) / (z k - z i) + 1 + (z i - z j) / (z k - z i) = 0; field_simp [hzki_ne]; ring)
        simpa only [map_add, map_one, map_zero] using congrArg (residue V) hV'
      have hF_scale : V.valuation (u k i ^ 3 * (w k - w i)) = V.valuation (force u w j k) := by
        rw [force, map_mul, map_mul, map_pow, map_pow, hu_ki, hw_ki]
      have hF_pos : 0 < V.valuation (force u w j k) := by
        rw [force, map_mul, map_pow]; exact mul_pos (pow_pos hup 3) hep
      have hci : residue V M₂ * residue V u₃ ^ 3 * residue V p₃ = residue V M₃ := by
        have hV' : residue V (M₂ * u₃ ^ 3 * p₃ - M₃) = 0 := by
          rw [res_zero]
          change V.valuation (m (1 / 4) j * (u i j / u k i) ^ 3 * ((w i - w j) / cw) - m (1 / 4) k) < 1
          have hrw : m (1 / 4) j * (u i j / u k i) ^ 3 * ((w i - w j) / cw) - m (1 / 4) k =
              (m (1 / 4) j * force u w i j + m (1 / 4) k * force u w i k) / (u k i ^ 3 * (w k - w i)) := by
            unfold force cw; rw [h.E.symm i k]; field_simp [huki_ne, hwki_ne]; ring
          rw [hrw, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
          have e := h.cancel_i; rw [h.force_eq.1, max_self, ← h.force_eq.1, ← h.force_eq.2] at e; exact e
        simp only [map_sub, map_mul, map_pow] at hV'; exact sub_eq_zero.mp hV'
      have hcj : residue V M₃ * residue V u₁ ^ 3 * residue V p₁ =
          residue V M₁ * residue V u₃ ^ 3 * residue V p₃ := by
        have hV' : residue V (M₃ * u₁ ^ 3 * p₁ - M₁ * u₃ ^ 3 * p₃) = 0 := by
          rw [res_zero]
          change V.valuation (m (1 / 4) k * (u j k / u k i) ^ 3 * ((w j - w k) / cw) -
            m (1 / 4) i * (u i j / u k i) ^ 3 * ((w i - w j) / cw)) < 1
          have hrw : m (1 / 4) k * (u j k / u k i) ^ 3 * ((w j - w k) / cw) -
              m (1 / 4) i * (u i j / u k i) ^ 3 * ((w i - w j) / cw) =
              (m (1 / 4) k * force u w j k + m (1 / 4) i * force u w j i) / (u k i ^ 3 * (w k - w i)) := by
            unfold force cw; rw [h.E.symm j i]; field_simp; ring
          rw [hrw, V.valuation.map_div, hF_scale, div_lt_one₀ hF_pos]
          have e := h.cancel_j; rw [force_flip h.E.swap V i j, h.force_eq.2, max_self] at e; rwa [h.force_eq.2]
        simp only [map_sub, map_mul, map_pow] at hV'; exact sub_eq_zero.mp hV'
      have hmet₁ : residue V u₁ ^ 2 * residue V d₁ * residue V p₁ = 1 := by
        have hV' : u₁ ^ 2 * d₁ * p₁ = 1 := Subtype.ext (by
          change (u j k / u k i) ^ 2 * ((z j - z k) / (z k - z i)) * ((w j - w k) / cw) = 1
          rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
            h.E.dist j k h.jk, h.E.dist k i h.ik.symm, div_one])
        simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV'
      have hmet₃ : residue V u₃ ^ 2 * residue V d₃ * residue V p₃ = 1 := by
        have hV' : u₃ ^ 2 * d₃ * p₃ = 1 := Subtype.ext (by
          change (u i j / u k i) ^ 2 * ((z i - z j) / (z k - z i)) * ((w i - w j) / cw) = 1
          rw [div_pow, mul_assoc, div_mul_div_comm, div_mul_div_comm,
            h.E.dist i j h.ij, h.E.dist k i h.ik.symm, div_one])
        simpa only [map_mul, map_pow, map_one] using congrArg (residue V) hV'
      have hB₁_eq : residue V M₂ * residue V M₃ * residue V u₁ ^ 3 * residue V p₁ =
          residue V M₃ * residue V M₁ := by
        calc _ = residue V M₂ * (residue V M₃ * residue V u₁ ^ 3 * residue V p₁) := by ring
          _ = residue V M₂ * (residue V M₁ * residue V u₃ ^ 3 * residue V p₃) := by rw [hcj]
          _ = residue V M₁ * (residue V M₂ * residue V u₃ ^ 3 * residue V p₃) := by ring
          _ = residue V M₃ * residue V M₁ := by rw [hci]; ring
      have hB₃_eq : residue V M₁ * residue V M₂ * residue V u₃ ^ 3 * residue V p₃ =
          residue V M₃ * residue V M₁ := by
        calc _ = residue V M₁ * (residue V M₂ * residue V u₃ ^ 3 * residue V p₃) := by ring
          _ = residue V M₃ * residue V M₁ := by rw [hci]; ring
      have h1 : residue V M₂ * residue V M₃ * residue V u₁ =
          residue V M₃ * residue V M₁ * residue V d₁ := by
        linear_combination residue V d₁ * hB₁_eq - residue V M₂ * residue V M₃ * residue V u₁ * hmet₁
      have h3 : residue V M₁ * residue V M₂ * residue V u₃ =
          residue V M₃ * residue V M₁ * residue V d₃ := by
        linear_combination residue V d₃ * hB₃_eq - residue V M₁ * residue V M₂ * residue V u₃ * hmet₃
      apply (res_zero (M₁ * M₂ * u₃ + M₂ * M₃ * u₁ + M₃ * M₁)).mp
      simp only [map_add, map_mul]
      rw [h1, h3]
      calc residue V M₃ * residue V M₁ * residue V d₃ +
              residue V M₃ * residue V M₁ * residue V d₁ + residue V M₃ * residue V M₁
          = residue V M₃ * residue V M₁ * (residue V d₁ + 1 + residue V d₃) := by ring
        _ = 0 := by rw [hD_sum, mul_zero]
    simp only [map_add, map_mul, map_neg] at hV; exact hV
  let lam : ResidueField V := residue V M₂ * residue V gj / residue V pj
  have hlam_ne : lam ≠ 0 := div_ne_zero (mul_ne_zero hM₂_ne hgj_ne) hpj_ne
  have hprop_j : residue V M₂ * residue V gj = lam * residue V pj := by unfold lam; field_simp
  have hprop_i : residue V M₁ * residue V gi = lam * residue V pi := by
    unfold lam; field_simp; linear_combination -hwork_res
  have hprop_k : residue V M₃ * residue V gk = lam * residue V pk := by
    linear_combination hmom_res - hprop_i - hprop_j - lam * hP_sum
  obtain ⟨_, v₀, _, hLp, _, hvim, _, hvp, _, _⟩ := h.quarter_noncollinear_of_not_midpoint hno
  have hB₁_pos : 0 < mass (1 / 4) j * mass (1 / 4) k := mul_pos hmj hmk
  have hB₂_pos : 0 < mass (1 / 4) k * mass (1 / 4) i := mul_pos hmk hmi
  have hB₃_pos : 0 < mass (1 / 4) i * mass (1 / 4) j := mul_pos hmi hmj
  obtain ⟨hv0_ne, hv0_p1⟩ := cyclicPoly_ne_zero_neg_one hB₁_pos hB₂_pos hB₃_pos hvp
  have hpi_res : residue V pi = baseMap h.hv v₀ := by
    obtain ⟨_, v₀', _, _, _, hLp', _, hres', _, _, _⟩ := h.residue_lifts
    have heq : v₀' = v₀ := hLp'.unique hLp h.hv
    rwa [heq] at hres'
  have hpj_res : residue V pj = 1 := by
    have : pj = 1 := Subtype.ext (div_self hwki_ne); rw [this, map_one]
  have hpk_res : residue V pk = baseMap h.hv (-(v₀ + 1)) := by
    rw [map_neg, map_add, map_one]; linear_combination hP_sum - hpi_res - hpj_res
  let r₁₂ : ℂ := v₀
  let r₂₃ : ℂ := (-(v₀ + 1))⁻¹
  let r₃₁ : ℂ := -(v₀ + 1) / v₀
  have hr₁₂_im : r₁₂.im ≠ 0 := hvim
  have hr₂₃_im : r₂₃.im ≠ 0 := by
    unfold r₂₃; intro h0
    rw [Complex.inv_im, Complex.neg_im, Complex.add_im, Complex.one_im, add_zero, neg_neg,
      div_eq_zero_iff] at h0
    rcases h0 with h1 | h1
    · exact hvim h1
    · exact hv0_p1 (Complex.normSq_eq_zero.mp (by rwa [Complex.normSq_neg] at h1))
  have hr₃₁_im : r₃₁.im ≠ 0 := by
    unfold r₃₁
    have heq : -(v₀ + 1) / v₀ = -1 - v₀⁻¹ := by field_simp; ring
    rw [heq]; intro h0
    rw [Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.inv_im, neg_zero, zero_sub,
      neg_div, neg_neg, div_eq_zero_iff] at h0
    rcases h0 with h1 | h1
    · exact hvim h1
    · exact hv0_ne (Complex.normSq_eq_zero.mp h1)
  have hlead_pair : ∀ {ga gb pa pb : V} {xa xb : K} {ma mb : ℝ} {r : ℂ}
      (hga : (ga : K) = xa / cF) (hgb : (gb : K) = xb / cF)
      (hga_res : baseMap h.hv (ma : ℂ) * residue V ga = lam * residue V pa)
      (hgb_res : baseMap h.hv (mb : ℂ) * residue V gb = lam * residue V pb)
      (hgb_ne : residue V gb ≠ 0) (hpb_ne : residue V pb ≠ 0)
      (hmb_pos : 0 < mb)
      (hr : residue V pa / residue V pb = baseMap h.hv r),
      Lead V ((realK ma * xa) / (realK mb * xb)) r := by
    intro ga gb pa pb xa xb ma mb r hga hgb hgar hgbr hgbn hpbn hmbp hr
    let Ma : V := ⟨realK ma, h.hv _⟩
    let Mb : V := ⟨realK mb, h.hv _⟩
    have hMbn : residue V Mb ≠ 0 := (map_ne_zero (baseMap h.hv)).mpr (Complex.ofReal_ne_zero.mpr hmbp.ne')
    have hval_den : V.valuation ((Mb * gb : V) : K) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).mpr (Mb * gb).property)
        (le_of_not_gt fun hlt => (mul_ne_zero hMbn hgbn) ((res_zero _).mpr hlt))
    have hmem : (Ma * ga : V).val / (Mb * gb : V).val ∈ V :=
      (V.valuation_le_one_iff _).mp (by
        rw [V.valuation.map_div, hval_den, div_one]
        exact (V.valuation_le_one_iff _).mpr (Ma * ga).property)
    let q : V := ⟨(Ma * ga : V).val / (Mb * gb : V).val, hmem⟩
    have hq_res : residue V q = baseMap h.hv r := by
      have hmul : q * (Mb * gb) = Ma * ga := Subtype.ext (by
        have hdn : (Mb * gb : V).val ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hval_den.symm)
        change ((Ma * ga : V).val / (Mb * gb : V).val) * (Mb * gb : V).val = (Ma * ga : V).val
        exact div_mul_cancel₀ _ hdn)
      have hrm := congrArg (residue V) hmul
      simp only [map_mul] at hrm
      apply mul_right_cancel₀ (mul_ne_zero hMbn hgbn)
      rw [hrm]
      change baseMap h.hv (ma : ℂ) * residue V ga = baseMap h.hv r * (baseMap h.hv (mb : ℂ) * residue V gb)
      rw [hgar, hgbr, ← mul_assoc, mul_comm (baseMap h.hv r) lam, mul_assoc, ← hr,
        div_mul_cancel₀ _ hpbn]
    have hq_eq : (q : K) = (realK ma * xa) / (realK mb * xb) := by
      change (realK ma * (ga : K)) / (realK mb * (gb : K)) = _
      rw [hga, hgb]
      have hcfn : cF ≠ 0 := V.valuation.pos_iff.mp (hZ_pos.trans_eq hZ_scale.symm)
      field_simp
    simpa only [hq_eq] using lead_of_residue_eq_baseMap h.hv hq_res
  refine ⟨gi, gj, gk, pi, pj, pk, lam, r₁₂, r₂₃, r₃₁,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hgi_ne, hgj_ne, hgk_ne, hpi_ne, hpj_ne, hpk_ne, hlam_ne,
    hprop_i, hprop_j, hprop_k, hr₁₂_im, hr₂₃_im, hr₃₁_im, ?_, ?_, ?_⟩
  · exact hlead_pair rfl rfl hprop_i hprop_j hgj_ne hpj_ne hmj (by rw [hpi_res, hpj_res, div_one])
  · exact hlead_pair rfl rfl hprop_j hprop_k hgk_ne hpk_ne hmk (by rw [hpj_res, hpk_res, one_div, ← map_inv₀])
  · exact hlead_pair rfl rfl hprop_k hprop_i hgi_ne hpi_ne hmi (by rw [hpk_res, hpi_res, ← map_div₀])

end CancellingTriple

/-! ### Part 2: Elementary cell/fibre helpers (identical to `LightActiveGroups`) -/

private lemma z_fibre_card_le_fiveA (H : Window (1 / 4) c u z w V a b) (p : I) :
    (Finset.univ.filter fun t => V.valuation (z t - z p) < a).card ≤ 5 := by
  let Z := Finset.univ.filter fun t => V.valuation (z t - z p) < a
  by_contra! hgt
  change 5 < Z.card at hgt
  have hZ : Z = Finset.univ := Finset.eq_univ_of_card Z (by
    have h1 : Z.card ≤ 6 := (Finset.card_le_univ Z).trans_eq fintype_card_IA
    rw [fintype_card_IA]; omega)
  obtain ⟨c₀, hc₀⟩ := H.attains
  have hall : ∀ t : I, V.valuation (z t - z c₀) < a := fun t => by
    have htZ : t ∈ Z := hZ.symm ▸ Finset.mem_univ t
    have hcZ : c₀ ∈ Z := hZ.symm ▸ Finset.mem_univ c₀
    have ht : V.valuation (z t - z p) < a := (Finset.mem_filter.mp htZ).2
    have hc : V.valuation (z c₀ - z p) < a := (Finset.mem_filter.mp hcZ).2
    rw [V.valuation.map_sub_swap] at hc
    simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt ht hc
  have hM_pos : 0 < ∑ t : I, mass (1 / 4) t :=
    Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) Finset.univ_nonempty
  have hM_val : V.valuation (∑ t : I, m (1 / 4) t) = 1 := by
    rw [show ∑ t : I, m (1 / 4) t = realK (∑ t : I, mass (1 / 4) t) by
      rw [map_sum]; exact Finset.sum_congr rfl fun t _ => real_mass (1 / 4) t]
    exact realK_unitA H.hv hM_pos.ne'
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

private lemma isolated_corner_impossibleA (H : Window (1 / 4) c u z w V a b) (q : I)
    (hzq : V.valuation (z q) = a)
    (hz : ∀ t, t ≠ q → V.valuation (z q - z t) = a)
    (hw : ∀ t, t ≠ q → V.valuation (w q - w t) = b) : False := by
  have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
  have hsm : V.valuation (∑ t : I, m (1 / 4) t * force u z q t) < a := by
    apply smallSum H.ap; intro t _
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases qt : q = t
    · subst t; simp [force, H.ap]
    · have hu_lt := u_lt_one_of_ab_q H (hz t (Ne.symm qt)) (hw t (Ne.symm qt))
      rw [force, map_mul, map_pow, hz t (Ne.symm qt)]
      simpa only [one_mul] using vg_mul_lt_rA (pow_lt_one₀ zero_le hu_lt (by decide : 3 ≠ 0)) H.ap
  rw [L.row q, hzq] at hsm; exact lt_irrefl a hsm

private lemma no_cell_card_ge_fourA (H : Window (1 / 4) c u z w V a b)
    (gz : Global V z a) (gw : Global V w b)
    {p r : I} (hr_z : V.valuation (z r - z p) < a) (hr_w : V.valuation (w r - w p) = b) :
    (Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b).card ≤ 3 := by
  let F := Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b
  by_contra! hgt
  change 3 < F.card at hgt
  have hF_ge4 : 4 ≤ F.card := by omega
  have hr_out : r ∈ Fᶜ := Finset.mem_compl.mpr fun hr => (Finset.mem_filter.mp hr).2.2.ne hr_w
  have hF_eq4 : F.card = 4 := by
    by_contra hne
    have hF_le6 : F.card ≤ 6 := (Finset.card_le_univ F).trans_eq fintype_card_IA
    have hcard1 : Fᶜ.card = 1 := by
      have hpos : 1 ≤ Fᶜ.card := Finset.card_pos.mpr ⟨r, hr_out⟩
      have hsum : F.card + Fᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_IA]
      omega
    have hFc1 : Fᶜ = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr_out, fun y hy =>
      Finset.card_le_one.mp hcard1.le y hy r hr_out⟩
    have hsub : Finset.univ ⊆ Finset.univ.filter fun t => V.valuation (z t - z p) < a := by
      intro t _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases ht : t ∈ F
      · exact (Finset.mem_filter.mp ht).2.1
      · have ht' : t ∈ Fᶜ := Finset.mem_compl.mpr ht
        rw [hFc1, Finset.mem_singleton] at ht'
        rwa [ht']
    have h6 : 6 ≤ (Finset.univ.filter fun t => V.valuation (z t - z p) < a).card :=
      card_univ_IA.symm.trans_le (Finset.card_le_card hsub)
    exact not_lt_of_ge (z_fibre_card_le_fiveA H p) (by omega)
  have hFc2 : Fᶜ.card = 2 := by
    have hsum : F.card + Fᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_IA]
    omega
  have hex_s : ∃ s ∈ Fᶜ, s ≠ r := by
    by_contra! hall
    have hle1 : Fᶜ.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => (hall x hx).trans (hall y hy).symm
    omega
  obtain ⟨s, hs_out, hsr⟩ := hex_s
  have hFc_eq : Fᶜ = {r, s} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hr_out, Finset.singleton_subset_iff.mpr hs_out⟩)
    (by rw [Finset.card_pair hsr.symm, hFc2])).symm
  have hsum_z : (∑ t ∈ F, m (1 / 4) t * z t) + m (1 / 4) r * z r + m (1 / 4) s * z s = 0 := by
    have := Finset.sum_add_sum_compl F (fun t => m (1 / 4) t * z t)
    rw [hFc_eq, Finset.sum_pair hsr.symm, H.E.left.1] at this; linear_combination this
  have hsum_w : (∑ t ∈ F, m (1 / 4) t * w t) + m (1 / 4) r * w r + m (1 / 4) s * w s = 0 := by
    have := Finset.sum_add_sum_compl F (fun t => m (1 / 4) t * w t)
    rw [hFc_eq, Finset.sum_pair hsr.symm, H.E.right.1] at this; linear_combination this
  have hM_pos : 0 < ∑ t ∈ F, mass (1 / 4) t :=
    Finset.sum_pos (fun t _ => mass_pos_of_pos H.hm t) (Finset.card_pos.mp (by omega))
  have hMF_eq : ∑ t ∈ F, m (1 / 4) t = realK (∑ t ∈ F, mass (1 / 4) t) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ => real_mass (1 / 4) t
  have hMF_val : V.valuation (∑ t ∈ F, m (1 / 4) t) = 1 := by
    rw [hMF_eq]; exact realK_unitA H.hv hM_pos.ne'
  have hMr_pos : 0 < mass (1 / 4) r := mass_pos_of_pos H.hm r
  have hMs_pos : 0 < mass (1 / 4) s := mass_pos_of_pos H.hm s
  obtain ⟨c₀, hc₀⟩ := H.attains
  by_cases hzp : V.valuation (z p) = a
  · have hs_z_rel : V.valuation (z s + realK ((∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) * z p) < a := by
      have hrew : m (1 / 4) s * (z s + realK ((∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) * z p) =
          -(∑ t ∈ F, m (1 / 4) t * (z t - z p)) - m (1 / 4) r * (z r - z p) := by
        have hms_k : m (1 / 4) s * realK ((∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) =
            (∑ t ∈ F, m (1 / 4) t) + m (1 / 4) r := by
          rw [← real_mass (1 / 4) s, hMF_eq, ← real_mass (1 / 4) r, ← map_add, ← map_mul,
            mul_div_cancel₀ _ hMs_pos.ne']
        have hdiff : ∑ t ∈ F, m (1 / 4) t * (z t - z p) =
            (∑ t ∈ F, m (1 / 4) t * z t) - (∑ t ∈ F, m (1 / 4) t) * z p := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        linear_combination hsum_z + z p * hms_k + hdiff
      have hval := congrArg V.valuation hrew
      rw [map_mul, mval H.hv H.hm, one_mul] at hval; rw [hval]
      apply V.valuation.map_sub_lt
      · rw [V.valuation.map_neg]
        exact smallSum H.ap fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp ht).2.1
      · rw [map_mul, mval H.hv H.hm, one_mul]; exact hr_z
    have hcoeff_pos : 0 < (∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s :=
      div_pos (add_pos hM_pos hMr_pos) hMs_pos
    have hz_s_eq : V.valuation (z s) = a := by
      have hcval : V.valuation (realK ((∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) * z p) = a := by
        rw [map_mul, realK_unitA H.hv hcoeff_pos.ne', one_mul, hzp]
      have := V.valuation.map_sub_eq_of_lt_right (hs_z_rel.trans_eq hcval.symm)
      rw [add_sub_cancel_right] at this; exact this.trans hcval
    have hz_s_sep : ∀ t, t ≠ s → V.valuation (z s - z t) = a := fun t hts => by
      have ht_close : V.valuation (z t - z p) < a := by
        by_cases ht : t ∈ F
        · exact (Finset.mem_filter.mp ht).2.1
        · have htr : t = r := by
            rcases Finset.mem_insert.mp (hFc_eq ▸ Finset.mem_compl.mpr ht) with h | h
            · exact h
            · exact (hts (Finset.mem_singleton.mp h)).elim
          rwa [htr]
      have hc1_pos : 0 < 1 + (∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s := by linarith
      have hc1_val : V.valuation (realK (1 + (∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) * z p) = a := by
        rw [map_mul, realK_unitA H.hv hc1_pos.ne', one_mul, hzp]
      have hrew : z s - z t =
          (z s + realK ((∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) * z p) - (z t - z p) -
          realK (1 + (∑ t ∈ F, mass (1 / 4) t + mass (1 / 4) r) / mass (1 / 4) s) * z p := by
        rw [map_add, map_one]; ring
      rw [hrew, V.valuation.map_sub_eq_of_lt_right
        ((V.valuation.map_sub_lt hs_z_rel ht_close).trans_eq hc1_val.symm), hc1_val]
    by_cases hwp : V.valuation (w p) = b
    · have htr : V.valuation (∑ t : I, m (1 / 4) t * z t * w t) < a * b := moment_trace_lt_ab H
      have hsum_tr : (∑ t ∈ F, m (1 / 4) t * z t * w t) + m (1 / 4) r * z r * w r + m (1 / 4) s * z s * w s =
          ∑ t : I, m (1 / 4) t * z t * w t := by
        have := Finset.sum_add_sum_compl F (fun t => m (1 / 4) t * z t * w t)
        rw [hFc_eq, Finset.sum_pair hsr.symm] at this; linear_combination this
      have hsub_tr : V.valuation ((∑ t ∈ F, m (1 / 4) t * z t * w t) + m (1 / 4) r * z r * w r +
          m (1 / 4) s * z s * w s - z p * ((∑ t ∈ F, m (1 / 4) t * w t) + m (1 / 4) r * w r + m (1 / 4) s * w s)) < a * b := by
        rw [hsum_tr, hsum_w, mul_zero, sub_zero]; exact htr
      have hsimp_tr : (∑ t ∈ F, m (1 / 4) t * z t * w t) + m (1 / 4) r * z r * w r + m (1 / 4) s * z s * w s -
          z p * ((∑ t ∈ F, m (1 / 4) t * w t) + m (1 / 4) r * w r + m (1 / 4) s * w s) =
          (∑ t ∈ F, m (1 / 4) t * (z t - z p) * w t) + m (1 / 4) r * (z r - z p) * w r +
            m (1 / 4) s * (z s - z p) * w s := by
        have hF : ∑ t ∈ F, m (1 / 4) t * (z t - z p) * w t =
            (∑ t ∈ F, m (1 / 4) t * z t * w t) - z p * (∑ t ∈ F, m (1 / 4) t * w t) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hF]; ring
      rw [hsimp_tr] at hsub_tr
      have hF_tr : V.valuation (∑ t ∈ F, m (1 / 4) t * (z t - z p) * w t) < a * b :=
        smallSum (mul_pos H.ap H.bp) fun t ht => by
          rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
          exact (vg_mul_le_lA (gw t)).trans_lt (vg_mul_lt_rA (Finset.mem_filter.mp ht).2.1 H.bp)
      have hr_tr : V.valuation (m (1 / 4) r * (z r - z p) * w r) < a * b := by
        rw [map_mul, map_mul, mval H.hv H.hm, one_mul]
        exact (vg_mul_le_lA (gw r)).trans_lt (vg_mul_lt_rA hr_z H.bp)
      have hs_tr : V.valuation (m (1 / 4) s * (z s - z p) * w s) < a * b := by
        have := V.valuation.map_sub_lt (V.valuation.map_sub_lt hsub_tr hF_tr) hr_tr
        have heq : (∑ t ∈ F, m (1 / 4) t * (z t - z p) * w t) + m (1 / 4) r * (z r - z p) * w r +
            m (1 / 4) s * (z s - z p) * w s - (∑ t ∈ F, m (1 / 4) t * (z t - z p) * w t) -
            m (1 / 4) r * (z r - z p) * w r = m (1 / 4) s * (z s - z p) * w s := by ring
        rwa [heq] at this
      have hps : s ≠ p := fun e => (Finset.mem_compl.mp hs_out)
        (e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H.ap], by simp [H.bp]⟩)
      rw [map_mul, map_mul, mval H.hv H.hm, one_mul, hz_s_sep p hps.symm] at hs_tr
      have hws_lt : V.valuation (w s) < b := lt_of_mul_lt_mul_left hs_tr H.ap.le
      have hwr_eq : V.valuation (w r) = b := by
        have hF_w : V.valuation (∑ t ∈ F, m (1 / 4) t * w t) = b := by
          have hrew : ∑ t ∈ F, m (1 / 4) t * w t =
              (∑ t ∈ F, m (1 / 4) t) * w p + ∑ t ∈ F, m (1 / 4) t * (w t - w p) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ => by ring
          have hsm : V.valuation (∑ t ∈ F, m (1 / 4) t * (w t - w p)) < b :=
            smallSum H.bp fun t ht => by
              rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp ht).2.2
          rw [hrew, V.valuation.map_add_eq_of_lt_left
            (by rw [map_mul, hMF_val, one_mul, hwp]; exact hsm), map_mul, hMF_val, one_mul, hwp]
        have heq : m (1 / 4) r * w r = -(∑ t ∈ F, m (1 / 4) t * w t) - m (1 / 4) s * w s := by linear_combination hsum_w
        have hv := congrArg V.valuation heq
        rw [map_mul, mval H.hv H.hm, one_mul, V.valuation.map_sub_eq_of_lt_left
          (by rw [V.valuation.map_neg, hF_w, map_mul, mval H.hv H.hm, one_mul]; exact hws_lt),
          V.valuation.map_neg, hF_w] at hv; exact hv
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
      exact isolated_corner_impossibleA H s hz_s_eq hz_s_sep hws_sep
    · have hw_plt : V.valuation (w p) < b := (gw p).lt_of_ne hwp
      have hw_F_lt : ∀ t ∈ F, V.valuation (w t) < b := fun t ht => by
        have := V.valuation.map_add_lt (Finset.mem_filter.mp ht).2.2 hw_plt
        rwa [sub_add_cancel] at this
      have hwr_eq : V.valuation (w r) = b := by
        have := V.valuation.map_add_eq_of_lt_right (x := w p) (y := w r - w p) (by rwa [hr_w])
        rw [add_sub_cancel, hr_w] at this; exact this
      have hws_rel : V.valuation (w s + realK (mass (1 / 4) r / mass (1 / 4) s) * w r) < b := by
        have hrew : m (1 / 4) s * (w s + realK (mass (1 / 4) r / mass (1 / 4) s) * w r) =
            -(∑ t ∈ F, m (1 / 4) t * w t) := by
          have hms_k : m (1 / 4) s * realK (mass (1 / 4) r / mass (1 / 4) s) = m (1 / 4) r := by
            rw [← real_mass (1 / 4) s, ← real_mass (1 / 4) r, ← map_mul, mul_div_cancel₀ _ hMs_pos.ne']
          linear_combination hsum_w + w r * hms_k
        have hval := congrArg V.valuation hrew
        rw [map_mul, mval H.hv H.hm, one_mul, V.valuation.map_neg] at hval; rw [hval]
        exact smallSum H.bp fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hw_F_lt t ht
      have hws_eq : V.valuation (w s) = b := by
        have hcval : V.valuation (realK (mass (1 / 4) r / mass (1 / 4) s) * w r) = b := by
          rw [map_mul, realK_unitA H.hv (div_pos hMr_pos hMs_pos).ne', one_mul, hwr_eq]
        have := V.valuation.map_sub_eq_of_lt_right (hws_rel.trans_eq hcval.symm)
        rw [add_sub_cancel_right] at this; exact this.trans hcval
      have hws_sep : ∀ t, t ≠ s → V.valuation (w s - w t) = b := fun t hts => by
        by_cases ht : t ∈ F
        · have := V.valuation.map_sub_eq_of_lt_left (x := w s) (y := w t) (by rw [hws_eq]; exact hw_F_lt t ht)
          rwa [hws_eq] at this
        · have htr : t = r := by
            rcases Finset.mem_insert.mp (hFc_eq ▸ Finset.mem_compl.mpr ht) with h | h
            · exact h
            · exact (hts (Finset.mem_singleton.mp h)).elim
          rw [htr]
          have hc1 : 0 < 1 + mass (1 / 4) r / mass (1 / 4) s := by positivity
          have hcval : V.valuation (realK (1 + mass (1 / 4) r / mass (1 / 4) s) * w r) = b := by
            rw [map_mul, realK_unitA H.hv hc1.ne', one_mul, hwr_eq]
          have hrew : w s - w r = (w s + realK (mass (1 / 4) r / mass (1 / 4) s) * w r) -
              realK (1 + mass (1 / 4) r / mass (1 / 4) s) * w r := by rw [map_add, map_one]; ring
          rw [hrew, V.valuation.map_sub_eq_of_lt_right (hws_rel.trans_eq hcval.symm), hcval]
      exact isolated_corner_impossibleA H s hz_s_eq hz_s_sep hws_sep
  · have hz_plt : V.valuation (z p) < a := (gz p).lt_of_ne hzp
    have hz_F_lt : ∀ t ∈ F, V.valuation (z t) < a := fun t ht => by
      have := V.valuation.map_add_lt (Finset.mem_filter.mp ht).2.1 hz_plt; rwa [sub_add_cancel] at this
    have hz_r_lt : V.valuation (z r) < a := by
      have := V.valuation.map_add_lt hr_z hz_plt; rwa [sub_add_cancel] at this
    have hc_in : c₀ ∈ Fᶜ := Finset.mem_compl.mpr fun hc => (hz_F_lt c₀ hc).ne hc₀.1
    have hcs : c₀ = s := by
      rcases Finset.mem_insert.mp (hFc_eq ▸ hc_in) with h | h
      · exact (hz_r_lt.ne (h ▸ hc₀.1)).elim
      · exact Finset.mem_singleton.mp h
    have heq : m (1 / 4) s * z s = -(∑ t ∈ F, m (1 / 4) t * z t) - m (1 / 4) r * z r := by linear_combination hsum_z
    have hval := congrArg V.valuation heq
    have hzs_eq : V.valuation (z s) = a := by rw [← hcs]; exact hc₀.1
    rw [map_mul, mval H.hv H.hm, one_mul, hzs_eq] at hval
    have hF_lt : V.valuation (∑ t ∈ F, m (1 / 4) t * z t) < a :=
      smallSum H.ap fun t ht => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hz_F_lt t ht
    have hsm : V.valuation (-(∑ t ∈ F, m (1 / 4) t * z t) - m (1 / 4) r * z r) < a :=
      V.valuation.map_sub_lt (by rwa [V.valuation.map_neg])
        (by rw [map_mul, mval H.hv H.hm, one_mul]; exact hz_r_lt)
    exact hsm.ne hval.symm

private lemma strong_imp_z_gtA {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    {x y : I} (xy : x ≠ y) (hw : V.valuation (w x - w y) < b)
    (hge : d ^ 3 * b ≤ V.valuation (force u w x y)) :
    d / b < V.valuation (force u z x y) ∧ a < V.valuation (force u z x y) := by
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
            vg_mul_lt_lA (pow_lt_pow_left₀ hw zero_le (by decide : 4 ≠ 0)) (pow_pos hFz_pos 3)
    exact lt_of_mul_lt_mul_right hmul (pow_pos H.bp 4).le
  have hdb : d / b < V.valuation (force u z x y) :=
    (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp hpow
  exact ⟨hdb, ((le_div_iff₀ H.bp).mpr M.large).trans_lt hdb⟩

private lemma no_unique_max_w_rowA (H : Window (1 / 4) c u z w V a b) (gw : Global V w b)
    {x y : I} {B : V.ValueGroup} (hB : b < B) (hxy : B ≤ V.valuation (force u w x y))
    (hother : ∀ l, l ≠ x → l ≠ y → V.valuation (force u w x l) < B) : False := by
  have L : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
  have hsum : ∑ l ∈ Finset.univ.erase y, m (1 / 4) l * force u w x l =
      w x - m (1 / 4) y * force u w x y := by
    have htot := L.row x
    rw [← Finset.sum_erase_add _ (fun l => m (1 / 4) l * force u w x l) (Finset.mem_univ y)] at htot
    linear_combination htot
  have hsm : V.valuation (∑ l ∈ Finset.univ.erase y, m (1 / 4) l * force u w x l) < B := by
    apply smallSum (H.bp.trans hB); intro l hl
    rw [map_mul, mval H.hv H.hm, one_mul]
    by_cases lx : l = x
    · subst l; simp [force, H.bp.trans hB]
    · exact hother l lx (Finset.mem_erase.mp hl).1
  rw [hsum] at hsm
  have hbig : V.valuation (w x - m (1 / 4) y * force u w x y) = V.valuation (force u w x y) := by
    rw [V.valuation.map_sub_eq_of_lt_right
      (by rw [map_mul, mval H.hv H.hm, one_mul]; exact ((gw x).trans_lt hB).trans_le hxy),
      map_mul, mval H.hv H.hm, one_mul]
  rw [hbig] at hsm; exact hsm.not_ge hxy

/-! ### Part 3: Killing ANY 3-element midpoint cell meeting an active group at `μ = 1/4` -/

set_option maxHeartbeats 2400000 in
private lemma midpoint_cell_at_active_impossible (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    {i₁ j₁ p₁ p₂ p r : I} (M : Major V u z w a b d Finset.univ i₁ j₁)
    {U : Finset I} (hU : ActiveGroup V z w b (delta d b) U)
    (hmid : IsMidpointTriple V z w p₁ p₂)
    (hpF : p ∈ ({p₁, p₂, 5} : Finset I)) (hpU : p ∈ U)
    (hrU : r ∈ U) (hwrp : V.valuation (w r - w p) = b)
    (hscales :
      V.valuation (z p₁ - z 5) = V.valuation (z p₁ - z p₂) ∧
      V.valuation (z p₂ - z 5) = V.valuation (z p₁ - z p₂) ∧
      V.valuation (z p₁ - z p₂) < a ∧
      V.valuation (w p₁ - w 5) = V.valuation (w p₁ - w p₂) ∧
      V.valuation (w p₂ - w 5) = V.valuation (w p₁ - w p₂) ∧
      V.valuation (w p₁ - w p₂) < b) : False := by
  set δ := delta d b
  set d₀ := V.valuation (z p₁ - z p₂)
  set e₀ := V.valuation (w p₁ - w p₂)
  set F : Finset I := {p₁, p₂, 5}
  set C_z : Finset I := Finset.univ.filter fun l => V.valuation (z l - z 5) < a
  have hd1 : 1 < d := H.large.trans_le M.large
  have hdp : 0 < d := zero_lt_one.trans hd1
  have hδa : δ < a := delta_lt_a H M.large
  have hpeak_gt_b : b < d ^ 3 * b := M.high H
  have hpeak_pos : 0 < d ^ 3 * b := H.bp.trans hpeak_gt_b
  have hF_card : F.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hmid.1, hmid.2.1]), Finset.card_pair hmid.2.2.1]
  have h5F : (5 : I) ∈ F := by simp [F]
  have hFz : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → V.valuation (z x - z y) = d₀ := fun x hx y hy hxy => by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact hscales.1
    · rw [V.valuation.map_sub_swap]
    · exact (hxy rfl).elim
    · exact hscales.2.1
    · rw [V.valuation.map_sub_swap]; exact hscales.1
    · rw [V.valuation.map_sub_swap]; exact hscales.2.1
    · exact (hxy rfl).elim
  have hFw : ∀ x ∈ F, ∀ y ∈ F, V.valuation (w x - w y) < b := fun x hx y hy => by
    by_cases hxy : x = y
    · subst hxy; simp [H.bp]
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hscales.2.2.2.2.2
      · rw [hscales.2.2.2.1]; exact hscales.2.2.2.2.2
      · rw [V.valuation.map_sub_swap]; exact hscales.2.2.2.2.2
      · exact (hxy rfl).elim
      · rw [hscales.2.2.2.2.1]; exact hscales.2.2.2.2.2
      · rw [V.valuation.map_sub_swap, hscales.2.2.2.1]; exact hscales.2.2.2.2.2
      · rw [V.valuation.map_sub_swap, hscales.2.2.2.2.1]; exact hscales.2.2.2.2.2
      · exact (hxy rfl).elim
  have hF_sub_Cz : F ⊆ C_z := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    by_cases hx5 : x = 5
    · subst hx5; simp [H.ap]
    · rw [hFz x hx 5 h5F hx5]; exact hscales.2.2.1⟩
  have hU_sub_Cz : U ⊆ C_z := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have h1 : V.valuation (z x - z p) < a := (hU.close hx hpU).trans_lt hδa
    have h2 : V.valuation (z p - z 5) < a := (Finset.mem_filter.mp (hF_sub_Cz hpF)).2
    rw [show z x - z 5 = (z x - z p) + (z p - z 5) by ring]; exact V.valuation.map_add_lt h1 h2⟩
  have hr_notF : r ∉ F := fun hrF => (hFw r hrF p hpF).ne hwrp
  have hr_Cz : r ∈ C_z := hU_sub_Cz hrU
  have hCz_ge4 : 4 ≤ C_z.card := by
    have hsub : insert r F ⊆ C_z := Finset.insert_subset_iff.mpr ⟨hr_Cz, hF_sub_Cz⟩
    have hc4 : (insert r F).card = 4 := by rw [Finset.card_insert_of_notMem hr_notF, hF_card]
    exact hc4 ▸ Finset.card_le_card hsub
  have hCz_le5 : C_z.card ≤ 5 := z_fibre_card_le_fiveA H 5
  have hwr_F : ∀ x ∈ F, V.valuation (w r - w x) = b := fun x hx => by
    rw [show w r - w x = (w r - w p) + (w p - w x) by ring]
    exact (V.valuation.map_add_eq_of_lt_left ((hFw p hpF x hx).trans_eq hwrp.symm)).trans hwrp
  have he₀_pkg : V.valuation (w p₁ - w 5) = V.valuation (w p₁ - w p₂) ∧
      V.valuation (w p₂ - w 5) = V.valuation (w p₁ - w p₂) ∧ V.valuation (w p₁ - w p₂) < b :=
    ⟨hscales.2.2.2.1, hscales.2.2.2.2.1, hscales.2.2.2.2.2⟩
  -- Split on d₀ ≤ δ (so F ⊆ U, killed directly by §23/§24!) vs δ < d₀!
  by_cases hd0_le : d₀ ≤ δ
  · have hF_sub_U : F ⊆ U := fun x hx => by
      rw [hU.mem_eq hpU, zGroup, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hxp : x = p
      · subst hxp; simp
      · rw [hFz x hx p hpF hxp]; exact hd0_le
    have hU_ge4 : 4 ≤ U.card := by
      have hsub : insert r F ⊆ U := Finset.insert_subset_iff.mpr ⟨hrU, hF_sub_U⟩
      have hc4 : (insert r F).card = 4 := by rw [Finset.card_insert_of_notMem hr_notF, hF_card]
      exact hc4 ▸ Finset.card_le_card hsub
    have hCz_cases : C_z.card = 4 ∨ C_z.card = 5 := by omega
    rcases hCz_cases with h4 | h5
    · -- k = 4: U = C_z = {p₁, p₂, 5, r} → midpoint_k4_cell_impossible!
      have hCz_eq : C_z = {p₁, p₂, 5, r} := by
        have hsub : insert r F ⊆ C_z := Finset.insert_subset_iff.mpr ⟨hr_Cz, hF_sub_Cz⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hr_notF, hF_card, h4])
        rw [← heq]; ext x; simp [F]; tauto
      have hU_eq_Cz : U = C_z := Finset.eq_of_subset_of_card_le hU_sub_Cz (by omega)
      have hCzc2 : C_zᶜ.card = 2 := by
        have := Finset.card_add_card_compl C_z; rw [fintype_card_IA, h4] at this; omega
      obtain ⟨J, K_o, hJK, hCzc⟩ := Finset.card_eq_two.mp hCzc2
      have hB4 : K4Basic c u z w V a b C_z J K_o :=
        ⟨hF_sub_Cz h5F, hJK, hCzc, fun x hx => (Finset.mem_filter.mp hx).2,
         (V.valuation.map_sub_le (gz J) (gz 5)).antisymm (le_of_not_gt fun hlt =>
           (Finset.mem_compl.mp (hCzc ▸ by simp : J ∈ C_zᶜ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)),
         (V.valuation.map_sub_le (gz K_o) (gz 5)).antisymm (le_of_not_gt fun hlt =>
           (Finset.mem_compl.mp (hCzc ▸ by simp : K_o ∈ C_zᶜ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))⟩
      exact midpoint_k4_cell_impossible H gz gw M hB4 hCz_eq (hU_eq_Cz ▸ hU) hmid hr_notF he₀_pkg (hwr_F 5 h5F)
    · -- k = 5: C_z = {A}ᶜ → midpoint_k5_cell_impossible!
      have hCzc1 : C_zᶜ.card = 1 := by
        have := Finset.card_add_card_compl C_z; rw [fintype_card_IA, h5] at this; omega
      obtain ⟨A, hA_eq⟩ := Finset.card_eq_one.mp hCzc1
      have hA_notC : A ∉ C_z := Finset.mem_compl.mp (hA_eq ▸ by simp)
      have hA5 : A ≠ 5 := fun e => hA_notC (e ▸ hF_sub_Cz h5F)
      have hclass : ∀ l : I, l ≠ A → V.valuation (z l - z 5) < a := fun l hlA => by
        have hlC : l ∈ C_z := by
          by_contra hnot
          have : l ∈ C_zᶜ := Finset.mem_compl.mpr hnot
          rw [hA_eq, Finset.mem_singleton] at this; exact hlA this
        exact (Finset.mem_filter.mp hlC).2
      have hB5 := mkK5Basic H gz gw hA5 hclass
      exact midpoint_k5_cell_impossible H hc strict gw h5_real M hB5 hU hU_ge4 hF_sub_U hmid he₀_pkg
  · -- Case δ < d₀: F ∩ U = {p}, r ∈ C_z \ F!
    push Not at hd0_le
    have hz_rx : ∀ x ∈ F, x ≠ p → V.valuation (z r - z x) = d₀ := fun x hx hxp => by
      have hpx : V.valuation (z p - z x) = d₀ := hFz p hpF x hx hxp.symm
      rw [show z r - z x = (z r - z p) + (z p - z x) by ring]
      exact (V.valuation.map_add_eq_of_lt_right (((hU.close hrU hpU).trans_lt hd0_le).trans_eq hpx.symm)).trans hpx
    have hfw_r_oth : ∀ x ∈ F, x ≠ p → V.valuation (force u w r x) < d ^ 3 * b := fun x hx hxp =>
      M.z_gt_delta_imp_force_lt H (hwr_F x hx) (hd0_le.trans_eq (hz_rx x hx hxp).symm)
    have hfw_pr_eq : V.valuation (force u w p r) = d ^ 3 * b :=
      (M.w_force_eq_peak_of_z_le_delta H (by rw [V.valuation.map_sub_swap]; exact hwrp) (hU.close hpU hrU)).2
    -- Helper: mass-summed w-row of F kills any configuration where no l ∈ C_z \ (insert r F) has z-gap ≤ δ to F!
    have hsum_F_kill : (∀ l ∈ Fᶜ, l ≠ r → ∀ x ∈ F, V.valuation (force u w x l) < d ^ 3 * b) → False := by
      intro hoth
      have hsum_F : ∑ x ∈ F, m (1 / 4) x * w x =
          ∑ x ∈ F, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u w x l := by
        have h1 : ∀ x ∈ F, m (1 / 4) x * w x =
            (∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y) +
            (∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u w x l) := fun x _ => by
          have htot := H.E.right.2 x
          have hs : ∑ l : I, m (1 / 4) l * force u w x l = w x := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          rw [← hs, Finset.mul_sum, ← Finset.sum_add_sum_compl F]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun y _ => by ring) (Finset.sum_congr rfl fun l _ => by ring)
        have hanti : ∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y = 0 := by
          have hneg : (∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y) =
              -(∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y) := by
            calc ∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y
                = ∑ y ∈ F, ∑ x ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y := Finset.sum_comm
              _ = ∑ y ∈ F, ∑ x ∈ F, -(m (1 / 4) y * m (1 / 4) x * force u w y x) :=
                  Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
                    unfold force; rw [H.E.symm y x]; ring
              _ = -(∑ y ∈ F, ∑ x ∈ F, m (1 / 4) y * m (1 / 4) x * force u w y x) := by
                  simp only [Finset.sum_neg_distrib]
          have h2 : (2 : K) * (∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u w x y) = 0 := by
            linear_combination hneg
          have h2ne : (2 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_two H.hv).symm)
          exact (mul_eq_zero.mp h2).resolve_left h2ne
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hanti, zero_add]
      have hrFc : r ∈ Fᶜ := Finset.mem_compl.mpr hr_notF
      have hsplit : m (1 / 4) p * m (1 / 4) r * force u w p r =
          (∑ x ∈ F, m (1 / 4) x * w x) -
          (∑ x ∈ F.erase p, m (1 / 4) x * m (1 / 4) r * force u w x r) -
          (∑ x ∈ F, ∑ l ∈ Fᶜ.erase r, m (1 / 4) x * m (1 / 4) l * force u w x l) := by
        have hstep : ∑ x ∈ F, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u w x l =
            (∑ x ∈ F, m (1 / 4) x * m (1 / 4) r * force u w x r) +
            (∑ x ∈ F, ∑ l ∈ Fᶜ.erase r, m (1 / 4) x * m (1 / 4) l * force u w x l) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => (Finset.add_sum_erase _ _ hrFc).symm
        have hsp2 : ∑ x ∈ F, m (1 / 4) x * m (1 / 4) r * force u w x r =
            m (1 / 4) p * m (1 / 4) r * force u w p r +
            ∑ x ∈ F.erase p, m (1 / 4) x * m (1 / 4) r * force u w x r :=
          (Finset.add_sum_erase _ _ hpF).symm
        rw [hstep, hsp2] at hsum_F
        linear_combination -hsum_F
      have hlt : V.valuation (m (1 / 4) p * m (1 / 4) r * force u w p r) < d ^ 3 * b := by
        rw [hsplit]
        apply V.valuation.map_sub_lt (V.valuation.map_sub_lt _ _) _
        · apply smallSum hpeak_pos; intro x _
          rw [map_mul, mval H.hv H.hm, one_mul]; exact (gw x).trans_lt hpeak_gt_b
        · apply smallSum hpeak_pos; intro x hx
          have ⟨hxp, hxF⟩ := Finset.mem_erase.mp hx
          rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul,
            ← force_flip H.E.swap V x r]
          exact hfw_r_oth x hxF hxp
        · apply smallSum hpeak_pos; intro x hx; apply smallSum hpeak_pos; intro l hl
          have ⟨hlr, hlFc⟩ := Finset.mem_erase.mp hl
          rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
          exact hoth l hlFc hlr x hx
      rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, hfw_pr_eq] at hlt
      exact lt_irrefl _ hlt
    have hCz_cases : C_z.card = 4 ∨ C_z.card = 5 := by omega
    rcases hCz_cases with h4 | h5
    · -- C_z = insert r F: every l ∈ Fᶜ \ {r} is in C_zᶜ, hence V(z x - z l) = a!
      apply hsum_F_kill; intro l hlFc hlr x hxF
      have hl_notC : l ∉ C_z := by
        have hCz_eq : C_z = insert r F :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hr_Cz, hF_sub_Cz⟩)
            (by rw [Finset.card_insert_of_notMem hr_notF, hF_card, h4])).symm
        rw [hCz_eq, Finset.mem_insert]; push Not; exact ⟨hlr, Finset.mem_compl.mp hlFc⟩
      have hzl5 : V.valuation (z l - z 5) = a :=
        (V.valuation.map_sub_le (gz l) (gz 5)).antisymm
          (le_of_not_gt fun hlt => hl_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      have hzxl : V.valuation (z x - z l) = a := by
        have hx5 : V.valuation (z x - z 5) < a := (Finset.mem_filter.mp (hF_sub_Cz hxF)).2
        rw [show z x - z l = (z x - z 5) - (z l - z 5) by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hx5.trans_eq hzl5.symm)).trans hzl5
      exact M.z_sep_w_force_lt H hzxl
    · -- C_z.card = 5: C_zᶜ = {A}, C_z \ (insert r F) = {B}!
      have hCzc1 : C_zᶜ.card = 1 := by
        have := Finset.card_add_card_compl C_z; rw [fintype_card_IA, h5] at this; omega
      obtain ⟨A, hA_eq⟩ := Finset.card_eq_one.mp hCzc1
      have hA_notC : A ∉ C_z := Finset.mem_compl.mp (hA_eq ▸ by simp)
      have hA5 : A ≠ 5 := fun e => hA_notC (e ▸ hF_sub_Cz h5F)
      have hclass : ∀ l : I, l ≠ A → V.valuation (z l - z 5) < a := fun l hlA => by
        have hlC : l ∈ C_z := by
          by_contra hnot
          have : l ∈ C_zᶜ := Finset.mem_compl.mpr hnot
          rw [hA_eq, Finset.mem_singleton] at this; exact hlA this
        exact (Finset.mem_filter.mp hlC).2
      have hB5 := mkK5Basic H gz gw hA5 hclass
      have hrem_card : (C_z \ insert r F).card = 1 := by
        have hsub : insert r F ⊆ C_z := Finset.insert_subset_iff.mpr ⟨hr_Cz, hF_sub_Cz⟩
        have := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_insert_of_notMem hr_notF, hF_card, h5] at this; omega
      obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hB_mem : B ∈ C_z \ insert r F := by rw [hB_eq]; simp
      have hB_Cz : B ∈ C_z := (Finset.mem_sdiff.mp hB_mem).1
      have hB_not : B ∉ insert r F := (Finset.mem_sdiff.mp hB_mem).2
      have hBr : B ≠ r := fun e => hB_not (by simp [e])
      have hB_notF : B ∉ F := fun h => hB_not (Finset.mem_insert_of_mem h)
      have hBA : B ≠ A := fun e => hA_notC (e ▸ hB_Cz)
      have hrA : r ≠ A := fun e => hA_notC (e ▸ hr_Cz)
      have hFc_eq : Fᶜ = {r, B, A} := by
        have hFc3 : Fᶜ.card = 3 := by
          have := Finset.card_add_card_compl F; rw [fintype_card_IA, hF_card] at this; omega
        symm; apply Finset.eq_of_subset_of_card_le
        · intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · exact Finset.mem_compl.mpr hr_notF
          · exact Finset.mem_compl.mpr hB_notF
          · exact Finset.mem_compl.mpr fun h => hA_notC (hF_sub_Cz h)
        · rw [Finset.card_insert_of_notMem (by simp [hBr.symm, hrA]), Finset.card_pair hBA, hFc3]
      have hfw_A : ∀ l : I, l ≠ A → V.valuation (force u w l A) < d ^ 3 * b := fun l hlA =>
        M.z_sep_w_force_lt H (by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap l hlA)
      -- Split on whether B ∈ U (V(z B - z p) ≤ δ) or B ∉ U!
      by_cases hBU : B ∈ U
      · -- Subcase: B ∈ U! Show V(w B - w p) = b and V(w B - w r) = b!
        have hwBp : V.valuation (w B - w p) = b := by
          by_contra hne
          have hwlt : V.valuation (w B - w p) < b := (V.valuation.map_sub_le (gw B) (gw p)).lt_of_ne hne
          have hbig : d ^ 3 * b < V.valuation (force u w B p) :=
            M.cell_force_gt_peak H (fun e => hB_notF (e ▸ hpF)) (hU.close hBU hpU) hwlt
          -- B and p have V(w B - w p) < b, so F_cell(p) contains {p₁, p₂, 5, B} (card 4), contradicting no_cell_card_ge_fourA!
          have hsub4 : insert B F ⊆ Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b := by
            intro t ht; simp only [Finset.mem_insert] at ht
            rcases ht with rfl | htF
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU.close hBU hpU).trans_lt hδa, hwlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by by_cases htp : t = p
                   · subst htp; simp [H.ap]
                   · rw [hFz t htF p hpF htp]; exact hscales.2.2.1,
                hFw t htF p hpF⟩
          have hc4 : 4 ≤ (Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b).card := by
            have := Finset.card_le_card hsub4
            rwa [Finset.card_insert_of_notMem hB_notF, hF_card] at this
          have hle3 := no_cell_card_ge_fourA H gz gw ((hU.close hrU hpU).trans_lt hδa) hwrp
          omega
        have hwB_F : ∀ x ∈ F, V.valuation (w B - w x) = b := fun x hx => by
          rw [show w B - w x = (w B - w p) + (w p - w x) by ring]
          exact (V.valuation.map_add_eq_of_lt_left ((hFw p hpF x hx).trans_eq hwBp.symm)).trans hwBp
        have hwBr : V.valuation (w B - w r) = b := by
          by_contra hne
          have hwlt : V.valuation (w B - w r) < b := (V.valuation.map_sub_le (gw B) (gw r)).lt_of_ne hne
          have hbig : d ^ 3 * b < V.valuation (force u w r B) :=
            M.cell_force_gt_peak H hBr.symm (hU.close hrU hBU) (by rwa [V.valuation.map_sub_swap])
          apply no_unique_max_w_rowA H gw (hpeak_gt_b.trans hbig) le_rfl
          intro l hlr hlB
          by_cases hlA : l = A
          · subst hlA; exact (hfw_A r hrA).trans hbig
          · have hlF : l ∈ F := by
              by_contra hnot
              have : l ∈ Fᶜ := Finset.mem_compl.mpr hnot
              rw [hFc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> contradiction
            have hu_le : V.valuation (u r l) ≤ d := M.best r (Finset.mem_univ _) l (Finset.mem_univ _) (.inr (hwr_F l hlF))
            rw [force, map_mul, map_pow, hwr_F l hlF]
            exact (vg_mul_le_rA (pow_le_pow_left₀ zero_le hu_le 3)).trans_lt hbig
        have hU_eq : U = {r, B, p} := by
          ext l; constructor
          · intro hlU
            by_cases hlF : l ∈ F
            · by_cases hlp : l = p
              · simp [hlp]
              · exact ((hd0_le.trans_eq (hFz l hlF p hpF hlp).symm).not_ge (hU.close hlU hpU)).elim
            · have : l ∈ Fᶜ := Finset.mem_compl.mpr hlF
              rw [hFc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · simp
              · simp
              · exact (hA_notC (hU_sub_Cz hlU)).elim
          · intro hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption
        have hp_ne_r : p ≠ r := fun e => hr_notF (e ▸ hpF)
        have hp_ne_B : p ≠ B := fun e => hB_notF (e ▸ hpF)
        have hz_Bx : ∀ x ∈ F, x ≠ p → V.valuation (z B - z x) = d₀ := fun x hx hxp => by
          have hpx : V.valuation (z p - z x) = d₀ := hFz p hpF x hx hxp.symm
          rw [show z B - z x = (z B - z p) + (z p - z x) by ring]
          exact (V.valuation.map_add_eq_of_lt_right (((hU.close hBU hpU).trans_lt hd0_le).trans_eq hpx.symm)).trans hpx
        have hfw_B_oth : ∀ x ∈ F, x ≠ p → V.valuation (force u w B x) < d ^ 3 * b := fun x hx hxp =>
          M.z_gt_delta_imp_force_lt H (hwB_F x hx) (hd0_le.trans_eq (hz_Bx x hx hxp).symm)
        -- Build CancellingTriple (1/4) c V u z w r B p!
        have hfrB : V.valuation (force u w r B) = d ^ 3 * b :=
          (M.w_force_eq_peak_of_z_le_delta H (by rw [V.valuation.map_sub_swap]; exact hwBr) (hU.close hrU hBU)).2
        have hfBp : V.valuation (force u w B p) = d ^ 3 * b :=
          (M.w_force_eq_peak_of_z_le_delta H hwBp (hU.close hBU hpU)).2
        have hfrp : V.valuation (force u w r p) = d ^ 3 * b :=
          (M.w_force_eq_peak_of_z_le_delta H hwrp (hU.close hrU hpU)).2
        have hc_r : V.valuation (m (1 / 4) B * force u w r B + m (1 / 4) p * force u w r p) < d ^ 3 * b := by
          have htot := H.E.right.2 r
          have hs : ∑ l : I, m (1 / 4) l * force u w r l = w r := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          have hsumU : ∑ l ∈ U, m (1 / 4) l * force u w r l =
              m (1 / 4) B * force u w r B + m (1 / 4) p * force u w r p := by
            rw [hU_eq, Finset.sum_insert (by simp [hBr.symm, hp_ne_r.symm]), Finset.sum_pair hp_ne_B.symm]
            simp only [force, sub_self, mul_zero, zero_add]
          rw [← Finset.sum_add_sum_compl U, hsumU] at hs
          have hrew : m (1 / 4) B * force u w r B + m (1 / 4) p * force u w r p =
              w r - ∑ l ∈ Uᶜ, m (1 / 4) l * force u w r l := by linear_combination hs
          rw [hrew]
          apply V.valuation.map_sub_lt ((gw r).trans_lt hpeak_gt_b)
          apply smallSum hpeak_pos; intro l hl
          have hlU : l ∉ U := Finset.mem_compl.mp hl
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hlA : l = A
          · subst hlA; exact hfw_A r hrA
          · have hlF : l ∈ F := by
              by_contra hnot
              have : l ∈ Fᶜ := Finset.mem_compl.mpr hnot
              rw [hFc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · exact hlU hrU
              · exact hlU hBU
              · exact hlA rfl
            exact hfw_r_oth l hlF (fun e => hlU (e ▸ hpU))
        have hc_B : V.valuation (m (1 / 4) p * force u w B p + m (1 / 4) r * force u w B r) < d ^ 3 * b := by
          have htot := H.E.right.2 B
          have hs : ∑ l : I, m (1 / 4) l * force u w B l = w B := by
            rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
          have hsumU : ∑ l ∈ U, m (1 / 4) l * force u w B l =
              m (1 / 4) p * force u w B p + m (1 / 4) r * force u w B r := by
            rw [hU_eq, Finset.sum_insert (by simp [hBr.symm, hp_ne_r.symm]), Finset.sum_pair hp_ne_B.symm]
            simp only [force, sub_self, mul_zero, zero_add]; ring
          rw [← Finset.sum_add_sum_compl U, hsumU] at hs
          have hrew : m (1 / 4) p * force u w B p + m (1 / 4) r * force u w B r =
              w B - ∑ l ∈ Uᶜ, m (1 / 4) l * force u w B l := by linear_combination hs
          rw [hrew]
          apply V.valuation.map_sub_lt ((gw B).trans_lt hpeak_gt_b)
          apply smallSum hpeak_pos; intro l hl
          have hlU : l ∉ U := Finset.mem_compl.mp hl
          rw [map_mul, mval H.hv H.hm, one_mul]
          by_cases hlA : l = A
          · subst hlA; exact hfw_A B hBA
          · have hlF : l ∈ F := by
              by_contra hnot
              have : l ∈ Fᶜ := Finset.mem_compl.mpr hnot
              rw [hFc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · exact hlU hrU
              · exact hlU hBU
              · exact hlA rfl
            exact hfw_B_oth l hlF (fun e => hlU (e ▸ hpU))
        have hTU : CancellingTriple (1 / 4) c V u z w r B p :=
          ⟨H.hm, H.hv, H.E, hBr.symm, hp_ne_r.symm, hp_ne_B.symm,
           by rw [hfrB, hfrp, max_self]; exact hc_r,
           by rw [hfBp, ← force_flip H.E.swap V B r, hfrB, max_self]; exact hc_B⟩
        -- Apply quarter_noncancel_or_midpoint to U = {r, B, p}!
        by_cases hU_mid : ∃ x y : I, ({r, B, p} : Finset I) = {x, y, 5} ∧ IsMidpointTriple V z w x y
        · obtain ⟨x₁, x₂, hUeq', hx_mid⟩ := hU_mid
          have hw_U_sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → V.valuation (w x - w y) = b := fun x hx y hy hxy => by
            rw [hU_eq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hxy rfl).elim
            · rw [V.valuation.map_sub_swap]; exact hwBr
            · exact hwrp
            · exact hwBr
            · exact (hxy rfl).elim
            · exact hwBp
            · rw [V.valuation.map_sub_swap]; exact hwrp
            · rw [V.valuation.map_sub_swap]; exact hwBp
            · exact (hxy rfl).elim
          exact midpoint_k5_vertical_impossible H hc strict gw h5_real M hB5 hU (hU_eq.trans hUeq') hx_mid hw_U_sep
        · -- U = {r, B, p} is non-midpoint: zNet_z all equal d / b ≥ a AND ratios r₁₂, r₂₃, r₃₁ have im ≠ 0!
          have hznc := hTU.quarter_noncancel_of_not_midpoint hU_mid
          have hmet_Bp : d ^ 2 * V.valuation (z B - z p) * b = 1 := by
            have h1 := Cancellation.metric H.E V hp_ne_B.symm
            rw [(M.w_force_eq_peak_of_z_le_delta H hwBp (hU.close hBU hpU)).1, hwBp] at h1; exact h1
          have hZ_scale : V.valuation (u B p) ^ 3 * V.valuation (z B - z p) = d / b := by
            rw [(M.w_force_eq_peak_of_z_le_delta H hwBp (hU.close hBU hpU)).1, eq_div_iff H.bp.ne']
            calc d ^ 3 * V.valuation (z B - z p) * b
                = d * (d ^ 2 * V.valuation (z B - z p) * b) := by
                    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]; ac_rfl
              _ = d := by rw [hmet_Bp, mul_one]
          have hzn_r : V.valuation (CancellingTriple.zNet (1 / 4) u z r B p) = d / b := hznc.1.trans hZ_scale
          have hzn_B : V.valuation (CancellingTriple.zNet (1 / 4) u z B p r) = d / b := hznc.2.1.trans hZ_scale
          have hzn_p : V.valuation (CancellingTriple.zNet (1 / 4) u z p r B) = d / b := hznc.2.2.trans hZ_scale
          have ha_le_db : a ≤ d / b := (le_div_iff₀ H.bp).mpr M.large
          -- For X ∈ {r, B} and l ∈ F \ {p}, V(force u z X l) < d / b!
          have hfz_oth_lt : ∀ X ∈ ({r, B} : Finset I), ∀ l ∈ F, l ≠ p → V.valuation (force u z X l) < d / b := by
            intro X hX l hl hlp
            have hwl : V.valuation (w X - w l) = b := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with rfl | rfl
              · exact hwr_F l hl
              · exact hwB_F l hl
            have hzl : δ < V.valuation (z X - z l) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with rfl | rfl
              · exact hd0_le.trans_eq (hz_rx l hl hlp).symm
              · exact hd0_le.trans_eq (hz_Bx l hl hlp).symm
            have hu_lt : V.valuation (u X l) < d := by
              have hle := M.best X (Finset.mem_univ _) l (Finset.mem_univ _) (.inr hwl)
              exact hle.lt_of_ne fun heq => hzl.ne' ((M.u_eq_d_iff_z_eq_delta H hwl).mp heq)
            have hfz : V.valuation (force u z X l) * b = V.valuation (u X l) := by
              have h1 : V.valuation (force u z X l) * V.valuation (w X - w l) = V.valuation (u X l) :=
                force_z_mul_w_eq H.E (gap_ne H.bp hwl)
              rwa [hwl] at h1
            rw [lt_div_iff₀ H.bp, hfz]; exact hu_lt
          -- If X ∈ {r, B} has V(w X - w A) = b, then V(zNet_z(U, X) - z 5) < d / b AND d = a * b!
          have hunm_z : ∀ X ∈ ({r, B} : Finset I), V.valuation (w X - w A) = b →
              (if X = r then V.valuation (CancellingTriple.zNet (1 / 4) u z r B p - z 5) < a
               else V.valuation (CancellingTriple.zNet (1 / 4) u z B p r - z 5) < a) ∧ d = a * b := by
            intro X hX hwXA
            have hXA : X ≠ A := by simp only [Finset.mem_insert, Finset.mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
            have hX_U : X ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
            have htot := H.E.left.2 X
            have hs : ∑ l : I, m (1 / 4) l * force u z X l = z X := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            rw [← Finset.sum_add_sum_compl U] at hs
            have huXA_lt1 : V.valuation (u X A) < 1 := u_lt_one_of_ab_q H (by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap X hXA) hwXA
            have hUc_lt : V.valuation (∑ l ∈ Uᶜ, m (1 / 4) l * force u z X l) < d / b := by
              apply smallSum (H.ap.trans_le ha_le_db); intro l hl
              have hlU := Finset.mem_compl.mp hl
              rw [map_mul, mval H.hv H.hm, one_mul]
              by_cases hlA : l = A
              · subst hlA; rw [force, map_mul, map_pow, V.valuation.map_sub_swap, hB5.hz_gap X hXA]
                exact (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le huXA_lt1 (by decide : 3 ≠ 0))).trans_le ha_le_db
              · have hlF : l ∈ F := by
                  by_contra hnot
                  have : l ∈ Fᶜ := Finset.mem_compl.mpr hnot
                  rw [hFc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl | rfl
                  · exact hlU hrU
                  · exact hlU hBU
                  · exact hlA rfl
                exact hfz_oth_lt X hX l hlF (fun e => hlU (e ▸ hpU))
            have hsum_U : V.valuation (∑ l ∈ U, m (1 / 4) l * force u z X l) = d / b := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with hXr | hXB
              · rw [hXr, hU_eq, Finset.sum_insert (by simp [hBr.symm, hp_ne_r.symm]), Finset.sum_pair hp_ne_B.symm]
                simpa [CancellingTriple.zNet, force] using hzn_r
              · rw [hXB, hU_eq, Finset.sum_insert (by simp [hBr.symm, hp_ne_r.symm]), Finset.sum_pair hp_ne_B.symm]
                have : m (1 / 4) r * force u z B r + (m (1 / 4) B * force u z B B + m (1 / 4) p * force u z B p) =
                    CancellingTriple.zNet (1 / 4) u z B p r := by unfold CancellingTriple.zNet force; simp; ring
                rw [this]; exact hzn_B
            have hdab : d = a * b := by
              have hzX_eq : V.valuation (z X) = d / b := by
                rw [← hs]; exact (V.valuation.map_add_eq_of_lt_left (hUc_lt.trans_eq hsum_U.symm)).trans hsum_U
              have ha_eq : d / b = a := le_antisymm (hzX_eq ▸ gz X) ha_le_db
              rw [← ha_eq, div_mul_cancel₀ _ H.bp.ne']
            have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
            rw [ha_eq] at hUc_lt
            have hdiff : V.valuation ((∑ l ∈ U, m (1 / 4) l * force u z X l) - z 5) < a := by
              rw [show (∑ l ∈ U, m (1 / 4) l * force u z X l) - z 5 =
                (z X - z 5) - ∑ l ∈ Uᶜ, m (1 / 4) l * force u z X l by linear_combination hs]
              exact V.valuation.map_sub_lt (hB5.hz_class X hXA) hUc_lt
            refine ⟨?_, hdab⟩
            split_ifs with hXr
            · rw [hXr, hU_eq, Finset.sum_insert (by simp [hBr.symm, hp_ne_r.symm]), Finset.sum_pair hp_ne_B.symm] at hdiff
              simpa [CancellingTriple.zNet, force] using hdiff
            · have hXB : X = B := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                exact hX.resolve_left hXr
              rw [hXB, hU_eq, Finset.sum_insert (by simp [hBr.symm, hp_ne_r.symm]), Finset.sum_pair hp_ne_B.symm] at hdiff
              have : m (1 / 4) r * force u z B r + (m (1 / 4) B * force u z B B + m (1 / 4) p * force u z B p) =
                  CancellingTriple.zNet (1 / 4) u z B p r := by unfold CancellingTriple.zNet force; simp; ring
              rwa [this] at hdiff
          -- Extract prop ratios r₁₂ (r/B), r₂₃ (B/p), r₃₁ (p/r) with nonzero im!
          obtain ⟨_, _, _, _, _, _, _, r₁₂, r₂₃, r₃₁, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, hr12_im, hr23_im, hr31_im, hL12, hL23, hL31⟩ :=
            hTU.quarter_triple_z_forces_prop_of_not_midpoint hU_mid
          have hmr : m (1 / 4) r = 1 := by rw [← real_mass, ordinary (1 / 4) (fun e => hr_notF (by rwa [e])), map_one]
          have hmB : m (1 / 4) B = 1 := by rw [← real_mass, ordinary (1 / 4) (fun e => hB_notF (by rwa [e])), map_one]
          have hz5 : V.valuation (z 5) = a := hB5.hz_in 5 hA5.symm
          -- Case split on whether r or B matches A in w!
          by_cases hwrA : V.valuation (w r - w A) = b
          · by_cases hwBA : V.valuation (w B - w A) = b
            · -- Neither r nor B matches A → zNet_r / zNet_B → 1 ∈ ℝ, contradicting hr12_im!
              have ⟨hr_cl, hdab⟩ := hunm_z r (by simp) hwrA
              have ⟨hB_cl, _⟩ := hunm_z B (by simp) hwBA
              simp only [↓reduceIte, hBr] at hr_cl hB_cl
              have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
              rw [ha_eq] at hzn_B
              have hL1 : Lead V ((m (1 / 4) r * CancellingTriple.zNet (1 / 4) u z r B p) /
                  (m (1 / 4) B * CancellingTriple.zNet (1 / 4) u z B p r)) 1 := by
                have hden_ne : CancellingTriple.zNet (1 / 4) u z B p r ≠ 0 :=
                  V.valuation.pos_iff.mp (H.ap.trans_eq hzn_B.symm)
                change V.valuation (_ - constC 1) < 1
                rw [hmr, hmB, one_mul, one_mul, map_one,
                  show CancellingTriple.zNet (1 / 4) u z r B p / CancellingTriple.zNet (1 / 4) u z B p r - 1 =
                    ((CancellingTriple.zNet (1 / 4) u z r B p - z 5) -
                     (CancellingTriple.zNet (1 / 4) u z B p r - z 5)) /
                    CancellingTriple.zNet (1 / 4) u z B p r by field_simp [hden_ne]; ring,
                  V.valuation.map_div, hzn_B, div_lt_one₀ H.ap]
                exact V.valuation.map_sub_lt hr_cl hB_cl
              have h1 := hL12.unique hL1 H.hv
              exact hr12_im (by rw [h1]; norm_num)
            · -- B matches A (V(w B - w A) < b), so r and ALL of F have V(w · - w A) = b!
              -- Newton's 3rd law in F gives m p * zNet_p ≈ (9/4) * z 5, while zNet_r ≈ z 5 → r₃₁ = 9/4 ∈ ℝ!
              have hwBA_lt : V.valuation (w B - w A) < b := (V.valuation.map_sub_le (gw B) (gw A)).lt_of_ne hwBA
              have ⟨hr_cl, hdab⟩ := hunm_z r (by simp) hwrA
              simp only [↓reduceIte] at hr_cl
              have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
              rw [ha_eq] at hzn_r hzn_p
              have hwF_A : ∀ x ∈ F, V.valuation (w x - w A) = b := fun x hx => by
                have hBx : V.valuation (w B - w x) = b := hwB_F x hx
                rw [show w x - w A = (w B - w A) - (w B - w x) by ring]
                exact (V.valuation.map_sub_eq_of_lt_right (hwBA_lt.trans_eq hBx.symm)).trans hBx
              -- Sum z-rows of F: internal F×F cancels, external to {r, B, A} all < a except p's U-net!
              have hp_cl : V.valuation (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B - realK (9 / 4) * z 5) < a := by
                have hsum_Fz : ∑ x ∈ F, m (1 / 4) x * z x =
                    ∑ x ∈ F, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l := by
                  have h1 : ∀ x ∈ F, m (1 / 4) x * z x =
                      (∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) +
                      (∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l) := fun x _ => by
                    have htot := H.E.left.2 x
                    have hs : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
                      rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                    rw [← hs, Finset.mul_sum, ← Finset.sum_add_sum_compl F]
                    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
                  have hanti : ∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y = 0 := by
                    have hneg : (∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) =
                        -(∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) := by
                      calc _ = ∑ y ∈ F, ∑ x ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y := Finset.sum_comm
                        _ = ∑ y ∈ F, ∑ x ∈ F, -(m (1 / 4) y * m (1 / 4) x * force u z y x) :=
                            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by unfold force; rw [H.E.symm y x]; ring
                        _ = -(∑ y ∈ F, ∑ x ∈ F, m (1 / 4) y * m (1 / 4) x * force u z y x) := by simp only [Finset.sum_neg_distrib]
                    have h2 : (2 : K) * (∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) = 0 := by linear_combination hneg
                    exact (mul_eq_zero.mp h2).resolve_left (V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_two H.hv).symm))
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hanti, zero_add]
                have hmass_F : ∑ x ∈ F, m (1 / 4) x = realK (9 / 4) := by
                  rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
                    ← real_mass, ordinary (1 / 4) hmid.2.1, ← real_mass, ordinary (1 / 4) hmid.2.2.1,
                    ← real_mass, Disk.last_mass]
                  have : (1 : ℝ) + (1 + 1 / 4) = 9 / 4 := by norm_num
                  rw [← map_add, ← map_add, this]
                have hrew : m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B - realK (9 / 4) * z 5 =
                    (∑ x ∈ F, m (1 / 4) x * (z x - z 5)) -
                    m (1 / 4) p * (m (1 / 4) A * force u z p A) -
                    ∑ x ∈ F.erase p, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l := by
                  have hsplit_Fz : ∑ x ∈ F, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l =
                      (∑ l ∈ Fᶜ, m (1 / 4) p * m (1 / 4) l * force u z p l) +
                      ∑ x ∈ F.erase p, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l :=
                    (Finset.add_sum_erase _ _ hpF).symm
                  have hF_p : ∑ l ∈ Fᶜ, m (1 / 4) p * m (1 / 4) l * force u z p l =
                      m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B + m (1 / 4) p * (m (1 / 4) A * force u z p A) := by
                    rw [hFc_eq, Finset.sum_insert (by simp [hBr.symm, hrA]), Finset.sum_pair hBA]
                    unfold CancellingTriple.zNet; ring
                  have hFz_sub : ∑ x ∈ F, m (1 / 4) x * (z x - z 5) =
                      (∑ x ∈ F, m (1 / 4) x * z x) - realK (9 / 4) * z 5 := by
                    rw [← hmass_F, Finset.sum_mul, ← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  rw [hFz_sub, hsum_Fz, hsplit_Fz, hF_p]; ring
                rw [hrew]
                apply V.valuation.map_sub_lt (V.valuation.map_sub_lt _ _) _
                · apply smallSum H.ap; intro x hx
                  rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hF_sub_Cz hx)).2
                · rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, force, map_mul, map_pow]
                  have hpA : p ≠ A := fun e => hA_notC (e ▸ hF_sub_Cz hpF)
                  have hzpA : V.valuation (z p - z A) = a := by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap p hpA
                  rw [hzpA]; exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hzpA (hwF_A p hpF)) (by decide : 3 ≠ 0))
                · apply smallSum H.ap; intro x hx; apply smallSum H.ap; intro l hl
                  have ⟨hxp, hxF⟩ := Finset.mem_erase.mp hx
                  rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
                  rw [hFc_eq] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
                  rcases hl with hlr | hlB | hlA
                  · rw [hlr, ← force_flip H.E V x r]; exact (hfz_oth_lt r (by simp) x hxF hxp).trans_eq ha_eq
                  · rw [hlB, ← force_flip H.E V x B]; exact (hfz_oth_lt B (by simp) x hxF hxp).trans_eq ha_eq
                  · rw [hlA]
                    have hxA : x ≠ A := fun e => hA_notC (e ▸ hF_sub_Cz hxF)
                    have hzxA : V.valuation (z x - z A) = a := by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap x hxA
                    rw [force, map_mul, map_pow, hzxA]
                    exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hzxA (hwF_A x hxF)) (by decide : 3 ≠ 0))
              have hL94 : Lead V ((m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B) /
                  (m (1 / 4) r * CancellingTriple.zNet (1 / 4) u z r B p)) (9 / 4 : ℂ) := by
                have hden_ne : CancellingTriple.zNet (1 / 4) u z r B p ≠ 0 :=
                  V.valuation.pos_iff.mp (H.ap.trans_eq hzn_r.symm)
                change V.valuation (_ - constC (9 / 4 : ℂ)) < 1
                have h94_eq : constC (9 / 4 : ℂ) = realK (9 / 4) := by
                  change constC (9 / 4 : ℂ) = constC ((9 / 4 : ℝ) : ℂ); push_cast; rfl
                rw [hmr, one_mul, h94_eq,
                  show (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B) / CancellingTriple.zNet (1 / 4) u z r B p - realK (9 / 4) =
                    ((m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B - realK (9 / 4) * z 5) -
                     realK (9 / 4) * (CancellingTriple.zNet (1 / 4) u z r B p - z 5)) /
                    CancellingTriple.zNet (1 / 4) u z r B p by field_simp [hden_ne]; ring,
                  V.valuation.map_div, hzn_r, div_lt_one₀ H.ap]
                exact V.valuation.map_sub_lt hp_cl (by rw [map_mul, realK_unitA H.hv (by norm_num), one_mul]; exact hr_cl)
              have h1 := hL31.unique hL94 H.hv
              exact hr31_im (by rw [h1]; norm_num)
          · -- r matches A (V(w r - w A) < b), so B and ALL of F have V(w · - w A) = b!
            -- Newton's 3rd law in F gives m p * zNet_p ≈ (9/4) * z 5, while zNet_B ≈ z 5 → r₂₃ = 4/9 ∈ ℝ!
            have hwrA_lt : V.valuation (w r - w A) < b := (V.valuation.map_sub_le (gw r) (gw A)).lt_of_ne hwrA
            have hwBA : V.valuation (w B - w A) = b := by
              rw [show w B - w A = (w B - w r) + (w r - w A) by ring]
              exact (V.valuation.map_add_eq_of_lt_left (hwrA_lt.trans_eq hwBr.symm)).trans hwBr
            have ⟨hB_cl, hdab⟩ := hunm_z B (by simp) hwBA
            simp only [hBr, ↓reduceIte] at hB_cl
            have ha_eq : d / b = a := by rw [hdab, mul_div_cancel_right₀ _ H.bp.ne']
            rw [ha_eq] at hzn_B hzn_p
            have hwF_A : ∀ x ∈ F, V.valuation (w x - w A) = b := fun x hx => by
              have hrx : V.valuation (w r - w x) = b := hwr_F x hx
              rw [show w x - w A = (w r - w A) - (w r - w x) by ring]
              exact (V.valuation.map_sub_eq_of_lt_right (hwrA_lt.trans_eq hrx.symm)).trans hrx
            have hp_cl : V.valuation (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B - realK (9 / 4) * z 5) < a := by
              have hsum_Fz : ∑ x ∈ F, m (1 / 4) x * z x =
                  ∑ x ∈ F, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l := by
                have h1 : ∀ x ∈ F, m (1 / 4) x * z x =
                    (∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) +
                    (∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l) := fun x _ => by
                  have htot := H.E.left.2 x
                  have hs : ∑ l : I, m (1 / 4) l * force u z x l = z x := by
                    rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
                  rw [← hs, Finset.mul_sum, ← Finset.sum_add_sum_compl F]
                  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
                have hanti : ∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y = 0 := by
                  have hneg : (∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) =
                      -(∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) := by
                    calc _ = ∑ y ∈ F, ∑ x ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y := Finset.sum_comm
                      _ = ∑ y ∈ F, ∑ x ∈ F, -(m (1 / 4) y * m (1 / 4) x * force u z y x) :=
                          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by unfold force; rw [H.E.symm y x]; ring
                      _ = -(∑ y ∈ F, ∑ x ∈ F, m (1 / 4) y * m (1 / 4) x * force u z y x) := by simp only [Finset.sum_neg_distrib]
                  have h2 : (2 : K) * (∑ x ∈ F, ∑ y ∈ F, m (1 / 4) x * m (1 / 4) y * force u z x y) = 0 := by linear_combination hneg
                  exact (mul_eq_zero.mp h2).resolve_left (V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_two H.hv).symm))
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hanti, zero_add]
              have hmass_F : ∑ x ∈ F, m (1 / 4) x = realK (9 / 4) := by
                rw [Finset.sum_insert (by simp [hmid.1, hmid.2.1]), Finset.sum_pair hmid.2.2.1,
                  ← real_mass, ordinary (1 / 4) hmid.2.1, ← real_mass, ordinary (1 / 4) hmid.2.2.1,
                  ← real_mass, Disk.last_mass]
                have : (1 : ℝ) + (1 + 1 / 4) = 9 / 4 := by norm_num
                rw [← map_add, ← map_add, this]
              have hrew : m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B - realK (9 / 4) * z 5 =
                  (∑ x ∈ F, m (1 / 4) x * (z x - z 5)) -
                  m (1 / 4) p * (m (1 / 4) A * force u z p A) -
                  ∑ x ∈ F.erase p, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l := by
                have hsplit_Fz : ∑ x ∈ F, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l =
                    (∑ l ∈ Fᶜ, m (1 / 4) p * m (1 / 4) l * force u z p l) +
                    ∑ x ∈ F.erase p, ∑ l ∈ Fᶜ, m (1 / 4) x * m (1 / 4) l * force u z x l :=
                  (Finset.add_sum_erase _ _ hpF).symm
                have hF_p : ∑ l ∈ Fᶜ, m (1 / 4) p * m (1 / 4) l * force u z p l =
                    m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B + m (1 / 4) p * (m (1 / 4) A * force u z p A) := by
                  rw [hFc_eq, Finset.sum_insert (by simp [hBr.symm, hrA]), Finset.sum_pair hBA]
                  unfold CancellingTriple.zNet; ring
                have hFz_sub : ∑ x ∈ F, m (1 / 4) x * (z x - z 5) =
                    (∑ x ∈ F, m (1 / 4) x * z x) - realK (9 / 4) * z 5 := by
                  rw [← hmass_F, Finset.sum_mul, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hFz_sub, hsum_Fz, hsplit_Fz, hF_p]; ring
              rw [hrew]
              apply V.valuation.map_sub_lt (V.valuation.map_sub_lt _ _) _
              · apply smallSum H.ap; intro x hx
                rw [map_mul, mval H.hv H.hm, one_mul]; exact (Finset.mem_filter.mp (hF_sub_Cz hx)).2
              · rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul, force, map_mul, map_pow]
                have hpA : p ≠ A := fun e => hA_notC (e ▸ hF_sub_Cz hpF)
                have hzpA : V.valuation (z p - z A) = a := by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap p hpA
                rw [hzpA]; exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hzpA (hwF_A p hpF)) (by decide : 3 ≠ 0))
              · apply smallSum H.ap; intro x hx; apply smallSum H.ap; intro l hl
                have ⟨hxp, hxF⟩ := Finset.mem_erase.mp hx
                rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
                rw [hFc_eq] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with hlr | hlB | hlA
                · rw [hlr, ← force_flip H.E V x r]; exact (hfz_oth_lt r (by simp) x hxF hxp).trans_eq ha_eq
                · rw [hlB, ← force_flip H.E V x B]; exact (hfz_oth_lt B (by simp) x hxF hxp).trans_eq ha_eq
                · rw [hlA]
                  have hxA : x ≠ A := fun e => hA_notC (e ▸ hF_sub_Cz hxF)
                  have hzxA : V.valuation (z x - z A) = a := by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap x hxA
                  rw [force, map_mul, map_pow, hzxA]
                  exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (u_lt_one_of_ab_q H hzxA (hwF_A x hxF)) (by decide : 3 ≠ 0))
            have hL49 : Lead V ((m (1 / 4) B * CancellingTriple.zNet (1 / 4) u z B p r) /
                (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B)) (4 / 9 : ℂ) := by
              have hmp_zn : V.valuation (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B) = a := by
                rw [map_mul, mval H.hv H.hm, one_mul, hzn_p]
              have hden_ne : m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B ≠ 0 :=
                V.valuation.pos_iff.mp (H.ap.trans_eq hmp_zn.symm)
              have hc49 : realK (4 / 9) * realK (9 / 4) = 1 := by rw [← map_mul]; norm_num
              change V.valuation (_ - constC (4 / 9 : ℂ)) < 1
              have h49_eq : constC (4 / 9 : ℂ) = realK (4 / 9) := by
                change constC (4 / 9 : ℂ) = constC ((4 / 9 : ℝ) : ℂ); push_cast; rfl
              rw [hmB, one_mul, h49_eq,
                show CancellingTriple.zNet (1 / 4) u z B p r / (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B) - realK (4 / 9) =
                  ((CancellingTriple.zNet (1 / 4) u z B p r - z 5) -
                   realK (4 / 9) * (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B - realK (9 / 4) * z 5)) /
                  (m (1 / 4) p * CancellingTriple.zNet (1 / 4) u z p r B) by
                    rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
                    have h1 : realK (4 / 9) * (realK (9 / 4) * z 5) = z 5 := by rw [← mul_assoc, hc49, one_mul]
                    linear_combination -h1,
                V.valuation.map_div, hmp_zn, div_lt_one₀ H.ap]
              exact V.valuation.map_sub_lt hB_cl (by rw [map_mul, realK_unitA H.hv (by norm_num), one_mul]; exact hp_cl)
            have h1 := hL23.unique hL49 H.hv
            exact hr23_im (by rw [h1]; norm_num)
      · -- Subcase: B ∉ U (so δ < V(z B - z p))!
        have hwBp : V.valuation (w B - w p) = b := by
          by_contra hne
          have hwlt : V.valuation (w B - w p) < b := (V.valuation.map_sub_le (gw B) (gw p)).lt_of_ne hne
          have hsub4 : insert B F ⊆ Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b := by
            intro t ht; simp only [Finset.mem_insert] at ht
            rcases ht with htB | htF
            · rw [htB]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [show z B - z p = (z B - z 5) - (z p - z 5) by ring]
                   exact V.valuation.map_sub_lt (Finset.mem_filter.mp hB_Cz).2 (Finset.mem_filter.mp (hF_sub_Cz hpF)).2,
                hwlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by by_cases htp : t = p
                   · subst htp; simp [H.ap]
                   · rw [hFz t htF p hpF htp]; exact hscales.2.2.1,
                hFw t htF p hpF⟩
          have hc4 : 4 ≤ (Finset.univ.filter fun t => V.valuation (z t - z p) < a ∧ V.valuation (w t - w p) < b).card := by
            have := Finset.card_le_card hsub4
            rwa [Finset.card_insert_of_notMem hB_notF, hF_card] at this
          have hle3 := no_cell_card_ge_fourA H gz gw ((hU.close hrU hpU).trans_lt hδa) hwrp
          omega
        have hwB_F : ∀ x ∈ F, V.valuation (w B - w x) = b := fun x hx => by
          rw [show w B - w x = (w B - w p) + (w p - w x) by ring]
          exact (V.valuation.map_add_eq_of_lt_left ((hFw p hpF x hx).trans_eq hwBp.symm)).trans hwBp
        by_cases hB_close_F : ∃ y ∈ F, V.valuation (z B - z y) ≤ δ
        · obtain ⟨y, hyF, hzBy⟩ := hB_close_F
          have hyp : y ≠ p := fun e => hBU (by
            rw [hU.mem_eq hpU, zGroup, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, e ▸ hzBy⟩)
          have hz_rB : V.valuation (z r - z B) = d₀ := by
            have hpy : V.valuation (z p - z y) = d₀ := hFz p hpF y hyF hyp.symm
            rw [show z r - z B = (z r - z p) + (z p - z y) - (z B - z y) by ring]
            have h1 : V.valuation ((z r - z p) + (z p - z y)) = d₀ :=
              (V.valuation.map_add_eq_of_lt_right (((hU.close hrU hpU).trans_lt hd0_le).trans_eq hpy.symm)).trans hpy
            exact (V.valuation.map_sub_eq_of_lt_left ((hzBy.trans_lt hd0_le).trans_eq h1.symm)).trans h1
          -- From r's w-row, V(force u w r B) ≥ d^3 * b, forcing V(w r - w B) < b!
          have hfrB_ge : d ^ 3 * b ≤ V.valuation (force u w r B) := by
            by_contra! hlt
            have hfw_rp_ge : d ^ 3 * b ≤ V.valuation (force u w r p) := by
              rw [← force_flip H.E.swap V r p]; exact hfw_pr_eq.ge
            apply no_unique_max_w_rowA H gw hpeak_gt_b hfw_rp_ge
            intro l hlr hlp
            by_cases hlB : l = B
            · subst hlB; exact hlt
            · by_cases hlA : l = A
              · subst hlA; exact hfw_A r hrA
              · have hlF : l ∈ F := by
                  by_contra hnot
                  have : l ∈ Fᶜ := Finset.mem_compl.mpr hnot
                  rw [hFc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl | rfl <;> contradiction
                exact hfw_r_oth l hlF hlp
          have hw_rB_lt : V.valuation (w r - w B) < b := by
            by_contra! hge
            have hweq : V.valuation (w r - w B) = b := le_antisymm (V.valuation.map_sub_le (gw r) (gw B)) hge
            exact (M.z_gt_delta_imp_force_lt H hweq (hd0_le.trans_eq hz_rB.symm)).not_ge hfrB_ge
          have ⟨hdb_rB, ha_rB⟩ := strong_imp_z_gtA M H hBr.symm hw_rB_lt hfrB_ge
          -- Both r and B must cancel force u z r B against A in their z-rows!
          have hfz_eq_A : ∀ X Y : I, ({r, B} : Finset I) = {X, Y} →
              V.valuation (force u z X A) = V.valuation (force u z r B) := by
            intro X Y hpair
            have hX_in : X ∈ ({r, B} : Finset I) := hpair ▸ by simp
            have hY_in : Y ∈ ({r, B} : Finset I) := hpair ▸ by simp
            have hXY : X ≠ Y := fun e => by
              have : ({r, B} : Finset I).card = 1 := by rw [hpair, e, Finset.pair_eq_singleton, Finset.card_singleton]
              rw [Finset.card_pair hBr.symm] at this; omega
            have hXA : X ≠ A := by simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in; rcases hX_in with rfl | rfl <;> assumption
            have hfXY : V.valuation (force u z X Y) = V.valuation (force u z r B) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in hY_in
              rcases hX_in with rfl | rfl <;> rcases hY_in with rfl | rfl
              · exact (hXY rfl).elim
              · rfl
              · exact (force_flip H.E V X Y).symm
              · exact (hXY rfl).elim
            have htot := H.E.left.2 X
            have hs : ∑ l : I, m (1 / 4) l * force u z X l = z X := by
              rw [← htot]; exact Finset.sum_congr rfl fun l _ => by unfold force; ring
            have hFc_pair : Fᶜ = {X, Y, A} := by
              rw [hFc_eq]; ext l
              simp only [Finset.mem_insert, Finset.mem_singleton]
              have hp' : l = r ∨ l = B ↔ l = X ∨ l = Y := by
                have := Finset.ext_iff.mp hpair l
                simpa only [Finset.mem_insert, Finset.mem_singleton] using this
              constructor
              · rintro (h | h | h)
                · rcases hp'.mp (.inl h) with h' | h' <;> simp [h']
                · rcases hp'.mp (.inr h) with h' | h' <;> simp [h']
                · simp [h]
              · rintro (h | h | h)
                · rcases hp'.mpr (.inl h) with h' | h' <;> simp [h']
                · rcases hp'.mpr (.inr h) with h' | h' <;> simp [h']
                · simp [h]
            have hYA : Y ≠ A := by simp only [Finset.mem_insert, Finset.mem_singleton] at hY_in; rcases hY_in with rfl | rfl <;> assumption
            have hsum_Fc : ∑ l ∈ Fᶜ, m (1 / 4) l * force u z X l =
                m (1 / 4) Y * force u z X Y + m (1 / 4) A * force u z X A := by
              rw [hFc_pair, Finset.sum_insert (by simp [hXY, hXA]), Finset.sum_pair hYA]
              simp only [force, sub_self, mul_zero, zero_add]
            rw [← Finset.sum_add_sum_compl F, hsum_Fc] at hs
            have hrew : m (1 / 4) A * force u z X A = z X - m (1 / 4) Y * force u z X Y -
                ∑ x ∈ F, m (1 / 4) x * force u z X x := by linear_combination hs
            have hF_lt : V.valuation (∑ x ∈ F, m (1 / 4) x * force u z X x) < V.valuation (force u z r B) := by
              apply smallSum (H.ap.trans ha_rB); intro x hx
              rw [map_mul, mval H.hv H.hm, one_mul]
              have hwx : V.valuation (w X - w x) = b := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in
                rcases hX_in with rfl | rfl
                · exact hwr_F x hx
                · exact hwB_F x hx
              exact (M.w_sep_z_force_le H hwx).trans_lt hdb_rB
            have hval := congrArg V.valuation hrew
            rw [map_mul, mval H.hv H.hm, one_mul] at hval; rw [hval]
            have h1 : V.valuation (z X - m (1 / 4) Y * force u z X Y) = V.valuation (force u z r B) := by
              rw [V.valuation.map_sub_eq_of_lt_right
                (by rw [map_mul, mval H.hv H.hm, one_mul, hfXY]; exact (gz X).trans_lt ha_rB),
                map_mul, mval H.hv H.hm, one_mul, hfXY]
            exact (V.valuation.map_sub_eq_of_lt_left (hF_lt.trans_eq h1.symm)).trans h1
          have hf_rA := hfz_eq_A r B rfl
          have hf_BA := hfz_eq_A B r (by rw [Finset.pair_comm])
          set L_A : V.ValueGroup := V.valuation (u r A)
          set e_rB : V.ValueGroup := V.valuation (w r - w B)
          have hzrA : V.valuation (z r - z A) = a := by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap r hrA
          have hzBA : V.valuation (z B - z A) = a := by rw [V.valuation.map_sub_swap]; exact hB5.hz_gap B hBA
          have hLA3a : L_A ^ 3 * a = V.valuation (force u z r B) := by
            rw [← hf_rA, force, map_mul, map_pow, hzrA]
          have huBA_eq : V.valuation (u B A) = L_A := by
            rw [← hf_BA, force, map_mul, map_pow, hzBA] at hLA3a
            exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hLA3a.symm)
          -- Compute (L_A^2 * a * e_rB)^3 = (u r B^2 * e_rB) * a > (u r B^2 * e_rB) * d₀ = 1!
          have hcube_gt1 : 1 < (L_A ^ 2 * a * e_rB) ^ 3 := by
            have hfz_w : V.valuation (force u z r B) * e_rB = V.valuation (u r B) := force_z_mul_w_eq H.E hBr.symm
            have hmet_rB : V.valuation (u r B) ^ 2 * d₀ * e_rB = 1 := by
              have h1 := Cancellation.metric H.E V hBr.symm; rwa [hz_rB] at h1
            have hprod_pos : 0 < V.valuation (u r B) ^ 2 * e_rB :=
              mul_pos (pow_pos (Cancellation.inverse_pos H.E V hBr.symm) 2) (Cancellation.gap_pos H.E.swap V hBr.symm)
            have hid : (L_A ^ 2 * a * e_rB) ^ 3 = (V.valuation (u r B) ^ 2 * e_rB) * a := by
              have ha3 : a ^ 3 = a ^ 2 * a := pow_succ a 2
              have he3 : e_rB ^ 3 = e_rB ^ 2 * e_rB := pow_succ e_rB 2
              calc (L_A ^ 2 * a * e_rB) ^ 3
                  = (L_A ^ 3 * a) ^ 2 * e_rB ^ 3 * a := by
                      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (2 : ℕ) * 3 = 6 by decide,
                        ha3, ← mul_assoc (L_A ^ 6), mul_right_comm]
                _ = (V.valuation (force u z r B) * e_rB) ^ 2 * e_rB * a := by
                      rw [hLA3a, mul_pow, he3]; ac_rfl
                _ = (V.valuation (u r B) ^ 2 * e_rB) * a := by rw [hfz_w]
            rw [hid]
            calc (1 : V.ValueGroup) = (V.valuation (u r B) ^ 2 * e_rB) * d₀ := by
                  rw [← hmet_rB]; ac_rfl
              _ < (V.valuation (u r B) ^ 2 * e_rB) * a := vg_mul_lt_lA hscales.2.2.1 hprod_pos
          have h1_lt : 1 < L_A ^ 2 * a * e_rB := by
            by_contra! hle; exact hcube_gt1.not_ge (pow_le_one₀ zero_le hle)
          have hwrA_lt : V.valuation (w r - w A) < e_rB := by
            have hm := Cancellation.metric H.E V hrA; rw [hzrA] at hm
            exact lt_of_mul_lt_mul_left (hm.trans_lt h1_lt) (mul_pos (pow_pos (Cancellation.inverse_pos H.E V hrA) 2) H.ap).le
          have hwBA_lt : V.valuation (w B - w A) < e_rB := by
            have hm := Cancellation.metric H.E V hBA; rw [hzBA, huBA_eq] at hm
            exact lt_of_mul_lt_mul_left (hm.trans_lt h1_lt) (mul_pos (pow_pos (Cancellation.inverse_pos H.E V hrA) 2) H.ap).le
          have hult : V.valuation (w r - w B) < e_rB := by
            rw [show w r - w B = (w r - w A) - (w B - w A) by ring]
            exact V.valuation.map_sub_lt hwrA_lt hwBA_lt
          exact lt_irrefl e_rB hult
        · -- ∀ y ∈ F, δ < V(z B - z y): sum w-rows of F contradicts!
          push Not at hB_close_F
          apply hsum_F_kill; intro l hlFc hlr x hxF
          rw [hFc_eq] at hlFc; simp only [Finset.mem_insert, Finset.mem_singleton] at hlFc
          rcases hlFc with rfl | rfl | rfl
          · exact (hlr rfl).elim
          · exact M.z_gt_delta_imp_force_lt H (by rw [V.valuation.map_sub_swap]; exact hwB_F x hxF)
              (by rw [V.valuation.map_sub_swap]; exact hB_close_F x hxF)
          · exact hfw_A x (fun e => hA_notC (e ▸ hF_sub_Cz hxF))

/-! ### Part 4: `midpoint_no_strong_cell_duplicate` and active-group structure at `μ = 1/4` -/

set_option maxHeartbeats 1200000 in
theorem midpoint_no_strong_cell_duplicate {i₁ j₁ p q : I} {U : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU : ActiveGroup V z w b (delta d b) U)
    (hp : p ∈ U) (pq : p ≠ q)
    (hzpq : V.valuation (z p - z q) < a) (hwpq : V.valuation (w p - w q) < b) :
    V.valuation (force u w p q) < d ^ 3 * b := by
  by_contra! hge
  set δ := delta d b
  have hd : 0 < d := (zero_lt_one.trans H.large).trans_le M.large
  have hδ_lt_a : δ < a := delta_lt_a H M.large
  have hpeak_gt_b : b < d ^ 3 * b := M.high H
  have hpeak_pos : 0 < d ^ 3 * b := H.bp.trans hpeak_gt_b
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
      exact vg_mul_le_rA (pow_le_pow_left₀ zero_le hu 3)
  have hthird_z : ∀ {x y : I}, x ≠ y → V.valuation (w x - w y) < b →
      d ^ 3 * b ≤ V.valuation (force u w x y) →
      ∃ t, t ≠ x ∧ t ≠ y ∧ V.valuation (w x - w t) < b ∧
        V.valuation (force u z x y) ≤ V.valuation (force u z x t) := by
    intro x y xy hw hstr
    have ⟨hdb, ha_lt⟩ := strong_imp_z_gtA M H xy hw hstr
    have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
    have hsum : ∑ l ∈ Finset.univ.erase y, m (1 / 4) l * force u z x l =
        z x - m (1 / 4) y * force u z x y := by
      have htot := L.row x
      rw [← Finset.sum_erase_add _ (fun l => m (1 / 4) l * force u z x l) (Finset.mem_univ y)] at htot
      linear_combination htot
    have heq : V.valuation (∑ l ∈ Finset.univ.erase y, m (1 / 4) l * force u z x l) =
        V.valuation (force u z x y) := by
      rw [hsum, V.valuation.map_sub_eq_of_lt_right
        (by rw [map_mul, mval H.hv H.hm, one_mul]; exact (gz x).trans_lt ha_lt),
        map_mul, mval H.hv H.hm, one_mul]
    have hFz_pos : 0 < V.valuation (force u z x y) := H.ap.trans ha_lt
    have hex : ∃ t ∈ Finset.univ.erase y, V.valuation (force u z x y) ≤ V.valuation (force u z x t) := by
      by_contra! hall
      have hsm : V.valuation (∑ l ∈ Finset.univ.erase y, m (1 / 4) l * force u z x l) <
          V.valuation (force u z x y) :=
        smallSum hFz_pos fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hall l hl
      exact hsm.ne heq
    obtain ⟨t, ht, hge_t⟩ := hex
    have hty : t ≠ y := (Finset.mem_erase.mp ht).1
    have htx : t ≠ x := fun e => by
      subst t; rw [show force u z x x = 0 by simp [force], map_zero] at hge_t; exact hFz_pos.not_ge hge_t
    have hwt : V.valuation (w x - w t) < b := by
      by_contra! hge_w
      have hweq : V.valuation (w x - w t) = b := (V.valuation.map_sub_le (gw x) (gw t)).antisymm hge_w
      exact ((M.w_sep_z_force_le H hweq).trans_lt hdb).not_ge hge_t
    exact ⟨t, htx, hty, hwt, hge_t⟩
  have hF_le3 : F.card ≤ 3 := no_cell_card_ge_fourA H gz gw hr_z hr_w
  have hF_ge2 : 2 ≤ F.card :=
    (Finset.card_pair pq).symm.trans_le (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hpF, Finset.singleton_subset_iff.mpr hqF⟩))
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
  -- Helper killing any CancellingTriple inside F with peak ≥ d^3 * b (using midpoint_cell_at_active_impossible if midpoint!)
  have hkill_F_trip : ∀ {x y t : I}, x ∈ F → y ∈ F → t ∈ F →
      CancellingTriple (1 / 4) c V u z w x y t →
      d ^ 3 * b ≤ V.valuation (force u w y t) → False := by
    intro x y t hxF hyF htF hT hpeak
    have hF_eq : F = {x, y, t} := (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hT.ij, hT.ik]), Finset.card_pair hT.jk]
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
    have ⟨hdb, ha_lt⟩ := strong_imp_z_gtA M H hT.jk he₀_lt_b hpeak
    have hZ_eq : V.valuation (force u z y t) = U₀ ^ 3 * d₀ := by rw [force, map_mul, map_pow]
    rw [hZ_eq] at hdb ha_lt
    -- Dichotomy at μ = 1/4: either noncancelling in z (exact LightActiveGroups contradiction) or midpoint cell!
    rcases hT.quarter_noncancel_or_midpoint with ⟨hznc, _⟩ | ⟨p₁, p₂, hTeq, hmid⟩
    · have hnb : ∀ (α β γ : I), α ∈ F → β ≠ γ → F = {α, β, γ} →
          V.valuation (CancellingTriple.zNet (1 / 4) u z α β γ) = U₀ ^ 3 * d₀ →
          ∃ s ∈ W \ F, V.valuation (w α - w s) < e₀ := by
        intro α β γ hαF hβγ hFeq hnet
        have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
        have hrow : ∑ l ∈ (Finset.univ.erase β).erase γ, m (1 / 4) l * force u z α l =
            z α - CancellingTriple.zNet (1 / 4) u z α β γ := by
          have htot := L.row α
          rw [← Finset.sum_erase_add _ (fun l => m (1 / 4) l * force u z α l) (Finset.mem_univ β),
            ← Finset.sum_erase_add _ (fun l => m (1 / 4) l * force u z α l)
              (Finset.mem_erase.mpr ⟨hβγ.symm, Finset.mem_univ γ⟩)] at htot
          unfold CancellingTriple.zNet; linear_combination htot
        have hsum_eq : V.valuation (∑ l ∈ (Finset.univ.erase β).erase γ, m (1 / 4) l * force u z α l) =
            U₀ ^ 3 * d₀ := by
          rw [hrow, V.valuation.map_sub_eq_of_lt_right (((gz α).trans_lt ha_lt).trans_eq hnet.symm), hnet]
        have hZ_pos : 0 < U₀ ^ 3 * d₀ := mul_pos (pow_pos hup 3) hdp
        have hex_big : ∃ s ∈ (Finset.univ.erase β).erase γ,
            U₀ ^ 3 * d₀ ≤ V.valuation (force u z α s) := by
          by_contra! hall
          have hsm : V.valuation (∑ l ∈ (Finset.univ.erase β).erase γ, m (1 / 4) l * force u z α l) <
              U₀ ^ 3 * d₀ :=
            smallSum hZ_pos fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hall l hl
          exact hsm.ne hsum_eq
        obtain ⟨s, hs_mem, hs_big⟩ := hex_big
        have hsγ : s ≠ γ := (Finset.mem_erase.mp hs_mem).1
        have hsβ : s ≠ β := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_mem).2).1
        have hsα : s ≠ α := fun e => by
          subst s; rw [show force u z α α = 0 by simp [force], map_zero] at hs_big; exact hZ_pos.not_ge hs_big
        have hs_out : s ∉ F := by rw [hFeq]; simp [hsα, hsβ, hsγ]
        have hsW : s ∈ W := by
          by_contra hnw
          have hbw := hW_Wc_gap α (hFW hαF) s (Finset.mem_compl.mpr hnw)
          exact ((M.w_sep_z_force_le H hbw).trans_lt hdb).not_ge hs_big
        have hsWF : s ∈ W \ F := Finset.mem_sdiff.mpr ⟨hsW, hs_out⟩
        have hsz : V.valuation (z α - z s) = a := hF_WF_zgap α hαF s hsWF
        refine ⟨s, hsWF, ?_⟩
        by_contra! hge_e
        have hne_s : α ≠ s := gap_ne H.ap hsz
        have hmet_s := Cancellation.metric H.E V hne_s; rw [hsz] at hmet_s
        have hL_s : V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3 = 1 := by
          have hw_eq_s : force u z α s * (w α - w s) = u α s := by
            have := (cut_laws H.E (Equiv.refl _)).work α s hne_s; unfold force at this ⊢; exact this
          have h1 : V.valuation (force u z α s) * V.valuation (w α - w s) = V.valuation (u α s) := by
            rw [← map_mul, hw_eq_s]
          calc V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3
              = (V.valuation (force u z α s) * V.valuation (w α - w s)) ^ 2 * a * V.valuation (w α - w s) := by
                  rw [mul_pow, show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = V.valuation (u α s) ^ 2 * a * V.valuation (w α - w s) := by rw [h1]
            _ = 1 := hmet_s
        have hL_0 : (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3 = 1 := by
          have hd3 : d₀ ^ 3 = d₀ ^ 2 * d₀ := pow_succ d₀ 2
          calc (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3
              = (U₀ ^ 2 * d₀ * e₀) ^ 3 := by
                  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (3 : ℕ) * 2 = 6 by decide,
                    hd3, ← mul_assoc (U₀ ^ 6)]
            _ = 1 := by rw [hmet, one_pow]
        have hstrict : (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3 < V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3 := by
          calc (U₀ ^ 3 * d₀) ^ 2 * d₀ * e₀ ^ 3
              < (U₀ ^ 3 * d₀) ^ 2 * a * e₀ ^ 3 :=
                  vg_mul_lt_rA (vg_mul_lt_lA hd₀_lt_a (pow_pos hZ_pos 2)) (pow_pos hep 3)
            _ ≤ V.valuation (force u z α s) ^ 2 * a * V.valuation (w α - w s) ^ 3 :=
                  vg_mul_le_rA (vg_mul_le_rA (pow_le_pow_left₀ zero_le hs_big 2)) |>.trans
                    (vg_mul_le_lA (pow_le_pow_left₀ zero_le hge_e 3))
        rw [hL_0, hL_s] at hstrict; exact lt_irrefl 1 hstrict
      obtain ⟨sx, hsx, hwsx⟩ := hnb x y t hxF hT.jk hF_eq hznc.1
      obtain ⟨sy, hsy, hwsy⟩ := hnb y t x hyF hT.ik.symm (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm]) hznc.2.1
      obtain ⟨st, hst, hwst⟩ := hnb t x y htF hT.ij (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm]) hznc.2.2
      have hsep_ne : ∀ {α β sα sβ : I}, V.valuation (w α - w β) = e₀ →
          V.valuation (w α - w sα) < e₀ → V.valuation (w β - w sβ) < e₀ → sα ≠ sβ := by
        intro α β sα sβ hg h1 h2 heq
        subst sβ; rw [V.valuation.map_sub_swap (w β) (w sα)] at h2
        have := V.valuation.map_add_lt h1 h2; rw [sub_add_sub_cancel, hg] at this; exact lt_irrefl e₀ this
      have hsxy : sx ≠ sy := hsep_ne hs.2.2.2.2.2.2.1 hwsx hwsy
      have hsxt : sx ≠ st := hsep_ne (by rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.1) hwsx hwst
      have hsyt : sy ≠ st := hsep_ne rfl hwsy hwst
      have h7 : (F ∪ ({sx, sy, st} ∪ {r})).card = 7 := by
        have hd1' : Disjoint F ({sx, sy, st} ∪ {r}) := Finset.disjoint_left.mpr fun l hl h => by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with (rfl | rfl | rfl) | rfl
          · exact (Finset.mem_sdiff.mp hsx).2 hl
          · exact (Finset.mem_sdiff.mp hsy).2 hl
          · exact (Finset.mem_sdiff.mp hst).2 hl
          · exact (Finset.mem_compl.mp hr_Wc) (hFW hl)
        have hd2' : Disjoint ({sx, sy, st} : Finset I) {r} := Finset.disjoint_left.mpr fun l hl h => by
          have hlr : l = r := Finset.mem_singleton.mp h; subst l
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · exact (Finset.mem_compl.mp hr_Wc) (Finset.mem_sdiff.mp hsx).1
          · exact (Finset.mem_compl.mp hr_Wc) (Finset.mem_sdiff.mp hsy).1
          · exact (Finset.mem_compl.mp hr_Wc) (Finset.mem_sdiff.mp hst).1
        rw [Finset.card_union_of_disjoint hd1', Finset.card_union_of_disjoint hd2',
          show F.card = 3 by rw [hF_eq, Finset.card_insert_of_notMem (by simp [hT.ij, hT.ik]), Finset.card_pair hT.jk],
          Finset.card_insert_of_notMem (by simp [hsxy, hsxt]), Finset.card_pair hsyt, Finset.card_singleton]
      have hle6 : (F ∪ ({sx, sy, st} ∪ {r})).card ≤ 6 := (Finset.card_le_univ _).trans_eq fintype_card_IA
      omega
    · -- Midpoint cell F = {p₁, p₂, 5} meeting active group U at p!
      have hF_mid : F = {p₁, p₂, 5} := hF_eq.trans hTeq
      have hp_in : p ∈ ({p₁, p₂, 5} : Finset I) := hF_mid ▸ hpF
      have hall_z : ∀ a₁ ∈ ({p₁, p₂, 5} : Finset I), ∀ a₂ ∈ ({p₁, p₂, 5} : Finset I), a₁ ≠ a₂ →
          V.valuation (z a₁ - z a₂) = d₀ := fun a₁ ha₁ a₂ ha₂ hne => by
        rw [← hTeq] at ha₁ ha₂; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
        rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hs.2.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.2.2.2.1
        · exact (hne rfl).elim
        · rfl
        · exact hs.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]
        · exact (hne rfl).elim
      have hall_w : ∀ a₁ ∈ ({p₁, p₂, 5} : Finset I), ∀ a₂ ∈ ({p₁, p₂, 5} : Finset I), a₁ ≠ a₂ →
          V.valuation (w a₁ - w a₂) = e₀ := fun a₁ ha₁ a₂ ha₂ hne => by
        rw [← hTeq] at ha₁ ha₂; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
        rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hs.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.2.1
        · exact (hne rfl).elim
        · rfl
        · exact hs.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]
        · exact (hne rfl).elim
      exact midpoint_cell_at_active_impossible H hc strict gz gw h5_real M hU hmid hp_in hp hrU hr_w
        ⟨(hall_z p₁ (by simp) 5 (by simp) hmid.2.1).trans (hall_z p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_z p₂ (by simp) 5 (by simp) hmid.2.2.1).trans (hall_z p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_z p₁ (by simp) p₂ (by simp) hmid.1).trans_lt hd₀_lt_a,
         (hall_w p₁ (by simp) 5 (by simp) hmid.2.1).trans (hall_w p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_w p₂ (by simp) 5 (by simp) hmid.2.2.1).trans (hall_w p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_w p₁ (by simp) p₂ (by simp) hmid.1).trans_lt he₀_lt_b⟩
  -- Split on |W| = 3 vs |W| ≥ 4!
  by_cases hW3 : W.card = 3
  · have hW_eq : W = {p, q, t₀} := (Finset.eq_of_subset_of_card_le
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · exact hFW hpF
          · exact hFW hqF
          · exact ht₀W)
      (by rw [Finset.card_insert_of_notMem (by simp [pq, ht₀p.symm]), Finset.card_pair ht₀q.symm, hW3])).symm
    have hWc3 : Wᶜ.card = 3 := by
      have hsum : W.card + Wᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_IA]
      omega
    have ⟨hdb_pq, ha_pq⟩ := strong_imp_z_gtA M H pq hwpq hge
    have hZ_pos : 0 < V.valuation (force u z p q) := H.ap.trans ha_pq
    have hci_W : V.valuation (m (1 / 4) q * force u z p q + m (1 / 4) t₀ * force u z p t₀) <
        max (V.valuation (force u z p q)) (V.valuation (force u z p t₀)) := by
      have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
      have hsum : ∑ l ∈ W, m (1 / 4) l * force u z p l + ∑ l ∈ Wᶜ, m (1 / 4) l * force u z p l = z p := by
        rw [Finset.sum_add_sum_compl]; exact L.row p
      have hWsum : ∑ l ∈ W, m (1 / 4) l * force u z p l =
          m (1 / 4) q * force u z p q + m (1 / 4) t₀ * force u z p t₀ := by
        rw [hW_eq, Finset.sum_insert (by simp [pq, ht₀p.symm]), Finset.sum_pair ht₀q.symm]; simp [force]
      have hWc_lt : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u z p l) < V.valuation (force u z p q) :=
        smallSum hZ_pos fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact (M.w_sep_z_force_le H (hW_Wc_gap p (hFW hpF) l hl)).trans_lt hdb_pq
      have heq : m (1 / 4) q * force u z p q + m (1 / 4) t₀ * force u z p t₀ =
          z p - ∑ l ∈ Wᶜ, m (1 / 4) l * force u z p l := by linear_combination hsum - hWsum
      rw [heq]; exact (V.valuation.map_sub_lt ((gz p).trans_lt ha_pq) hWc_lt).trans_le (le_max_left _ _)
    have hcj_W : V.valuation (m (1 / 4) t₀ * force u z q t₀ + m (1 / 4) p * force u z q p) <
        max (V.valuation (force u z q t₀)) (V.valuation (force u z q p)) := by
      have L : Laws (m (1 / 4)) z w u := cut_laws H.E (Equiv.refl _)
      have hsum : ∑ l ∈ W, m (1 / 4) l * force u z q l + ∑ l ∈ Wᶜ, m (1 / 4) l * force u z q l = z q := by
        rw [Finset.sum_add_sum_compl]; exact L.row q
      have hWsum : ∑ l ∈ W, m (1 / 4) l * force u z q l =
          m (1 / 4) t₀ * force u z q t₀ + m (1 / 4) p * force u z q p := by
        rw [hW_eq, Finset.sum_insert (by simp [pq, ht₀p.symm]), Finset.sum_pair ht₀q.symm]; simp [force]; ring
      have hWc_lt : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u z q l) < V.valuation (force u z p q) :=
        smallSum hZ_pos fun l hl => by
          rw [map_mul, mval H.hv H.hm, one_mul]
          exact (M.w_sep_z_force_le H (hW_Wc_gap q (hFW hqF) l hl)).trans_lt hdb_pq
      have heq : m (1 / 4) t₀ * force u z q t₀ + m (1 / 4) p * force u z q p =
          z q - ∑ l ∈ Wᶜ, m (1 / 4) l * force u z q l := by linear_combination hsum - hWsum
      rw [heq]
      have hflip : V.valuation (force u z q p) = V.valuation (force u z p q) := force_flip H.E V p q
      exact (V.valuation.map_sub_lt ((gz q).trans_lt ha_pq) hWc_lt).trans_le (hflip.symm.trans_le (le_max_right _ _))
    have hwt : CancellingTriple (1 / 4) c V u w z p q t₀ :=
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
      have : V.valuation (force u w p q) = U₀ ^ 3 * e₀ := by rw [force, map_mul, map_pow, hu₀_eq, he₀_eq]
      rwa [← this]
    -- Dichotomy at μ = 1/4: either noncancelling in w (exact LightActiveGroups contradiction) or midpoint cell!
    rcases hwt.quarter_noncancel_or_midpoint with ⟨hwnc, _⟩ | ⟨p₁, p₂, hWeq, hmid_wz⟩
    · have hnb_w : ∀ (α β γ : I), α ∈ W → β ≠ γ → W = {α, β, γ} →
          V.valuation (CancellingTriple.zNet (1 / 4) u w α β γ) = U₀ ^ 3 * e₀ →
          ∃ s ∈ Wᶜ, V.valuation (z α - z s) = δ := by
        intro α β γ hαW hβγ hWeq' hnet
        have L : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
        have hrow : ∑ l ∈ Wᶜ, m (1 / 4) l * force u w α l = w α - CancellingTriple.zNet (1 / 4) u w α β γ := by
          have htot := L.row α
          rw [← Finset.sum_add_sum_compl W (fun l => m (1 / 4) l * force u w α l)] at htot
          have hWsum : ∑ l ∈ W, m (1 / 4) l * force u w α l = CancellingTriple.zNet (1 / 4) u w α β γ := by
            have hαβ : α ≠ β := by
              intro e; subst β
              have : W.card ≤ 2 := by rw [hWeq', show ({α, α, γ} : Finset I) = {α, γ} by ext l; simp]; exact Finset.card_le_two
              omega
            have hαγ : α ≠ γ := by
              intro e; subst γ
              have : W.card ≤ 2 := by rw [hWeq', show ({α, β, α} : Finset I) = {α, β} by ext l; simp [or_comm]]; exact Finset.card_le_two
              omega
            rw [hWeq', Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]
            unfold CancellingTriple.zNet; simp [force]
          linear_combination htot - hWsum
        have hsum_eq : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u w α l) = U₀ ^ 3 * e₀ := by
          rw [hrow, V.valuation.map_sub_eq_of_lt_right (((gw α).trans_lt (hpeak_gt_b.trans_le hE_ge)).trans_eq hnet.symm), hnet]
        have hE_pos : 0 < U₀ ^ 3 * e₀ := hpeak_pos.trans_le hE_ge
        have hex_big : ∃ s ∈ Wᶜ, U₀ ^ 3 * e₀ ≤ V.valuation (force u w α s) := by
          by_contra! hall
          have hsm : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u w α l) < U₀ ^ 3 * e₀ :=
            smallSum hE_pos fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hall l hl
          exact hsm.ne hsum_eq
        obtain ⟨s, hsWc, hs_big⟩ := hex_big
        have hbw := hW_Wc_gap α hαW s hsWc
        have hu_le : V.valuation (u α s) ≤ d := M.best α (Finset.mem_univ _) s (Finset.mem_univ _) (.inr hbw)
        have hF_le : V.valuation (force u w α s) ≤ d ^ 3 * b := by
          rw [force, map_mul, map_pow, hbw]; exact vg_mul_le_rA (pow_le_pow_left₀ zero_le hu_le 3)
        have hF_eq : V.valuation (force u w α s) = d ^ 3 * b := le_antisymm hF_le (hE_ge.trans hs_big)
        have hu_eq : V.valuation (u α s) = d := by
          rw [force, map_mul, map_pow, hbw] at hF_eq
          exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.bp.ne' hF_eq)
        exact ⟨s, hsWc, (M.u_eq_d_iff_z_eq_delta H hbw).mp hu_eq⟩
      obtain ⟨rp, hrp, hzrp⟩ := hnb_w p q t₀ (hFW hpF) ht₀q.symm hW_eq hwnc.1
      obtain ⟨rq, hrq, hzrq⟩ := hnb_w q t₀ p (hFW hqF) ht₀p (by rw [hW_eq]; ext l; simp [or_comm, or_left_comm]) hwnc.2.1
      obtain ⟨rt, hrt, hzrt⟩ := hnb_w t₀ p q ht₀W pq (by rw [hW_eq]; ext l; simp [or_comm, or_left_comm]) hwnc.2.2
      have hE_eq : U₀ ^ 3 * e₀ = d ^ 3 * b := by
        have hle' : U₀ ^ 3 * e₀ ≤ d ^ 3 * b := by
          have hL : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
          have hrow : ∑ l ∈ Wᶜ, m (1 / 4) l * force u w p l = w p - CancellingTriple.zNet (1 / 4) u w p q t₀ := by
            have htot := hL.row p
            rw [← Finset.sum_add_sum_compl W (fun l => m (1 / 4) l * force u w p l)] at htot
            have hWsum : ∑ l ∈ W, m (1 / 4) l * force u w p l = CancellingTriple.zNet (1 / 4) u w p q t₀ := by
              rw [hW_eq, Finset.sum_insert (by simp [pq, ht₀p.symm]), Finset.sum_pair ht₀q.symm]
              unfold CancellingTriple.zNet; simp [force]
            linear_combination htot - hWsum
          have hsum_eq : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u w p l) = U₀ ^ 3 * e₀ := by
            rw [hrow, V.valuation.map_sub_eq_of_lt_right (((gw p).trans_lt (hpeak_gt_b.trans_le hE_ge)).trans_eq hwnc.1.symm), hwnc.1]
          have hsum_le : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u w p l) ≤ d ^ 3 * b := by
            by_contra! hgt
            have hsm : V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u w p l) < V.valuation (∑ l ∈ Wᶜ, m (1 / 4) l * force u w p l) := by
              apply smallSum (hpeak_pos.trans hgt); intro l hl
              rw [map_mul, mval H.hv H.hm, one_mul]
              have hbwl := hW_Wc_gap p (hFW hpF) l hl
              rw [force, map_mul, map_pow, hbwl]
              exact (vg_mul_le_rA (pow_le_pow_left₀ zero_le (M.best p (Finset.mem_univ _) l (Finset.mem_univ _) (.inr hbwl)) 3)).trans_lt hgt
            exact lt_irrefl _ hsm
          exact hsum_eq.symm.trans_le hsum_le
        exact le_antisymm hle' hE_ge
      have hd_lt_U : d < U₀ := by
        apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
        have : d ^ 3 * b < U₀ ^ 3 * b := by rw [← hE_eq]; exact vg_mul_lt_lA he₀_lt_b (pow_pos hup 3)
        exact lt_of_mul_lt_mul_right this H.bp.le
      have hδ_lt_d₀ : δ < d₀ := by
        have hmet_w : U₀ ^ 2 * e₀ * d₀ = 1 := hs.2.2.2.2.2.2.2.2.2
        have hcmp : U₀ ^ 2 * e₀ < d ^ 2 * b := by
          apply lt_of_mul_lt_mul_right _ hup.le
          calc U₀ ^ 2 * e₀ * U₀ = U₀ ^ 3 * e₀ := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; ac_rfl
            _ = d ^ 3 * b := hE_eq
            _ = d ^ 2 * b * d := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; ac_rfl
            _ < d ^ 2 * b * U₀ := vg_mul_lt_lA hd_lt_U (mul_pos (pow_pos hd 2) H.bp)
        unfold δ delta
        have hmul : (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀) < 1 := by
          calc (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀) < (d ^ 2 * b)⁻¹ * (d ^ 2 * b) := vg_mul_lt_lA hcmp (delta_pos hd H.bp)
            _ = 1 := inv_mul_cancel₀ (mul_pos (pow_pos hd 2) H.bp).ne'
        calc (d ^ 2 * b)⁻¹ = (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀ * d₀) := by rw [hmet_w, mul_one]
          _ = (d ^ 2 * b)⁻¹ * (U₀ ^ 2 * e₀) * d₀ := by ac_rfl
          _ < 1 * d₀ := vg_mul_lt_rA hmul hdp
          _ = d₀ := one_mul d₀
      have hsep_r : ∀ {α β rα rβ : I}, V.valuation (z α - z β) = d₀ →
          V.valuation (z α - z rα) = δ → V.valuation (z β - z rβ) = δ → rα ≠ rβ := by
        intro α β rα rβ hg h1 h2 heq
        subst rβ; rw [V.valuation.map_sub_swap (z β) (z rα)] at h2
        have := V.valuation.map_add_lt (h1.trans_lt hδ_lt_d₀) (h2.trans_lt hδ_lt_d₀)
        rw [sub_add_sub_cancel, hg] at this; exact lt_irrefl d₀ this
      have hrpq : rp ≠ rq := hsep_r hs.2.2.2.2.2.2.1 hzrp hzrq
      have hrpt : rp ≠ rt := hsep_r (by rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.1) hzrp hzrt
      have hrqt : rq ≠ rt := hsep_r rfl hzrq hzrt
      have hWc_eq_r : Wᶜ = {rp, rq, rt} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hrpq, hrpt]), Finset.card_pair hrqt, hWc3])).symm
      have hsub : Finset.univ ⊆ Finset.univ.filter fun l => V.valuation (z l - z p) < a := by
        intro l _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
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
            have e1 : V.valuation (z rq - z q) < a := by rw [V.valuation.map_sub_swap, hzrq]; exact hδ_lt_a
            have e2 : V.valuation (z q - z p) < a := by rwa [V.valuation.map_sub_swap]
            simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2
          · rw [h]
            have e1 : V.valuation (z rt - z t₀) < a := by rw [V.valuation.map_sub_swap, hzrt]; exact hδ_lt_a
            have e2 : V.valuation (z t₀ - z p) < a := by rw [hs.2.2.2.2.2.1]; exact hd₀_lt_a
            simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e1 e2
      have h6 : 6 ≤ (Finset.univ.filter fun l => V.valuation (z l - z p) < a).card :=
        card_univ_IA.symm.trans_le (Finset.card_le_card hsub)
      exact not_lt_of_ge (z_fibre_card_le_fiveA H p) (by omega)
    · -- Midpoint cell W = {p₁, p₂, 5} meeting active group U at p!
      have hmid := hmid_wz.swap_zw
      have hp_in : p ∈ ({p₁, p₂, 5} : Finset I) := hWeq ▸ by simp
      have hall_z : ∀ a₁ ∈ ({p₁, p₂, 5} : Finset I), ∀ a₂ ∈ ({p₁, p₂, 5} : Finset I), a₁ ≠ a₂ →
          V.valuation (z a₁ - z a₂) = d₀ := fun a₁ ha₁ a₂ ha₂ hne => by
        rw [← hWeq] at ha₁ ha₂; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
        rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hs.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.2.1
        · exact (hne rfl).elim
        · rfl
        · exact hs.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]
        · exact (hne rfl).elim
      have hall_w : ∀ a₁ ∈ ({p₁, p₂, 5} : Finset I), ∀ a₂ ∈ ({p₁, p₂, 5} : Finset I), a₁ ≠ a₂ →
          V.valuation (w a₁ - w a₂) = e₀ := fun a₁ ha₁ a₂ ha₂ hne => by
        rw [← hWeq] at ha₁ ha₂; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
        rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hs.2.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]; exact hs.2.2.2.2.2.2.2.2.1
        · exact (hne rfl).elim
        · rfl
        · exact hs.2.2.2.2.2.2.2.1
        · rw [V.valuation.map_sub_swap]
        · exact (hne rfl).elim
      exact midpoint_cell_at_active_impossible H hc strict gz gw h5_real M hU hmid hp_in hp hrU hr_w
        ⟨(hall_z p₁ (by simp) 5 (by simp) hmid.2.1).trans (hall_z p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_z p₂ (by simp) 5 (by simp) hmid.2.2.1).trans (hall_z p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_z p₁ (by simp) p₂ (by simp) hmid.1).trans_lt hd₀_lt_a,
         (hall_w p₁ (by simp) 5 (by simp) hmid.2.1).trans (hall_w p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_w p₂ (by simp) 5 (by simp) hmid.2.2.1).trans (hall_w p₁ (by simp) p₂ (by simp) hmid.1).symm,
         (hall_w p₁ (by simp) p₂ (by simp) hmid.1).trans_lt he₀_lt_b⟩
  · -- 4 ≤ W.card, so Wᶜ.card ≤ 2 (identical to LightActiveGroups, calling hkill_F_trip!)
    have hW_ge4 : 4 ≤ W.card := by omega
    have hWc_le2 : Wᶜ.card ≤ 2 := by
      have hsum : W.card + Wᶜ.card = 6 := by rw [Finset.card_add_card_compl, fintype_card_IA]
      omega
    have hno_Wc_pair : ∀ x ∈ Wᶜ, ∀ y ∈ Wᶜ, x ≠ y → V.valuation (w x - w y) < b →
        V.valuation (force u w x y) < d ^ 3 * b := by
      intro x hx y hy xy hxyw; by_contra! hstr
      obtain ⟨t, htx, hty, htw, _⟩ := hthird_z xy hxyw hstr
      have htWc : t ∈ Wᶜ := Finset.mem_compl.mpr fun htW => by
        have := hW_Wc_gap t htW x hx; rw [V.valuation.map_sub_swap] at this; exact htw.ne this
      have hsub : ({x, y, t} : Finset I) ⊆ Wᶜ := by
        intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      have hcard : ({x, y, t} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [xy, htx.symm]), Finset.card_pair hty.symm]
      have : 3 ≤ Wᶜ.card := hcard.symm.trans_le (Finset.card_le_card hsub); omega
    have hkill_r_row : ∀ {y : I}, y ∈ Wᶜ → y ∉ U → y ≠ r →
        (∀ s ∈ F, s ≠ p → s ∉ U) → False := by
      intro y hyWc hyU hyr hF_nonU
      have hWc_eq' : Wᶜ = {r, y} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hr_Wc, Finset.singleton_subset_iff.mpr hyWc⟩)
        (by rw [Finset.card_pair hyr.symm]; exact hWc_le2)).symm
      have hrp_val : V.valuation (force u w r p) = d ^ 3 * b :=
        (M.w_force_eq_peak_of_z_le_delta H (by rw [V.valuation.map_sub_swap]; exact hW_Wc_gap p (hFW hpF) r hr_Wc)
          (hU.close hrU hp)).2
      apply no_unique_max_w_rowA H gw hpeak_gt_b hrp_val.ge
      intro l hlr hlp
      by_cases hlW : l ∈ W
      · by_cases hlF : l ∈ F
        · have hlU : l ∉ U := hF_nonU l hlF hlp
          have hbw : V.valuation (w r - w l) = b := by rw [V.valuation.map_sub_swap]; exact hW_Wc_gap l hlW r hr_Wc
          exact M.z_gt_delta_imp_force_lt H hbw (hU.out_gt hrU hlU)
        · have hlz : V.valuation (z l - z p) = a := by
            have := hF_WF_zgap p hpF l (Finset.mem_sdiff.mpr ⟨hlW, hlF⟩); rwa [V.valuation.map_sub_swap] at this
          have hrlz : V.valuation (z r - z l) = a := by
            rw [show z r - z l = (z r - z p) - (z l - z p) by ring,
              V.valuation.map_sub_eq_of_lt_right (hr_z.trans_eq hlz.symm), hlz]
          exact M.z_sep_w_force_lt H hrlz
      · have hly : l = y := by
          rcases Finset.mem_insert.mp (hWc_eq' ▸ Finset.mem_compl.mpr hlW) with h | h
          · exact (hlr h).elim
          · exact Finset.mem_singleton.mp h
        subst l
        by_cases hbw : V.valuation (w r - w y) = b
        · exact M.z_gt_delta_imp_force_lt H hbw (hU.out_gt hrU hyU)
        · exact hno_Wc_pair r hr_Wc y hyWc hyr.symm ((V.valuation.map_sub_le (gw r) (gw y)).lt_of_ne hbw)
    by_cases hF2 : F.card = 2
    · have hF_eq : F = {p, q} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hpF, Finset.singleton_subset_iff.mpr hqF⟩)
        (by rw [Finset.card_pair pq, hF2])).symm
      rcases hge.eq_or_lt with hge_eq | hge_gt
      · have hqU : q ∉ U := fun hqU =>
          lt_irrefl _ ((M.cell_force_gt_peak H pq (hU.close hp hqU) hwpq).trans_eq hge_eq.symm)
        have hex_y : ∃ y ∈ Wᶜ, d ^ 3 * b ≤ V.valuation (force u w q y) := by
          by_contra! hall
          apply no_unique_max_w_rowA H gw hpeak_gt_b (by rw [force_flip H.E.swap V p q]; exact hge_eq.le)
          intro l hlq hlp
          by_cases hlW : l ∈ W
          · have hlF : l ∉ F := by rw [hF_eq]; simp [hlp, hlq]
            exact M.z_sep_w_force_lt H (hF_WF_zgap q hqF l (Finset.mem_sdiff.mpr ⟨hlW, hlF⟩))
          · exact hall l (Finset.mem_compl.mpr hlW)
        obtain ⟨y, hyWc, hy_big⟩ := hex_y
        have hyU : y ∉ U := fun hyU =>
          (M.z_gt_delta_imp_force_lt H (hW_Wc_gap q (hFW hqF) y hyWc)
            (by rw [V.valuation.map_sub_swap]; exact hU.out_gt hyU hqU)).not_ge hy_big
        exact hkill_r_row hyWc hyU (fun e => hyU (e ▸ hrU)) fun s hs hsp => by
          rw [hF_eq] at hs; rcases Finset.mem_insert.mp hs with rfl | h
          · exact (hsp rfl).elim
          · rwa [Finset.mem_singleton.mp h]
      · apply no_unique_max_w_rowA H gw (hpeak_gt_b.trans hge_gt) le_rfl
        intro l hlp hlq
        exact (hF_ext_le p hpF l (by rw [hF_eq]; simp [hlp, hlq])).trans_lt hge_gt
    · have hF3 : F.card = 3 := by omega
      have hex_t : ∃ t ∈ F, t ≠ p ∧ t ≠ q := by
        by_contra! hall
        have hsub : F ⊆ {p, q} := fun l hl => by
          by_cases hlp : l = p
          · simp [hlp]
          · simp [hall l hl hlp]
        have : F.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair pq); omega
      obtain ⟨t, htF, htp, htq⟩ := hex_t
      have hF_eq : F = {p, q, t} := (Finset.eq_of_subset_of_card_le
        (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [pq, htp.symm]), Finset.card_pair htq.symm, hF3])).symm
      let Mw := max (V.valuation (force u w p q))
        (max (V.valuation (force u w p t)) (V.valuation (force u w q t)))
      have hMw_ge : d ^ 3 * b ≤ Mw := hge.trans (le_max_left _ _)
      rcases hMw_ge.eq_or_lt with hMw_eq | hMw_gt
      · have hqU : q ∉ U := fun hqU =>
          lt_irrefl _ ((M.cell_force_gt_peak H pq (hU.close hp hqU) hwpq).trans_le ((le_max_left _ _).trans_eq hMw_eq.symm))
        have htU : t ∉ U := fun htU => by
          have hwpt : V.valuation (w p - w t) < b := by rw [V.valuation.map_sub_swap]; exact (Finset.mem_filter.mp htF).2.2
          exact lt_irrefl _ ((M.cell_force_gt_peak H htp.symm (hU.close hp htU) hwpt).trans_le
            (((le_max_left _ _).trans (le_max_right _ _)).trans_eq hMw_eq.symm))
        have hF_nonU : ∀ s ∈ F, s ≠ p → s ∉ U := fun s hs hsp => by
          rw [hF_eq] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact (hsp rfl).elim
          · exact hqU
          · exact htU
        have hqt_ext_lt : ∀ x ∈ ({q, t} : Finset I), ∀ y ∉ F, V.valuation (force u w x y) < d ^ 3 * b := by
          intro x hx y hyF
          have hxF : x ∈ F := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hxU : x ∉ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          by_cases hyW : y ∈ W
          · exact M.z_sep_w_force_lt H (hF_WF_zgap x hxF y (Finset.mem_sdiff.mpr ⟨hyW, hyF⟩))
          · by_contra! hbig
            have hyWc : y ∈ Wᶜ := Finset.mem_compl.mpr hyW
            have hyU : y ∉ U := fun hyU =>
              (M.z_gt_delta_imp_force_lt H (hW_Wc_gap x (hFW hxF) y hyWc)
                (by rw [V.valuation.map_sub_swap]; exact hU.out_gt hyU hxU)).not_ge hbig
            exact hkill_r_row hyWc hyU (fun e => hyU (e ▸ hrU)) hF_nonU
        have hrow_F : ∀ (α β γ : I), α ∈ ({q, t} : Finset I) → β ≠ γ → F = {α, β, γ} →
            V.valuation (m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ) < d ^ 3 * b := by
          intro α β γ hα hβγ hFeq
          have L : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
          have htot := L.row α
          rw [← Finset.sum_add_sum_compl F (fun l => m (1 / 4) l * force u w α l)] at htot
          have hαβ : α ≠ β := by
            intro e; subst β; have : F.card ≤ 2 := by rw [hFeq, show ({α, α, γ} : Finset I) = {α, γ} by ext l; simp]; exact Finset.card_le_two
            omega
          have hαγ : α ≠ γ := by
            intro e; subst γ; have : F.card ≤ 2 := by rw [hFeq, show ({α, β, α} : Finset I) = {α, β} by ext l; simp [or_comm]]; exact Finset.card_le_two
            omega
          have hFsum : ∑ l ∈ F, m (1 / 4) l * force u w α l =
              m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ := by
            rw [hFeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]; simp [force]
          have heq : m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ =
              w α - ∑ l ∈ Fᶜ, m (1 / 4) l * force u w α l := by linear_combination htot - hFsum
          rw [heq]
          exact V.valuation.map_sub_lt ((gw α).trans_lt hpeak_gt_b)
            (smallSum hpeak_pos fun l hl => by rw [map_mul, mval H.hv H.hm, one_mul]; exact hqt_ext_lt α hα l (Finset.mem_compl.mp hl))
        have hfpq_eq : V.valuation (force u w p q) = d ^ 3 * b := le_antisymm ((le_max_left _ _).trans_eq hMw_eq.symm) hge
        have hcq : V.valuation (m (1 / 4) t * force u w q t + m (1 / 4) p * force u w q p) <
            max (V.valuation (force u w q t)) (V.valuation (force u w q p)) :=
          (hrow_F q t p (by simp) htp (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm])).trans_le
            (by rw [force_flip H.E.swap V p q, hfpq_eq]; exact le_max_right _ _)
        have hct : V.valuation (m (1 / 4) p * force u w t p + m (1 / 4) q * force u w t q) <
            max (V.valuation (force u w t p)) (V.valuation (force u w t q)) := by
          have hqt_eq : V.valuation (force u w q t) = d ^ 3 * b := by
            have e : V.valuation (force u w q t) = V.valuation (force u w q p) := by
              by_contra hne; rcases lt_or_gt_of_ne hne with lt | gt
              · have := V.valuation.map_add_eq_of_lt_right (x := m (1 / 4) t * force u w q t) (y := m (1 / 4) p * force u w q p)
                  (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact lt)
                rw [max_eq_right lt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcq; exact lt_irrefl _ hcq
              · have := V.valuation.map_add_eq_of_lt_left (x := m (1 / 4) t * force u w q t) (y := m (1 / 4) p * force u w q p)
                  (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact gt)
                rw [max_eq_left gt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcq; exact lt_irrefl _ hcq
            rw [e, force_flip H.E.swap V p q, hfpq_eq]
          exact (hrow_F t p q (by simp) pq (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm])).trans_le
            (by rw [force_flip H.E.swap V q t, hqt_eq]; exact le_max_right _ _)
        have hT : CancellingTriple (1 / 4) c V u z w q t p := ⟨H.hm, H.hv, H.E, htq.symm, pq.symm, htp, hcq, hct⟩
        exact hkill_F_trip hqF htF hpF hT (by have e := hT.force_eq; rw [e.2, e.1, force_flip H.E.swap V p q, hfpq_eq])
      · have hrow_Mw : ∀ (α β γ : I), β ≠ γ → F = {α, β, γ} →
            V.valuation (m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ) < Mw := by
          intro α β γ hβγ hFeq
          have L : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
          have htot := L.row α
          rw [← Finset.sum_add_sum_compl F (fun l => m (1 / 4) l * force u w α l)] at htot
          have hαβ : α ≠ β := by
            intro e; subst β; have : F.card ≤ 2 := by rw [hFeq, show ({α, α, γ} : Finset I) = {α, γ} by ext l; simp]; exact Finset.card_le_two
            omega
          have hαγ : α ≠ γ := by
            intro e; subst γ; have : F.card ≤ 2 := by rw [hFeq, show ({α, β, α} : Finset I) = {α, β} by ext l; simp [or_comm]]; exact Finset.card_le_two
            omega
          have hFsum : ∑ l ∈ F, m (1 / 4) l * force u w α l =
              m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ := by
            rw [hFeq, Finset.sum_insert (by simp [hαβ, hαγ]), Finset.sum_pair hβγ]; simp [force]
          have hαF : α ∈ F := by rw [hFeq]; simp
          have heq : m (1 / 4) β * force u w α β + m (1 / 4) γ * force u w α γ =
              w α - ∑ l ∈ Fᶜ, m (1 / 4) l * force u w α l := by linear_combination htot - hFsum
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
          have hcy' : V.valuation (m (1 / 4) s * force u w y s + m (1 / 4) x * force u w y x) <
              max (V.valuation (force u w y s)) (V.valuation (force u w y x)) :=
            hcy.trans_le (hmax.symm.trans_le (le_max_left _ _))
          have hyx_eq : V.valuation (force u w x y) = Mw := by
            have hflip := force_flip H.E.swap V x y
            by_contra hne; have hne' : V.valuation (force u w y x) ≠ V.valuation (force u w y s) := by rwa [hflip, hmax]
            rcases lt_or_gt_of_ne hne' with lt | gt
            · have := V.valuation.map_add_eq_of_lt_left (x := m (1 / 4) s * force u w y s) (y := m (1 / 4) x * force u w y x)
                (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact lt)
              rw [max_eq_left lt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcy'; exact lt_irrefl _ hcy'
            · have := V.valuation.map_add_eq_of_lt_right (x := m (1 / 4) s * force u w y s) (y := m (1 / 4) x * force u w y x)
                (by rw [map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]; exact gt)
              rw [max_eq_right gt.le, this, map_mul, mval H.hv H.hm, one_mul] at hcy'; exact lt_irrefl _ hcy'
          have hcx' : V.valuation (m (1 / 4) y * force u w x y + m (1 / 4) s * force u w x s) <
              max (V.valuation (force u w x y)) (V.valuation (force u w x s)) :=
            hcx.trans_le (hyx_eq.symm.trans_le (le_max_left _ _))
          exact hkill_F_trip hxF hyF hsF ⟨H.hm, H.hv, H.E, hxy, hxs, hys, hcx', hcy'⟩ (hMw_ge.trans_eq hmax.symm)
        rcases max_choice (V.valuation (force u w p q))
            (max (V.valuation (force u w p t)) (V.valuation (force u w q t))) with hm1 | hm1
        · exact hmk_trip t p q htF hpF hqF htp htq pq (by rw [hF_eq]; ext l; simp [or_comm, or_left_comm]) hm1.symm
        · rcases max_choice (V.valuation (force u w p t)) (V.valuation (force u w q t)) with hm2 | hm2
          · exact hmk_trip q p t hqF hpF htF pq.symm htq.symm htp.symm (by rw [hF_eq]; ext l; simp [or_left_comm]) (hm1.trans hm2).symm
          · exact hmk_trip p q t hpF hqF htF pq htp.symm htq.symm hF_eq (hm1.trans hm2).symm

theorem midpoint_no_duplicate_in_active {i₁ j₁ p q : I} {U : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU : ActiveGroup V z w b (delta d b) U) (hp : p ∈ U) (hq : q ∈ U) (pq : p ≠ q) :
    V.valuation (w p - w q) = b := by
  by_contra hne'
  have hwpq : V.valuation (w p - w q) < b := (V.valuation.map_sub_le (gw p) (gw q)).lt_of_ne hne'
  have hzpq : V.valuation (z p - z q) < a := (hU.close hp hq).trans_lt (delta_lt_a H M.large)
  exact (midpoint_no_strong_cell_duplicate M H hc strict gz gw h5_real hU hp pq hzpq hwpq).not_gt
    (M.cell_force_gt_peak H pq (hU.close hp hq) hwpq)

theorem midpoint_active_ext_w_lt {i₁ j₁ p q : I} {U : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU : ActiveGroup V z w b (delta d b) U) (hp : p ∈ U) (hq : q ∉ U) :
    V.valuation (force u w p q) < d ^ 3 * b := by
  have pq : p ≠ q := fun e => hq (e ▸ hp)
  by_cases hz : V.valuation (z p - z q) = a
  · exact M.z_sep_w_force_lt H hz
  · have hzlt : V.valuation (z p - z q) < a := (V.valuation.map_sub_le (gz p) (gz q)).lt_of_ne hz
    by_cases hw : V.valuation (w p - w q) = b
    · exact M.z_gt_delta_imp_force_lt H hw (hU.out_gt hp hq)
    · have hwlt : V.valuation (w p - w q) < b := (V.valuation.map_sub_le (gw p) (gw q)).lt_of_ne hw
      exact midpoint_no_strong_cell_duplicate M H hc strict gz gw h5_real hU hp pq hzlt hwlt

theorem midpoint_active_internal_balance {i₁ j₁ p : I} {U : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU : ActiveGroup V z w b (delta d b) U) (hp : p ∈ U) :
    V.valuation (∑ q ∈ U, m (1 / 4) q * force u w p q) < d ^ 3 * b := by
  have L : Laws (m (1 / 4)) w z u := cut_laws H.E.swap (Equiv.refl _)
  have heq : ∑ q ∈ U, m (1 / 4) q * force u w p q = w p - ∑ q ∈ Uᶜ, m (1 / 4) q * force u w p q := by
    have htot := L.row p
    rw [← Finset.sum_add_sum_compl U (fun q => m (1 / 4) q * force u w p q)] at htot
    linear_combination htot
  rw [heq]
  have hpeak_gt_b : b < d ^ 3 * b := M.high H
  exact V.valuation.map_sub_lt ((gw p).trans_lt hpeak_gt_b)
    (smallSum (H.bp.trans hpeak_gt_b) fun q hq => by
      rw [map_mul, mval H.hv H.hm, one_mul]
      exact midpoint_active_ext_w_lt M H hc strict gz gw h5_real hU hp (Finset.mem_compl.mp hq))

theorem midpoint_active_card_ge_three {i₁ j₁ : I} {U : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU : ActiveGroup V z w b (delta d b) U) : 3 ≤ U.card := by
  obtain ⟨p, hp, q, hq, hw⟩ := hU.2
  have pq : p ≠ q := gap_ne H.bp hw
  have hbal := midpoint_active_internal_balance M H hc strict gz gw h5_real hU hp
  have hfpq : V.valuation (force u w p q) = d ^ 3 * b := (M.w_force_eq_peak_of_z_le_delta H hw (hU.close hp hq)).2
  have hex : ∃ t ∈ U, t ≠ p ∧ t ≠ q := by
    by_contra! hall
    have hUeq : U = {p, q} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩)
      (Finset.card_le_card fun l hl => by
        by_cases lp : l = p
        · simp [lp]
        · simp [hall l hl lp])).symm
    rw [hUeq, Finset.sum_pair pq, show force u w p p = 0 by simp [force], mul_zero, zero_add,
      map_mul, mval H.hv H.hm, one_mul, hfpq] at hbal
    exact lt_irrefl _ hbal
  obtain ⟨t, ht, htp, htq⟩ := hex
  have hsub : ({p, q, t} : Finset I) ⊆ U := by
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, t} : Finset I).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [pq, htp.symm]), Finset.card_pair htq.symm]
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

theorem midpoint_single_active_per_z_fibre {i₁ j₁ p₁ p₂ : I} {U₁ U₂ : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU₁ : ActiveGroup V z w b (delta d b) U₁) (hU₂ : ActiveGroup V z w b (delta d b) U₂)
    (hp₁ : p₁ ∈ U₁) (hp₂ : p₂ ∈ U₂) (hz : V.valuation (z p₁ - z p₂) < a) : U₁ = U₂ := by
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
    have c1 := midpoint_active_card_ge_three M H hc strict gz gw h5_real hU₁
    have c2 := midpoint_active_card_ge_three M H hc strict gz gw h5_real hU₂
    omega
  have h5 := z_fibre_card_le_fiveA H p₁
  have hle := Finset.card_le_card hsub
  exact not_lt_of_ge h5 ((by omega : 5 < (U₁ ∪ U₂).card).trans_le hle)

theorem midpoint_active_cancelling_triple {i₁ j₁ i j k : I} {U : Finset I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ))
    (hU : ActiveGroup V z w b (delta d b) U)
    (hcard : U = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    CancellingTriple (1 / 4) c V u z w i j k := by
  have hi : i ∈ U := by rw [hcard]; simp
  have hj : j ∈ U := by rw [hcard]; simp
  have hk : k ∈ U := by rw [hcard]; simp
  have hw_ij := midpoint_no_duplicate_in_active M H hc strict gz gw h5_real hU hi hj hij
  have hw_ik := midpoint_no_duplicate_in_active M H hc strict gz gw h5_real hU hi hk hik
  have hw_jk := midpoint_no_duplicate_in_active M H hc strict gz gw h5_real hU hj hk hjk
  have hf_ij := (M.w_force_eq_peak_of_z_le_delta H hw_ij (hU.close hi hj)).2
  have hf_ik := (M.w_force_eq_peak_of_z_le_delta H hw_ik (hU.close hi hk)).2
  have hf_jk := (M.w_force_eq_peak_of_z_le_delta H hw_jk (hU.close hj hk)).2
  have hbi := midpoint_active_internal_balance M H hc strict gz gw h5_real hU hi
  have hbj := midpoint_active_internal_balance M H hc strict gz gw h5_real hU hj
  rw [hcard, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk,
    show force u w i i = 0 by simp [force], mul_zero, zero_add] at hbi
  rw [show U = {j, k, i} by rw [hcard]; ext l; simp [or_comm, or_left_comm],
    Finset.sum_insert (by simp [hjk, hij.symm]), Finset.sum_pair hik.symm,
    show force u w j j = 0 by simp [force], mul_zero, zero_add] at hbj
  exact ⟨H.hm, H.hv, H.E, hij, hik, hjk,
    by rw [hf_ij, hf_ik, max_self]; exact hbi,
    by rw [hf_jk, force_flip H.E.swap V i j, hf_ij, max_self]; exact hbj⟩

theorem midpoint_active_size_split {i₁ j₁ : I}
    (M : Major V u z w a b d Finset.univ i₁ j₁) (H : Window (1 / 4) c u z w V a b)
    (hc : 0 < c) (strict : (5 * (2 + (1 / 4 : ℝ))) ^ 3 < (5 + (1 / 4 : ℝ)) * c ^ 3)
    (gz : Global V z a) (gw : Global V w b)
    (h5_real : z 5 * w 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ z 5 * w 5 = constC (h : ℂ)) :
    (∃ U, ActiveGroup V z w b (delta d b) U ∧ 4 ≤ U.card) ∨
    (∃ U, ActiveGroup V w z a (delta d a) U ∧ 4 ≤ U.card) ∨
    ((∀ U, ActiveGroup V z w b (delta d b) U → U.card = 3) ∧
     (∀ U, ActiveGroup V w z a (delta d a) U → U.card = 3)) := by
  have h5_swap : w 5 * z 5 ∈ V → ∃ h : ℝ, 0 ≤ h ∧ w 5 * z 5 = constC (h : ℂ) := fun hm => by
    rw [mul_comm] at hm ⊢; exact h5_real hm
  by_cases hz : ∃ U, ActiveGroup V z w b (delta d b) U ∧ 4 ≤ U.card
  · exact .inl hz
  · by_cases hw : ∃ U, ActiveGroup V w z a (delta d a) U ∧ 4 ≤ U.card
    · exact .inr (.inl hw)
    · right; right; constructor
      · intro U hU
        have hge := midpoint_active_card_ge_three M H hc strict gz gw h5_real hU
        have hlt : U.card < 4 := by by_contra! h; exact hz ⟨U, hU, h⟩
        omega
      · intro U hU
        obtain ⟨p, hp, q, hq, hz_eq⟩ := hU.2
        have M' : Major V u w z b a d Finset.univ p q := M.swap_of_cross H hz_eq (hU.close hp hq)
        have hge := midpoint_active_card_ge_three M' H.swap hc strict gw gz h5_swap hU
        have hlt : U.card < 4 := by by_contra! h; exact hw ⟨U, hU, h⟩
        omega

end
end Six.Radial
#print axioms Six.Radial.CancellingTriple.quarter_noncancel_of_not_midpoint
#print axioms Six.Radial.CancellingTriple.quarter_noncollinear_of_not_midpoint
#print axioms Six.Radial.CancellingTriple.quarter_triple_z_forces_prop_of_not_midpoint
#print axioms Six.Radial.midpoint_no_strong_cell_duplicate
#print axioms Six.Radial.midpoint_active_size_split

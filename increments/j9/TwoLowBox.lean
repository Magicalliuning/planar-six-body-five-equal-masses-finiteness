import TripleMass
/-! Eliminate the non-global four-label box subcase with exactly two
labels strictly below the global z-threshold, for every μ > 0. -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup}

private lemma force_sq_val (E : Equations μ c u z w) {i j : I} (ne : i ≠ j) :
    V.valuation (force u z i j) ^ 2 *
      (V.valuation (z i - z j) * V.valuation (w i - w j) ^ 3) = 1 := by
  have m := Cancellation.metric E V ne
  rw [force, map_mul, map_pow, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul]
  have e : (V.valuation (u i j) ^ 2) ^ 3 * V.valuation (z i - z j) ^ 2 *
      (V.valuation (z i - z j) * V.valuation (w i - w j) ^ 3) =
      (V.valuation (u i j) ^ 2 * V.valuation (z i - z j) * V.valuation (w i - w j)) ^ 3 := by
    simp only [mul_pow, ← pow_mul, pow_succ]
    ac_rfl
  rw [e, m, one_pow]

private lemma fg_beats_outer (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ f g : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hf : f ∈ box V z w a b) (hg : g ∈ box V z w a b) (fg : f ≠ g)
    (zf : V.valuation (z f) < a) (zg : V.valuation (z g) < a)
    (high : a ≤ V.valuation (force u z f g))
    (other : ∀ t ∈ ({f, g} : Finset I), ∀ s ∈ box V z w a b, s ≠ f → s ≠ g →
      V.valuation (force u z t s) < V.valuation (force u z f g))
    (top : ∀ s ∈ box V z w a b, s ≠ f → s ≠ g → V.valuation (z s) = a) : False := by
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have wf : V.valuation (w f) ≤ b := (box_mem.mp hf).2
  have wg : V.valuation (w g) ≤ b := (box_mem.mp hg).2
  have wfg : V.valuation (w f - w g) < B :=
    (V.valuation.map_sub_le wf wg).trans_lt gt₁
  have wfe {t e : I} (ht : t ∈ box V z w a b) (he : e ∈ ({e₁, e₂} : Finset I)) :
      V.valuation (w t - w e) = B := by
    have wt : V.valuation (w t) ≤ b := (box_mem.mp ht).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact V.valuation.map_sub_eq_of_lt_right (wt.trans_lt gt₁)
    · exact (V.valuation.map_sub_eq_of_lt_right (wt.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have ne_oe {t e : I} (ht : t ∈ box V z w a b) (he : e ∈ ({e₁, e₂} : Finset I)) : t ≠ e := by
    intro h; subst t
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    exact he.elim (fun h => out₁ (h ▸ ht)) (fun h => out₂ (h ▸ ht))
  have dom_no {t t' : I} (ht : t ∈ ({f, g} : Finset I)) (ht' : t' ∈ ({f, g} : Finset I))
      (hval : V.valuation (force u z t t') = V.valuation (force u z f g))
      (hzt : V.valuation (z t) < a)
      (h1 : V.valuation (force u z t e₁) < V.valuation (force u z f g))
      (h2 : V.valuation (force u z t e₂) < V.valuation (force u z f g)) : False := by
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have tt' : t ≠ t' := by
      intro h; subst t'
      have := hval; simp only [force, sub_self, mul_zero, map_zero] at this
      exact (H.ap.trans_le high).ne this
    have eq := L.row t
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t')] at eq
    have sm : V.valuation (∑ s ∈ Finset.univ.erase t', m μ s * force u z t s) <
        V.valuation (force u z f g) := by
      apply smallSum (H.ap.trans_le high)
      intro s hs
      rw [map_mul, mval H.hv H.hm, one_mul]
      have st' : s ≠ t' := (Finset.mem_erase.mp hs).1
      by_cases st : s = t
      · rw [st, force, sub_self, mul_zero, map_zero]; exact H.ap.trans_le high
      by_cases s1 : s = e₁
      · subst s; exact h1
      by_cases s2 : s = e₂
      · subst s; exact h2
      have sbox : s ∈ box V z w a b := Finset.notMem_compl.mp (by rw [pair]; simp [s1, s2])
      have sf : s ≠ f := fun h => by
        subst s
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
        rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> tauto
      have sg : s ≠ g := fun h => by
        subst s
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
        rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> tauto
      exact other t ht s sbox sf sg
    have lhs : V.valuation (z t - ∑ s ∈ Finset.univ.erase t', m μ s * force u z t s) <
        V.valuation (force u z f g) :=
      V.valuation.map_sub_lt (hzt.trans_le high) sm
    rw [show z t - ∑ s ∈ Finset.univ.erase t', m μ s * force u z t s =
        m μ t' * force u z t t' by linear_combination -eq,
      map_mul, mval H.hv H.hm, one_mul, hval] at lhs
    exact lt_irrefl _ lhs
  have f_flip : V.valuation (force u z g f) = V.valuation (force u z f g) :=
    (force_flip H.E V g f).symm
  have ex_f : ∃ e ∈ ({e₁, e₂} : Finset I),
      V.valuation (force u z f g) ≤ V.valuation (force u z f e) := by
    by_contra! h
    exact dom_no (by simp) (by simp) rfl zf (h e₁ (by simp)) (h e₂ (by simp))
  have ex_g : ∃ e ∈ ({e₁, e₂} : Finset I),
      V.valuation (force u z f g) ≤ V.valuation (force u z g e) := by
    by_contra! h
    exact dom_no (by simp) (by simp) f_flip zg (h e₁ (by simp)) (h e₂ (by simp))
  obtain ⟨e, he, hfe⟩ := ex_f
  obtain ⟨e', he', hge'⟩ := ex_g
  have zclose {t t' eo : I} (ht : t ∈ box V z w a b) (ht' : t' ∈ box V z w a b)
      (hne : t ≠ t') (heo : eo ∈ ({e₁, e₂} : Finset I))
      (hle : V.valuation (force u z t t') ≤ V.valuation (force u z t eo)) :
      V.valuation (z t - z eo) < V.valuation (z t - z t') := by
    by_contra! ge
    have sq1 := force_sq_val (V := V) H.E (ne_oe ht heo)
    have sq2 := force_sq_val (V := V) H.E hne
    have wt := wfe ht heo
    have wtt' : V.valuation (w t - w t') < B :=
      (V.valuation.map_sub_le (box_mem.mp ht).2 (box_mem.mp ht').2).trans_lt gt₁
    have ztp : 0 < V.valuation (z t - z t') := Cancellation.gap_pos H.E V hne
    have dlt : V.valuation (z t - z t') * V.valuation (w t - w t') ^ 3 <
        V.valuation (z t - z eo) * B ^ 3 := by
      have wlt : V.valuation (w t - w t') ^ 3 < B ^ 3 :=
        pow_lt_pow_left₀ wtt' zero_le (by decide : 3 ≠ 0)
      exact (mul_le_mul_of_nonneg_right ge zero_le).trans_lt
        (mul_lt_mul_of_pos_left wlt (ztp.trans_le ge))
    have fp : 0 < V.valuation (force u z t t') := by
      by_contra hz
      have z0 : V.valuation (force u z t t') = 0 := le_antisymm (le_of_not_gt hz) zero_le
      rw [z0, zero_pow (by decide : 2 ≠ 0), zero_mul] at sq2
      exact zero_ne_one sq2
    have hlt : V.valuation (force u z t eo) ^ 2 < V.valuation (force u z t t') ^ 2 := by
      have p1 : V.valuation (force u z t eo) ^ 2 * (V.valuation (z t - z eo) * B ^ 3) = 1 := by
        rwa [wt] at sq1
      by_contra! le'
      exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left dlt (pow_pos fp 2))
        (mul_le_mul_of_nonneg_right le' zero_le)).not_ge (by rw [sq2, p1])
    exact (pow_le_pow_left₀ zero_le hle 2).not_gt hlt
  have zfe := zclose hf hg fg he hfe
  have zge' := zclose hg hf fg.symm he' (by rwa [f_flip])
  rw [V.valuation.map_sub_swap (z g) (z f)] at zge'
  have ee' : e ≠ e' := by
    intro h; subst e'
    have : V.valuation (z f - z g) < V.valuation (z f - z g) := by
      have sub := V.valuation.map_sub_lt zfe zge'
      rwa [show z f - z e - (z g - z e) = z f - z g by ring] at sub
    exact lt_irrefl _ this
  have e_out : e ∉ box V z w a b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    exact he.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
  have e'_out : e' ∉ box V z w a b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    exact he'.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
  have ze_e' : V.valuation (z e - z e') = V.valuation (z f - z g) := by
    rw [show z e - z e' = (z f - z g) - ((z f - z e) - (z g - z e')) by ring]
    exact V.valuation.map_sub_eq_of_lt_left (V.valuation.map_sub_lt zfe zge')
  have ze_g : V.valuation (z e - z g) = V.valuation (z f - z g) := by
    rw [show z e - z g = (z f - z g) - (z f - z e) by ring]
    exact V.valuation.map_sub_eq_of_lt_left zfe
  have we_val : V.valuation (w e) = B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    exact he.elim (fun h => h ▸ rfl) (fun h => h ▸ weq.symm)
  have u_cmp {t : I} (ht : V.valuation (z e - z t) = V.valuation (z f - z g))
      (wt : V.valuation (w e - w t) = B) (net : e ≠ t) :
      V.valuation (u e t) < V.valuation (u e f) := by
    have wfe' : V.valuation (w e - w f) = B := (V.valuation.map_sub_swap ..).trans (wfe hf he)
    have zfe' : V.valuation (z e - z f) < V.valuation (z f - z g) :=
      (V.valuation.map_sub_swap ..).trans_lt zfe
    have m1 := Cancellation.metric H.E V net
    have m2 := Cancellation.metric H.E V (ne_oe hf he).symm
    rw [ht, wt] at m1
    rw [wfe'] at m2
    have up : 0 < V.valuation (u e f) := Cancellation.inverse_pos H.E V (ne_oe hf he).symm
    have lt : V.valuation (u e t) ^ 2 < V.valuation (u e f) ^ 2 := by
      by_contra! le
      have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left zfe' (pow_pos up 2)) Bpos
      rw [m2] at this
      exact this.not_ge (by
        rw [← m1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le zero_le) zero_le)
    by_contra! le
    exact (pow_le_pow_left₀ zero_le le 2).not_gt lt
  have we_e' : V.valuation (w e - w e') = B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact (ee' rfl).elim
    · exact wgap
    · exact (V.valuation.map_sub_swap ..).trans wgap
    · exact (ee' rfl).elim
  have u_small : V.valuation (u e f) ≤ 1 := by
    by_contra! gt1
    have peak : B < V.valuation (force u w e f) := by
      rw [force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans (wfe hf he)]
      exact lt_mul_of_one_lt_left Bpos (one_lt_pow₀ gt1 (by decide))
    have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
    have eq := L.row e
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)] at eq
    have sm : V.valuation (∑ s ∈ Finset.univ.erase f, m μ s * force u w e s) <
        V.valuation (force u w e f) := by
      apply smallSum (Bpos.trans peak)
      intro s hs
      rw [map_mul, mval H.hv H.hm, one_mul]
      have sf : s ≠ f := (Finset.mem_erase.mp hs).1
      by_cases se : s = e
      · rw [se, force, sub_self, mul_zero, map_zero]; exact Bpos.trans peak
      by_cases se' : s = e'
      · subst s
        rw [force, map_mul, map_pow, we_e',
          force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans (wfe hf he)]
        exact mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ (u_cmp ze_e' we_e' ee') zero_le (by decide : 3 ≠ 0)) Bpos
      by_cases sg : s = g
      · subst s
        have weg : V.valuation (w e - w g) = B := (V.valuation.map_sub_swap ..).trans (wfe hg he)
        rw [force, map_mul, map_pow, weg,
          force, map_mul, map_pow, (V.valuation.map_sub_swap ..).trans (wfe hf he)]
        exact mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ (u_cmp ze_g weg (ne_oe hg he).symm) zero_le (by decide : 3 ≠ 0)) Bpos
      have sbox : s ∈ box V z w a b := Finset.notMem_compl.mp (by
        rw [pair]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> tauto)
      exact (outer_to_top H G e_out (top s sbox sf sg)).2.2.2.1.trans (gt₁.trans peak)
    have lhs : V.valuation (w e - ∑ s ∈ Finset.univ.erase f, m μ s * force u w e s) <
        V.valuation (force u w e f) :=
      V.valuation.map_sub_lt (we_val.trans_lt peak) sm
    rw [show w e - ∑ s ∈ Finset.univ.erase f, m μ s * force u w e s =
        m μ f * force u w e f by linear_combination -eq,
      map_mul, mval H.hv H.hm, one_mul] at lhs
    exact lt_irrefl _ lhs
  have ffe_small : V.valuation (force u z f e) < a := by
    have m := Cancellation.metric H.E V (ne_oe hf he)
    have wfe' := wfe hf he
    rw [wfe'] at m
    have up : 0 < V.valuation (u f e) := Cancellation.inverse_pos H.E V (ne_oe hf he)
    have uf1 : V.valuation (u f e) ≤ 1 := by rwa [H.E.symm]
    have u3 : V.valuation (u f e) ^ 3 ≤ V.valuation (u f e) ^ 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_pos up 2).le uf1
    have le : V.valuation (force u z f e) ≤ B⁻¹ := by
      apply le_of_mul_le_mul_right _ Bpos
      rw [inv_mul_cancel₀ Bpos.ne', force, map_mul, map_pow]
      calc
        V.valuation (u f e) ^ 3 * V.valuation (z f - z e) * B
            ≤ V.valuation (u f e) ^ 2 * V.valuation (z f - z e) * B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u3 zero_le) zero_le
        _ = 1 := m
    have binv : B⁻¹ < a := by
      apply lt_of_mul_lt_mul_right _ Bpos.le
      rw [inv_mul_cancel₀ Bpos.ne']
      exact H.large.trans (mul_lt_mul_of_pos_left gt₁ H.ap)
    exact le.trans_lt binv
  exact (ffe_small.trans_le high).not_ge hfe

private lemma outer_triple_unit_absurd (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ g f : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hg : g ∈ box V z w a b) (hf : f ∈ box V z w a b) (fg : f ≠ g)
    (_me₁ : mass μ e₁ = 1) (_me₂ : mass μ e₂ = 1) (mg : mass μ g = 1)
    (_zf : V.valuation (z f) < a) (_zg : V.valuation (z g) < a)
    (wg : V.valuation (w g) ≤ b) (wf : V.valuation (w f) ≤ b)
    (uge : 1 < V.valuation (u g e₁))
    (hge : V.valuation (force u z g f) ≤ V.valuation (force u z g e₁))
    (top : ∀ s ∈ box V z w a b, s ≠ f → s ≠ g → V.valuation (z s) = a) : False := by
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have out₁ : e₁ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁g : e₁ ≠ g := fun h => out₁ (h ▸ hg)
  have e₂g : e₂ ≠ g := fun h => out₂ (h ▸ hg)
  have e₁f : e₁ ≠ f := fun h => out₁ (h ▸ hf)
  have e₂f : e₂ ≠ f := fun h => out₂ (h ▸ hf)
  have we1g : V.valuation (w e₁ - w g) = B := V.valuation.map_sub_eq_of_lt_left (wg.trans_lt gt₁)
  have we2g : V.valuation (w e₂ - w g) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wg.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have we1f : V.valuation (w e₁ - w f) = B := V.valuation.map_sub_eq_of_lt_left (wf.trans_lt gt₁)
  have we2f : V.valuation (w e₂ - w f) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wf.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have zge_lt : V.valuation (z g - z e₁) < V.valuation (z g - z f) := by
    by_contra! ge
    have sq1 := force_sq_val (V := V) H.E e₁g.symm
    have sq2 := force_sq_val (V := V) H.E fg.symm
    have wgf : V.valuation (w g - w f) < B := (V.valuation.map_sub_le wg wf).trans_lt gt₁
    have wg1 : V.valuation (w g - w e₁) = B := (V.valuation.map_sub_swap ..).trans we1g
    have dlt : V.valuation (z g - z f) * V.valuation (w g - w f) ^ 3 <
        V.valuation (z g - z e₁) * B ^ 3 :=
      (mul_le_mul_of_nonneg_right ge zero_le).trans_lt
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ wgf zero_le (by decide : 3 ≠ 0))
          ((Cancellation.gap_pos H.E V fg.symm).trans_le ge))
    have fp : 0 < V.valuation (force u z g f) := by
      by_contra hz
      have z0 : V.valuation (force u z g f) = 0 := le_antisymm (le_of_not_gt hz) zero_le
      rw [z0, zero_pow (by decide : 2 ≠ 0), zero_mul] at sq2; exact zero_ne_one sq2
    have p1 : V.valuation (force u z g e₁) ^ 2 * (V.valuation (z g - z e₁) * B ^ 3) = 1 := by
      rwa [wg1] at sq1
    have hlt : V.valuation (force u z g e₁) ^ 2 < V.valuation (force u z g f) ^ 2 := by
      by_contra! le'
      exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left dlt (pow_pos fp 2))
        (mul_le_mul_of_nonneg_right le' zero_le)).not_ge (by rw [sq2, p1])
    exact (pow_le_pow_left₀ zero_le hge 2).not_gt hlt
  have ue1g : 1 < V.valuation (u e₁ g) := by rwa [H.E.symm]
  let D := V.valuation (u e₁ g)
  have Dpos : 0 < D := zero_lt_one.trans ue1g
  have peak : B < D ^ 3 * B := lt_mul_of_one_lt_left Bpos (one_lt_pow₀ ue1g (by decide))
  have u_cmp_e {e t : I} (he_out : e ∉ box V z w a b)
      (hzt : V.valuation (z e - z g) < V.valuation (z e - z t))
      (wgt : V.valuation (w e - w g) = B) (wet : V.valuation (w e - w t) = B)
      (egt : e ≠ t) (eg : e ≠ g) : V.valuation (u e t) < V.valuation (u e g) := by
    have m1 := Cancellation.metric H.E V egt
    have m2 := Cancellation.metric H.E V eg
    rw [wet] at m1; rw [wgt] at m2
    have up : 0 < V.valuation (u e g) := Cancellation.inverse_pos H.E V eg
    by_contra! le
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hzt (pow_pos up 2)) Bpos
    rw [m2] at this
    exact this.not_ge (by
      rw [← m1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le) zero_le)
  have ze1f : V.valuation (z e₁ - z f) = V.valuation (z g - z f) := by
    rw [show z e₁ - z f = (z g - z f) - (z g - z e₁) by ring]
    exact V.valuation.map_sub_eq_of_lt_left zge_lt
  have ze1g_lt_f : V.valuation (z e₁ - z g) < V.valuation (z e₁ - z f) := by
    rw [V.valuation.map_sub_swap, ze1f]; exact zge_lt
  have ue1f_lt : V.valuation (u e₁ f) < D := u_cmp_e out₁ ze1g_lt_f we1g we1f e₁f e₁g
  have no_dom {e p q r : I} (he_out : e ∉ box V z w a b)
      (he_val : V.valuation (w e) = B) (ep : e ≠ p) (eq : e ≠ q) (er : e ≠ r)
      (hwp : V.valuation (w e - w p) = B) (hwq : V.valuation (w e - w q) = B)
      (hwr : V.valuation (w e - w r) = B)
      (hup : 1 < V.valuation (u e p))
      (hq : V.valuation (u e q) < V.valuation (u e p))
      (hr : V.valuation (u e r) < V.valuation (u e p))
      (hset : ({e, p, q, r} : Finset I)ᶜ ⊆ box V z w a b)
      (htop : ∀ s, s ≠ e → s ≠ p → s ≠ q → s ≠ r → V.valuation (z s) = a) : False := by
    have pk : B < V.valuation (force u w e p) := by
      rw [force, map_mul, map_pow, hwp]
      exact lt_mul_of_one_lt_left Bpos (one_lt_pow₀ hup (by decide))
    have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
    have eqe := L.row e
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at eqe
    have sm : V.valuation (∑ s ∈ Finset.univ.erase p, m μ s * force u w e s) <
        V.valuation (force u w e p) := by
      apply smallSum (Bpos.trans pk)
      intro s hs
      rw [map_mul, mval H.hv H.hm, one_mul]
      have sp : s ≠ p := (Finset.mem_erase.mp hs).1
      by_cases se : s = e
      · rw [se, force, sub_self, mul_zero, map_zero]; exact Bpos.trans pk
      by_cases sq : s = q
      · subst s
        rw [force, map_mul, map_pow, hwq, force, map_mul, map_pow, hwp]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq zero_le (by decide : 3 ≠ 0)) Bpos
      by_cases sr : s = r
      · subst s
        rw [force, map_mul, map_pow, hwr, force, map_mul, map_pow, hwp]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hr zero_le (by decide : 3 ≠ 0)) Bpos
      exact (outer_to_top H G he_out (htop s se sp sq sr)).2.2.2.1.trans (gt₁.trans pk)
    have lhs : V.valuation (w e - ∑ s ∈ Finset.univ.erase p, m μ s * force u w e s) <
        V.valuation (force u w e p) :=
      V.valuation.map_sub_lt (he_val.trans_lt pk) sm
    rw [show w e - ∑ s ∈ Finset.univ.erase p, m μ s * force u w e s =
        m μ p * force u w e p by linear_combination -eqe,
      map_mul, mval H.hv H.hm, one_mul] at lhs
    exact lt_irrefl _ lhs
  have htop_e : ∀ s, s ≠ e₁ → s ≠ e₂ → s ≠ g → s ≠ f → V.valuation (z s) = a := by
    intro s s1 s2 sg' sf'
    exact top s (Finset.notMem_compl.mp (by rw [pair]; simp [s1, s2])) sf' sg'
  have ze_eq : V.valuation (z e₁ - z e₂) = V.valuation (z e₁ - z g) := by
    rcases lt_trichotomy (V.valuation (z e₁ - z e₂)) (V.valuation (z e₁ - z g)) with lt | eq | gt
    · exfalso
      have m1 := Cancellation.metric H.E V e₁g
      have m2 := Cancellation.metric H.E V ne
      rw [we1g] at m1; rw [wgap] at m2
      have u12_gt : D < V.valuation (u e₁ e₂) := by
        by_contra! le
        have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt (pow_pos Dpos 2)) Bpos
        rw [m1] at this
        have rhs_le : V.valuation (u e₁ e₂) ^ 2 * V.valuation (z e₁ - z e₂) * B ≤
            D ^ 2 * V.valuation (z e₁ - z e₂) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le) zero_le
        rw [show V.valuation (u e₁ e₂) ^ 2 * V.valuation (z e₁ - z e₂) * B = 1 from m2] at rhs_le
        exact this.not_ge rhs_le
      have uf_lt : V.valuation (u e₁ f) < V.valuation (u e₁ e₂) := ue1f_lt.trans u12_gt
      exact no_dom out₁ rfl ne e₁g e₁f wgap we1g we1f (ue1g.trans u12_gt) u12_gt uf_lt
        (by intro s hs; simp [Finset.mem_compl, Finset.mem_singleton] at hs; exact Finset.notMem_compl.mp (by rw [pair]; simp [hs.1, hs.2.1]))
        (fun s s1 s2 sg' sf' => htop_e s s1 s2 sg' sf')
    · exact eq
    · exfalso
      have ug_lt := u_cmp_e out₁ gt we1g wgap ne e₁g
      exact no_dom out₁ rfl e₁g ne e₁f we1g wgap we1f ue1g ug_lt ue1f_lt
        (by intro s hs; simp [Finset.mem_compl, Finset.mem_singleton] at hs; exact Finset.notMem_compl.mp (by rw [pair]; simp [hs.1, hs.2.2.1]))
        (fun s s1 sg' s2 sf' => htop_e s s1 s2 sg' sf')
  have ue12 : V.valuation (u e₁ e₂) = D := by
    have m1 := Cancellation.metric H.E V e₁g
    have m2 := Cancellation.metric H.E V ne
    rw [we1g, mul_assoc] at m1; rw [wgap, ze_eq, mul_assoc] at m2
    have e : V.valuation (u e₁ e₂) ^ 2 = D ^ 2 :=
      mul_right_cancel₀ (mul_pos (Cancellation.gap_pos H.E V e₁g) Bpos).ne' (m2.trans m1.symm)
    exact (pow_left_inj₀ zero_le Dpos.le (by decide : 2 ≠ 0)).mp e
  have ze2f : V.valuation (z e₂ - z f) = V.valuation (z g - z f) := by
    have : V.valuation (z e₂ - z e₁) < V.valuation (z e₁ - z f) :=
      (V.valuation.map_sub_swap ..).trans_lt (ze_eq.trans_lt ze1g_lt_f)
    rw [show z e₂ - z f = (z e₁ - z f) + (z e₂ - z e₁) by ring]
    exact (V.valuation.map_add_eq_of_lt_left this).trans ze1f
  have ze2g_eq : V.valuation (z e₂ - z g) = V.valuation (z e₁ - z g) := by
    rcases lt_trichotomy (V.valuation (z e₂ - z g)) (V.valuation (z e₁ - z g)) with lt | eq | gt
    · exfalso
      have ze21 : V.valuation (z e₂ - z e₁) = V.valuation (z e₁ - z g) :=
        (V.valuation.map_sub_swap ..).trans ze_eq
      have u12_lt := u_cmp_e out₂ (lt.trans_eq ze21.symm) we2g
        ((V.valuation.map_sub_swap ..).trans wgap) ne.symm e₂g
      have u2f_lt := u_cmp_e out₂ (lt.trans (by rw [ze2f, ← ze1f]; exact ze1g_lt_f)) we2g we2f e₂f e₂g
      have u2g_gt : D < V.valuation (u e₂ g) := by
        rw [← ue12, H.E.symm e₁ e₂]; exact u12_lt
      exact no_dom out₂ weq.symm e₂g ne.symm e₂f we2g ((V.valuation.map_sub_swap ..).trans wgap) we2f
        (ue1g.trans u2g_gt) u12_lt u2f_lt
        (by intro s hs; simp [Finset.mem_compl, Finset.mem_singleton] at hs; exact Finset.notMem_compl.mp (by rw [pair]; simp [hs.2.2.1, hs.1]))
        (fun s s2 sg' s1 sf' => htop_e s s1 s2 sg' sf')
    · exact eq
    · exfalso
      have : z e₂ - z g = (z e₂ - z e₁) + (z e₁ - z g) := by ring
      rw [this] at gt
      exact gt.not_ge ((V.valuation.map_add ..).trans
        (max_le ((V.valuation.map_sub_swap ..).trans ze_eq).le le_rfl))
  have ue2g : V.valuation (u e₂ g) = D := by
    have m1 := Cancellation.metric H.E V e₁g
    have m2 := Cancellation.metric H.E V e₂g
    rw [we1g, mul_assoc] at m1; rw [we2g, ze2g_eq, mul_assoc] at m2
    have e : V.valuation (u e₂ g) ^ 2 = D ^ 2 :=
      mul_right_cancel₀ (mul_pos (Cancellation.gap_pos H.E V e₁g) Bpos).ne' (m2.trans m1.symm)
    exact (pow_left_inj₀ zero_le Dpos.le (by decide : 2 ≠ 0)).mp e
  have ue2f_lt : V.valuation (u e₂ f) < D := by
    rw [← ue2g]
    exact u_cmp_e out₂ (ze2g_eq.trans_lt (by rw [ze2f, ← ze1f]; exact ze1g_lt_f)) we2g we2f e₂f e₂g
  have hmass := outer_triple_mass H G pair ne hg ue1g ue12 ue2g (by
    intro t t1 t2 tg
    by_cases tf : t = f
    · subst t
      have h1 : V.valuation (force u w e₁ f) < D ^ 3 * B := by
        rw [force, map_mul, map_pow, we1f]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ue1f_lt zero_le (by decide : 3 ≠ 0)) Bpos
      have h2 : V.valuation (force u w e₂ f) < D ^ 3 * B := by
        rw [force, map_mul, map_pow, we2f]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ue2f_lt zero_le (by decide : 3 ≠ 0)) Bpos
      exact ⟨h1, h2⟩
    · have peak : B < D ^ 3 * B := lt_mul_of_one_lt_left Bpos (one_lt_pow₀ ue1g (by decide))
      have ht := htop_e t t1 t2 tg tf
      exact ⟨(outer_to_top H G out₁ ht).2.2.2.1.trans (gt₁.trans peak),
        (outer_to_top H G out₂ ht).2.2.2.1.trans (gt₁.trans peak)⟩)
  linarith [hmass.2.2.1, mg]

theorem no_two_low_box (H : Window μ c u z w V a b) (G : Global V z a)
    (n : (box V z w a b).card = 4)
    (two : ((box V z w a b).filter fun s => V.valuation (z s) < a).card = 2) : False := by
  classical
  let S := box V z w a b
  let S₀ := S.filter fun s => V.valuation (z s) < a
  let S₁ := S.filter fun s => V.valuation (z s) = a
  have disj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun s hs₀ hs₁ =>
    (Finset.mem_filter.mp hs₀).2.ne (Finset.mem_filter.mp hs₁).2
  have hunion : S₀ ∪ S₁ = S := by
    ext s
    simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      exact (G s).lt_or_eq.elim (fun lt => .inl ⟨h, lt⟩) (fun eq => .inr ⟨h, eq⟩)
  have card1 : S₁.card = 2 := by
    have := Finset.card_union_of_disjoint disj
    rw [hunion, n, two] at this
    omega
  obtain ⟨e₁, e₂, ee, pair⟩ := Finset.card_eq_two.mp
    (show Sᶜ.card = 2 by rw [Finset.card_compl, n]; decide)
  obtain ⟨f, g, fg, eq0⟩ := Finset.card_eq_two.mp two
  obtain ⟨s₁, s₂, ss, eq1⟩ := Finset.card_eq_two.mp card1
  have f0 : f ∈ S₀ := by change f ∈ {s ∈ box V z w a b | V.valuation (z s) < a}; rw [eq0]; simp
  have g0 : g ∈ S₀ := by change g ∈ {s ∈ box V z w a b | V.valuation (z s) < a}; rw [eq0]; simp
  have hf : f ∈ S := (Finset.mem_filter.mp f0).1
  have hg : g ∈ S := (Finset.mem_filter.mp g0).1
  have zf : V.valuation (z f) < a := (Finset.mem_filter.mp f0).2
  have zg : V.valuation (z g) < a := (Finset.mem_filter.mp g0).2
  have hs1' : s₁ ∈ S₁ := by rw [eq1]; simp
  have hs2' : s₂ ∈ S₁ := by rw [eq1]; simp
  have hs₁ : s₁ ∈ S := (Finset.mem_filter.mp hs1').1
  have hs₂ : s₂ ∈ S := (Finset.mem_filter.mp hs2').1
  have zs₁ : V.valuation (z s₁) = a := (Finset.mem_filter.mp hs1').2
  have zs₂ : V.valuation (z s₂) = a := (Finset.mem_filter.mp hs2').2
  have ws₁_le : V.valuation (w s₁) ≤ b := (box_mem.mp hs₁).2
  have ws₂_le : V.valuation (w s₂) ≤ b := (box_mem.mp hs₂).2
  have wf_le : V.valuation (w f) ≤ b := (box_mem.mp hf).2
  have wg_le : V.valuation (w g) ≤ b := (box_mem.mp hg).2
  have distinct_S : s₁ ≠ f ∧ s₁ ≠ g ∧ s₂ ≠ f ∧ s₂ ≠ g := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact zf.ne (h ▸ zs₁)
    · exact zg.ne (h ▸ zs₁)
    · exact zf.ne (h ▸ zs₂)
    · exact zg.ne (h ▸ zs₂)
  obtain ⟨s₁f, s₁g, s₂f, s₂g⟩ := distinct_S
  have S_eq : S = {s₁, s₂, f, g} := by
    rw [← hunion]
    have e0' : S₀ = {f, g} := eq0
    rw [e0', eq1]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have top_S : ∀ t ∈ S, t ≠ f → t ≠ g → V.valuation (z t) = a := by
    intro t ht tf tg
    rw [S_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zs₁
    · exact zs₂
    · exact (tf rfl).elim
    · exact (tg rfl).elim
  have zpair : V.valuation (m μ s₁ * z s₁ + m μ s₂ * z s₂) < a := by
    have e := Finset.sum_add_sum_compl ({s₁, s₂} : Finset I) (fun t => m μ t * z t)
    rw [H.E.left.1, Finset.sum_pair ss] at e
    rw [eq_neg_of_add_eq_zero_left e, V.valuation.map_neg]
    apply smallSum H.ap
    intro t ht
    rw [map_mul, mval H.hv H.hm, one_mul]
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    by_cases tS : t ∈ S
    · rw [S_eq] at tS; simp only [Finset.mem_insert, Finset.mem_singleton] at tS
      rcases tS with rfl | rfl | rfl | rfl
      · exact (ht.1 rfl).elim
      · exact (ht.2 rfl).elim
      · exact zf
      · exact zg
    · have tmem : t ∈ Sᶜ := Finset.mem_compl.mpr tS
      rw [pair, Finset.mem_insert, Finset.mem_singleton] at tmem
      obtain ⟨_, _, _, ze1, ze2⟩ := outer_balance H G pair ee
      exact tmem.elim (fun h => h ▸ ze1) (fun h => h ▸ ze2)
  have zs₁s₂ : V.valuation (z s₁ - z s₂) = a :=
    (V.valuation.map_sub_le zs₁.le zs₂.le).antisymm
      (by
        have h := sum_far H.hm H.hv H.ap (S := {s₁, s₂}) (by rwa [Finset.sum_pair ss]) (by simp) zs₁
        obtain ⟨j, hmem, hle⟩ := h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rw [sub_self, map_zero] at hle; exact (H.ap.not_ge hle).elim
        · exact hle)
  have zgap_S {p q : I} (hp : p ∈ S₁) (hq : q ∈ S) (pq : p ≠ q) :
      V.valuation (z p - z q) = a := by
    have hps : p ∈ ({s₁, s₂} : Finset I) := by rw [← eq1]; exact hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hps
    rw [S_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hps with rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact (pq rfl).elim
    · exact zs₁s₂
    · exact (V.valuation.map_sub_eq_of_lt_left (zf.trans_eq zs₁.symm)).trans zs₁
    · exact (V.valuation.map_sub_eq_of_lt_left (zg.trans_eq zs₁.symm)).trans zs₁
    · exact (V.valuation.map_sub_swap ..).trans zs₁s₂
    · exact (pq rfl).elim
    · exact (V.valuation.map_sub_eq_of_lt_left (zf.trans_eq zs₂.symm)).trans zs₂
    · exact (V.valuation.map_sub_eq_of_lt_left (zg.trans_eq zs₂.symm)).trans zs₂
  obtain ⟨i₀, hi₀⟩ := H.corner
  have hi₀_S : i₀ ∈ S := corner_in hi₀
  have hi₀_z : V.valuation (z i₀) = a := (corner_iff.mp hi₀).1
  have hi₀_w : V.valuation (w i₀) = b := (corner_iff.mp hi₀).2
  have hi₀_1 : i₀ ∈ S₁ := Finset.mem_filter.mpr ⟨hi₀_S, hi₀_z⟩
  have exists_big : ∃ p ∈ S₁, ∃ q ∈ S, p ≠ q ∧ a * b ≤ V.valuation (u p q) := by
    have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
    by_contra! small
    have low : V.valuation (w i₀) < b := by
      rw [← L.row i₀]
      apply smallSum H.bp
      intro q _
      rw [map_mul, mval H.hv H.hm, one_mul]
      by_cases qi : q = i₀
      · subst q; simp [force, H.bp]
      by_cases qS : q ∈ S
      · have hlt := small i₀ hi₀_1 q qS (Ne.symm qi)
        have zg_eq := zgap_S hi₀_1 qS (Ne.symm qi)
        have m := Cancellation.metric H.E V (Ne.symm qi)
        rw [zg_eq] at m
        apply lt_of_mul_lt_mul_right _ H.ap.le
        rw [force, map_mul, map_pow]
        calc
          V.valuation (u i₀ q) ^ 3 * V.valuation (w i₀ - w q) * a
              = V.valuation (u i₀ q) * (V.valuation (u i₀ q) ^ 2 * a * V.valuation (w i₀ - w q)) := by
                rw [pow_succ' (V.valuation (u i₀ q)) 2]; ac_rfl
          _ = V.valuation (u i₀ q) := by rw [m, mul_one]
          _ < a * b := hlt
          _ = b * a := mul_comm a b
      · exact (H.outside_small G hi₀_z qS).2
    exact low.ne hi₀_w
  let P := (S₁ ×ˢ S).filter fun t => t.1 ≠ t.2
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ := Finset.exists_max_image P
    (fun t => V.valuation (u t.1 t.2)) (by
      obtain ⟨p₀, hp₀, q₀, hq₀, hne, _⟩ := exists_big
      exact ⟨(p₀, q₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₀, hq₀⟩, hne⟩⟩)
  let H' := V.valuation (u p q)
  have hp1 : p ∈ S₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hpq_mem).1).1
  have hqS : q ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpq_mem).1).2
  have pq : p ≠ q := (Finset.mem_filter.mp hpq_mem).2
  have hpS : p ∈ S := (Finset.mem_filter.mp hp1).1
  have zp : V.valuation (z p) = a := (Finset.mem_filter.mp hp1).2
  have H_ge : a * b ≤ H' := by
    obtain ⟨p₀, hp₀, q₀, hq₀, hne, hle⟩ := exists_big
    exact hle.trans (hpq_max (p₀, q₀) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₀, hq₀⟩, hne⟩))
  have H_gt1 : 1 < H' := H.large.trans_le H_ge
  have Hpos : 0 < H' := zero_lt_one.trans H_gt1
  have H_best {x y : I} (hx : x ∈ S₁) (hy : y ∈ S) (xy : x ≠ y) :
      V.valuation (u x y) ≤ H' :=
    hpq_max (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, xy⟩)
  have zpq : V.valuation (z p - z q) = a := zgap_S hp1 hqS pq
  have δpos : 0 < (H' ^ 2 * a)⁻¹ := inv_pos.mpr (mul_pos (pow_pos Hpos 2) H.ap)
  let δ := (H' ^ 2 * a)⁻¹
  have wpq : V.valuation (w p - w q) = δ := by
    have m := Cancellation.metric H.E V pq
    rw [zpq] at m
    apply eq_inv_of_mul_eq_one_right
    simpa only [mul_assoc, δ] using m
  have δ_lt_b : δ < b := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (pow_pos Hpos 2) H.ap).le
    rw [mul_inv_cancel₀ (mul_pos (pow_pos Hpos 2) H.ap).ne', mul_assoc]
    exact one_lt_mul_of_lt_of_le (one_lt_pow₀ H_gt1 (by decide)) H.large.le
  have fpeak : V.valuation (force u z p q) = H' ^ 3 * a := by
    rw [force, map_mul, map_pow, zpq]
  have peak_gt : a < H' ^ 3 * a := lt_mul_of_one_lt_left H.ap (one_lt_pow₀ H_gt1 (by decide))
  have ex_r : ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ V.valuation (u p r) = H' ∧ V.valuation (w p - w r) = δ := by
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have eqp := L.row p
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q)] at eqp
    by_contra! none_big
    have sm : V.valuation (∑ s ∈ Finset.univ.erase q, m μ s * force u z p s) < H' ^ 3 * a := by
      apply smallSum (H.ap.trans peak_gt)
      intro s hs
      rw [map_mul, mval H.hv H.hm, one_mul]
      have sq' : s ≠ q := (Finset.mem_erase.mp hs).1
      by_cases sp : s = p
      · subst s; simp [force, H.ap.trans peak_gt]
      by_cases sS : s ∈ S
      · have zps := zgap_S hp1 sS (Ne.symm sp)
        have hlt : V.valuation (u p s) < H' := by
          apply (H_best hp1 sS (Ne.symm sp)).lt_of_ne
          intro heq
          have m := Cancellation.metric H.E V (Ne.symm sp)
          rw [zps, heq] at m
          have wps : V.valuation (w p - w s) = δ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using m)
          exact none_big s sS sp sq' heq wps
        rw [force, map_mul, map_pow, zps]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
      · exact (H.outside_small G zp sS).1.trans peak_gt
    have lhs : V.valuation (z p - ∑ s ∈ Finset.univ.erase q, m μ s * force u z p s) < H' ^ 3 * a :=
      V.valuation.map_sub_lt (zp.trans_lt peak_gt) sm
    rw [show z p - ∑ s ∈ Finset.univ.erase q, m μ s * force u z p s =
        m μ q * force u z p q by linear_combination -eqp,
      map_mul, mval H.hv H.hm, one_mul, fpeak] at lhs
    exact lt_irrefl _ lhs
  obtain ⟨r, hrS, rp, rq, upr, wpr⟩ := ex_r
  have sub3 : ({p, q, r} : Finset I) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hpS, hqS, hrS⟩
  have hfg_not_both : ¬ (V.valuation (w p - w f) ≤ δ ∧ V.valuation (w p - w g) ≤ δ) := by
    rintro ⟨wpf, wpg⟩
    have wfg : V.valuation (w f - w g) ≤ δ := by
      rw [show w f - w g = (w p - w g) - (w p - w f) by ring]
      exact (V.valuation.map_sub ..).trans (max_le wpg wpf)
    have zfg_lt : V.valuation (z f - z g) < a := V.valuation.map_sub_lt zf zg
    have ufg_gt : H' < V.valuation (u f g) := by
      have m := Cancellation.metric H.E V fg
      have dp : 0 < V.valuation (u f g) := Cancellation.inverse_pos H.E V fg
      by_contra! le
      have h1 : V.valuation (u f g) ^ 2 * (V.valuation (z f - z g) * V.valuation (w f - w g)) <
          H' ^ 2 * (a * δ) := by
        calc
          V.valuation (u f g) ^ 2 * (V.valuation (z f - z g) * V.valuation (w f - w g))
              ≤ H' ^ 2 * (V.valuation (z f - z g) * δ) :=
                mul_le_mul (pow_le_pow_left₀ zero_le le 2)
                  (mul_le_mul_of_nonneg_left wfg zero_le) zero_le zero_le
          _ < H' ^ 2 * (a * δ) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right zfg_lt δpos) (pow_pos Hpos 2)
      rw [mul_assoc] at m
      rw [m, show H' ^ 2 * (a * δ) = (H' ^ 2 * a) * (H' ^ 2 * a)⁻¹ from by rw [mul_assoc],
        mul_inv_cancel₀ (mul_pos (pow_pos Hpos 2) H.ap).ne'] at h1
      exact lt_irrefl _ h1
    have ffg_gt : H' ^ 3 * a < V.valuation (force u z f g) := by
      have wfg_pos : 0 < V.valuation (w f - w g) := Cancellation.gap_pos H.E.swap V fg
      have m := Cancellation.metric H.E V fg
      apply lt_of_mul_lt_mul_right _ wfg_pos.le
      rw [force, map_mul, map_pow,
        show V.valuation (u f g) ^ 3 * V.valuation (z f - z g) * V.valuation (w f - w g) =
          V.valuation (u f g) * (V.valuation (u f g) ^ 2 * (V.valuation (z f - z g) * V.valuation (w f - w g))) by
            rw [pow_succ' (V.valuation (u f g)) 2]; simp only [mul_assoc],
        ← mul_assoc (V.valuation (u f g) ^ 2), m, mul_one]
      calc
        H' ^ 3 * a * V.valuation (w f - w g)
            ≤ H' ^ 3 * a * δ := mul_le_mul_of_nonneg_left wfg zero_le
        _ = H' := by
            show H' ^ 3 * a * (H' ^ 2 * a)⁻¹ = H'
            rw [show H' ^ 3 * a = H' * (H' ^ 2 * a) by rw [pow_succ' H' 2, mul_assoc], mul_assoc,
              mul_inv_cancel₀ (mul_pos (pow_pos Hpos 2) H.ap).ne', mul_one]
        _ < V.valuation (u f g) := ufg_gt
    refine fg_beats_outer H G pair ee hf hg fg zf zg (peak_gt.le.trans ffg_gt.le) ?_ top_S
    intro t ht s sS sf sg
    have s1 : s ∈ S₁ := by
      have sS' : s ∈ S := sS
      rw [S_eq] at sS'; simp only [Finset.mem_insert, Finset.mem_singleton] at sS'
      rcases sS' with rfl | rfl | rfl | rfl
      · exact hs1'
      · exact hs2'
      · exact (sf rfl).elim
      · exact (sg rfl).elim
    have ts : t ≠ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact fun h => sf h.symm
      · exact fun h => sg h.symm
    have tS : t ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      exact ht.elim (fun h => h ▸ hf) (fun h => h ▸ hg)
    rw [force_flip H.E V s t, force, map_mul, map_pow, zgap_S s1 tS ts.symm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le (H_best s1 tS ts.symm) 3) zero_le).trans_lt ffg_gt
  have case_split : ∃ f₀ g₀ : I, ({f₀, g₀} : Finset I) = {f, g} ∧
      V.valuation (w p - w f₀) ≤ δ ∧ δ < V.valuation (w p - w g₀) ∧
      ({p, q, r} : Finset I) = {s₁, s₂, f₀} := by
    have pqr_card : ({p, q, r} : Finset I).card = 3 := by simp [pq, rp.symm, rq.symm]
    have mem_f_or_g : f ∈ ({p, q, r} : Finset I) ∨ g ∈ ({p, q, r} : Finset I) := by
      by_contra! h
      have : ({p, q, r} : Finset I) ⊆ {s₁, s₂} := by
        intro t ht
        have tS := sub3 ht
        rw [S_eq] at tS; simp only [Finset.mem_insert, Finset.mem_singleton] at tS
        rcases tS with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (h.1 ht).elim
        · exact (h.2 ht).elim
      have := Finset.card_le_card this
      rw [pqr_card, show ({s₁, s₂} : Finset I).card = 2 by simp [ss]] at this
      omega
    have wp_le_of_mem {t : I} (ht : t ∈ ({p, q, r} : Finset I)) : V.valuation (w p - w t) ≤ δ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · rw [sub_self, map_zero]; exact δpos.le
      · exact wpq.le
      · exact wpr.le
    rcases mem_f_or_g with hfm | hgm
    · have g_gt : δ < V.valuation (w p - w g) := lt_of_not_ge fun le => hfg_not_both ⟨wp_le_of_mem hfm, le⟩
      have g_out : g ∉ ({p, q, r} : Finset I) := fun h => g_gt.not_ge (wp_le_of_mem h)
      refine ⟨f, g, rfl, wp_le_of_mem hfm, g_gt, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        have tS := sub3 ht
        rw [S_eq] at tS; simp only [Finset.mem_insert, Finset.mem_singleton] at tS
        rcases tS with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact (g_out ht).elim
      · rw [pqr_card, show ({s₁, s₂, f} : Finset I).card = 3 by simp [ss, s₁f, s₂f]]
    · have f_gt : δ < V.valuation (w p - w f) := lt_of_not_ge fun le => hfg_not_both ⟨le, wp_le_of_mem hgm⟩
      have f_out : f ∉ ({p, q, r} : Finset I) := fun h => f_gt.not_ge (wp_le_of_mem h)
      refine ⟨g, f, Finset.pair_comm g f, wp_le_of_mem hgm, f_gt, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        have tS := sub3 ht
        rw [S_eq] at tS; simp only [Finset.mem_insert, Finset.mem_singleton] at tS
        rcases tS with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (f_out ht).elim
        · simp
      · rw [pqr_card, show ({s₁, s₂, g} : Finset I).card = 3 by simp [ss, s₁g, s₂g]]
  obtain ⟨f₀, g₀, fgeq, wpf₀, wpg₀, pqr_eq⟩ := case_split
  have f₀_ne_g₀ : f₀ ≠ g₀ := by
    intro h; subst g₀
    have : ({f, g} : Finset I).card = 1 := by rw [← fgeq]; simp
    rw [show ({f, g} : Finset I).card = 2 by simp [fg]] at this; omega
  have hf₀ : f₀ ∈ S := by
    have h : f₀ ∈ ({f, g} : Finset I) := by rw [← fgeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun h => h ▸ hf) (fun h => h ▸ hg)
  have hg₀ : g₀ ∈ S := by
    have h : g₀ ∈ ({f, g} : Finset I) := by rw [← fgeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun h => h ▸ hf) (fun h => h ▸ hg)
  have zf₀ : V.valuation (z f₀) < a := by
    have h : f₀ ∈ ({f, g} : Finset I) := by rw [← fgeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun h => h ▸ zf) (fun h => h ▸ zg)
  have zg₀ : V.valuation (z g₀) < a := by
    have h : g₀ ∈ ({f, g} : Finset I) := by rw [← fgeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun h => h ▸ zf) (fun h => h ▸ zg)
  have wf₀ : V.valuation (w f₀) ≤ b := (box_mem.mp hf₀).2
  have wg₀ : V.valuation (w g₀) ≤ b := (box_mem.mp hg₀).2
  have top_f₀g₀ : ∀ s ∈ S, s ≠ f₀ → s ≠ g₀ → V.valuation (z s) = a := by
    intro s hs sf' sg'
    apply top_S s hs
    · intro h; subst s; have : f ∈ ({f₀, g₀} : Finset I) := by rw [fgeq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim sf' sg'
    · intro h; subst s; have : g ∈ ({f₀, g₀} : Finset I) := by rw [fgeq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim sf' sg'
  -- Relabel s₁, s₂ so that p = s₁
  have relabel : ∃ a₁ a₂ : I, a₁ ≠ a₂ ∧ ({a₁, a₂} : Finset I) = {s₁, s₂} ∧
      a₁ = p ∧ a₁ ∈ S₁ ∧ a₂ ∈ S₁ ∧ a₁ ∈ S ∧ a₂ ∈ S ∧
      V.valuation (z a₁) = a ∧ V.valuation (z a₂) = a ∧
      a₁ ≠ f₀ ∧ a₂ ≠ f₀ ∧ a₁ ≠ g₀ ∧ a₂ ≠ g₀ ∧
      V.valuation (z a₁ - z a₂) = a ∧
      V.valuation (m μ a₁ * z a₁ + m μ a₂ * z a₂) < a ∧
      V.valuation (u a₁ a₂) = H' ∧ V.valuation (u a₁ f₀) = H' ∧
      V.valuation (w a₁ - w a₂) ≤ δ ∧ V.valuation (w a₁ - w f₀) ≤ δ ∧
      δ < V.valuation (w a₁ - w g₀) := by
    have hp_in : p ∈ ({s₁, s₂} : Finset I) := by rw [← eq1]; exact hp1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    have qr_eq : ∀ a₂, a₂ ≠ p → a₂ ∈ ({s₁, s₂} : Finset I) →
        ({q, r} : Finset I) = {a₂, f₀} := by
      intro a₂ ha₂p ha₂mem
      have : ({p, q, r} : Finset I) = {p, a₂, f₀} := by
        rw [pqr_eq]
        rcases hp_in with hp_eq | hp_eq <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha₂mem
        · rcases ha₂mem with h' | h'
          · exact (ha₂p (h'.trans hp_eq.symm)).elim
          · rw [hp_eq, h']
        · rcases ha₂mem with h' | h'
          · rw [hp_eq, h']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm
          · exact (ha₂p (h'.trans hp_eq.symm)).elim
      ext t
      have ht := Finset.ext_iff.mp this t
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      constructor
      · intro h; rcases ht.mp (Or.inr h) with rfl | h'
        · rcases h with rfl | rfl
          · exact (pq rfl).elim
          · exact (rp rfl).elim
        · exact h'
      · intro h; rcases ht.mpr (Or.inr h) with rfl | h'
        · rcases h with rfl | rfl
          · exact (ha₂p rfl).elim
          · exact (zf₀.ne zp).elim
        · exact h'
    rcases hp_in with hp_eq | hp_eq
    · have hqr := qr_eq s₂ (hp_eq ▸ ss.symm) (by simp)
      have ha₂f₀ : s₂ ≠ f₀ := fun h => zf₀.ne (h ▸ zs₂)
      have ha₂g₀ : s₂ ≠ g₀ := fun h => zg₀.ne (h ▸ zs₂)
      have ha₁f₀ : s₁ ≠ f₀ := fun h => zf₀.ne (h ▸ zs₁)
      have ha₁g₀ : s₁ ≠ g₀ := fun h => zg₀.ne (h ▸ zs₁)
      have hu12 : V.valuation (u s₁ s₂) = H' := by
        have h : s₂ ∈ ({q, r} : Finset I) := by rw [hqr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim (fun h' => by rw [← hp_eq, h']) (fun h' => by rw [← hp_eq, h']; exact upr)
      have hu1f : V.valuation (u s₁ f₀) = H' := by
        have h : f₀ ∈ ({q, r} : Finset I) := by rw [hqr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim (fun h' => by rw [← hp_eq, h']) (fun h' => by rw [← hp_eq, h']; exact upr)
      have hw12 : V.valuation (w s₁ - w s₂) ≤ δ := by
        have h : s₂ ∈ ({q, r} : Finset I) := by rw [hqr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim (fun h' => by rw [← hp_eq, h']; exact wpq.le) (fun h' => by rw [← hp_eq, h']; exact wpr.le)
      exact ⟨s₁, s₂, ss, rfl, hp_eq.symm, hp_eq ▸ hp1, by rw [eq1]; simp, hs₁, hs₂, zs₁, zs₂,
        ha₁f₀, ha₂f₀, ha₁g₀, ha₂g₀, zs₁s₂, zpair, hu12, hu1f, hw12, hp_eq ▸ wpf₀, hp_eq ▸ wpg₀⟩
    · have hqr := qr_eq s₁ (hp_eq ▸ ss) (by simp)
      have ha₂f₀ : s₁ ≠ f₀ := fun h => zf₀.ne (h ▸ zs₁)
      have ha₂g₀ : s₁ ≠ g₀ := fun h => zg₀.ne (h ▸ zs₁)
      have ha₁f₀ : s₂ ≠ f₀ := fun h => zf₀.ne (h ▸ zs₂)
      have ha₁g₀ : s₂ ≠ g₀ := fun h => zg₀.ne (h ▸ zs₂)
      have hu12 : V.valuation (u s₂ s₁) = H' := by
        have h : s₁ ∈ ({q, r} : Finset I) := by rw [hqr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim (fun h' => by rw [← hp_eq, h']) (fun h' => by rw [← hp_eq, h']; exact upr)
      have hu1f : V.valuation (u s₂ f₀) = H' := by
        have h : f₀ ∈ ({q, r} : Finset I) := by rw [hqr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim (fun h' => by rw [← hp_eq, h']) (fun h' => by rw [← hp_eq, h']; exact upr)
      have hw12 : V.valuation (w s₂ - w s₁) ≤ δ := by
        have h : s₁ ∈ ({q, r} : Finset I) := by rw [hqr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim (fun h' => by rw [← hp_eq, h']; exact wpq.le) (fun h' => by rw [← hp_eq, h']; exact wpr.le)
      exact ⟨s₂, s₁, ss.symm, Finset.pair_comm s₂ s₁, hp_eq.symm, hp_eq ▸ hp1, by rw [eq1]; simp, hs₂, hs₁, zs₂, zs₁,
        ha₁f₀, ha₂f₀, ha₁g₀, ha₂g₀, (V.valuation.map_sub_swap ..).trans zs₁s₂,
        by rwa [add_comm], hu12, hu1f, hw12, hp_eq ▸ wpf₀, hp_eq ▸ wpg₀⟩
  obtain ⟨a₁, a₂, a12, aeq, _, ha1_1, ha2_1, ha1_S, ha2_S, za1, za2, a1f, a2f, a1g, a2g,
    za1a2, zpair_a, ua1a2, ua1f, wa1a2, wa1f, wa1g⟩ := relabel
  have z_a1f : V.valuation (z a₁ - z f₀) = a :=
    (V.valuation.map_sub_eq_of_lt_left (zf₀.trans_eq za1.symm)).trans za1
  have z_a2f : V.valuation (z a₂ - z f₀) = a :=
    (V.valuation.map_sub_eq_of_lt_left (zf₀.trans_eq za2.symm)).trans za2
  have z_a1g : V.valuation (z a₁ - z g₀) = a :=
    (V.valuation.map_sub_eq_of_lt_left (zg₀.trans_eq za1.symm)).trans za1
  have z_a2g : V.valuation (z a₂ - z g₀) = a :=
    (V.valuation.map_sub_eq_of_lt_left (zg₀.trans_eq za2.symm)).trans za2
  have wa2g : V.valuation (w a₂ - w g₀) = V.valuation (w a₁ - w g₀) := by
    rw [show w a₂ - w g₀ = (w a₁ - w g₀) - (w a₁ - w a₂) by ring]
    exact V.valuation.map_sub_eq_of_lt_left (wa1a2.trans_lt wa1g)
  have wfg₀ : V.valuation (w f₀ - w g₀) = V.valuation (w a₁ - w g₀) := by
    rw [show w f₀ - w g₀ = (w a₁ - w g₀) - (w a₁ - w f₀) by ring]
    exact V.valuation.map_sub_eq_of_lt_left (wa1f.trans_lt wa1g)
  have u_g_lt {x : I} (zx : V.valuation (z x - z g₀) = a)
      (wx : V.valuation (w x - w g₀) = V.valuation (w a₁ - w g₀)) (xg : x ≠ g₀) :
      V.valuation (u x g₀) < H' := by
    have m := Cancellation.metric H.E V xg
    rw [zx, wx] at m
    by_contra! le
    have hlt : H' ^ 2 * (a * δ) < V.valuation (u x g₀) ^ 2 * (a * V.valuation (w a₁ - w g₀)) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (pow_le_pow_left₀ zero_le le 2)
        (mul_lt_mul_of_pos_left wa1g H.ap) (mul_nonneg H.ap.le δpos.le) (pow_pos (Hpos.trans_le le) 2)
    rw [mul_assoc] at m
    rw [m, show H' ^ 2 * (a * δ) = (H' ^ 2 * a) * (H' ^ 2 * a)⁻¹ from (mul_assoc ..).symm,
      mul_inv_cancel₀ (mul_pos (pow_pos Hpos 2) H.ap).ne'] at hlt
    exact lt_irrefl _ hlt
  have ua1g_lt : V.valuation (u a₁ g₀) < H' := u_g_lt z_a1g rfl a1g
  have ua2g_lt : V.valuation (u a₂ g₀) < H' := u_g_lt z_a2g wa2g a2g
  have ua2g_eq : V.valuation (u a₂ g₀) = V.valuation (u a₁ g₀) := by
    have m1 := Cancellation.metric H.E V a1g
    have m2 := Cancellation.metric H.E V a2g
    rw [z_a1g, mul_assoc] at m1; rw [z_a2g, wa2g, mul_assoc] at m2
    have e : V.valuation (u a₂ g₀) ^ 2 = V.valuation (u a₁ g₀) ^ 2 :=
      mul_right_cancel₀ (mul_pos H.ap (δpos.trans wa1g)).ne' (m2.trans m1.symm)
    exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp e
  have fg_a1_small {x : I} (hx : V.valuation (u x g₀) < H') (zx : V.valuation (z x - z g₀) = a) :
      V.valuation (force u z x g₀) < H' ^ 3 * a := by
    rw [force, map_mul, map_pow, zx]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx zero_le (by decide : 3 ≠ 0)) H.ap
  have hS_other : ∀ t, t ≠ a₁ → t ≠ a₂ → t ≠ f₀ →
      t = g₀ ∨ t ∉ S := by
    intro t t1 t2 tf'
    by_cases tS : t ∈ S
    · left
      rw [S_eq] at tS; simp only [Finset.mem_insert, Finset.mem_singleton] at tS
      have t_in : t ∈ ({a₁, a₂, f₀, g₀} : Finset I) := by
        rcases tS with ht | ht | ht | ht
        · have h : t ∈ ({a₁, a₂} : Finset I) := by rw [aeq, ht]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h1 | h2
          · exact .inl h1
          · exact .inr (.inl h2)
        · have h : t ∈ ({a₁, a₂} : Finset I) := by rw [aeq, ht]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h1 | h2
          · exact .inl h1
          · exact .inr (.inl h2)
        · have h : t ∈ ({f₀, g₀} : Finset I) := by rw [fgeq, ht]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h1 | h2
          · exact .inr (.inr (.inl h1))
          · exact .inr (.inr (.inr h2))
        · have h : t ∈ ({f₀, g₀} : Finset I) := by rw [fgeq, ht]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h1 | h2
          · exact .inr (.inr (.inl h1))
          · exact .inr (.inr (.inr h2))
      simp only [Finset.mem_insert, Finset.mem_singleton] at t_in
      rcases t_in with rfl | rfl | rfl | rfl
      · exact (t1 rfl).elim
      · exact (t2 rfl).elim
      · exact (tf' rfl).elim
      · rfl
    · exact .inr tS
  have ua2f_eq : V.valuation (u a₂ f₀) = H' := by
    apply (H_best ha2_1 hf₀ a2f).antisymm
    by_contra! hlt
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have eq2 := L.row a₂
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₁)] at eq2
    have sm : V.valuation (∑ t ∈ Finset.univ.erase a₁, m μ t * force u z a₂ t) < H' ^ 3 * a := by
      apply smallSum (H.ap.trans peak_gt)
      intro t ht
      rw [map_mul, mval H.hv H.hm, one_mul]
      have t1 : t ≠ a₁ := (Finset.mem_erase.mp ht).1
      by_cases t2 : t = a₂
      · subst t; simp [force, H.ap.trans peak_gt]
      by_cases tf' : t = f₀
      · subst t
        rw [force, map_mul, map_pow, z_a2f]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.ap
      rcases hS_other t t1 t2 tf' with rfl | tout
      · exact fg_a1_small ua2g_lt z_a2g
      · exact (H.outside_small G za2 tout).1.trans peak_gt
    have lhs : V.valuation (z a₂ - ∑ t ∈ Finset.univ.erase a₁, m μ t * force u z a₂ t) < H' ^ 3 * a :=
      V.valuation.map_sub_lt (za2.trans_lt peak_gt) sm
    rw [show z a₂ - ∑ t ∈ Finset.univ.erase a₁, m μ t * force u z a₂ t =
        m μ a₁ * force u z a₂ a₁ by linear_combination -eq2,
      map_mul, mval H.hv H.hm, one_mul, force, map_mul, map_pow,
      H.E.symm a₂ a₁, ua1a2, (V.valuation.map_sub_swap ..).trans za1a2] at lhs
    exact lt_irrefl _ lhs
  have mass_W := triple_mass_rule H.E H.hm H.hv H.ap Hpos a12 a1f a2f ua1a2 ua1f ua2f_eq
    za1a2 z_a1f z_a2f (triple_scalar_small H.hm H.hv H.ap za1a2 zf₀ zpair_a)
    (triple_force_cancel H.E H.hm H.hv H.ap Hpos a12 a1f a2f (za1.trans_lt peak_gt)
      fun t t1 t2 tf' => (hS_other t t1 t2 tf').elim
        (fun h => h ▸ fg_a1_small ua1g_lt z_a1g)
        (fun tout => (H.outside_small G za1 tout).1.trans peak_gt))
    (triple_force_cancel H.E H.hm H.hv H.ap Hpos a12.symm a2f a1f (za2.trans_lt peak_gt)
      fun t t2 t1 tf' => (hS_other t t1 t2 tf').elim
        (fun h => h ▸ fg_a1_small ua2g_lt z_a2g)
        (fun tout => (H.outside_small G za2 tout).1.trans peak_gt))
  obtain ⟨ma1, ma2, mf₀, hμ, hf5⟩ := mass_W
  have mg₀ : mass μ g₀ = 1 := ordinary μ fun h => f₀_ne_g₀ (hf5.trans h.symm)
  have me₁ : mass μ e₁ = 1 := ordinary μ fun h => out₁ (hf5.trans h.symm ▸ hf₀)
  have me₂ : mass μ e₂ = 1 := ordinary μ fun h => out₂ (hf5.trans h.symm ▸ hf₀)
  have f_beats_s : V.valuation (force u z g₀ a₁) < V.valuation (force u z g₀ f₀) := by
    have zgf_lt : V.valuation (z g₀ - z f₀) < a := V.valuation.map_sub_lt zg₀ zf₀
    have wg1_eq : V.valuation (w g₀ - w a₁) = V.valuation (w a₁ - w g₀) := V.valuation.map_sub_swap ..
    have wgf_eq : V.valuation (w g₀ - w f₀) = V.valuation (w a₁ - w g₀) :=
      (V.valuation.map_sub_swap ..).trans wfg₀
    have zga1 : V.valuation (z g₀ - z a₁) = a := (V.valuation.map_sub_swap ..).trans z_a1g
    have sq1 := force_sq_val (V := V) H.E a1g.symm
    have sq2 := force_sq_val (V := V) H.E f₀_ne_g₀.symm
    rw [zga1, wg1_eq] at sq1
    rw [wgf_eq] at sq2
    have fp : 0 < V.valuation (force u z g₀ a₁) := by
      by_contra hz
      have z0 : V.valuation (force u z g₀ a₁) = 0 := le_antisymm (le_of_not_gt hz) zero_le
      rw [z0, zero_pow (by decide : 2 ≠ 0), zero_mul] at sq1; exact zero_ne_one sq1
    have hlt : V.valuation (force u z g₀ a₁) ^ 2 < V.valuation (force u z g₀ f₀) ^ 2 := by
      by_contra! le'
      have dlt := mul_lt_mul_of_pos_right zgf_lt (pow_pos (δpos.trans wa1g) 3)
      have := mul_lt_mul_of_pos_left dlt (pow_pos fp 2)
      rw [sq1] at this
      exact this.not_ge (by rw [← sq2]; exact mul_le_mul_of_nonneg_right le' zero_le)
    by_contra! le
    exact (pow_le_pow_left₀ zero_le le 2).not_gt hlt
  have f_beats_a2 : V.valuation (force u z g₀ a₂) < V.valuation (force u z g₀ f₀) := by
    have : V.valuation (force u z g₀ a₂) = V.valuation (force u z g₀ a₁) := by
      rw [force_flip H.E V a₂ g₀, force_flip H.E V a₁ g₀,
        force, map_mul, map_pow, force, map_mul, map_pow, ua2g_eq, z_a2g, z_a1g]
    rwa [this]
  have f_small_or_outer : V.valuation (force u z g₀ f₀) < a ∨
      ∃ e ∈ ({e₁, e₂} : Finset I), a ≤ V.valuation (force u z g₀ e) ∧
        V.valuation (force u z g₀ f₀) ≤ V.valuation (force u z g₀ e) := by
    by_cases small : V.valuation (force u z g₀ f₀) < a
    · exact .inl small
    right
    have high : a ≤ V.valuation (force u z g₀ f₀) := le_of_not_gt small
    by_contra! no_e
    have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
    have eqg := L.row g₀
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f₀)] at eqg
    have sm : V.valuation (∑ t ∈ Finset.univ.erase f₀, m μ t * force u z g₀ t) <
        V.valuation (force u z g₀ f₀) := by
      apply smallSum (H.ap.trans_le high)
      intro t ht
      rw [map_mul, mval H.hv H.hm, one_mul]
      have tf' : t ≠ f₀ := (Finset.mem_erase.mp ht).1
      by_cases tg' : t = g₀
      · rw [tg', force, sub_self, mul_zero, map_zero]; exact H.ap.trans_le high
      by_cases t1 : t = a₁
      · subst t; exact f_beats_s
      by_cases t2 : t = a₂
      · subst t; exact f_beats_a2
      have tout : t ∉ S := (hS_other t t1 t2 tf').resolve_left tg'
      have tmem : t ∈ Sᶜ := Finset.mem_compl.mpr tout
      rw [pair] at tmem
      by_cases hte : a ≤ V.valuation (force u z g₀ t)
      · exact no_e t tmem hte
      · exact (lt_of_not_ge hte).trans_le high
    have lhs : V.valuation (z g₀ - ∑ t ∈ Finset.univ.erase f₀, m μ t * force u z g₀ t) <
        V.valuation (force u z g₀ f₀) :=
      V.valuation.map_sub_lt (zg₀.trans_le high) sm
    rw [show z g₀ - ∑ t ∈ Finset.univ.erase f₀, m μ t * force u z g₀ t =
        m μ f₀ * force u z g₀ f₀ by linear_combination -eqg,
      map_mul, mval H.hv H.hm, one_mul] at lhs
    exact lt_irrefl _ lhs
  rcases f_small_or_outer with fsmall | ⟨e, he, hge_a, hge_f⟩
  · -- V(u a₁ g₀) < 1 and V(u a₂ g₀) < 1, apply Midpoint.no_midpoint to {a₁, a₂, f₀}
    have ua1g_lt1 : V.valuation (u a₁ g₀) < 1 := by
      have h := f_beats_s.trans fsmall
      rw [force_flip H.E V a₁ g₀, force, map_mul, map_pow, z_a1g] at h
      by_contra! ge
      exact h.not_ge (le_mul_of_one_le_left zero_le (one_le_pow₀ ge))
    have ua2g_lt1 : V.valuation (u a₂ g₀) < 1 := ua2g_eq.trans_lt ua1g_lt1
    have wcorner : V.valuation (w a₁) = b ∨ V.valuation (w a₂) = b := by
      have hi₀_mem : i₀ ∈ ({a₁, a₂} : Finset I) := by rw [aeq, ← eq1]; exact hi₀_1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_mem
      exact hi₀_mem.elim (fun h => .inl (h ▸ hi₀_w)) (fun h => .inr (h ▸ hi₀_w))
    have mid_kill {b₁ b₂ : I} (b12 : b₁ ≠ b₂) (b1f : b₁ ≠ f₀) (b2f : b₂ ≠ f₀)
        (hb1_w : V.valuation (w b₁) = b) (hb1_z : V.valuation (z b₁) = a)
        (hb2_z : V.valuation (z b₂) = a)
        (mb1 : mass μ b₁ = 1) (mb2 : mass μ b₂ = 1)
        (ub12 : V.valuation (u b₁ b₂) = H') (ub1f : V.valuation (u b₁ f₀) = H')
        (ub2f : V.valuation (u b₂ f₀) = H')
        (zb12 : V.valuation (z b₁ - z b₂) = a)
        (zb1f : V.valuation (z b₁ - z f₀) = a)
        (zb2f : V.valuation (z b₂ - z f₀) = a)
        (zbpair : V.valuation (m μ b₁ * z b₁ + m μ b₂ * z b₂) < a)
        (b_other : ∀ t, t ≠ b₁ → t ≠ b₂ → t ≠ f₀ → t = g₀ ∨ t ∉ S)
        (ub1g : V.valuation (u b₁ g₀) < 1) (ub2g : V.valuation (u b₂ g₀) < 1)
        (zb1g : V.valuation (z b₁ - z g₀) = a) (zb2g : V.valuation (z b₂ - z g₀) = a) : False := by
      have low1 : ∀ t, t ≠ b₂ → t ≠ f₀ → V.valuation (force u z b₁ t) < a := by
        intro t t2 tf'
        by_cases t1 : t = b₁
        · subst t; simp [force, H.ap]
        rcases b_other t t1 t2 tf' with rfl | tout
        · rw [force, map_mul, map_pow, zb1g]
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le ub1g (by decide))
        · exact (H.outside_small G hb1_z tout).1
      have low2 : ∀ t, t ≠ b₁ → t ≠ f₀ → V.valuation (force u z b₂ t) < a := by
        intro t t1 tf'
        by_cases t2 : t = b₂
        · subst t; simp [force, H.ap]
        rcases b_other t t1 t2 tf' with rfl | tout
        · rw [force, map_mul, map_pow, zb2g]
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le ub2g (by decide))
        · exact (H.outside_small G hb2_z tout).1
      have wlow1 : ∀ t, t ≠ b₂ → t ≠ f₀ → V.valuation (force u w b₁ t) < b := by
        intro t t2 tf'
        by_cases t1 : t = b₁
        · subst t; simp [force, H.bp]
        rcases b_other t t1 t2 tf' with ht | tout
        · rw [ht]
          have b1g : b₁ ≠ g₀ := fun h => zg₀.ne (h ▸ hb1_z)
          have m' := Cancellation.metric H.E V b1g
          rw [zb1g] at m'
          have : V.valuation (force u w b₁ g₀) < a⁻¹ := by
            apply lt_of_mul_lt_mul_right _ H.ap.le
            rw [inv_mul_cancel₀ H.ap.ne', force, map_mul, map_pow]
            calc
              V.valuation (u b₁ g₀) ^ 3 * V.valuation (w b₁ - w g₀) * a
                  = V.valuation (u b₁ g₀) * (V.valuation (u b₁ g₀) ^ 2 * a * V.valuation (w b₁ - w g₀)) := by
                    rw [pow_succ' (V.valuation (u b₁ g₀)) 2]; ac_rfl
              _ = V.valuation (u b₁ g₀) := by rw [m', mul_one]
              _ < 1 := ub1g
          have ainv_lt_b : a⁻¹ < b := by
            apply lt_of_mul_lt_mul_left _ H.ap.le
            rw [mul_inv_cancel₀ H.ap.ne']; exact H.large
          exact this.trans ainv_lt_b
        · exact (H.outside_small G hb1_z tout).2
      have px : V.valuation (ratioU u b₁ b₂ f₀) = 1 := by
        rw [ratioU, V.valuation.map_div, ub1f, ub12, div_self Hpos.ne']
      have py : V.valuation (ratioU u b₂ b₁ f₀) = 1 := by
        rw [ratioU, V.valuation.map_div, ub2f, H.E.symm b₂ b₁, ub12, div_self Hpos.ne']
      have pu : V.valuation (frac z b₁ b₂ f₀) = 1 := by
        rw [frac, V.valuation.map_div, zb1f, zb12, div_self H.ap.ne']
      have met := frac_metric H.E b12 b1f
      have qu : V.valuation (frac w b₁ b₂ f₀) = 1 := by
        have e := congrArg V.valuation met
        rw [map_mul, map_pow, px, one_pow, one_mul, map_mul, pu, one_mul, map_one] at e; exact e
      have zn : z b₁ - z b₂ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq zb12.symm)
      have wn : w b₁ - w b₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V b12)
      have met' := frac_metric H.E b12.symm b2f
      rw [frac_compl zn, frac_compl wn] at met'
      have e1 := end_low H b12 b2f hb1_z zb12 low1
      rw [ub12, mb2, mf₀] at e1
      have e2 := end_low H b12.symm b1f hb2_z ((V.valuation.map_sub_swap ..).trans zb12) low2
      rw [H.E.symm b₂ b₁, ub12, mb1, mf₀, frac_compl zn] at e2
      have raised : 1 < V.valuation (realK 1 + realK (1 / 4) * ratioU u b₁ b₂ f₀ ^ 3 *
          frac w b₁ b₂ f₀) * H' := by
        have err := two_error H.E.swap H.hm H.hv H.bp b2f wlow1
        have eq := V.valuation.map_sub_eq_of_lt_left (err.trans_eq hb1_w.symm)
        rw [sub_sub_cancel, factored H.E.swap b12, map_mul, hb1_w, mb2, mf₀] at eq
        have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
        have wk := L.work b₁ b₂ b12
        rw [← ub12, ← wk, map_mul, zb12, ← mul_assoc, eq]
        exact H.swap.large
      have sc := triple_scalar_small H.hm H.hv H.ap zb12 zf₀ zbpair
      rw [mb1, mb2] at sc
      exact no_midpoint ⟨H.hv, H_gt1, one_pos, one_pos, by norm_num, px, py, pu, qu, sc, e1, e2, met, met', raised⟩
    rcases wcorner with hw1 | hw2
    · exact mid_kill a12 a1f a2f hw1 za1 za2 ma1 ma2 ua1a2 ua1f ua2f_eq za1a2 z_a1f z_a2f
        zpair_a hS_other ua1g_lt1 ua2g_lt1 z_a1g z_a2g
    · exact mid_kill a12.symm a2f a1f hw2 za2 za1 ma2 ma1
        (by rw [H.E.symm]; exact ua1a2) ua2f_eq ua1f
        ((V.valuation.map_sub_swap ..).trans za1a2) z_a2f z_a1f (by rwa [add_comm])
        (fun t t2 t1 tf' => hS_other t t1 t2 tf') ua2g_lt1 ua1g_lt1 z_a2g z_a1g
  · -- a ≤ V(force u z g₀ e) and V(force u z g₀ f₀) ≤ V(force u z g₀ e), apply outer_triple_unit_absurd
    obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ee
    let B := V.valuation (w e₁)
    have Bpos : 0 < B := H.bp.trans gt₁
    have uge_gt1 : 1 < V.valuation (u g₀ e) := by
      have wg_e : V.valuation (w g₀ - w e) = B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact V.valuation.map_sub_eq_of_lt_right (wg₀.trans_lt gt₁)
        · exact (V.valuation.map_sub_eq_of_lt_right (wg₀.trans_lt (gt₁.trans_eq weq))).trans weq.symm
      have g0_ne_e : g₀ ≠ e := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he1 | he2
        · exact out₁ (he1 ▸ h ▸ hg₀)
        · exact out₂ (he2 ▸ h ▸ hg₀)
      have m := Cancellation.metric H.E V g0_ne_e
      rw [wg_e] at m
      have aB : 1 < a * B := H.large.trans (mul_lt_mul_of_pos_left gt₁ H.ap)
      have hge' : a * B ≤ V.valuation (u g₀ e) := by
        have := mul_le_mul_of_nonneg_right hge_a Bpos.le
        rw [force, map_mul, map_pow,
          show V.valuation (u g₀ e) ^ 3 * V.valuation (z g₀ - z e) * B =
            V.valuation (u g₀ e) * (V.valuation (u g₀ e) ^ 2 * V.valuation (z g₀ - z e) * B) by
              rw [pow_succ' (V.valuation (u g₀ e)) 2]; ac_rfl,
          m, mul_one] at this
        exact this
      exact aB.trans_le hge'
    have he_cases : e = e₁ ∨ e = e₂ := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using he
    rcases he_cases with he1 | he2
    · rw [he1] at uge_gt1 hge_f
      exact outer_triple_unit_absurd H G pair ee hg₀ hf₀ f₀_ne_g₀ me₁ me₂ mg₀
        zf₀ zg₀ wg₀ wf₀ uge_gt1 hge_f (fun s hs sf' sg' => top_f₀g₀ s hs sf' sg')
    · rw [he2] at uge_gt1 hge_f
      have pair' : Sᶜ = {e₂, e₁} := pair.trans (Finset.pair_comm e₁ e₂)
      exact outer_triple_unit_absurd H G pair' ee.symm hg₀ hf₀ f₀_ne_g₀ me₂ me₁ mg₀
        zf₀ zg₀ wg₀ wf₀ uge_gt1 hge_f (fun s hs sf' sg' => top_f₀g₀ s hs sf' sg')

theorem scale_alternatives_singleton_low (H : Window μ c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    (Global V z a ∧ Global V w b) ∨
    ((box V z w a b).card = 4 ∧
      ((Global V z a ∧ (Above V w b).card = 2 ∧
          ∃ l ∈ box V z w a b, V.valuation (z l) < a ∧
            ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a) ∨
       (Global V w b ∧ (Above V z a).card = 2 ∧
          ∃ l ∈ box V z w a b, V.valuation (w l) < b ∧
            ∀ s ∈ box V z w a b, s ≠ l → V.valuation (w s) = b))) := by
  have single_of {z' w' : Point} {a' b' : V.ValueGroup}
      (H' : Window μ c u z' w' V a' b') (G : Global V z' a')
      (n : (box V z' w' a' b').card = 4)
      (ex : ∃ i ∈ box V z' w' a' b', V.valuation (z' i) < a') :
      ∃ l ∈ box V z' w' a' b', V.valuation (z' l) < a' ∧
        ∀ s ∈ box V z' w' a' b', s ≠ l → V.valuation (z' s) = a' := by
    let S := box V z' w' a' b'
    let S₀ := S.filter fun s => V.valuation (z' s) < a'
    let S₁ := S.filter fun s => V.valuation (z' s) = a'
    have disj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun s hs₀ hs₁ =>
      (Finset.mem_filter.mp hs₀).2.ne (Finset.mem_filter.mp hs₁).2
    have hunion : S₀ ∪ S₁ = S := by
      ext s; simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun h => (G s).lt_or_eq.elim (fun lt => .inl ⟨h, lt⟩) (fun eq => .inr ⟨h, eq⟩)⟩
    have c1 : S₀.card + S₁.card = 4 := by rw [← Finset.card_union_of_disjoint disj, hunion, n]
    have c0_pos : 1 ≤ S₀.card := by
      obtain ⟨i, hi, lt⟩ := ex
      exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, lt⟩⟩
    have c1_ge2 : 2 ≤ S₁.card := by
      by_contra! le1
      have : S₁.card ≤ 1 := by omega
      obtain ⟨k, hk⟩ := H'.corner
      have hk1 : k ∈ S₁ := Finset.mem_filter.mpr ⟨corner_in hk, (corner_iff.mp hk).1⟩
      have sm : V.valuation (∑ t ∈ Finset.univ.erase k, m μ t * z' t) < a' := by
        apply smallSum H'.ap
        intro t ht
        rw [map_mul, mval H'.hv H'.hm, one_mul]
        have tk : t ≠ k := (Finset.mem_erase.mp ht).1
        by_cases tS : t ∈ S
        · apply (G t).lt_of_ne
          intro heq
          exact tk (Finset.card_le_one.mp this t (Finset.mem_filter.mpr ⟨tS, heq⟩) k hk1)
        · have gt : b' < V.valuation (w' t) := lt_of_not_ge fun le => tS (box_mem.mpr ⟨G t, le⟩)
          exact H'.swap.cross_cap gt
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), H'.E.left.1, zero_sub,
        V.valuation.map_neg, map_mul, mval H'.hv H'.hm, one_mul, (corner_iff.mp hk).1] at sm
      exact lt_irrefl _ sm
    have c0_eq : S₀.card = 1 := by
      by_contra hne
      have two : S₀.card = 2 := by omega
      exact no_two_low_box H' G n two
    obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp c0_eq
    have hl0 : l ∈ S₀ := by rw [hl_eq]; simp
    refine ⟨l, (Finset.mem_filter.mp hl0).1, (Finset.mem_filter.mp hl0).2, fun s hs sl => ?_⟩
    apply (G s).eq_of_not_lt
    intro lt
    have : s ∈ S₀ := Finset.mem_filter.mpr ⟨hs, lt⟩
    rw [hl_eq, Finset.mem_singleton] at this
    exact sl this
  rcases scale_alternatives_refined H hc strict with h | ⟨n, ⟨gz, cw, ex⟩ | ⟨gw, cz, ex⟩⟩
  · exact .inl h
  · exact .inr ⟨n, .inl ⟨gz, cw, single_of H gz n ex⟩⟩
  · exact .inr ⟨n, .inr ⟨gw, cz, by simpa only [box_swap] using single_of H.swap gw (by rwa [box_swap]) (by simpa [box_swap] using ex)⟩⟩

end
end Six.Radial
#print axioms Six.Radial.no_two_low_box
#print axioms Six.Radial.scale_alternatives_singleton_low

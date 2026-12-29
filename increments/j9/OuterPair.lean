import IsolatedFour
/-! Structure of the remaining non-global four-label box case:
two exterior labels share a strictly larger w-scale B > b, all edges
between the exterior pair and the top-z labels are strictly small,
and when only one box label has small z-valuation, either all edges
in the outer triple satisfy V(u) ≤ 1 or the entire outer triple has
strictly small internal potential energy. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Center

lemma work_bound_at (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (T : Finset I) (z₀ : K)
    (term : ∀ i ∈ T, V.valuation (z i - z₀) *
      V.valuation (∑ j ∈ T, m μ j * force u w i j) < 1) :
    V.valuation (sectionEnergy μ u T T) < 1 := by
  rw [work_sum E T z₀, map_mul, val_two hv, one_mul]
  apply smallSum one_pos
  intro i hi
  rw [map_mul, map_mul, mval hv hm, one_mul]
  exact term i hi

lemma outer_balance (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂) :
    V.valuation (w e₁) = V.valuation (w e₂) ∧
    b < V.valuation (w e₁) ∧
    V.valuation (w e₁ - w e₂) = V.valuation (w e₁) ∧
    V.valuation (z e₁) < a ∧ V.valuation (z e₂) < a := by
  have out₁ : e₁ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have gt₁ : b < V.valuation (w e₁) := lt_of_not_ge fun le => out₁ (box_mem.mpr ⟨G _, le⟩)
  have gt₂ : b < V.valuation (w e₂) := lt_of_not_ge fun le => out₂ (box_mem.mpr ⟨G _, le⟩)
  have box_le : V.valuation (∑ s ∈ box V z w a b, m μ s * w s) ≤ b := by
    apply V.valuation.map_sum_le
    intro s hs
    rw [map_mul, mval H.hv H.hm, one_mul]
    exact (box_mem.mp hs).2
  have sum_eq : m μ e₁ * w e₁ + m μ e₂ * w e₂ = -(∑ s ∈ box V z w a b, m μ s * w s) := by
    have e := Finset.sum_add_sum_compl (box V z w a b) (fun s => m μ s * w s)
    rw [pair, Finset.sum_pair ne, H.E.right.1] at e
    exact eq_neg_of_add_eq_zero_right e
  have pair_lt : V.valuation (m μ e₁ * w e₁ + m μ e₂ * w e₂) < V.valuation (w e₁) := by
    rw [sum_eq, V.valuation.map_neg]
    exact box_le.trans_lt gt₁
  have p₁ : V.valuation (m μ e₁ * w e₁) = V.valuation (w e₁) := by
    rw [map_mul, mval H.hv H.hm, one_mul]
  have eq : V.valuation (w e₁) = V.valuation (w e₂) := by
    have h := V.valuation.map_sub_eq_of_lt_right (pair_lt.trans_eq p₁.symm)
    rw [add_sub_cancel_left, p₁, map_mul, mval H.hv H.hm, one_mul] at h
    exact h.symm
  have unit := mass_unit (S := {e₁, e₂}) H.hm H.hv (by simp)
  rw [Finset.sum_pair ne] at unit
  have pv : V.valuation ((m μ e₁ + m μ e₂) * w e₁) = V.valuation (w e₁) := by
    rw [map_mul, unit, one_mul]
  have gap : V.valuation (w e₁ - w e₂) = V.valuation (w e₁) := by
    have h := V.valuation.map_sub_eq_of_lt_left (pair_lt.trans_eq pv.symm)
    rw [pv, show (m μ e₁ + m μ e₂) * w e₁ - (m μ e₁ * w e₁ + m μ e₂ * w e₂) =
        m μ e₂ * (w e₁ - w e₂) by ring, map_mul, mval H.hv H.hm, one_mul] at h
    exact h
  exact ⟨eq, gt₁, gap, H.swap.cross_cap gt₁, H.swap.cross_cap gt₂⟩

lemma outer_to_top (H : Window μ c u z w V a b) (G : Global V z a)
    {e s : I} (he : e ∉ box V z w a b) (hs : V.valuation (z s) = a) :
    V.valuation (z s - z e) = a ∧
    V.valuation (w s - w e) = V.valuation (w e) ∧
    V.valuation (u s e) < 1 ∧
    V.valuation (force u w e s) < b ∧
    V.valuation (force u z e s) < (V.valuation (w e))⁻¹ := by
  have gt : b < V.valuation (w e) := lt_of_not_ge fun le => he (box_mem.mpr ⟨G _, le⟩)
  have ze : V.valuation (z e) < a := H.swap.cross_cap gt
  have ws : V.valuation (w s) ≤ b := H.swap.cap hs
  have dz : V.valuation (z s - z e) = a :=
    (V.valuation.map_sub_eq_of_lt_left (ze.trans_eq hs.symm)).trans hs
  have dw : V.valuation (w s - w e) = V.valuation (w e) :=
    V.valuation.map_sub_eq_of_lt_right (ws.trans_lt gt)
  have su : V.valuation (u s e) < 1 := small_inv H dz.ge (gt.le.trans_eq dw.symm)
  have dz' : V.valuation (z e - z s) = a := (V.valuation.map_sub_swap ..).trans dz
  have dw' : V.valuation (w e - w s) = V.valuation (w e) := (V.valuation.map_sub_swap ..).trans dw
  have fw : V.valuation (force u w e s) < b := by
    have h := (H.outside_small G hs he).2
    rw [force_flip H.E.swap V s e]
    exact h
  have fz : V.valuation (force u z e s) < (V.valuation (w e))⁻¹ := by
    have Bpos : 0 < V.valuation (w e) := H.bp.trans gt
    have ne : e ≠ s := gap_ne H.ap dz'
    have me := metric H.E V ne
    rw [dz', dw', mul_assoc] at me
    have usmall : V.valuation (u e s) < 1 := by rwa [H.E.symm]
    have up : 0 < V.valuation (u e s) :=
      pos_of_ne_zero fun hz => by rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at me; exact zero_ne_one me
    have u3 : V.valuation (u e s) ^ 3 < V.valuation (u e s) ^ 2 := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos up 2) usmall
    apply lt_of_mul_lt_mul_right _ Bpos.le
    rw [inv_mul_cancel₀ Bpos.ne', force, map_mul, map_pow, dz']
    calc
      V.valuation (u e s) ^ 3 * a * V.valuation (w e)
          < V.valuation (u e s) ^ 2 * a * V.valuation (w e) := by
            rw [mul_assoc, mul_assoc]
            exact mul_lt_mul_of_pos_right u3 (mul_pos H.ap Bpos)
      _ = 1 := by rw [mul_assoc]; exact me
  exact ⟨dz, dw, su, fw, fz⟩

theorem singleton_low_triple_vanishes (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a) :
    (V.valuation (u e₁ e₂) ≤ 1 ∧ V.valuation (u e₁ l) ≤ 1 ∧ V.valuation (u e₂ l) ≤ 1) ∨
    (V.valuation (u e₁ l) = V.valuation (u e₂ l) ∧
      V.valuation (u e₁ e₂) = V.valuation (u e₁ l) ∧
      1 < V.valuation (u e₁ l) ∧
      V.valuation (sectionEnergy μ u {e₁, e₂, l} {e₁, e₂, l}) < 1) := by
  let T : Finset I := {e₁, e₂, l}
  have out₁ : e₁ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun e => out₁ (e ▸ hl)
  have e₂l : e₂ ≠ l := fun e => out₂ (e ▸ hl)
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have wl : V.valuation (w l) ≤ b := (box_mem.mp hl).2
  have g₁l : V.valuation (w e₁ - w l) = B := V.valuation.map_sub_eq_of_lt_left (wl.trans_lt gt₁)
  have g₂l : V.valuation (w e₂ - w l) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wl.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have away {e s : I} (he : e ∈ ({e₁, e₂} : Finset I)) (hs : s ∉ T) :
      V.valuation (force u w e s) < b := by
    have s_in : s ∈ box V z w a b := Finset.notMem_compl.mp (by
      rw [pair]; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => hs (by simp only [T, Finset.mem_insert, Finset.mem_singleton]; tauto))
    have sl : s ≠ l := fun h => hs (by simp [T, h])
    have e_out : e ∉ box V z w a b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact he.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
    exact (outer_to_top H G e_out (full s s_in sl)).2.2.2.1
  let d := max (V.valuation (u e₁ e₂)) (max (V.valuation (u e₁ l)) (V.valuation (u e₂ l)))
  by_cases small : d ≤ 1
  · exact .inl ⟨(le_max_left ..).trans small,
      ((le_max_left ..).trans (le_max_right ..)).trans small,
      ((le_max_right ..).trans (le_max_right ..)).trans small⟩
  right
  have dgt : 1 < d := lt_of_not_ge small
  have peak : B < d ^ 3 * B := lt_mul_of_one_lt_left Bpos (one_lt_pow₀ dgt (by decide))
  have pair_step {e p q : I} (he : e ∈ ({e₁, e₂} : Finset I))
      (heq : T = {e, p, q}) (ep : e ≠ p) (eq : e ≠ q) (pq : p ≠ q)
      (wp : V.valuation (w e - w p) = B) (wq : V.valuation (w e - w q) = B)
      (we : V.valuation (w e) = B) (hp : V.valuation (u e p) = d) :
      V.valuation (u e q) = d := by
    have fpeak : V.valuation (force u w e p) = d ^ 3 * B := by
      rw [force, map_mul, map_pow, wp, hp]
    have low : ∀ s, s ≠ p → s ≠ q → V.valuation (force u w e s) < V.valuation (force u w e p) := by
      intro s sp sq
      rw [fpeak]
      by_cases se : s = e
      · rw [se, force, sub_self, mul_zero, map_zero]; exact Bpos.trans peak
      have out : s ∉ T := by rw [heq]; simp [se, sp, sq]
      exact (away he out).trans (gt₁.trans peak)
    have res := two_balance H.E.swap H.hv H.hm pq (we.trans_lt (peak.trans_eq fpeak.symm)) rfl low
    have eqf := res.second
    rw [fpeak, force, map_mul, map_pow, wq] at eqf
    exact (pow_left_inj₀ zero_le (zero_le_one.trans dgt.le) (by decide : 3 ≠ 0)).mp
      (mul_right_cancel₀ Bpos.ne' eqf)
  have T₂ : T = {e₂, e₁, l} := by ext s; simp only [T, Finset.mem_insert, Finset.mem_singleton]; tauto
  have T₃ : T = {e₁, l, e₂} := by ext s; simp only [T, Finset.mem_insert, Finset.mem_singleton]; tauto
  have T₄ : T = {e₂, l, e₁} := by ext s; simp only [T, Finset.mem_insert, Finset.mem_singleton]; tauto
  have g₂₁ : V.valuation (w e₂ - w e₁) = B := (V.valuation.map_sub_swap ..).trans wgap
  have h12_or : V.valuation (u e₁ e₂) = d ∨ V.valuation (u e₁ l) = d ∨ V.valuation (u e₂ l) = d := by
    rcases max_choice (V.valuation (u e₁ e₂)) (max (V.valuation (u e₁ l)) (V.valuation (u e₂ l))) with h | h
    · exact .inl h.symm
    · rcases max_choice (V.valuation (u e₁ l)) (V.valuation (u e₂ l)) with h' | h'
      · exact .inr (.inl (h'.symm.trans h.symm))
      · exact .inr (.inr (h'.symm.trans h.symm))
  have ⟨u12, u1l, u2l⟩ : V.valuation (u e₁ e₂) = d ∧ V.valuation (u e₁ l) = d ∧
      V.valuation (u e₂ l) = d := by
    rcases h12_or with h | h | h
    · refine ⟨h, pair_step (by simp) rfl ne e₁l e₂l wgap g₁l rfl h,
        pair_step (by simp) T₂ ne.symm e₂l e₁l g₂₁ g₂l weq.symm
          (by rw [H.E.symm]; exact h)⟩
    · have h12 := pair_step (by simp) T₃ e₁l ne e₂l.symm g₁l wgap rfl h
      exact ⟨h12, h, pair_step (by simp) T₂ ne.symm e₂l e₁l g₂₁ g₂l weq.symm
        (by rw [H.E.symm]; exact h12)⟩
    · have h12 := pair_step (by simp) T₄ e₂l ne.symm e₁l.symm g₂l g₂₁ weq.symm h
      rw [H.E.symm] at h12
      exact ⟨h12, pair_step (by simp) rfl ne e₁l e₂l wgap g₁l rfl h12, h⟩
  have energy : V.valuation (sectionEnergy μ u T T) < 1 := by
    apply work_bound_at H.E H.hm H.hv T (z l)
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht | ht | ht
    · subst t
      have net : V.valuation (∑ j ∈ T, m μ j * force u w e₁ j) ≤ B := by
        rw [eq_sub_of_add_eq (cut_identity H.E.swap T e₁)]
        refine V.valuation.map_sub_le le_rfl (V.valuation.map_sum_le fun s hs => ?_)
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact (away (by simp) (Finset.mem_compl.mp hs)).le.trans gt₁.le
      have me := metric H.E V e₁l
      rw [g₁l, u1l, mul_assoc] at me
      have up : 0 < V.valuation (z e₁ - z l) * B := mul_pos (gap_pos H.E V e₁l) Bpos
      exact (mul_le_mul_of_nonneg_left net zero_le).trans_lt
        ((lt_mul_of_one_lt_left up (one_lt_pow₀ dgt (by decide : 2 ≠ 0))).trans_eq me)
    · subst t
      have net : V.valuation (∑ j ∈ T, m μ j * force u w e₂ j) ≤ B := by
        rw [eq_sub_of_add_eq (cut_identity H.E.swap T e₂)]
        refine V.valuation.map_sub_le weq.symm.le (V.valuation.map_sum_le fun s hs => ?_)
        rw [map_mul, mval H.hv H.hm, one_mul]
        exact (away (by simp) (Finset.mem_compl.mp hs)).le.trans gt₁.le
      have me := metric H.E V e₂l
      rw [g₂l, u2l, mul_assoc] at me
      have up : 0 < V.valuation (z e₂ - z l) * B := mul_pos (gap_pos H.E V e₂l) Bpos
      exact (mul_le_mul_of_nonneg_left net zero_le).trans_lt
        ((lt_mul_of_one_lt_left up (one_lt_pow₀ dgt (by decide : 2 ≠ 0))).trans_eq me)
    · subst t; simp
  exact ⟨u1l.trans u2l.symm, u12.trans u1l.symm, u1l.symm ▸ dgt, energy⟩

end
end Six.Radial
#print axioms Six.Radial.outer_balance
#print axioms Six.Radial.outer_to_top
#print axioms Six.Radial.singleton_low_triple_vanishes

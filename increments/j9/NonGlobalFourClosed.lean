import BoxEnergy
import OuterTriple
/-! Close the entire non-global four-label box branch:
a Window with Global V z a, (box V z w a b).card = 4, (Above V w b).card = 2,
and a unique label l in the box with V(z l) < a is impossible for every μ > 0. -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup} {l : I}

private lemma box_cross_small (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ : I} (pair : (box V z w a b)ᶜ = {e₁, e₂})
    (_hl : l ∈ box V z w a b)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a) :
    V.valuation (sectionEnergy μ u ((box V z w a b).erase l) ({e₁, e₂} : Finset I)) < 1 := by
  let S := box V z w a b
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  apply smallSum one_pos; intro s hs
  apply smallSum one_pos; intro e he
  have hsS := Finset.mem_of_mem_erase hs
  have hsl := (Finset.mem_erase.mp hs).1
  have he_out : e ∉ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    exact he.elim (fun h => h ▸ out₁) (fun h => h ▸ out₂)
  rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
  exact (outer_to_top H G he_out (full s hsS hsl)).2.2.1

private lemma triple_box_split (E : Equations μ c u z w) {S : Finset I} {e₁ e₂ : I}
    (pair : Sᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂) (hl : l ∈ S) :
    let T : Finset I := {e₁, e₂, l}
    sectionEnergy μ u S S + sectionEnergy μ u T T +
      2 * sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I) = realK (2 * c) := by
  intro T
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun h => out₁ (h ▸ hl)
  have e₂l : e₂ ≠ l := fun h => out₂ (h ▸ hl)
  have sym (x y : I) : Cut.pair (m μ) u x y = Cut.pair (m μ) u y x := by
    rw [Cut.pair, Cut.pair, E.symm x y, mul_comm (m μ x)]
  have htot := energy_partition E pair
  have hT_eq : sectionEnergy μ u T T =
      sectionEnergy μ u ({e₁, e₂} : Finset I) ({e₁, e₂} : Finset I) +
      2 * (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) := by
    have hT_ins : T = insert l ({e₁, e₂} : Finset I) := by
      ext t; simp only [T, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
        fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    have hl_not : l ∉ ({e₁, e₂} : Finset I) := by simp [e₁l.symm, e₂l.symm]
    rw [sectionEnergy, hT_ins, Finset.sum_insert hl_not, Finset.sum_insert hl_not]
    simp_rw [Finset.sum_insert hl_not]
    rw [Finset.sum_add_distrib, Finset.sum_pair ne, Finset.sum_pair ne]
    have hll : Cut.pair (m μ) u l l = 0 := by simp [Cut.pair, E.diag]
    rw [hll, zero_add, sym l e₁, sym l e₂, sectionEnergy, Finset.sum_pair ne]
    simp only [Cut.pair]; ring
  have hcr : sectionEnergy μ u S ({e₁, e₂} : Finset I) =
      sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I) +
      (Cut.pair (m μ) u e₁ l + Cut.pair (m μ) u e₂ l) := by
    rw [sectionEnergy, ← Finset.sum_erase_add _ _ hl, Finset.sum_pair ne,
      sym l e₁, sym l e₂, sectionEnergy]
  linear_combination htot + hT_eq - 2 * hcr

theorem no_non_global_four_energy (F : EnergySource μ q)
    (H : Window μ (inertia μ q) u z w V a b) (G : Global V z a)
    (h5 : z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ))
    (n : (box V z w a b).card = 4)
    (_cw : (Above V w b).card = 2)
    (hl : l ∈ box V z w a b)
    (zl : V.valuation (z l) < a)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a) : False := by
  let S := box V z w a b
  obtain ⟨e₁, e₂, ne, pair⟩ := Finset.card_eq_two.mp
    (show Sᶜ.card = 2 by rw [Finset.card_compl, n]; decide)
  have out₁ : e₁ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁l : e₁ ≠ l := fun h => out₁ (h ▸ hl)
  have e₂l : e₂ ≠ l := fun h => out₂ (h ▸ hl)
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  have Bpos : 0 < B := H.bp.trans gt₁
  have wl : V.valuation (w l) ≤ b := (box_mem.mp hl).2
  have g₁l : V.valuation (w e₁ - w l) = B := V.valuation.map_sub_eq_of_lt_left (wl.trans_lt gt₁)
  have g₂l : V.valuation (w e₂ - w l) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wl.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have hcr := box_cross_small H G pair hl full
  have h2c : V.valuation (realK (2 * inertia μ q)) = 1 :=
    const_unit H.hv _ (Complex.ofReal_ne_zero.mpr (by linarith [F.positive]))
  rcases singleton_low_triple_vanishes H G pair ne hl full with
    ⟨u12, u1l, u2l⟩ | ⟨u1l_eq, u12_eq, dgt, hTen⟩
  · -- Disjunct 1: V(u e₁ e₂), V(u e₁ l), V(u e₂ l) ≤ 1
    have hT_le : V.valuation (sectionEnergy μ u ({e₁, e₂, l} : Finset I) ({e₁, e₂, l} : Finset I)) ≤ 1 := by
      let T : Finset I := {e₁, e₂, l}
      apply V.valuation.map_sum_le; intro x hx
      apply V.valuation.map_sum_le; intro y hy
      rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · simp [H.E.diag]
      · exact u12
      · exact u1l
      · rw [H.E.symm]; exact u12
      · simp [H.E.diag]
      · exact u2l
      · rw [H.E.symm]; exact u1l
      · rw [H.E.symm]; exact u2l
      · simp [H.E.diag]
    have hS_le : V.valuation (sectionEnergy μ u S S) ≤ 1 := by
      have hsp := triple_box_split H.E pair ne hl
      rw [show sectionEnergy μ u S S = realK (2 * inertia μ q) -
          (sectionEnergy μ u ({e₁, e₂, l} : Finset I) ({e₁, e₂, l} : Finset I) +
           2 * sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I)) by linear_combination hsp]
      exact V.valuation.map_sub_le h2c.le
        (V.valuation.map_add_le hT_le (by rw [map_mul, val_two H.hv, one_mul]; exact hcr.le))
    obtain ⟨ze1, ze2⟩ := outer_triple_low_z_bound H G pair ne hl full u12 u1l u2l
    have hcase : (V.valuation (z e₁) < b⁻¹ ∧ V.valuation (z e₂) < b⁻¹ ∧ V.valuation (z l) < b⁻¹) ∨
        (V.valuation (∑ s ∈ S, m μ s * w s) < b ∧
          ∀ s ∈ S, V.valuation (outsideForce μ u w S s) < b) := by
      by_cases hzl : V.valuation (z l) < b⁻¹
      · exact .inl ⟨ze1, ze2, hzl⟩
      · right
        push Not at hzl
        have fw_l_lt : V.valuation (outsideForce μ u w S l) < b := by
          rw [outsideForce, pair, Finset.sum_pair ne]
          have edge_lt {e : I} (he : e = e₁ ∨ e = e₂) :
              V.valuation (force u w l e) < b := by
            have ze_lt : V.valuation (z e) < b⁻¹ := he.elim (fun h => h ▸ ze1) (fun h => h ▸ ze2)
            have z_gap : V.valuation (z l - z e) = V.valuation (z l) :=
              V.valuation.map_sub_eq_of_lt_left (ze_lt.trans_le hzl)
            have w_gap : V.valuation (w l - w e) = B := by
              rw [V.valuation.map_sub_swap]
              exact he.elim (fun h => h ▸ g₁l) (fun h => h ▸ g₂l)
            have le_ne : l ≠ e := he.elim (fun h => h ▸ e₁l.symm) (fun h => h ▸ e₂l.symm)
            have m := Cancellation.metric H.E V le_ne
            rw [z_gap, w_gap] at m
            have hu_lt : V.valuation (u l e) < 1 := by
              by_contra! ge
              have h1 : 1 * (b⁻¹ * B) ≤ V.valuation (u l e) ^ 2 * (V.valuation (z l) * B) :=
                mul_le_mul (one_le_pow₀ ge) (mul_le_mul_of_nonneg_right hzl Bpos.le) zero_le zero_le
              rw [← mul_assoc, one_mul, ← mul_assoc (V.valuation (u l e) ^ 2), m] at h1
              have hgt : 1 < b⁻¹ * B :=
                lt_of_mul_lt_mul_left (by rw [← mul_assoc, mul_inv_cancel₀ H.bp.ne', one_mul, mul_one]; exact gt₁)
                  H.bp.le
              exact hgt.not_ge h1
            apply lt_of_mul_lt_mul_right _ (inv_pos.mpr H.bp).le
            rw [mul_inv_cancel₀ H.bp.ne']
            have hfl : V.valuation (force u w l e) * V.valuation (z l) = V.valuation (u l e) := by
              have m' := Cancellation.metric H.E V le_ne
              rw [z_gap] at m'
              rw [force, map_mul, map_pow, pow_succ' (V.valuation (u l e)) 2]
              calc V.valuation (u l e) * V.valuation (u l e) ^ 2 * V.valuation (w l - w e) *
                    V.valuation (z l)
                  = V.valuation (u l e) * (V.valuation (u l e) ^ 2 * V.valuation (z l) *
                    V.valuation (w l - w e)) := by ac_rfl
                _ = V.valuation (u l e) := by rw [m', mul_one]
            exact (mul_le_mul_of_nonneg_left hzl zero_le).trans_lt (hfl.trans_lt hu_lt)
          exact V.valuation.map_add_lt
            (by rw [map_mul, mval H.hv H.hm, one_mul]; exact edge_lt (.inl rfl))
            (by rw [map_mul, mval H.hv H.hm, one_mul]; exact edge_lt (.inr rfl))
        have fw_all : ∀ s ∈ S, V.valuation (outsideForce μ u w S s) < b := by
          intro s hs; by_cases sl : s = l
          · exact sl ▸ fw_l_lt
          · have zs := full s hs sl
            rw [outsideForce, pair, Finset.sum_pair ne]
            exact V.valuation.map_add_lt
              (by rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V e₁ s]
                  exact (outer_to_top H G out₁ zs).2.2.2.1)
              (by rw [map_mul, mval H.hv H.hm, one_mul, force_flip H.E.swap V e₂ s]
                  exact (outer_to_top H G out₂ zs).2.2.2.1)
        have hwsum : V.valuation (∑ s ∈ S, m μ s * w s) < b := by
          rw [center_cut H.E.swap]
          apply smallSum H.bp; intro s hs
          rw [map_mul, mval H.hv H.hm, one_mul]; exact fw_all s hs
        exact ⟨hwsum, fw_all⟩
    have S_en := box_energy_lt_one H G pair ne n hl zl full hS_le hcase
    exact outer_triple_from_energy F H G h5 pair ne hl full S_en u12 u1l u2l
  · -- Disjunct 2: V(u e₁ l) = V(u e₂ l) = V(u e₁ e₂) = d > 1
    have hsp := triple_box_split H.E pair ne hl
    have hS_eq : sectionEnergy μ u S S - realK (2 * inertia μ q) =
        -(sectionEnergy μ u ({e₁, e₂, l} : Finset I) ({e₁, e₂, l} : Finset I) +
          2 * sectionEnergy μ u (S.erase l) ({e₁, e₂} : Finset I)) := by
      linear_combination hsp
    have hdiff_lt : V.valuation (sectionEnergy μ u S S - realK (2 * inertia μ q)) < 1 := by
      rw [hS_eq, V.valuation.map_neg]
      exact V.valuation.map_add_lt hTen (by rw [map_mul, val_two H.hv, one_mul]; exact hcr)
    have hS_le : V.valuation (sectionEnergy μ u S S) ≤ 1 := by
      rw [show sectionEnergy μ u S S =
          (sectionEnergy μ u S S - realK (2 * inertia μ q)) + realK (2 * inertia μ q) by ring]
      exact V.valuation.map_add_le hdiff_lt.le h2c.le
    obtain ⟨ze1, ze2, hzl⟩ := outer_triple_high_z_small H G pair ne hl full u1l_eq u12_eq dgt
    have S_en := box_energy_lt_one H G pair ne n hl zl full hS_le (.inl ⟨ze1, ze2, hzl⟩)
    have bad := V.valuation.map_sub_lt S_en hdiff_lt
    rw [sub_sub_cancel, h2c] at bad
    exact lt_irrefl _ bad

theorem no_non_global_four (F : FamilyPoint μ q z w u)
    (H : Window μ (inertia μ q) u z w V a b) (G : Global V z a)
    (h5 : z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ))
    (n : (box V z w a b).card = 4)
    (_cw : (Above V w b).card = 2)
    (hl : l ∈ box V z w a b)
    (zl : V.valuation (z l) < a)
    (full : ∀ s ∈ box V z w a b, s ≠ l → V.valuation (z s) = a) : False :=
  no_non_global_four_energy ⟨F.physical,F.positive,F.lower⟩ H G h5 n _cw hl zl full

end
end Six.Radial
#print axioms Six.Radial.no_non_global_four
#print axioms Six.Radial.no_non_global_four_energy

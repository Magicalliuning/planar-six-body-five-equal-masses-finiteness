import FanEnergy
import OppositeLayout
/-! Eliminate the smaller cross-layer force branch inside an isolated
four-label box for every positive value of the sixth mass, including μ = 1. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

private lemma unit_mass (t : I) : mass 1 t = 1 := by
  by_cases h : t = 5
  · rw [h, Disk.last_mass]
  · exact ordinary 1 h

private lemma quiet_of_no_major (D : Isolated V z w a b (box V z w a b))
    (H : Window μ c u z w V a b)
    (no_maj : ¬ ∃ i ∈ box V z w a b, ∃ j ∈ box V z w a b,
      Crosses V z w a b i j ∧ a * b ≤ V.valuation (u i j)) :
    Quiet V z w u a b := by
  by_contra bad
  obtain ⟨i, j, X⟩ := fails_quiet.mp bad
  have G := D.zone H (Finset.Subset.refl _) (fun _ h => corner_in h)
  have hi : i ∈ box V z w a b :=
    box_mem.mpr ⟨le_of_not_gt fun gt => (H.cross_cap gt).ne X.wi, X.wi.le⟩
  have hj : j ∈ box V z w a b := by
    by_contra out
    exact (G.ext i hi j out).1.not_ge X.high
  have dw : V.valuation (w i - w j) = b :=
    (V.valuation.map_sub_le X.wi.le (box_mem.mp hj).2).antisymm X.cross
  exact no_maj ⟨i, hi, j, hj, .inr dw, X.inverse H⟩

private lemma free_link_unit (H : Window 1 c u z w V a b)
    (C : Centred 1 V z w a b) (D : Centred 1 V w z b a) (T : Quiet V z w u a b)
    (n : (corners V z w a b).card = 4) (hi : i ∈ corners V z w a b)
    (g : Free V z w a b i) :
    ∃ j ∈ corners V z w a b, i ≠ j ∧ fibre V w b i = {i, j} ∧
      Estimate V (Cut.pair (m 1) u i j) 1 := by
  obtain ⟨j, hj, zij, wij⟩ := C.mate H hi
  have ne := gap_ne H.ap zij
  rw [V.valuation.map_sub_swap] at wij
  have mem := group_iff.mpr ⟨fibre_iff.mpr wij, hj⟩
  have sub : ({i, j} : Finset I) ⊆ group V z w a b i := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(C.partition H).own _ hi, mem⟩
  have f := free_fibre g (j := j) (Finset.eq_of_subset_of_card_le sub
    (by rw [group_two C D H n hi]; simp [ne])).symm
  have f' : fibre V w b j = {j, i} := by rw [fibre_eq (fibre_iff.mpr wij), f, Finset.pair_comm]
  have p := solo_cube H.E H.hm H.hv H.ap zij
    (fun t ti tj => T i (corner_iff.mp hi).2 t (outside_gap f ti tj))
    (fun t tj ti => T j (corner_iff.mp hj).2 t (outside_gap f' tj ti))
  rw [unit_mass i, unit_mass j] at p
  obtain ⟨r, rp, r3⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 1 + 1)
  refine ⟨j, hj, ne, f, ?_⟩
  rw [Cut.pair, ← real_mass, ← real_mass, unit_mass i, unit_mass j, map_one, one_mul, one_mul]
  apply (cube_bound H.hv rp r3 p).mono
  have le : 1 ≤ r :=
    (pow_le_pow_iff_left₀ zero_le_one rp.le (by decide : 3 ≠ 0)).mp (by rw [r3]; norm_num)
  exact inv_le_one_of_one_le₀ le

private lemma unit_row (H : Window 1 c u z w V a b) (C : Cells 1 V u z w a b)
    (n : (corners V z w a b).card = 4) (hi : i ∈ corners V z w a b)
    (det : ∀ r ∈ corners V z w a b, ∀ s ∉ corners V z w a b,
      a ≤ V.valuation (z r - z s) ∧ b ≤ V.valuation (w r - w s)) :
    Estimate V (∑ t, Cut.pair (m 1) u i t) 2 := by
  obtain ⟨j, _, _, f, p⟩ := free_link_unit H C.rows C.cols C.left n hi
    (fun t ht => (det i hi t ht).2)
  obtain ⟨l, _, _, r, q⟩ := free_link_unit H.swap C.cols C.rows C.right
    (by rwa [corners_swap V z w]) (i := i) (by rwa [corners_swap V z w])
    (fun t ht => (det i hi t (by rwa [corners_swap V z w] at ht)).1)
  let cost (t : I) : ℝ := (if t = j then 1 else 0) + (if t = l then 1 else 0)
  have e : ∑ t, cost t = 2 := by simp [cost, Finset.sum_add_distrib]; norm_num
  rw [← e]
  apply Estimate.sum
  intro t _
  by_cases tj : t = j
  · subst t
    apply p.mono
    simp [cost]
    split <;> norm_num
  by_cases tl : t = l
  · subst t
    exact q.mono (by simp [cost, tj])
  rw [show cost t = 0 by simp [cost, tj, tl]]
  by_cases ti : t = i
  · subst t; exact Estimate.small (by simp [Cut.pair, H.E.diag])
  exact pair_free H (outside_gap r ti tl) (outside_gap f ti tj)

private theorem unit_isolated_impossible (D : Isolated V z w a b (box V z w a b))
    (H : Window 1 c u z w V a b) (C : Cells 1 V u z w a b)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + 1) * c ^ 3) : False := by
  let S := box V z w a b
  have eq_corners : corners V z w a b = S :=
    Finset.eq_of_subset_of_card_le (fun _ h => corner_in h) (by rw [D.n]; exact C.four)
  have nc : (corners V z w a b).card = 4 := by rw [eq_corners]; exact D.n
  have det : ∀ r ∈ corners V z w a b, ∀ s ∉ corners V z w a b,
      a ≤ V.valuation (z r - z s) ∧ b ≤ V.valuation (w r - w s) := by
    intro r hr s hs
    exact D.far r (by rwa [eq_corners] at hr) s (by rwa [eq_corners] at hs)
  obtain ⟨e₁, e₂, ne, pair⟩ := Finset.card_eq_two.mp
    (show Sᶜ.card = 2 by rw [Finset.card_compl, D.n]; decide)
  obtain ⟨p, hp, p3⟩ := positive_cube_root (by norm_num : (0 : ℝ) < 1 + 1)
  have charge_le : charge 1 p e₁ e₂ ≤ 1 := by
    unfold charge
    split
    · rw [one_mul]
      exact inv_le_one_of_one_le₀ ((pow_le_pow_iff_left₀ zero_le_one hp.le
        (by decide : 3 ≠ 0)).mp (by rw [p3]; norm_num))
    · exact le_rfl
  have opp : Estimate V (sectionEnergy 1 u Sᶜ Sᶜ) 2 :=
    (D.outer_energy H pair ne hp p3).mono (by linarith only [charge_le])
  have cr := D.cross_energy H
  have row_sum : Estimate V (∑ i ∈ S, ∑ t, Cut.pair (m 1) u i t) 8 := by
    have e : ∑ _i ∈ S, (2 : ℝ) = 8 := by rw [Finset.sum_const, nsmul_eq_mul, D.n]; norm_num
    rw [← e]
    exact Estimate.sum fun r hr => unit_row H C nc (eq_corners.symm ▸ hr) det
  have part : (∑ i ∈ S, ∑ t, Cut.pair (m 1) u i t) +
      sectionEnergy 1 u Sᶜ Sᶜ + sectionEnergy 1 u S Sᶜ = realK (2 * c) := by
    have row : (∑ i ∈ S, ∑ t, Cut.pair (m 1) u i t) =
        sectionEnergy 1 u S S + sectionEnergy 1 u S Sᶜ := by
      rw [sectionEnergy, sectionEnergy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_add_sum_compl ..).symm
    rw [row, ← energy_partition H.E (rfl : Sᶜ = Sᶜ)]
    ring
  have total := (row_sum.add opp).add cr
  rw [part] at total
  have cap : c ≤ 5 := by linarith only [Estimate.bound H.hv total]
  have cmp : c ^ 3 ≤ (5 : ℝ) ^ 3 :=
    (Odd.strictMono_pow (show Odd (3 : ℕ) from ⟨1, rfl⟩)).monotone cap
  linarith only [cmp, strict]

theorem no_isolated_four (D : Isolated V z w a b (box V z w a b))
    (H : Window μ c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) : False := by
  have no_maj := D.no_major H (Finset.Subset.refl _) (fun _ h => corner_in h) hc strict
  have q₁ := quiet_of_no_major D H no_maj
  have q₂ := quiet_of_no_major (box_swap V z w a b ▸ D.rev) H.swap (by
    intro ⟨i, hi, j, hj, cr, le⟩
    rw [box_swap] at hi hj
    exact no_maj ⟨i, hi, j, hj, Or.symm cr, (mul_comm a b).trans_le le⟩)
  have C : Cells μ V u z w a b := by
    rcases H.split with d | d | C
    · obtain ⟨i, j, X, _⟩ := d
      exact (q₁ i X.wi j X.cross).not_ge X.high |>.elim
    · obtain ⟨i, j, X, _⟩ := d
      exact (q₂ i X.wi j X.cross).not_ge X.high |>.elim
    · exact C
  have eq1 : μ = 1 := C.equal_only H hc strict
  subst μ
  exact unit_isolated_impossible D H C strict

theorem scale_alternatives_refined (H : Window μ c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    (Global V z a ∧ Global V w b) ∨
    ((box V z w a b).card = 4 ∧
      ((Global V z a ∧ (Above V w b).card = 2 ∧
          ∃ i ∈ box V z w a b, V.valuation (z i) < a) ∨
       (Global V w b ∧ (Above V z a).card = 2 ∧
          ∃ i ∈ box V z w a b, V.valuation (w i) < b))) := by
  rcases Midpoint.scale_alternatives H with h | ⟨n, ⟨gz, cw⟩ | ⟨gw, cz⟩⟩
  · exact .inl h
  · refine .inr ⟨n, .inl ⟨gz, cw, ?_⟩⟩
    by_contra! full
    exact no_isolated_four (full_isolated H gz n fun i hi => (gz i).antisymm (full i hi))
      H hc strict
  · refine .inr ⟨n, .inr ⟨gw, cz, ?_⟩⟩
    by_contra! full
    have D := full_isolated H.swap gw (by rwa [box_swap]) fun i hi =>
      (gw i).antisymm (full i (by rwa [box_swap] at hi))
    exact no_isolated_four D H.swap hc strict

end
end Six.Radial
#print axioms Six.Radial.no_isolated_four
#print axioms Six.Radial.scale_alternatives_refined

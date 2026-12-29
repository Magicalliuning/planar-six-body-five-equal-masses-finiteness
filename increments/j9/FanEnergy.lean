import SeparatedFour
/-! Energy upper bound for an isolated four-label region containing a
maximal crossing. The three-label cluster contributes a strictly small
potential, the eight cross edges vanish in the residue, and only the
single surviving fourth-body edge and the exterior pair remain. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint Center
variable {d : V.ValueGroup} {x y r s : I} {n p t : ℝ}

lemma Isolated.cross_energy (D : Isolated V z w a b S) (H : Window μ c u z w V a b) :
    Estimate V (sectionEnergy μ u S Sᶜ) 0 := by
  have e : ∑ _i ∈ S, (∑ _j ∈ Sᶜ, (0 : ℝ)) = 0 := by simp
  rw [sectionEnergy, ← e]
  apply Estimate.sum
  intro s hs
  apply Estimate.sum
  intro t ht
  have g := D.far s hs t (Finset.mem_compl.mp ht)
  exact pair_free H g.1 g.2

lemma Isolated.outer_energy (D : Isolated V z w a b S) (H : Window μ c u z w V a b)
    (pair : Sᶜ = {i, j}) (ne : i ≠ j) (hp : 0 < p) (cube : p ^ 3 = 1 + μ) :
    Estimate V (sectionEnergy μ u Sᶜ Sᶜ) (2 * charge μ p i j) := by
  have eq : sectionEnergy μ u Sᶜ Sᶜ =
      Cut.pair (m μ) u i j + Cut.pair (m μ) u i j := by
    rw [sectionEnergy, pair, Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne]
    simp only [Cut.pair, H.E.diag, H.E.symm j i, mul_zero, zero_add, add_zero]
    rw [mul_comm (m μ j) (m μ i)]
  rw [eq, two_mul]
  have h := paid H.hm H.hv ne hp cube (D.out_pair H pair ne)
  exact h.add h

lemma Fan.edge_charge (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (hx : x ∈ ({i, j, k} : Finset I))
    (iso : Solo V u z a r x) (hn : 0 < n)
    (n3 : n ^ 3 = (loadMass μ S / loadMass μ {i, j, k}) * mass μ x) :
    Estimate V (Cut.pair (m μ) u r x) (mass μ r * mass μ x * n⁻¹) := by
  have mr := mass_pos H.hm r
  have mx := mass_pos H.hm x
  rw [Cut.pair, ← real_mass, ← real_mass, ← map_mul]
  have h := cube_bound H.hv hn n3 (F.cubic H G hx iso)
  exact h.scale H.hv (mul_pos mr mx).le

lemma Fan.inner_energy (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (hx : x ∈ ({i, j, k} : Finset I))
    (iso : Solo V u z a r x)
    (out : ∀ y ∈ ({i, j, k} : Finset I), y ≠ x → V.valuation (u r y) < 1)
    (hn : 0 < n)
    (n3 : n ^ 3 = (loadMass μ S / loadMass μ {i, j, k}) * mass μ x) :
    Estimate V (sectionEnergy μ u S S) (2 * (mass μ r * mass μ x * n⁻¹)) := by
  let T : Finset I := {i, j, k}
  have rt : r ∉ T := by simp [T, F.frame.ri, F.frame.rj, F.frame.rk]
  have sym (s₁ s₂ : I) : Cut.pair (m μ) u s₁ s₂ = Cut.pair (m μ) u s₂ s₁ := by
    rw [Cut.pair, Cut.pair, H.E.symm s₁ s₂, mul_comm (m μ s₁)]
  have split : sectionEnergy μ u S S =
      sectionEnergy μ u T T +
        ((∑ y ∈ T, Cut.pair (m μ) u r y) + (∑ y ∈ T, Cut.pair (m μ) u r y)) := by
    have cutT : S = insert r T := F.frame.cut
    rw [sectionEnergy, sectionEnergy, cutT, Finset.sum_insert rt]
    simp_rw [Finset.sum_insert rt]
    rw [Finset.sum_add_distrib]
    simp only [Cut.pair, H.E.diag, mul_zero, zero_add]
    have swap : (∑ y ∈ T, Cut.pair (m μ) u y r) = ∑ y ∈ T, Cut.pair (m μ) u r y :=
      Finset.sum_congr rfl fun y _ => sym y r
    change (∑ y ∈ T, Cut.pair (m μ) u r y) +
      ((∑ y ∈ T, Cut.pair (m μ) u y r) + sectionEnergy μ u T T) = _
    rw [swap, sectionEnergy]
    simp only [Cut.pair]
    ring
  have star : Estimate V (∑ y ∈ T, Cut.pair (m μ) u r y) (mass μ r * mass μ x * n⁻¹) := by
    let g (y : I) : ℝ := if y = x then mass μ r * mass μ x * n⁻¹ else 0
    have e : ∑ y ∈ T, g y = mass μ r * mass μ x * n⁻¹ := by
      simp [g, show x ∈ T from hx]
    rw [← e]
    apply Estimate.sum
    intro y hy
    by_cases yx : y = x
    · subst y
      rw [show g x = mass μ r * mass μ x * n⁻¹ by simp [g]]
      exact F.edge_charge H G hx iso hn n3
    · rw [show g y = 0 from if_neg yx]
      apply Estimate.small
      rw [Cut.pair, map_mul, map_mul, mval H.hv H.hm, mval H.hv H.hm, one_mul, one_mul]
      exact out y hy yx
  have core : Estimate V (sectionEnergy μ u T T) 0 := Estimate.small (F.energy_small H G)
  rw [split, two_mul]
  simpa only [zero_add] using core.add (star.add star)

theorem Fan.upper (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (D : Isolated V z w a b S)
    {e₁ e₂ : I} (pair : Sᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hx : x ∈ ({i, j, k} : Finset I)) (iso : Solo V u z a r x)
    (out : ∀ y ∈ ({i, j, k} : Finset I), y ≠ x → V.valuation (u r y) < 1)
    (hn : 0 < n) (n3 : n ^ 3 = (loadMass μ S / loadMass μ {i, j, k}) * mass μ x)
    (hp : 0 < p) (p3 : p ^ 3 = 1 + μ) :
    c ≤ mass μ r * mass μ x * n⁻¹ + charge μ p e₁ e₂ := by
  have inn := F.inner_energy H G hx iso out hn n3
  have opp := D.outer_energy H pair ne hp p3
  have cr := D.cross_energy H
  have all := (inn.add opp).add (cr.add cr)
  rw [energy_partition H.E (rfl : Sᶜ = Sᶜ)] at all
  linarith only [Estimate.bound H.hv all]

lemma mass_cases (μ : ℝ) (i : I) : (i = 5 ∧ mass μ i = μ) ∨ (i ≠ 5 ∧ mass μ i = 1) := by
  by_cases h : i = 5
  · exact .inl ⟨h, by rw [h, Disk.last_mass]⟩
  · exact .inr ⟨h, ordinary μ h⟩

lemma fan_energy_gap (F : Fan V u z w a b S i j k r) (hm : 0 < μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (hx : x ∈ ({i, j, k} : Finset I)) (e₁ e₂ : I)
    (hn : 0 < n) (n3 : n ^ 3 = (loadMass μ S / loadMass μ {i, j, k}) * mass μ x)
    (hp : 0 < p) (p3 : p ^ 3 = 1 + μ) :
    mass μ r * mass μ x * n⁻¹ + charge μ p e₁ e₂ < c := by
  obtain ⟨v, vp, v3⟩ := positive_cube_root hm
  obtain ⟨f, fp, f3⟩ := positive_cube_root (by positivity : 0 < 5 + μ)
  have large : 5 * (2 + μ) < f * c := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow f c, f3]
  have rt : r ∉ ({i, j, k} : Finset I) := by simp [F.frame.ri, F.frame.rj, F.frame.rk]
  have rx : r ≠ x := fun e => rt (e ▸ hx)
  have lp : 0 < loadMass μ {i, j, k} := Finset.sum_pos (fun s _ => mass_pos hm s) ⟨_, hx⟩
  have mtot : loadMass μ S = mass μ r + loadMass μ {i, j, k} := by
    rw [F.frame.cut, loadMass, Finset.sum_insert rt]; rfl
  have ratio_ge : 1 ≤ loadMass μ S / loadMass μ {i, j, k} := by
    rw [one_le_div lp, mtot]; linarith [mass_pos hm r]
  have h1 : mass μ r * mass μ x * n⁻¹ ≤ 1 + (3 / 2) * v ^ 2 := by
    rcases mass_cases μ r with ⟨r5, mr⟩ | ⟨r5, mr⟩
    · have x5 : x ≠ 5 := fun e => rx (r5.trans e.symm)
      have mx : mass μ x = 1 := ordinary μ x5
      have l3 : loadMass μ {i, j, k} = 3 := by
        have n5 : (5 : I) ∉ ({i, j, k} : Finset I) := fun h => rt (r5 ▸ h)
        rw [ordinary_load μ n5]
        have : ({i, j, k} : Finset I).card = 3 := by
          simp [F.frame.ij, F.frame.ik, F.frame.jk]
        exact_mod_cast this
      rw [mr, mx, mul_one]
      rw [mx, mul_one, mtot, mr, l3] at n3
      have qv : 2 * v ≤ 3 * n := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        rw [mul_pow, mul_pow, v3, n3]
        linarith only [hm]
      have bound : μ * n⁻¹ ≤ (3 / 2) * v ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hn, ← v3]
        nlinarith only [qv, sq_nonneg v]
      linarith only [bound]
    · rcases mass_cases μ x with ⟨x5, mx⟩ | ⟨x5, mx⟩
      · rw [mr, mx, one_mul]
        rw [mx] at n3
        have vn : v ≤ n := by
          apply (pow_le_pow_iff_left₀ vp.le hn.le (by decide : 3 ≠ 0)).mp
          rw [v3, n3]
          exact le_mul_of_one_le_left hm.le ratio_ge
        have bound : μ * n⁻¹ ≤ v ^ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hn, ← v3]
          nlinarith only [vn, sq_nonneg v]
        linarith only [bound, sq_nonneg v]
      · rw [mr, mx, one_mul, one_mul]
        rw [mx, mul_one] at n3
        have on : 1 ≤ n := by
          apply (pow_le_pow_iff_left₀ zero_le_one hn.le (by decide : 3 ≠ 0)).mp
          rw [one_pow, n3]; exact ratio_ge
        have bound : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ on
        linarith only [bound, sq_nonneg v]
  have h2 : charge μ p e₁ e₂ ≤ 1 + v ^ 2 := by
    unfold charge
    split
    · have vp' : v ≤ p := by
        apply (pow_le_pow_iff_left₀ vp.le hp.le (by decide : 3 ≠ 0)).mp
        rw [v3, p3]; linarith
      have bound : μ * p⁻¹ ≤ v ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hp, ← v3]
        nlinarith only [vp', sq_nonneg v]
      linarith only [bound]
    · linarith only [sq_nonneg v]
  have U1 : 3 * f ≤ 7 + μ := by
    linarith only [f3, mul_nonneg (sq_nonneg (f - 1)) (by positivity : 0 ≤ f + 2)]
  have U2 : 3 * f * v ^ 2 ≤ 5 + 3 * μ := by
    linarith only [f3, v3, mul_nonneg (sq_nonneg (f - v)) (by positivity : 0 ≤ f + 2 * v)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 6 * f)
  linarith only [U1, U2, large, hm,
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 6 * f)]

theorem Fan.impossible (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (D : Isolated V z w a b S)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) : False := by
  obtain ⟨e₁, e₂, ne, pair⟩ := Finset.card_eq_two.mp
    (show Sᶜ.card = 2 by rw [Finset.card_compl, D.n]; decide)
  obtain ⟨x, hx, _, iso, out⟩ := F.link H G
  have lp : 0 < loadMass μ {i, j, k} := Finset.sum_pos (fun s _ => mass_pos H.hm s) ⟨_, hx⟩
  have sp : 0 < loadMass μ S := Finset.sum_pos (fun s _ => mass_pos H.hm s) ⟨_, F.frame.inside hx⟩
  obtain ⟨n, hn, n3⟩ := positive_cube_root (mul_pos (div_pos sp lp) (mass_pos H.hm x))
  obtain ⟨p, hp, p3⟩ := positive_cube_root (add_pos one_pos H.hm)
  have up := F.upper H G D pair ne hx iso out hn n3 hp p3
  have gap := fan_energy_gap F H.hm hc strict hx e₁ e₂ hn n3 hp p3
  exact gap.not_ge up

theorem Isolated.no_major (D : Isolated V z w a b S) (H : Window μ c u z w V a b)
    (sub : S ⊆ box V z w a b) (inc : corners V z w a b ⊆ S)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    ¬ ∃ i ∈ S, ∃ j ∈ S, Crosses V z w a b i j ∧ a * b ≤ V.valuation (u i j) := by
  intro high
  have G := D.zone H sub inc
  obtain ⟨i, j, d, M | M⟩ := major_exists V u z w a b S high
  · obtain ⟨k, r, Q, dik, dir⟩ := M.four H G D.n
    exact (M.triple H G Q dik dir).impossible H G D hc strict
  · obtain ⟨k, r, Q, dik, dir⟩ := M.four H.swap G.swap D.n
    exact (M.triple H.swap G.swap Q dik dir).impossible H.swap G.swap D.rev hc strict

end
end Six.Radial
#print axioms Six.Radial.Fan.upper
#print axioms Six.Radial.Fan.impossible
#print axioms Six.Radial.Isolated.no_major

import DistanceStress
/-! A direct comparison with the physical lower bound. Elementary upper
bounds on ratios of cube roots avoid differentiating with respect to μ. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {μ c : ℝ} {x y : I → ℂ} {D T : I → I → ℂ}

private lemma ratio_bound {a t L E P : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hp : 0 ≤ P) (h : a*E ≤ P) (e : t ≤ L*a) : t*E ≤ L*P := by
  calc
    _ ≤ t / a * P := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      nlinarith only [mul_le_mul_of_nonneg_left h ht.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mpr e) hp

private lemma cube_test {a t L : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hl : 0 < L) (h : t^3 ≤ L^3*a^3) : t ≤ L*a := by
  apply (pow_le_pow_iff_left₀ ht.le (mul_pos hl ha).le (by decide : 3 ≠ 0)).mp
  rwa [mul_pow]

lemma threshold_A {a b t X Y : ℝ} (hm : 0 < μ)
    (ap : 0 < a) (bp : 0 < b) (tp : 0 < t)
    (ha : a^3 = μ+3) (hb : b^3 = 2) (ht : t^3 = 5+μ)
    (high : 10*(2+μ) < t*(X+Y)) (pair : b*Y ≤ 2) :
    2*(μ+1)*(49/10) < a*X := by
  have ra : t ≤ (1 + 2/(3*(μ+3)))*a := by
    apply cube_test ap tp (by positivity)
    rw [ha,ht]
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  have rb : t ≤ (5/3 + (μ+1)/10)*b := by
    apply cube_test bp tp (by positivity)
    rw [hb,ht]
    apply sub_nonneg.mp
    ring_nf
    positivity
  by_contra! he
  have bound := add_le_add (ratio_bound ap tp (by positivity) he ra)
    (ratio_bound bp tp (by norm_num) pair rb)
  rw [← mul_add] at bound
  have bad := high.trans_le bound
  apply bad.not_ge
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma threshold_B {a b t X Y : ℝ} (hm : 0 < μ)
    (ap : 0 < a) (bp : 0 < b) (tp : 0 < t)
    (ha : a^3 = 4) (hb : b^3 = μ+1) (ht : t^3 = 5+μ)
    (high : 10*(2+μ) < t*(X+Y)) (pair : b*Y ≤ 2*μ) :
    4*(23/5) < a*X := by
  have ra : t ≤ (25/23 + μ/5)*a := by
    apply cube_test ap tp (by positivity)
    rw [ha,ht]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have rb : t ≤ 2*b := by
    apply cube_test bp tp (by positivity)
    rw [hb,ht]
    linarith
  by_contra! he
  have bound := add_le_add (ratio_bound ap tp (by norm_num) he ra)
    (ratio_bound bp tp (by positivity) pair rb)
  linarith only [bound,high,hm]

/-- Twice-counted core energy. The left alternative corresponds to the
exceptional mass in the core, the right to the exceptional mass in the pair.
Both formulas hold at μ = 1. -/
theorem chart_threshold (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    {a : ℝ} (ap : 0 < a) (ha : a^3 = total S (mass μ)) :
    (total S (mass μ) = μ+3 ∧ weight S (mass μ) = 6*(μ+1) ∧
      2*(μ+1)*(49/10) < a*(pairSum S (mass μ) D).re) ∨
    (total S (mass μ) = 4 ∧ weight S (mass μ) = 12 ∧
      4*(23/5) < a*(pairSum S (mass μ) D).re) := by
  obtain ⟨t,tp,ht⟩ := positive_cube_root (show 0 < 5 + μ by positivity)
  have gt : 5 * (2 + μ) < t*c := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow t,ht]
  have et := congrArg Complex.re h.add_energy
  rw [Complex.add_re,show (2:ℂ) * c = (c : ℂ) + c by ring,Complex.add_re,Complex.ofReal_re] at et
  have high : 10*(2+μ) < t*((pairSum S (mass μ) D).re+(pairSum Sᶜ (mass μ) D).re) := by
    rw [et]; linarith only [gt]
  have hp : 0 < total Sᶜ (mass μ) := by
    rcases mass_assignments_88 S card μ with ⟨_,_,r,_⟩|⟨_,_,r,_⟩ <;> rw [r] <;> positivity
  obtain ⟨b,bp,hb⟩ := positive_cube_root hp
  have pair := pair_bound h card (mass_pos hm) hb
  rcases mass_assignments_88 S card μ with ⟨m1,w1,m2,w2⟩|⟨m1,w1,m2,w2⟩
  · rw [w2] at pair
    exact Or.inl ⟨m1,w1,threshold_A hm ap bp tp (ha.trans m1) (hb.trans m2) ht high pair⟩
  · rw [w2] at pair
    exact Or.inr ⟨m1,w1,threshold_B hm ap bp tp (ha.trans m1) (hb.trans m2) ht high pair⟩

end
end Six
#print axioms Six.chart_threshold

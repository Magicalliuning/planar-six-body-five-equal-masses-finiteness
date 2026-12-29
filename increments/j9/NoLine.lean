import Pair
/-! The scalar bound is strictly below the physical threshold for both
mass assignments. No verification by parameter sampling is needed. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {S : Finset I} {μ c : ℝ} {x y : I → ℂ} {D T : I → I → ℂ}

private lemma weight_eq (S : Finset I) (m : I → ℝ) :
    weight S m = total S m ^ 2 - ∑ i ∈ S, m i ^ 2 := by
  unfold weight total
  rw [sq,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have eq (j : I) : (if i = j then 0 else m i * m j) =
      m i * m j - (if i = j then m i * m j else 0) := by split <;> simp
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq_of_mem _ _ _ hi,sq]

private lemma mass_sums (S : Finset I) (μ : ℝ) :
    total S (mass μ) = S.card + (if (5:I) ∈ S then μ - 1 else 0) ∧
    (∑ i ∈ S, mass μ i ^ 2) = S.card + (if (5:I) ∈ S then μ^2 - 1 else 0) := by
  have eq (i : I) : mass μ i = 1 + (if i = 5 then μ - 1 else 0) := by
    by_cases h : i = 5
    · subst i; simp [mass]
    have lt : i.val < 5 := (by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i h
    simp [mass,lt,h]
  have eq' (i : I) : mass μ i ^ 2 = 1 + (if i = 5 then μ^2 - 1 else 0) := by
    rw [eq]; split <;> ring
  constructor
  · unfold total
    simp_rw [eq,Finset.sum_add_distrib]
    simp
  · simp_rw [eq',Finset.sum_add_distrib]
    simp

lemma mass_assignments_88 (S : Finset I) (hS : S.card = 4) (μ : ℝ) :
    (total S (mass μ) = μ + 3 ∧ weight S (mass μ) = 6 * (μ + 1) ∧
      total Sᶜ (mass μ) = 2 ∧ weight Sᶜ (mass μ) = 2) ∨
    (total S (mass μ) = 4 ∧ weight S (mass μ) = 12 ∧
      total Sᶜ (mass μ) = μ + 1 ∧ weight Sᶜ (mass μ) = 2 * μ) := by
  have hT : Sᶜ.card = 2 := by rw [Finset.card_compl,hS]; decide
  rw [weight_eq,weight_eq,(mass_sums S μ).1,(mass_sums S μ).2,
    (mass_sums Sᶜ μ).1,(mass_sums Sᶜ μ).2,hS,hT]
  by_cases h : (5 : I) ∈ S
  · left; simp [h]; (repeat' apply And.intro) <;> ring
  · right; simp [h]; (repeat' apply And.intro) <;> ring

private lemma compare_scale {a t W E : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hw : 0 ≤ W) (h : a * E ≤ W) :
    t * E ≤ (2 * a ^ 3 + t ^ 3) / (3 * a ^ 3) * W := by
  have aux : 3 * a ^ 2 * t ≤ 2 * a ^ 3 + t ^ 3 := by
    linarith only [mul_nonneg (sq_nonneg (t-a)) (show 0 ≤ t + 2*a by positivity)]
  calc
    _ ≤ t / a * W := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      nlinarith only [mul_le_mul_of_nonneg_left h ht.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hw
      rw [div_le_div_iff₀ ha (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left aux ha.le]

private lemma strict_gap (hm : 0 < μ) (hS : S.card = 4) :
    (2 * total S (mass μ) + (5+μ)) / (3 * total S (mass μ)) *
      (4/3 * weight S (mass μ)) +
    (2 * total Sᶜ (mass μ) + (5+μ)) / (3 * total Sᶜ (mass μ)) *
      weight Sᶜ (mass μ) < 2 * (5 * (2 + μ)) := by
  rcases mass_assignments_88 S hS μ with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [a,b,c,d]
    field_simp
    apply sub_pos.mp
    ring_nf
    positivity
  · rw [a,b,c,d]
    field_simp
    apply sub_pos.mp
    ring_nf
    positivity

private lemma wt_pos (hm : 0 < μ) (S : Finset I) : 0 ≤ weight S (mass μ) := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split
    · exact le_rfl
    exact (mul_pos (mass_pos hm i) (mass_pos hm j)).le

lemma positive_cube_root {x : ℝ} (p : 0 < x) : ∃ a : ℝ, 0 < a ∧ a ^ 3 = x :=
  ⟨_,Real.rpow_pos_of_pos p _,Real.rpow_inv_natCast_pow p.le (by decide : 3 ≠ 0)⟩

theorem no_one_slope (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    ¬ OneSlope S (mass μ) x y D := by
  intro line
  have hp : 0 < total S (mass μ) ∧ 0 < total Sᶜ (mass μ) := by
    rcases mass_assignments_88 S card μ with ⟨a,_,b,_⟩|⟨a,_,b,_⟩ <;> rw [a,b] <;>
      constructor <;> positivity
  obtain ⟨a,ap,ha⟩ := positive_cube_root hp.1
  obtain ⟨b,bp,hb⟩ := positive_cube_root hp.2
  obtain ⟨t,tp,ht⟩ := positive_cube_root (show 0 < 5 + μ by positivity)
  have gt : 5 * (2 + μ) < t*c := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow t,ht]
  have ea := compare_scale ap tp (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (wt_pos hm S))
    (core_bound h card (mass_pos hm) line ap ha)
  have eb := compare_scale bp tp (wt_pos hm Sᶜ) (pair_bound h card (mass_pos hm) hb)
  rw [ha,ht] at ea
  rw [hb,ht] at eb
  have et := congrArg Complex.re h.add_energy
  rw [Complex.add_re,show (2:ℂ) * c = (c : ℂ) + c by ring,Complex.add_re,Complex.ofReal_re] at et
  have contra := (add_le_add ea eb).trans_lt (strict_gap hm card)
  rw [← mul_add,et] at contra
  linarith only [contra,gt]

theorem noncollinear_88 (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    ¬ ∃ k : ℂ, ∀ i ∈ S, ∀ j ∈ S, x i - x j = k * (y i - y j) := by
  rintro ⟨k,hk⟩
  exact no_one_slope hm card h hc strict ⟨k,fun i hi j hj _ _ => hk i hi j hj⟩

theorem surviving_88 {u : Edges} {z w : Point} {V : ValuationSubring K} {b : V.ValueGroup}
    (hm : 0 < μ) (B : Balanced μ c u z w V b) (g : Cover V z w u b S Sᶜ)
    (card : S.card = 4) :
    ∃ X Y d t, Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S X Y d t ∧
      ¬ OneSlope S (mass μ) X Y d := by
  obtain ⟨X,Y,d,t,h⟩ := complex_chart hm B g
  exact ⟨X,Y,d,t,h,no_one_slope hm card h B.positive B.strict⟩

end
end Six
#print axioms Six.no_one_slope
#print axioms Six.noncollinear_88
#print axioms Six.surviving_88

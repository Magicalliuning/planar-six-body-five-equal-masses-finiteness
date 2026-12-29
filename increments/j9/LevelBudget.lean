import SmallEnergy
/-! A common additive allowance excludes a partition into groups of
size two and three for all positive values of the sixth mass. -/
namespace Six.Angle
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def light (μ : ℝ) := 5/3 + 2*μ/9
def budget (μ : ℝ) (i : I) := if i = 5 then 2+4*μ-light μ else light μ

lemma budget_pos {μ : ℝ} (hm : 0 < μ) (i : I) : 0 < budget μ i := by
  unfold budget light
  split <;> linarith

lemma budget_sum (μ : ℝ) (S : Finset I) :
    ∑ i ∈ S, budget μ i =
    S.card * light μ + (if (5:I) ∈ S then 2+4*μ-2*light μ else 0) := by
  have e (i : I) : budget μ i = light μ + (if i = 5 then 2+4*μ-2*light μ else 0) := by
    unfold budget; split <;> ring
  simp_rw [e,Finset.sum_add_distrib]
  simp

lemma budget_total {μ : ℝ} (hm : 0 < μ) : ∑ i, budget μ i < 5*(2+μ) := by
  rw [budget_sum]
  simp [light,I]
  linarith

lemma weight_mass (μ : ℝ) (S : Finset I) :
    total S (mass μ) = S.card + (if (5:I) ∈ S then μ-1 else 0) ∧
    weight S (mass μ) = total S (mass μ)^2 -
      (S.card + (if (5:I) ∈ S then μ^2-1 else 0)) := by
  have e (i : I) : mass μ i = 1 + (if i = 5 then μ-1 else 0) := by
    by_cases eq : i = 5
    · subst i; simp [mass]
    have hl := (by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i eq
    simp [mass,eq,hl]
  have sqs (i : I) : mass μ i ^ 2 = 1 + (if i = 5 then μ^2-1 else 0) := by
    rw [e]; split <;> ring
  have row (i : I) (hi : i ∈ S) :
      (∑ j ∈ S, if i = j then (0 : ℝ) else mass μ i * mass μ j) =
      mass μ i * total S (mass μ) - mass μ i ^ 2 := by
    have eq (j : I) : (if i = j then 0 else mass μ i * mass μ j) =
        mass μ i * mass μ j - (if i = j then mass μ i * mass μ j else 0) := by split <;> simp
    simp_rw [eq]
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq_of_mem _ i _ hi,← Finset.mul_sum,sq]
    rfl
  constructor
  · unfold total; simp_rw [e,Finset.sum_add_distrib]; simp
  · rw [weight,Finset.sum_congr rfl row,Finset.sum_sub_distrib,← Finset.sum_mul,sq]
    simp_rw [sqs,Finset.sum_add_distrib]
    simp [total]

variable {S : Finset I} {μ t : ℝ} {q : Config}

set_option maxHeartbeats 600000 in
lemma cube_budget (hm : 0 < μ) (two : 2 ≤ S.card) (three : S.card ≤ 3) :
    (5+μ) * (4/3 * weight S (mass μ))^3 ≤
      total S (mass μ) * (2 * ∑ i ∈ S, budget μ i)^3 := by
  obtain ⟨a,b⟩ := weight_mass μ S
  rw [budget_sum,b,a,light]
  have hc : S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with h|h <;> rw [h] <;> by_cases he : (5:I) ∈ S <;>
    simp [he] <;>
    apply sub_nonneg.mp <;> ring_nf <;> try positivity

lemma Local.level_budget (h : Local μ q S) (hm : 0 < μ) (two : 2 ≤ S.card)
    (three : S.card ≤ 3) (tp : 0 < t) (ht : t^3 = 5+μ) :
    t * portion S (mass μ) q ≤ ∑ i ∈ S, budget μ i := by
  have ne := Finset.card_pos.mp (show 0 < S.card by omega)
  have mp : 0 < total S (mass μ) := Finset.sum_pos (fun _ _ => mass_pos hm _) ne
  obtain ⟨a,ap,ha⟩ := positive_cube_root mp
  have pe : 0 ≤ portion S (mass μ) q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mass_pos hm i).le (sq_nonneg _)
  have bp : 0 < ∑ i ∈ S, budget μ i := Finset.sum_pos (fun _ _ => budget_pos hm _) ne
  have hb : t * (4/3 * weight S (mass μ)) ≤ a * (2 * ∑ i ∈ S, budget μ i) := by
    have w : 0 ≤ weight S (mass μ) := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by split; exact le_rfl; exact (mul_pos (mass_pos hm i) (mass_pos hm j)).le
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow t,mul_pow a,ht,ha]
    exact cube_budget hm two three
  have le := (mul_le_mul_of_nonneg_left (h.small_energy hm three ap ha) tp.le).trans hb
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith only [le]

/-- At any angular place with no centre label, some scale contains
at least four bodies. -/
theorem large_level {z w : Point} {u : Edges} {V : ValuationSubring K}
    (hm : 0 < μ) (F : FamilyPoint μ q z w u) (r : radii q z w)
    (off : ∀ i, q i ≠ 0) (hv : underC V) :
    ∃ b : V.ValueGroup, 4 ≤ (level V z b).card := by
  classical
  by_contra! small
  let g := fun i => V.valuation (z i)
  let B := Finset.univ.image g
  have hb : ∀ i ∈ Finset.univ, g i ∈ B := fun i hi => Finset.mem_image_of_mem g hi
  obtain ⟨t,tp,ht⟩ := positive_cube_root (show (0:ℝ) < 5+μ by positivity)
  have le : t * inertia μ q ≤ ∑ i, budget μ i := by
    unfold inertia
    rw [← Finset.sum_fiberwise_of_maps_to hb,← Finset.sum_fiberwise_of_maps_to hb (budget μ),
        Finset.mul_sum]
    refine Finset.sum_le_sum fun b h => ?_
    have ne : (level V z b).Nonempty := by
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
      exact ⟨i,mem_level.mpr he⟩
    have two := (units_of_off_center hv r off).at_least_two F.eqs hv hm ne
    have three : (level V z b).card ≤ 3 := Nat.le_of_lt_succ (small b)
    exact (off_center_local hv F.eqs hm r off rfl three ne).level_budget hm two three tp ht
  have gt : 5*(2+μ) < t * inertia μ q := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (mul_pos tp F.positive).le (by decide : 3 ≠ 0)).mp
    rw [mul_pow t,ht]
    exact F.lower
  exact gt.not_ge (le.trans (budget_total hm).le)

end
end Six.Angle
#print axioms Six.Angle.large_level

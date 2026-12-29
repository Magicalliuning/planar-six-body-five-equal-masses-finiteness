import Gap
/-! Signed scalar configurations. For a planar complex chart we need
the real part of its energy, because the total c is real. No ordering
of the signed inverse distances or of the complex positions occurs. -/
namespace Six.Gap
open Cut
noncomputable section

def adjusted (d X : ℂ) (G : ℝ) : ℂ :=
  d + (d^3 - 1)*X*((G : ℂ) - X)

lemma edge {d X : ℂ} {G : ℝ} (h : d^2 * X^2 = 1) (hg : Good X.re G) :
    (adjusted d X G).re ≤ 4/3 := by
  have p : ‖d‖ * ‖X‖ = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,← norm_pow,← norm_pow,← norm_mul,h,norm_one,one_pow]
  have f : (d^3*X).re * X.re^2 ≤ 1 := by
    calc
      _ ≤ ‖d^3*X‖ * ‖X‖ ^ 2 := by
        have e : X.re ^ 2 ≤ ‖X‖ ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg X)]
          exact Complex.abs_re_le_norm X)
        exact mul_le_mul (Complex.re_le_norm _) e (sq_nonneg _) (norm_nonneg _)
      _ = (‖d‖ * ‖X‖)^3 := by rw [norm_mul,norm_pow]; ring
      _ = 1 := by rw [p,one_pow]
  have e : adjusted d X G = X^2 + G * (d^3*X-X) := by
    unfold adjusted
    linear_combination -d*h
  rw [e,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re,sq,Complex.mul_re]
  linarith only [budget hg f, sq_nonneg X.im]

lemma either_edge {d X : ℂ} {G : ℝ} (h : d^3 ≠ 1 → d^2 * X^2 = 1)
    (hg : Good X.re G ∨ Good (-X.re) (-G)) : (adjusted d X G).re ≤ 4/3 := by
  by_cases e : d^3 = 1
  · have n : ‖d‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
      rw [← norm_pow,e,norm_one,one_pow]
    simp [adjusted,e]
    linarith only [Complex.re_le_norm d,n]
  rcases hg with hg | hg
  · exact edge (h e) hg
  have r : adjusted d X G = adjusted d (-X) (-G) := by
    unfold adjusted
    rw [Complex.ofReal_neg]
    ring
  rw [r]
  apply edge
  · rw [neg_sq, h e]
  · rwa [Complex.neg_re]

variable {S : Finset I} {m : I → ℝ} {X : I → ℂ} {D : I → I → ℂ}

def pairSum (S : Finset I) (m : I → ℝ) (D : I → I → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S, ((m i * m j : ℝ) : ℂ) * D i j

def weight (S : Finset I) (m : I → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else m i * m j

def ScalarRows (S : Finset I) (m : I → ℝ) (X : I → ℂ) (D : I → I → ℂ) : Prop :=
  ∀ i ∈ S, ∑ j ∈ S, (m j : ℂ) * (D i j ^ 3 - 1) * (X i - X j) = 0

lemma work (sym : ∀ i j, D i j = D j i) (h : ScalarRows S m X D)
    (g : I → ℝ) :
    pairSum S m (fun i j => adjusted (D i j) (X i - X j) (g i - g j)) = pairSum S m D := by
  let f := fun (i j : I) => ((g i : ℂ) - X i) * (m i : ℂ) *
    ((m j : ℂ) * (D i j ^ 3 - 1) * (X i - X j))
  have hh : ∑ i ∈ S, ∑ j ∈ S, f i j = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    unfold f
    rw [← Finset.mul_sum,h i hi,mul_zero]
  have hh' : ∑ i ∈ S, ∑ j ∈ S, f j i = 0 := by rw [Finset.sum_comm]; exact hh
  have e (i j : I) : ((m i * m j : ℝ) : ℂ) * adjusted (D i j) (X i - X j) (g i - g j) =
      ((m i * m j : ℝ) : ℂ) * D i j + f i j + f j i := by
    unfold f adjusted
    rw [sym j i,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  unfold pairSum
  simp_rw [e,Finset.sum_add_distrib]
  rw [hh,hh',add_zero,add_zero]

theorem scalar_bound (card : S.card = 4) (hm : ∀ i, 0 < m i) (sym : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 0) (h : ScalarRows S m X D)
    (act : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j ^ 3 ≠ 1 → D i j ^ 2 * (X i-X j)^2 = 1) :
    (pairSum S m D).re ≤ 4/3 * weight S m := by
  obtain ⟨g,hg⟩ := test_function card (fun i => (X i).re)
  rw [← work sym h g]
  unfold pairSum weight
  simp_rw [Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases ij : i = j
  · subst j; simp [adjusted,diag]
  rw [if_neg ij,mul_comm (4/3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hm i) (hm j)).le
  apply either_edge (act i hi j hj ij)
  rw [Complex.sub_re,neg_sub,neg_sub]
  exact hg i hi j hj

end
end Six.Gap
#print axioms Six.Gap.scalar_bound

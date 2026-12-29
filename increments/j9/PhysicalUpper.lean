import PlaneGaps

/-! Apply the two coordinate tests to the six physical positions.
This only uses positive real masses and the normalized force rows. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

namespace Plane
variable {m : I → ℝ} {q : Config}

def row (m : I → ℝ) (q : Config) : Prop :=
  ∀ i, ∑ j, (m j * (‖q i - q j‖⁻¹ ^ 3 - 1)) • (q i - q j) = 0

def trial (q : Config) (k : Fin 2) (g : I → ℝ) (i j : I) :=
  (g i - g j) * (q i k - q j k)

lemma correction (h : row m q) (k : Fin 2) (g : I → ℝ) :
    ∑ i, ∑ j, m i * m j * ((‖q i - q j‖⁻¹ ^ 3 - 1)*trial q k g i j) = 0 := by
  let F := fun i j => m i * g i *
    (m j * (‖q i - q j‖⁻¹ ^ 3 - 1) * (q i k - q j k))
  have eq : ∑ i, ∑ j, F i j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have p := congrArg (EuclideanSpace.proj k : Vec2 →L[ℝ] ℝ) (h i)
    simp only [map_sum,map_smul,map_sub,map_zero,smul_eq_mul] at p
    unfold F
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ p
  have eq' : ∑ i, ∑ j, F j i = 0 := by rw [Finset.sum_comm]; exact eq
  have E (i j : I) : m i * m j * ((‖q i - q j‖⁻¹ ^ 3 - 1)*trial q k g i j) =
      F i j + F j i := by
    unfold F trial
    rw [norm_sub_rev (q j)]
    ring
  simp_rw [E,Finset.sum_add_distrib,eq,eq',add_zero]

/-- Real planar six-body estimate, with no equal-mass requirement. -/
theorem pair_upper (hm : ∀ i, 0 < m i) (hi : Function.Injective q) (h : row m q) :
    ∑ i, ∑ j, m i * m j * ‖q j - q i‖^2 ≤ 21/10 * weight Finset.univ m := by
  obtain ⟨g,hg⟩ := test_function (fun i => q i 0)
  obtain ⟨f,hf⟩ := test_function (fun i => q i 1)
  have eq (i j : I) : ‖q i - q j‖^2 =
      (q i 0 - q j 0)^2 + (q i 1 - q j 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
  conv =>
    lhs
    rw [← add_zero (∑ i, ∑ j, m i * m j * ‖q j - q i‖^2),← correction h 0 g]
    rw [← add_zero (_ + _),← correction h 1 f]
  unfold weight
  simp_rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases ij : i = j
  · subst j; simp [trial]
  have E := edge_upper (norm_sub_pos_iff.mpr (hi.ne ij)) (eq i j) (hg i j) (hf i j)
  rw [if_neg ij,norm_sub_rev (q j)]
  unfold trial
  linarith only [mul_le_mul_of_nonneg_left E (mul_pos (hm i) (hm j)).le]

end Plane

variable {μ : ℝ} {q : Config} {a : ℝ}

lemma physical_row (b : Bal μ (5+μ) q) (c : ∑ i, mass μ i • q i = 0) :
    Plane.row (mass μ) q := by
  intro i
  have F : (∑ j, (mass μ j * (‖q i - q j‖⁻¹ ^ 3)) • (q i - q j)) =
      (5+μ) • q i := by
    calc
      _ = -(∑ j, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_sub_rev (q i),div_eq_mul_inv,inv_pow,← smul_neg,neg_sub]
      _ = _ := by rw [b i,neg_smul,neg_neg]
  simp_rw [mul_sub,mul_one,sub_smul,Finset.sum_sub_distrib]
  rw [F]
  simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum_mass,c,sub_zero,sub_self]

lemma full_weight (μ : ℝ) : weight Finset.univ (mass μ) = 10*(2+μ) := by
  have r (i : I) :
      (∑ j, if i = j then 0 else mass μ i * mass μ j) =
      mass μ i * (5+μ) - mass μ i * mass μ i := by
    have e (j : I) : (if i = j then 0 else mass μ i * mass μ j) =
        mass μ i * mass μ j - (if i = j then mass μ i * mass μ j else 0) := by
      split <;> simp
    simp_rw [e]
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ i),
      ← Finset.mul_sum,sum_mass]
  unfold weight
  simp_rw [r]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_mass]
  norm_num [Fin.sum_univ_succ,mass]
  ring

theorem physical_upper (hm : 0 < μ) (h : UnitForce μ q) (ap : 0 < a)
    (ha : a^3 = 5+μ) : a * inertia μ q ≤ 21/10 * (5*(2+μ)) := by
  have b := scale_bal (inv_pos.mpr ap) h.2.2
  rw [inv_pow,one_div,inv_inv,ha] at b
  have c := scale_center a⁻¹ h.2.1
  have t := Plane.pair_upper (mass_pos hm) (scale_inj (inv_pos.mpr ap) h.1) (physical_row b c)
  rw [pair_inertia c,full_weight,scale_inertia (inv_pos.mpr ap),← ha,
    show 2 * a^3 * ((a⁻¹)^2 * inertia μ q) = 2*(a * inertia μ q) by field_simp] at t
  linarith only [t]

end
end Six
#print axioms Six.Plane.pair_upper
#print axioms Six.physical_upper

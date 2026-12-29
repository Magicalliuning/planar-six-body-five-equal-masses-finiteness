import OrdinaryLabel
/-! Single-radius criterion at exactly the platform normalization.
An infinite set of ordinary squared radii also witnesses infinitely many
distance vectors, by the parallel-axis identity. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

def readRadius (μ : ℝ) (d : Data15) (i : I) :=
  ((∑ j, mass μ j * len d i j ^ 2) - 1) / (5 + μ)

lemma readRadius_correct (hm : 0 < μ) (h : IsCentralConfig μ q) (i : I) :
    readRadius μ (squaredDistanceVector q) i = ‖q i‖^2 := by
  have cm : ∑ j, mass μ j * inner ℝ (q j) (q i) = 0 := by
    simp_rw [← real_inner_smul_left,← sum_inner,h.2.1,inner_zero_left]
  have e (j) : mass μ j * len (squaredDistanceVector q) i j ^ 2 =
      mass μ j * ‖q j‖^2 - 2 * (mass μ j * inner ℝ (q j) (q i)) + mass μ j * ‖q i‖^2 := by
    rw [len_dist,norm_sub_sq_real]; ring
  unfold readRadius
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [cm,sum_mass,h.2.2.1]
  field_simp
  ring

theorem one_radius_iff (hm : 0 < μ) :
    (distanceSet μ).Finite ↔ (plainRadii μ).Finite := by
  constructor
  · intro h
    apply (h.image (fun d => readRadius μ d 0)).subset
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,readRadius_correct hm hq 0⟩
  · intro h
    rw [← all_distances]
    apply fixed_radii_finite hm
    intro i hi
    apply h.subset
    rintro _ ⟨q,hq,_,rfl⟩
    exact ordinary_radius hq hi

theorem radius_infinite_iff (hm : 0 < μ) :
    (distanceSet μ).Infinite ↔ (plainRadii μ).Infinite :=
  not_congr (one_radius_iff hm)

theorem target_iff_radius : (∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) ↔
    ∀ μ : ℝ, 0 < μ → {x | ∃ q, IsCentralConfig μ q ∧ ‖q 0‖^2 = x}.Finite :=
  ⟨fun μs _ hm => (one_radius_iff hm).mp (μs _ hm),
    fun rs _ hm => (one_radius_iff hm).mpr (rs _ hm)⟩

theorem target_iff_spoke : (∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) ↔
    ∀ μ : ℝ, 0 < μ → {x | ∃ q, IsCentralConfig μ q ∧ ‖q 0-q 5‖^2 = x}.Finite :=
  ⟨fun μs _ hm => (one_spoke_iff hm).mp (μs _ hm),
    fun rs _ hm => (one_spoke_iff hm).mpr (rs _ hm)⟩

end
end Six
#print axioms Six.one_radius_iff
#print axioms Six.radius_infinite_iff
#print axioms Six.target_iff_radius
#print axioms Six.target_iff_spoke

import Algebraic
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

/-- The exact target type of the upstream statement, without its stub. -/
def Target : Prop := ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite

theorem exact_reduction : Target ↔ ∀ μ : ℝ, 0 < μ → ¬ RealPole μ := by
  constructor
  · exact fun h μ hm hp => (pole_iff hm).mpr hp (h μ hm)
  · intro h μ hm
    by_contra hinf
    exact h μ hm ((pole_iff hm).mp hinf)

/-- A sufficient algebraic test. Its converse would require a real
realization result that the construction does not supply. -/
theorem sufficient (h : ∀ μ : ℝ, 0 < μ → ¬ AlgebraicPole μ) : Target := by
  intro μ hm
  by_contra hinf
  exact h μ hm (algebraic_of_infinite hm hinf)

example : (∀ μ : ℝ, 0 < μ → ¬ AlgebraicPole μ) →
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := sufficient
end Six

#print axioms Six.exact_reduction
#print axioms Six.sufficient

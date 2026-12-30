import HeavyStep1
import HeavyStep2
import HeavyStep3
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Six.Radial

theorem heavy_from_three_steps : ∀ μ : ℝ, 1 < μ → (distanceSet μ).Finite :=
  OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.main heavy_step_1 heavy_step_2 heavy_step_3

#print axioms heavy_from_three_steps

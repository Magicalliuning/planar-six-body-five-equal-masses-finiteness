import HeavySplit
import SeparatedGroups

namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

theorem heavy_step_3 : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.H3 := by
  simp only [OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.H3]
  intro μ hm c z w u V a b hc strict hsym hdiag hdist hcz hrz hcw hrw hen hv ha hb hab gz gw att
  have H : Window μ c u z w V a b :=
    ⟨zero_lt_one.trans hm,hv,⟨hsym,hdiag,hdist,⟨hcz,hrz⟩,⟨hcw,hrw⟩,hen⟩,ha,hb,hab,
      fun i => mul_le_mul (gz i) (gw i) zero_le zero_le,att⟩
  rintro ⟨d,U,hd,n,cl,ap,out⟩
  have S : Separated V z w b d U := ⟨n,cl,ap,out⟩
  exact S.impossible_ge_one H gz gw hd hm.le hc strict

end Six.Radial
#print axioms Six.Radial.heavy_step_3

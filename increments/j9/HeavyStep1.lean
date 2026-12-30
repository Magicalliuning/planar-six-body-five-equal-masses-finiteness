import HeavySplit
import GlobalBoth
import UnequalCrossing

namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

theorem heavy_step_1 : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.H1 := by
  intro μ hm inf
  obtain ⟨q,z,w,u,V,a,b,F,_,H,h5,_,_,dis⟩ :=
    unequal_crossing (zero_lt_one.trans hm) hm.ne' inf
  obtain ⟨gz,gw⟩ := window_global_both F H h5
  refine ⟨inertia μ q,z,w,u,V,a,b,F.positive,F.lower,H.E.symm,H.E.diag,H.E.dist,H.E.left.1,
    H.E.left.2,H.E.right.1,H.E.right.2,H.E.energy,H.hv,H.ap,H.bp,H.large,gz,gw,H.attains,?_⟩
  rcases dis with ⟨i,j,g,h,_⟩|⟨i,j,g,h,_⟩
  · exact ⟨i,j,.inr (le_antisymm (V.valuation.map_sub_le (gw i) (gw j)) g.cross),h⟩
  · exact ⟨i,j,.inl (le_antisymm (V.valuation.map_sub_le (gz i) (gz j)) g.cross),
       (mul_comm a b).trans_le h⟩

end Six.Radial
#print axioms Six.Radial.heavy_step_1

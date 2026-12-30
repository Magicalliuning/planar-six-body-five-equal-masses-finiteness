import EqualSplit
import GlobalBoth

namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

theorem equal_step_1 : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R2.H1 := by
  intro e
  have inf := Set.infinite_of_injective_forall_mem
    (s := distanceSet 1) (f := fun n => (e n).val)
    (fun _ _ h => e.injective (Subtype.ext h)) (fun n => (e n).property)
  obtain ⟨q,z,w,u,V,a,b,F,_,H,h5,_⟩ := pole_window zero_lt_one inf
  obtain ⟨gz,gw⟩ := window_global_both F H h5
  exact ⟨inertia 1 q,z,w,u,V,a,b,F.positive,F.lower,H.E.symm,H.E.diag,H.E.dist,
    H.E.left.1,H.E.left.2,H.E.right.1,H.E.right.2,H.E.energy,H.hv,
    H.ap,H.bp,H.large,gz,gw,H.attains⟩

end Six.Radial
#print axioms Six.Radial.equal_step_1

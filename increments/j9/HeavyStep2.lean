import HeavySplit
import ActiveTriples

namespace Six.Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

theorem heavy_step_2 : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.H2 := by
  simp only [OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.H2]
  intro μ hm c z w u V a b hc strict hsym hdiag hdist hcz hrz hcw hrw hen hv ha hb hab gz gw att
  have H : Window μ c u z w V a b :=
    ⟨zero_lt_one.trans hm,hv,⟨hsym,hdiag,hdist,⟨hcz,hrz⟩,⟨hcw,hrw⟩,hen⟩,ha,hb,hab,
      fun i => mul_le_mul (gz i) (gw i) zero_le zero_le,att⟩
  rintro ⟨i,j,h,hin⟩
  obtain ⟨p,q,d,maj⟩ := major_exists V u z w a b Finset.univ
    ⟨i,Finset.mem_univ _,j,Finset.mem_univ _,h,hin⟩
  refine ⟨d,?_,?_⟩
  · rcases maj with M|M
    · exact M.large
    · exact (mul_comm a b).trans_le M.large
  · rcases maj with M|M
    · rcases active_size_split M H hm.le gz gw with ⟨U,G,n⟩|⟨U,G,n⟩|⟨sz,sw⟩
      · exact .inl ⟨U,n,fun _ hi _ hj => G.close hi hj,
          fun _ hi _ hj ne => no_duplicate_in_active M H hm.le gz gw G hi hj ne,
          fun _ hi _ hj => G.out_gt hi hj⟩
      · obtain ⟨k,hk,l,hl,e⟩ := G.2
        have N := M.swap_of_cross H e (G.close hk hl)
        exact .inr ⟨U,n,fun _ hi _ hj => G.close hi hj,
          fun _ hi _ hj ne => no_duplicate_in_active N H.swap hm.le gw gz G hi hj ne,
          fun _ hi _ hj => G.out_gt hi hj⟩
      · exact (no_all_size_three_active_groups H strict hm gz gw M sz sw).elim
    · rcases active_size_split M H.swap hm.le gw gz with ⟨U,G,n⟩|⟨U,G,n⟩|⟨sw,sz⟩
      · exact .inr ⟨U,n,fun _ hi _ hj => G.close hi hj,
          fun _ hi _ hj ne => no_duplicate_in_active M H.swap hm.le gw gz G hi hj ne,
          fun _ hi _ hj => G.out_gt hi hj⟩
      · obtain ⟨k,hk,l,hl,e⟩ := G.2
        have N := M.swap_of_cross H.swap e (G.close hk hl)
        exact .inl ⟨U,n,fun _ hi _ hj => G.close hi hj,
          fun _ hi _ hj ne => no_duplicate_in_active N H hm.le gz gw G hi hj ne,
          fun _ hi _ hj => G.out_gt hi hj⟩
      · exact (no_all_size_three_active_groups H.swap strict hm gw gz M sw sz).elim

end Six.Radial
#print axioms Six.Radial.heavy_step_2

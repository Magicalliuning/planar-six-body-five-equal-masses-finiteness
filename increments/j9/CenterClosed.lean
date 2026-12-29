import CenterRigid
/-! There are no angular poles with a central label. The argument uses
only valuation inequalities and exact equalities in the original field. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

theorem no_extreme (D : Centered μ q o z w u) (hv : underC V) (B : TopPair V z i j) :
    False := by
  obtain ⟨k,l,t,T,rz,rw'⟩ := B.rigid D hv
  obtain ⟨cz,cw⟩ := T.full_center B D hv rz rw'
  have P := B.duo D
  have Q := P.reverse D hv
  have hk := T.members.1
  have fz := P.zero_force D cz cw hv hk
  have fw := Q.zero_force D.swap cw cz hv hk
  obtain ⟨ko,ki,kj⟩ := in_rest.mp hk
  have ne : z i*w k - w i*z k ≠ 0 := by
    intro h
    have e := congrArg V.valuation (sub_eq_zero.mp h)
    rw [map_mul,map_mul] at e
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (B.opp D hv hk)
      (B.less _ ki kj).le zero_le (D.pos hv P.ioff)).ne (e.symm.trans (mul_comm ..))
  have un : u k i ≠ 0 := by
    intro h
    have e := D.E.dist k i ki
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    exact zero_ne_one e
  obtain ⟨mi,mj⟩ := B.masses D hv
  rw [lin,mi,mj,one_mul,one_mul] at cz cw
  rw [mi,mj,one_mul,one_mul,force,force,eq_neg_of_add_eq_zero_right cz] at fz
  rw [mi,mj,one_mul,one_mul,force,force,eq_neg_of_add_eq_zero_right cw] at fw
  have impossible : (2:K)*u k i^3*(z i*w k - w i*z k) = 0 := by
    linear_combination (z k + z i)*fw - (w k + w i)*fz
  exact mul_ne_zero (mul_ne_zero twice_ne (pow_ne_zero _ un)) ne impossible

theorem no_separation (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o)
    (hj : j ≠ o) (lt : V.valuation (z i) < V.valuation (z j)) : False := by
  rcases extreme_pair D hv hi hj lt with ⟨a,b,B⟩|⟨a,b,B⟩
  · exact no_extreme D hv B
  · exact no_extreme D.swap hv B

end
end Six.Center

namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

theorem no_fixed_angle {μ : ℝ} {q : Config} {z w : Point} {u : Edges}
    (hm : 0 < μ) (F : FamilyPoint μ q z w u) (hs : PhysicalSigns u) :
    ¬ AngularCase q z w := by
  intro A
  obtain ⟨o,ho⟩ := Angle.angular_central hm F hs A
  have D := Center.of_point hm F A.1 ho
  obtain ⟨_,v,hv,_,i,j,hi,hj,lt⟩ := A
  exact Center.no_separation (i := i) (j := j) D hv (fun e => hi (e.symm ▸ ho)) (fun e => hj (e.symm ▸ ho)) lt

theorem radial_only {μ : ℝ} (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, FamilyPoint μ q z w u ∧ PhysicalSigns u ∧ RadialCase q z w u := by
  obtain ⟨q,z,w,u,F,hs,h⟩ := signed_radius_split hm hi
  exact ⟨q,z,w,u,F,hs,h.resolve_right (no_fixed_angle hm F hs)⟩

theorem sufficient_radial
    (radial : ∀ μ : ℝ, 0 < μ → ∀ q z w u, FamilyPoint μ q z w u → PhysicalSigns u →
      ¬ RadialCase q z w u) :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  intro μ hm
  by_contra hi
  obtain ⟨q,z,w,u,F,hs,h⟩ := radial_only hm hi
  exact radial μ hm q z w u F hs h

end Six
#print axioms Six.Center.no_extreme
#print axioms Six.no_fixed_angle
#print axioms Six.radial_only
#print axioms Six.sufficient_radial

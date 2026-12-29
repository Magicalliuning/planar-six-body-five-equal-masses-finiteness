import CenterPair
/-! Both leading sums hold with ordinary masses as weights.
Comparison of the two columns forces equal masses. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma small_const (hv : underC V) {x : K} (f : Fixed x) (sm : V.valuation x < 1) :
    x = 0 := by_contra fun nz => sm.ne (f.unit hv nz)

lemma fixed_real (x : ℝ) : Fixed (realK x) := ⟨_,rfl⟩

lemma TopPair.equal_mass (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : mass μ i = mass μ j := by
  have P := B.duo D
  have Q := P.reverse D hv
  have e := B.equal_radii D hv
  have eq : z i*w i = z j*w j := by rw [D.rad,D.rad,e]
  have id : realK (mass μ i ^ 2 - mass μ j ^ 2) * (z i*w i) =
      lin μ z i j * (m μ i*w i) - lin μ w i j * (m μ j*z j) := by
    rw [map_sub,map_pow,map_pow,real_mass,real_mass,lin,lin]
    linear_combination -(m μ j)^2*eq
  have sm : V.valuation (realK (mass μ i ^ 2 - mass μ j ^ 2)) < 1 := by
    rw [← mul_one (V.valuation (realK _)),← D.unit hv P.ioff,← map_mul,← map_mul,id,
      map_mul _ (z i) (w i),D.unit hv P.ioff]
    apply V.valuation.map_sub_lt
    · rw [map_mul,map_mul,mval hv D.hm,one_mul]
      exact (mul_lt_mul_of_pos_right (B.center D hv) (D.swap.pos hv P.ioff)).trans_eq
        (D.unit hv P.ioff)
    · rw [map_mul,map_mul,mval hv D.hm,one_mul,P.eq]
      exact (mul_lt_mul_of_pos_right (Q.center D.swap hv e) (D.pos hv P.ioff)).trans_eq
        (D.swap.unit hv P.ioff)
  have zero := realK.injective ((small_const hv (fixed_real _) sm).trans (map_zero realK).symm)
  exact (sq_eq_sq₀ (mass_pos D.hm i).le (mass_pos D.hm j).le).mp (sub_eq_zero.mp zero)

lemma TopPair.masses (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : m μ i = 1 ∧ m μ j = 1 := by
  have e := B.equal_mass D hv
  have hi : mass μ i = 1 := by
    by_cases h : i = 5
    · rw [e]; exact ordinary μ (by rintro rfl; exact B.ne h)
    · exact ordinary μ h
  rw [← real_mass,← real_mass,← e,hi,map_one]
  exact ⟨rfl,rfl⟩

lemma TopPair.distance (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) :
    V.valuation ((z i-z j)*(w i-w j) - realK (4*‖q i‖^2)) < 1 := by
  obtain ⟨mi,mj⟩ := B.masses D hv
  have P := B.duo D
  have e := B.equal_radii D hv
  have iz := B.center D hv
  have iw := (P.reverse D hv).center D.swap hv e
  rw [lin,mi,mj,one_mul,one_mul] at iz iw
  have ei : z i*w i = realK (‖q i‖^2) := D.rad i
  have ej : z j*w j = realK (‖q i‖^2) := by rw [e]; exact D.rad j
  have id : (z i-z j)*(w i-w j) - realK (4*‖q i‖^2) = -((z i+z j)*(w i+w j)) := by
    rw [map_mul,map_ofNat]
    linear_combination 2*ei + 2*ej
  rw [id,V.valuation.map_neg,map_mul]
  exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos iz iw.le zero_le
    (D.swap.pos hv P.ioff)).trans_eq (D.unit hv P.ioff)

end
end Six.Center
#print axioms Six.Center.TopPair.equal_mass

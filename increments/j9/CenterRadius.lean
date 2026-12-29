import CenterMass
/-! At an extreme binary the sum of the two internal work terms
is the signed inverse distance. Its square gives the radius test. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma close_mul (hv : underC V) {x y : K} {a b : ℝ}
    (hx : V.valuation (x-realK a) < 1) (hy : V.valuation (y-realK b) < 1) :
    V.valuation (x*y-realK (a*b)) < 1 := by
  have by' : V.valuation y ≤ 1 := by
    have e := V.valuation.map_add_le hy.le ((V.valuation_le_one_iff (realK b)).mpr (hv _))
    rwa [sub_add_cancel] at e
  rw [map_mul,show x*y-realK a * realK b = (x-realK a)*y + realK a*(y-realK b) by ring]
  apply V.valuation.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le by').trans_lt hx
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le
      ((V.valuation_le_one_iff (realK a)).mpr (hv _))).trans_lt hy

lemma TopPair.work (B : TopPair V z i j) (D : Centered μ q o z w u) (hv : underC V) :
    V.valuation (u i j - realK (2*coeff μ q o i*‖q i‖^2)) < 1 := by
  obtain ⟨mi,mj⟩ := B.masses D hv
  have P := B.duo D
  have eq := B.equal_radii D hv
  have e : coeff μ q o j = coeff μ q o i := by rw [coeff,coeff,invCube,invCube,eq]
  have L : Laws (m μ) z w u := cut_laws D.E (Equiv.refl _)
  have ei : z i*w i = realK (‖q i‖^2) := D.rad i
  have ej : z j*w j = realK (‖q i‖^2) := by rw [eq]; exact D.rad j
  have id : u i j - realK (2*coeff μ q o i*‖q i‖^2) =
      -((realK (coeff μ q o i)*z i - m μ j*force u z i j)*w i +
        (realK (coeff μ q o j)*z j - m μ i*force u z j i)*w j) := by
    rw [map_mul,map_mul,map_ofNat,e,mi,mj,L.flip j i]
    linear_combination realK (coeff μ q o i)*(ei+ej) - L.work i j B.ne
  rw [id,V.valuation.map_neg]
  apply V.valuation.map_add_lt
  · rw [map_mul]
    exact (mul_lt_mul_of_pos_right (P.row D hv) (D.swap.pos hv P.ioff)).trans_eq
      (D.unit hv P.ioff)
  · rw [map_mul]
    exact (mul_lt_mul_of_pos_right (P.flip.row D hv) (D.swap.pos hv P.joff)).trans_eq
      (D.unit hv P.joff)

theorem TopPair.radius (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : (‖q i‖^3 - mass μ o)^2 = 1/16 := by
  have e := B.work D hv
  have h := close_mul hv (close_mul hv e e) (B.distance D hv)
  rw [← sq (u i j),D.E.dist i j B.ne,← map_one realK,← map_sub] at h
  have val := realK.injective ((small_const hv (fixed_real _) h).trans (map_zero realK).symm)
  have rp := D.away (B.off D)
  have id : 1 - (2*coeff μ q o i*‖q i‖^2 * (2*coeff μ q o i*‖q i‖^2) * (4*‖q i‖^2)) =
      1 - 16*(‖q i‖^3 - mass μ o)^2 := by
    unfold coeff invCube
    field_simp
    ring
  rw [id] at val
  linarith only [val]

theorem TopPair.small (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : ‖q i‖^3 ≤ mass μ o + 1/4 := by
  have h := B.radius D hv
  nlinarith only [h,sq_nonneg (‖q i‖^3 - mass μ o - 1/4)]

end
end Six.Center
#print axioms Six.Center.TopPair.radius
#print axioms Six.Center.TopPair.small

import AngleWeight
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {i j : I} {b : V.ValueGroup}

lemma Units.distance_scale (H : Units V z w) (E : Equations μ c u z w)
    {i k : I} (lt : V.valuation (z k) < V.valuation (z i)) :
    V.valuation (u i k)^2 * (V.valuation (z i) / V.valuation (z k)) = 1 := by
  have h := congrArg V.valuation (E.dist i k (by rintro rfl; exact (lt_irrefl _ lt)))
  have lt' : V.valuation (w i) < V.valuation (w k) := by
    rw [H.rev,H.rev]; exact (inv_lt_inv₀ (H.left i) (H.left k)).mpr lt
  rw [map_mul,map_pow,map_mul,V.valuation.map_sub_eq_of_lt_left lt,
    V.valuation.map_sub_eq_of_lt_right lt',H.rev k,← div_eq_mul_inv,map_one] at h
  exact h

lemma Binary.large_side (B : Binary V z i j)
    (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ) (H : Units V z w)
    (other : level V z b = ({i,j} : Finset I)ᶜ) (lt : b < V.valuation (z i))
    (al : lin μ z i j * (m μ i * w i) = lin μ w i j * (m μ j * z j)) :
    V.valuation (weightFn μ z w i j) * (V.valuation (z i) / b)^3 ≤ 1 := by
  let S : Finset I := {i,j}
  have card : S.card = 2 := by simp [S,B.distinct]
  obtain ⟨l,hl⟩ : Sᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl,card]; decide)
  have zl : V.valuation (z l) = b := mem_level.mp (by rwa [other])
  have bp := (H.left l).trans_eq zl
  let r := V.valuation (z i) / b
  have rp : 0 < r := div_pos (H.left i) bp
  let d := V.valuation (u i l)
  have e : d^2 * r = 1 := by
    have h := H.distance_scale E (zl.trans_lt lt)
    rwa [zl] at h
  have cross {a k} (ha : a ∈ S) (hk : k ∈ Sᶜ) :
      V.valuation (force u z a k) ≤ d^3 * V.valuation (z i) := by
    have za : V.valuation (z a) = V.valuation (z i) := mem_level.mp (by rwa [B.pair])
    have zk : V.valuation (z k) = b := mem_level.mp (by rwa [other])
    have ak : V.valuation (z k) < V.valuation (z a) := by rw [za,zk]; exact lt
    have h := H.distance_scale E ak
    rw [za,zk] at h
    have eq : V.valuation (u a k) = d :=
      (sq_eq_sq₀ zero_le zero_le).mp (mul_right_cancel₀ rp.ne' (h.trans e.symm))
    rw [force,map_mul,map_pow,eq,V.valuation.map_sub_eq_of_lt_left ak,za]
  have small : V.valuation (lin μ z i j) ≤ d^3 * V.valuation (z i) := by
    have cut := center_cut E S
    have pair : lin μ z i j = ∑ a ∈ S, m μ a * z a := by
      unfold S lin
      rw [Finset.sum_pair B.distinct]
    rw [pair,cut]
    apply V.valuation.map_sum_le
    intro a ha
    rw [map_mul,mval hv hm,one_mul]
    unfold outsideForce
    apply V.valuation.map_sum_le
    intro k hk
    rw [map_mul,mval hv hm,one_mul]
    exact cross ha hk
  apply le_of_mul_le_mul_right _ (pow_pos (H.left i) 2)
  change V.valuation (weightFn μ z w i j) * r ^ 3 * V.valuation (z i) ^ 2 ≤ _
  rw [mul_right_comm,pair_modulus H hv hm al B,one_mul]
  calc
    _ ≤ (d ^ 3 * V.valuation (z i))^2 * r^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le small 2) zero_le
    _ = V.valuation (z i)^2 * (d^2*r)^3 := by
      rw [mul_pow,mul_pow (d^2),← pow_mul,← pow_mul,show 3*2 = (2:ℕ)*3 by decide, mul_assoc, mul_left_comm]
    _ = _ := by rw [e,one_pow,mul_one]

end
end Six.Angle
#print axioms Six.Angle.Binary.large_side

import DoubleFine
/-! The mass-weighted sum on the row determines the live link's
inverse cube. The sum of the two inverse distances has cost at most one. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

open Center

lemma DoubleRow.charge_live (g : DoubleRow V z w a b i j x)
    (H : Window μ c u z w V a b) (P : Quiet V z w u a b)
    (C : Centred μ V z w a b) (mi : i ≠ 5) (mj : j ≠ 5)
    (weak : Faint V u i j x) : Estimate V (u j x) 1 := by
  have e := C i g.first
  have row : group V z w a b i = {i,j,x} := by
    rw [group,g.row]
    apply Finset.inter_eq_left.mpr
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨g.first,g.second,g.third⟩
  have ix := gap_ne H.ap g.far
  have jx := gap_ne H.ap g.flip.far
  have ii : m μ i = 1 := by simp [m,ordinary μ mi]
  have jj : m μ j = 1 := by simp [m,ordinary μ mj]
  rw [row,Finset.sum_insert (by simp [g.ne,ix]),Finset.sum_pair jx,ii,jj,one_mul,one_mul] at e
  have s := (g.at_single H P weak).error H.E H.hm H.hv H.ap jx.symm
  rw [jj,one_mul,force,H.E.symm x j] at s
  have two : V.valuation 2 = 1 := by
    rw [← map_ofNat constC 2]; exact const_unit H.hv _ (by norm_num)
  let r := (mass μ x+2)/2
  have id : 2*(1-realK r*u j x^3)*z x =
      2*(z x-u j x^3*(z x-z j)) +
      u j x^3*((z i-z j)-(z i+(z j+m μ x*z x))) := by
    have eq : 2*realK r = m μ x + 2 := by
      rw [← map_ofNat realK 2,← real_mass,← map_add,← map_mul]
      congr 1; unfold r; ring
    linear_combination -(u j x^3*z x)*eq
  have small : V.valuation (2*(1-realK r*u j x^3)*z x) < a := by
    rw [id]
    apply V.valuation.map_add_lt
    · rw [map_mul,two,one_mul]; exact s
    · rw [map_mul,map_pow,g.live H P weak,one_pow,one_mul]
      exact V.valuation.map_sub_lt g.near e
  rw [map_mul,map_mul,two,one_mul,(corner_iff.mp g.third).1] at small
  have hr : 1 ≤ r := by unfold r; linarith [mass_pos H.hm x]
  obtain ⟨d,dp,dr⟩ := positive_cube_root (zero_lt_one.trans_le hr)
  have t := cube_bound H.hv dp dr (lt_of_mul_lt_mul_right
    (small.trans_eq (one_mul a).symm) H.ap.le)
  exact t.mono (inv_le_one_of_one_le₀
    ((pow_le_pow_iff_left₀ zero_le_one dp.le (by decide : 3 ≠ 0)).mp (by rw [one_pow,dr]; exact hr)))

lemma DoubleRow.charge (g : DoubleRow V z w a b i j x)
    (H : Window μ c u z w V a b) (P : Quiet V z w u a b)
    (C : Centred μ V z w a b) (mi : i ≠ 5) (mj : j ≠ 5) :
    Estimate V (u i x + u j x) 1 := by
  rcases g.faint_alternative H P with h|h
  · simpa only [zero_add] using (Estimate.small (h.small (g.pole H P))).add
      (g.charge_live H P C mi mj h)
  · simpa only [add_zero] using (g.flip.charge_live H P C mj mi h).add
      (Estimate.small (h.small (g.flip.pole H P)))

end
end Six.Radial
#print axioms Six.Radial.DoubleRow.charge

import FanPotential
/-! The remaining link in the four-label region joins the singleton
to a member of the triple. Its leading inverse cube is determined
by the weighted z moment. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint
variable {d : V.ValueGroup} {x y r s : I}

open Center

lemma Fan.sum (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (hx : x ∈ ({i,j,k}:Finset I)) :
    V.valuation (realK (loadMass μ {i,j,k}) * z x + m μ r*z r) < a := by
  have e := G.total H
  have rt : r ∉ ({i,j,k}:Finset I) := by simp [F.frame.ri,F.frame.rj,F.frame.rk]
  rw [F.frame.cut,Finset.sum_insert rt] at e
  have f : V.valuation (∑ t ∈ ({i,j,k}:Finset I), m μ t * (z x-z t)) < a := by
    apply smallSum H.ap
    intro t ht
    rw [map_mul,mval H.hv H.hm,one_mul]
    exact F.near x hx t ht
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at f
  have total : realK (loadMass μ {i,j,k}) = ∑ t ∈ ({i,j,k}:Finset I), m μ t := by
    rw [loadMass,map_sum]; rfl
  rw [total]
  convert V.valuation.map_add_lt f e using 2
  ring

lemma Fan.cubic (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (hx : x ∈ ({i,j,k}:Finset I))
    (iso : Solo V u z a r x) :
    V.valuation (1-realK ((loadMass μ S / loadMass μ {i,j,k}) * mass μ x)*u r x^3) < 1 := by
  let T : Finset I := {i,j,k}
  let L := loadMass μ T
  have lp : 0 < L := Finset.sum_pos (fun t _ => mass_pos H.hm t) ⟨_,hx⟩
  have rt : r ∉ T := by simp [T,F.frame.ri,F.frame.rj,F.frame.rk]
  have rx := gap_ne H.ap (F.far _ hx)
  have n := iso.error H.E H.hm H.hv H.ap rx
  have p := F.sum H G hx
  have mtot : loadMass μ S = mass μ r + L := by
    rw [F.frame.cut,loadMass,Finset.sum_insert rt]; rfl
  have small : V.valuation ((1-realK ((loadMass μ S / L)*mass μ x)*u r x^3)*z r) < a := by
    have val : V.valuation (m μ x*u r x^3) ≤ 1 := by
      rw [map_mul,mval H.hv H.hm,one_mul,map_pow]
      exact pow_le_one₀ zero_le (F.inverse_le H G hx)
    have e : (1-realK ((loadMass μ S / L)*mass μ x)*u r x^3)*z r =
        (z r-m μ x*force u z r x) - (m μ x*u r x^3)*((realK L*z x + m μ r*z r)/realK L) := by
      rw [mtot,map_mul,map_div₀,map_add,real_mass,real_mass,force]
      have nL := (map_ne_zero realK).mpr lp.ne'
      field_simp
      ring
    rw [e]
    apply V.valuation.map_sub_lt n
    rw [map_mul,V.valuation.map_div,const_val H.hv lp.ne',div_one]
    exact (mul_le_of_le_one_left zero_le val).trans_lt p
  rw [map_mul,F.top] at small
  exact lt_of_mul_lt_mul_right (small.trans_eq (one_mul a).symm) H.ap.le

end
end Six.Radial
#print axioms Six.Radial.Fan.cubic

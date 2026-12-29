import TriplePrice
/-! A single inequality treats one or two attachments to a rectangle.
Each three-label row is charged 2s² with s³ equal to the attached
mass plus three eighths. The three transversal links are charged separately. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma double_price (hm : 0 < μ) {r s t d : ℝ}
    (rp : 0 < r) (rr : r^3 = μ+3/8)
    (sp : 0 < s) (ss : s^3 = 1+3/8)
    (tp : 0 < t) (tt : t^3 = 1+μ)
    (dp : 0 < d) (dd : d^3 = 5+μ) :
    d*(2*r^2 + 2*s^2 + 2 + μ*t⁻¹) < 5*(2+μ) := by
  have L : 12*d ≤ 21+μ := by
    linarith only [dd,mul_nonneg (sq_nonneg (d-2)) (by positivity : 0 ≤ d+4)]
  have S : 2*s^2 ≤ 5/2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,ss]
    norm_num
  have R : 2*d*r^2 ≤ (5+μ)/6 + 8*(μ+3/8)/3 := by
    linarith only [dd,rr,mul_nonneg (sq_nonneg (d-2*r)) (by positivity : 0 ≤ d+4*r)]
  have T : d*t⁻¹ ≤ 7/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ tp]
    apply (pow_le_pow_iff_left₀ dp.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [dd,mul_pow,tt]
    linarith only [hm]
  linarith only [L,R,hm,mul_le_mul_of_nonneg_left S dp.le,mul_le_mul_of_nonneg_left T hm.le]

end
end Six.Radial
#print axioms Six.Radial.double_price

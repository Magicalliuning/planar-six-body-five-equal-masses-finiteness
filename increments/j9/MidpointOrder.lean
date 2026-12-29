import AxisRoots
/-! Signed midpoint elimination. The two normalized large-coordinate
equations have errors bounded by d⁻³. Their work identity controls both
the sum and the product of the two signed inverse ratios to that order. -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c M N L : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k l : I} {a b d : V.ValueGroup} {x y p q : K}

lemma four_quarter : (4:K)*realK (1/4) = 1 := by
  rw [← map_ofNat realK 4,← map_mul,show (4:ℝ)*(1/4)=1 by norm_num,map_one]

lemma num_val (hv : underC V) (n : ℕ) : V.valuation (n:K) ≤ 1 := by
  rw [← map_natCast constC]
  exact (V.valuation_le_one_iff _).mpr (hv _)

lemma four_val (hv : underC V) : V.valuation 4 = 1 := by
  rw [← map_ofNat constC 4]; exact const_unit hv _ (by norm_num)

lemma Test.normalized (h : Test V d 1 1 (1/4) x y p q) :
    Err V d (4+x^3*p) ∧ Err V d (4+y^3*(1-p)) ∧ Err V d (x+y+4) := by
  have e := h.first
  have f := h.second
  have g := h.work
  rw [map_one] at e f g
  have le := (four_val h.hv).le
  refine ⟨?_,?_,?_⟩
  · have t := e.mul le
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc,four_quarter,one_mul] at t
    exact t
  · have t := f.mul le
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc,four_quarter,one_mul] at t
    exact t
  · have t := g.mul le
    rw [one_mul,one_mul,one_mul,mul_add,mul_one,← mul_assoc,four_quarter,one_mul,add_comm] at t
    exact t

lemma poly_unit (h : Test V d 1 1 (1/4) x y p q) :
    V.valuation ((x*y)^2+4*(x*y)+64) = 1 := by
  have p := h.mid_lead.1.mul h.mid_lead.2 h.hv
  have k := ((p.pow h.hv 2).add ((Lead.exact_value V 4).mul p h.hv)).add (Lead.exact_value V 64)
  rw [map_ofNat,map_ofNat] at k
  exact k.unit h.hv (by norm_num)

lemma Test.product_control (h : Test V d 1 1 (1/4) x y p q) : Err V d (x*y-4) := by
  obtain ⟨f,g,s⟩ := h.normalized
  have mul : Err V d ((x*y)^3+4*x^3+4*y^3) := by
    have X : V.valuation (x^3) ≤ 1 := by rw [map_pow,h.xu,one_pow]
    have Y : V.valuation (y^3) ≤ 1 := by rw [map_pow,h.yu,one_pow]
    convert (f.mul Y).add (g.mul X) using 1
    ring
  have le : V.valuation ((x+y)^2-4*(x+y)+16-3*(x*y)) ≤ 1 := by
    have sum := V.valuation.map_add_le h.xu.le h.yu.le
    apply V.valuation.map_sub_le
    · apply V.valuation.map_add_le
      · apply V.valuation.map_sub_le
        · rw [map_pow]; exact pow_le_one₀ zero_le sum
        · rw [map_mul,four_val h.hv,one_mul]; exact sum
      · exact num_val h.hv 16
    · rw [map_mul,map_mul,h.xu,h.yu,one_mul,mul_one]; exact num_val h.hv 3
  apply Err.cancel _ (poly_unit h)
  convert mul.sub ((s.mul le).mul (four_val h.hv).le) using 1
  ring

theorem Test.square_error (h : Test V d 1 1 (1/4) x y p q) : Err V d ((x+2)^2) := by
  convert (h.normalized.2.2.mul h.xu.le).sub h.product_control using 1
  ring

lemma Err.strong (h : Err V d x) (big : 1 < d) : V.valuation x * d < 1 := by
  have lt : d < d^3 := by simpa only [pow_one] using pow_lt_pow_right₀ big (by decide : 1 < 3)
  by_cases zero : V.valuation x = 0
  · rw [zero,zero_mul]; exact one_pos
  exact (mul_lt_mul_of_pos_left lt (pos_of_ne_zero zero)).trans_le h

lemma Err.root (h : Err V d (x^2)) (big : 1 < d) : V.valuation x * d < 1 := by
  apply (pow_lt_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← map_pow]
  by_cases zero : V.valuation (x^2) = 0
  · rw [zero,zero_mul]; exact one_pos
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ big (by decide : 2 < 3))
    (pos_of_ne_zero zero)).trans_le h

theorem no_midpoint (h : Test V d 1 1 (1/4) x y p q) : False := by
  have e := h.normalized.1
  have small := h.square_error.root h.big
  have fourth : V.valuation (x^4-16) * d < 1 := by
    have le : V.valuation ((x-2)*(x^2+4)) ≤ 1 := by
      rw [map_mul]
      refine mul_le_one₀ ?_ zero_le ?_
      · exact V.valuation.map_sub_le h.xu.le (num_val h.hv 2)
      · apply V.valuation.map_add_le _ (four_val h.hv).le
        rw [map_pow,h.xu,one_pow]
    rw [show x^4-16=(x-2)*(x^2+4)*(x+2) by ring,map_mul,mul_assoc]
    exact (mul_le_of_le_one_left zero_le le).trans_lt small
  have bound : V.valuation (4*p+x)*d < 1 := by
    have t := (e.mul (four_val h.hv).le).strong h.big
    have eq : V.valuation (4*p+x) = V.valuation (x^3*(4*p+x)) := by
      rw [map_mul,map_pow,h.xu,one_pow,one_mul]
    rw [eq,show x^3*(4*p+x)=4*(4+x^3*p)+(x^4-16) by ring]
    exact (mul_le_mul_of_nonneg_right (V.valuation.map_add ..) zero_le).trans_lt
      (Fine.max_times t fourth)
  have id : 4*p*(realK 1+realK (1/4)*x^3*q)=4*p+x := by
    rw [map_one]
    linear_combination x^3*p*q*four_quarter + x*h.metric
  rw [← id,map_mul,map_mul,four_val h.hv,h.pu,one_mul,one_mul] at bound
  exact h.raised.not_ge bound.le

end
end Six.Midpoint
#print axioms Six.Midpoint.Test.product_control
#print axioms Six.Midpoint.no_midpoint

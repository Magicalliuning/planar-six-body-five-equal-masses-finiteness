import DoubleScale
/-! The required precision is one extra inverse-distance factor.
This comparison works over the whole valuation group. It needs neither
an ordered residue field nor a Laurent-series derivation. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

def Fine (V : ValuationSubring K) (d p : V.ValueGroup) (x y : K) :=
  V.valuation (x-y) * d < p

namespace Fine
variable {p q d : V.ValueGroup} {x y t s : K}

lemma refl (d : V.ValueGroup) (x : K) (hp : 0 < p) :
    Fine V d p x x := by simp [Fine,hp]

lemma symm (h : Fine V d p x y) : Fine V d p y x := by
  unfold Fine at *
  rwa [V.valuation.map_sub_swap]

lemma max_times {u v : V.ValueGroup} (h : u*d < p) (g : v*d < p) :
    max u v * d < p := by
  rcases le_total u v with l|l
  · rwa [max_eq_right l]
  · rwa [max_eq_left l]

lemma trans (h : Fine V d p x y) (g : Fine V d p y t) : Fine V d p x t := by
  unfold Fine at *
  rw [← sub_add_sub_cancel x y t]
  exact (mul_le_mul_of_nonneg_right (V.valuation.map_add ..) zero_le).trans_lt
    (max_times h g)

lemma add (h : Fine V d p x y) (g : Fine V d p t s) : Fine V d p (x+t) (y+s) := by
  unfold Fine at *
  rw [show x+t-(y+s) = (x-y)+(t-s) by ring]
  exact (mul_le_mul_of_nonneg_right (V.valuation.map_add ..) zero_le).trans_lt
    (max_times h g)

lemma neg (h : Fine V d p x y) : Fine V d p (-x) (-y) := by
  unfold Fine at *
  rw [neg_sub_neg,V.valuation.map_sub_swap]; exact h

lemma mul (h : Fine V d p x y) (g : Fine V d q t s)
    (hp : 0 < p) (hq : 0 < q) (hy : V.valuation y ≤ p) (ht : V.valuation t ≤ q) :
    Fine V d (p*q) (x*t) (y*s) := by
  unfold Fine at *
  rw [show x*t-y*s = (x-y)*t+y*(t-s) by ring]
  apply (mul_le_mul_of_nonneg_right (V.valuation.map_add ..) zero_le).trans_lt
  apply max_times
  · rw [map_mul,mul_right_comm]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h ht zero_le hq
  · rw [map_mul,mul_assoc]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hy g zero_le hp

lemma square (h : Fine V d p x y) (hp : 0 < p) (hx : V.valuation x ≤ p)
    (hy : V.valuation y ≤ p) : Fine V d (p^2) (x^2) (y^2) := by
  rw [sq,sq,sq]; exact h.mul h hp hp hy hx

lemma factor (h : Fine V d p (t*x) (t*y)) (ht : V.valuation t = 1) :
    Fine V d p x y := by
  unfold Fine at *
  rwa [← mul_sub,map_mul,ht,one_mul] at h

lemma scale (h : Fine V d p x y) (ht : V.valuation t ≤ 1) :
    Fine V d p (t*x) (t*y) := by
  unfold Fine at *
  rw [← mul_sub,map_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le ht) zero_le).trans_lt h

end Fine

lemma scale_gap {p q d : V.ValueGroup} (big : 1 < d) (four : d^4 = p*q)
    {x : K} (le : p * V.valuation x ≤ d) :
    V.valuation x * d < q := by
  have dp := zero_lt_one.trans big
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p from zero_le)
  rw [← mul_assoc,← four]
  apply (mul_le_mul_of_nonneg_right le dp.le).trans_lt
  rw [← sq]
  exact pow_lt_pow_right₀ big (by decide)

end
end Six.Radial
#print axioms Six.Radial.Fine.mul
#print axioms Six.Radial.scale_gap

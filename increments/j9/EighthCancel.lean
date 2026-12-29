import Fine
/-! A bounded sum of opposite poles vanishes to leading order
if the eighth powers agree one order more closely. Three successive
differences of squares suffice, in any rank. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {p d : V.ValueGroup} {x y : K}

lemma val_two (hv : underC V) : V.valuation 2 = 1 := by
  rw [← map_ofNat constC 2]; exact const_unit hv _ (by norm_num)

lemma doubled (hv : underC V) (h : V.valuation x = p)
    (cl : V.valuation (x-y) < p) : V.valuation (x+y) = p := by
  have e : V.valuation (2*x) = p := by rw [map_mul,val_two hv,h,one_mul]
  have eq := V.valuation.map_sub_eq_of_lt_left (cl.trans_eq e.symm)
  rw [show 2*x-(x-y)=x+y by ring,e] at eq
  exact eq

lemma sq_close (pos : 0 < d) (h : V.valuation x = d) (g : V.valuation y = d)
    (cl : V.valuation (x-y) < d) : V.valuation (x^2-y^2) < d^2 := by
  rw [sq_sub_sq,map_mul,sq]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (V.valuation.map_add_le h.le g.le) cl zero_le pos

theorem eighth_cancel (hv : underC V) (big : 1 < d) (ex : V.valuation x = d)
    (ey : V.valuation y = d) (bounded : V.valuation (x+y) ≤ 1)
    (fine : Fine V d ((d^4)^2) (x^8) (y^8)) : V.valuation (x+y) < 1 := by
  have dp := zero_lt_one.trans big
  have n : V.valuation (x - -y) < d := by rw [sub_neg_eq_add]; exact bounded.trans_lt big
  have h1 := doubled hv ex n
  rw [← sub_eq_add_neg] at h1
  have n2 := sq_close dp ex ((V.valuation.map_neg y).trans ey) n
  rw [neg_sq] at n2
  have x2 : V.valuation (x^2) = d^2 := by rw [map_pow,ex]
  have y2 : V.valuation (y^2) = d^2 := by rw [map_pow,ey]
  have h2 := doubled hv x2 n2
  have n4 := sq_close (pow_pos dp _) x2 y2 n2
  have h4 := doubled hv (show V.valuation ((x^2)^2) = (d^2)^2 by rw [map_pow,x2]) n4
  have id : x^8-y^8 =
      ((x^2)^2+(y^2)^2)*((x^2+y^2)*((x+y)*(x-y))) := by ring
  unfold Fine at fine
  rw [id,map_mul,map_mul,map_mul,h4,h2,h1] at fine
  have mul : (d^2)^2*(d^2*(V.valuation (x+y)*d))*d = V.valuation (x+y)*(d^4)^2 := by
    rw [show d^4 = d^2*d^2 by rw [← pow_add]]
    simp only [sq]
    ac_rfl
  rw [mul] at fine
  exact lt_of_mul_lt_mul_right (fine.trans_eq (one_mul _).symm) zero_le

end
end Six.Radial
#print axioms Six.Radial.eighth_cancel

import LimitEnergy
/-! Leading complex constants represented inside the original
valued field. All denominators in the operations below are checked. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def Lead (V : ValuationSubring K) (x : K) (v : ℂ) := V.valuation (x-constC v) < 1

namespace Lead
variable {x y : K} {r s : ℂ}

lemma exact_value (V : ValuationSubring K) (r : ℂ) : Lead V (constC r) r := by simp [Lead]

lemma one (V : ValuationSubring K) : Lead V 1 1 := by simp [Lead]

lemma zero (h : V.valuation x < 1) : Lead V x 0 := by simpa [Lead] using h

lemma bound (h : Lead V x r) (hv : underC V) : V.valuation x ≤ 1 := by
  have e := V.valuation.map_add_le (show V.valuation (x-constC r) < 1 from h).le
    ((V.valuation_le_one_iff _).mpr (hv r))
  rwa [sub_add_cancel] at e

lemma unit (h : Lead V x r) (hv : underC V) (n : r ≠ 0) : V.valuation x = 1 := by
  have e := const_unit hv r n
  have t := V.valuation.map_add_eq_of_lt_right
    ((show V.valuation (x-constC r) < 1 from h).trans_eq e.symm)
  rwa [sub_add_cancel,e] at t

lemma small_iff (h : Lead V x r) (hv : underC V) : V.valuation x < 1 ↔ r = 0 := by
  constructor
  · exact fun t => by_contra fun n => t.ne (h.unit hv n)
  · rintro rfl
    simpa [Lead] using h

lemma unique (h : Lead V x r) (g : Lead V x s) (hv : underC V) : r = s := by
  unfold Lead at h g
  have t := V.valuation.map_sub_lt g h
  rw [sub_sub_sub_cancel_left,← map_sub] at t
  exact sub_eq_zero.mp (by_contra fun ne => t.ne (const_unit hv _ ne))

lemma transfer (h : Lead V x r) (d : V.valuation (y-x) < 1) : Lead V y r := by
  unfold Lead at *
  simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt d h

lemma add (h : Lead V x r) (g : Lead V y s) : Lead V (x+y) (r+s) := by
  unfold Lead at *
  rw [map_add,show x+y-(constC r+constC s) = x-constC r+(y-constC s) by ring]
  exact V.valuation.map_add_lt h g

lemma mul (h : Lead V x r) (g : Lead V y s) (hv : underC V) : Lead V (x*y) (r*s) := by
  have le := g.bound hv
  unfold Lead at *
  rw [map_mul,show x*y-constC r*constC s = (x-constC r)*y+constC r*(y-constC s) by ring]
  apply V.valuation.map_add_lt
  · rw [map_mul]; exact (mul_le_of_le_one_right zero_le le).trans_lt h
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le
      ((V.valuation_le_one_iff _).mpr (hv r))).trans_lt g

lemma pow (h : Lead V x r) (hv : underC V) (n : ℕ) : Lead V (x^n) (r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one V
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h hv

lemma inv (h : Lead V x r) (hv : underC V) (n : r ≠ 0) : Lead V x⁻¹ r⁻¹ := by
  have e := h.unit hv n
  have nx := V.valuation.pos_iff.mp (zero_lt_one.trans_eq e.symm)
  have nr := (map_ne_zero constC).mpr n
  unfold Lead at *
  rw [map_inv₀,show x⁻¹ - (constC r)⁻¹ = (constC r-x)/(x*constC r) by field_simp,
    V.valuation.map_div,map_mul,e,const_unit hv _ n,one_mul,div_one,V.valuation.map_sub_swap]
  exact h

lemma div (h : Lead V x r) (g : Lead V y s) (hv : underC V) (n : s ≠ 0) :
    Lead V (x/y) (r/s) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hv n) hv

lemma root2 (h : Lead V (x^2) r) : ∃ d : ℂ, d^2 = r ∧ Lead V x d := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 2)
  by_contra! no
  have l : 1 ≤ V.valuation (x-constC d) := le_of_not_gt (no d hd)
  have e : (-d)^2 = r := by rwa [neg_sq]
  have p : 1 ≤ V.valuation (x-constC (-d)) := le_of_not_gt (no _ e)
  unfold Lead at h
  rw [← hd,map_pow,sq_sub_sq,map_mul] at h
  rw [map_neg,sub_neg_eq_add] at p
  exact h.not_ge (one_le_mul_of_one_le_of_one_le p l)

lemma root3 (h : Lead V (x^3) r) : ∃ d : ℂ, d^3 = r ∧ Lead V x d := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 3)
  unfold Lead at h
  rw [← hd,map_pow] at h
  obtain ⟨a,ha,e⟩ := cube_specialize h
  exact ⟨a,ha.trans hd,e⟩

end Lead

end
end Six.Radial
#print axioms Six.Radial.Lead.root2
#print axioms Six.Radial.Lead.root3

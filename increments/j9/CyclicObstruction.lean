import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Exact algebraic test on cyclic inverse distances of a unit-mass
triple. If the leading forces in one column cancel, then two leading
net forces in the opposite column cannot coincide. -/
namespace Six.Cancellation
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {x y z : F}

def EqualNet (p q : F) : Prop := p + q = 2 ∨ 2*p = 1+q ∨ 2*q = 1+p

lemma pair_impossible (sum : 1+x+y = 0) (cubic : x^3*y^3 + x^3 + y^3 = 0)
    (four : x^4+y^4 = 2) : False := by
  have yx : y = -1-x := by linear_combination sum
  subst y
  let p := x*(-1-x)
  have P : p^3+3*p-1 = 0 := by
    unfold p
    linear_combination cubic
  have Q : 2*p^2-4*p-1 = 0 := by
    unfold p
    linear_combination four
  have Z : 15*p = 0 := by linear_combination 2*P - (p+2)*Q
  have eq := (mul_eq_zero.mp Z).resolve_left (by norm_num : (15:F) ≠ 0)
  rw [eq] at P
  norm_num at P

lemma homogeneous (nz : z ≠ 0) (sum : z+x+y = 0)
    (cubic : x^3*y^3 + z^3*x^3 + z^3*y^3 = 0)
    (four : x^4+y^4 = 2*z^4) : False := by
  apply pair_impossible (x := x/z) (y := y/z)
  · field_simp
    linear_combination sum
  · field_simp
    linear_combination cubic
  · field_simp
    linear_combination four

lemma no_net (nx : x ≠ 0) (ny : y ≠ 0) (sum : 1+x+y = 0)
    (cubic : x^3*y^3+x^3+y^3=0) (net : EqualNet (x^4) (y^4)) : False := by
  rcases net with h|h|h
  · exact pair_impossible sum cubic h
  · apply homogeneous (x := 1) (y := y) nx
    · linear_combination sum
    · linear_combination cubic
    · linear_combination -h
  · apply homogeneous (x := 1) (y := x) ny
    · linear_combination sum
    · linear_combination cubic
    · linear_combination -h

def Mid (r s : F) := r = s ∨ r = 1 ∨ s = 1

omit [CharZero F] in
lemma equal_or_mid {p q r s : F} (net : EqualNet p q) (gaps : 1+r+s=0)
    (work : 1+p*r+q*s = 0) : (p=1 ∧ q=1) ∨ Mid r s := by
  rcases net with h|h|h
  · have eq : (p-1)*(r-s) = 0 := by linear_combination work - gaps - s*h
    rcases mul_eq_zero.mp eq with e|e
    · exact .inl ⟨sub_eq_zero.mp e,by linear_combination h-e⟩
    · exact .inr (.inl (sub_eq_zero.mp e))
  · have eq : (p-1)*(s-1) = 0 := by linear_combination work - p*gaps + s*h
    rcases mul_eq_zero.mp eq with e|e
    · exact .inl ⟨sub_eq_zero.mp e,by linear_combination 2*e-h⟩
    · exact .inr (.inr (.inr (sub_eq_zero.mp e)))
  · have eq : (q-1)*(r-1) = 0 := by linear_combination work - q*gaps + r*h
    rcases mul_eq_zero.mp eq with e|e
    · exact .inl ⟨by linear_combination 2*e-h,sub_eq_zero.mp e⟩
    · exact .inr (.inr (.inl (sub_eq_zero.mp e)))

end
end Six.Cancellation
#print axioms Six.Cancellation.no_net
#print axioms Six.Cancellation.equal_or_mid

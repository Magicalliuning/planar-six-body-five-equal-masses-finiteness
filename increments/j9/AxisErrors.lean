import AxisThree
/-! At inverse scale d use the error bound d⁻³.
Products by bounded quantities preserve this precision. -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c M N L : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k l : I} {a b d : V.ValueGroup} {x y p q : K}

def Err (V : ValuationSubring K) (d : V.ValueGroup) (x : K) :=
  V.valuation x * d^3 ≤ 1

namespace Err
lemma neg (h : Err V d x) : Err V d (-x) := by unfold Err at *; rwa [V.valuation.map_neg]

lemma add (h : Err V d x) (g : Err V d y) : Err V d (x+y) := by
  unfold Err at *
  apply (mul_le_mul_of_nonneg_right (V.valuation.map_add ..) zero_le).trans
  rcases le_total (V.valuation x) (V.valuation y) with l|l
  · rwa [max_eq_right l]
  · rwa [max_eq_left l]

lemma sub (h : Err V d x) (g : Err V d y) : Err V d (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma mul (h : Err V d x) (hy : V.valuation y ≤ 1) : Err V d (y*x) := by
  unfold Err at *
  rw [map_mul,mul_assoc]
  exact mul_le_one₀ hy zero_le h

lemma real (h : Err V d x) (hv : underC V) (m : ℝ) : Err V d (realK m*x) :=
  h.mul ((V.valuation_le_one_iff _).mpr (hv _))

lemma cancel (h : Err V d (y*x)) (hy : V.valuation y = 1) : Err V d x := by
  unfold Err at *
  rwa [map_mul,hy,one_mul] at h

lemma small (h : Err V d x) (big : 1 < d) : V.valuation x < 1 := by
  by_contra! ge
  exact (one_lt_pow₀ big (by decide : 3 ≠ 0)).not_ge ((le_mul_of_one_le_left zero_le ge).trans h)

end Err

structure Test (V : ValuationSubring K) (d : V.ValueGroup) (M N L : ℝ)
    (x y p q : K) : Prop where
  hv : underC V
  big : 1 < d
  mp : 0 < M
  np : 0 < N
  lp : 0 < L
  xu : V.valuation x = 1
  yu : V.valuation y = 1
  pu : V.valuation p = 1
  qu : V.valuation q = 1
  scalar : V.valuation ((realK M + realK N)*p-realK N) < 1
  first : Err V d (realK N + realK L*x^3*p)
  second : Err V d (realK M + realK L*y^3*(1-p))
  metric : x^2*(p*q) = 1
  metric' : y^2*((1-p)*(1-q)) = 1
  raised : 1 < V.valuation (realK N + realK L*x^3*q) * d

lemma Test.work (h : Test V d M N L x y p q) :
    Err V d (realK M*realK N + realK L*(realK M*x + realK N*y)) := by
  have le : V.valuation (1-q) ≤ 1 := V.valuation.map_sub_le (map_one _).le h.qu.le
  have eq : realK M*realK N + realK L*(realK M*x + realK N*y) =
      realK M*(q*(realK N+realK L*x^3*p)) + realK N*((1-q)*(realK M+realK L*y^3*(1-p))) := by
    linear_combination -realK M*realK L*x*h.metric - realK N*realK L*y*h.metric'
  rw [eq]
  exact ((h.first.mul h.qu.le).real h.hv M).add ((h.second.mul le).real h.hv N)

lemma Test.p_other (h : Test V d M N L x y p q) : V.valuation (1-p) = 1 := by
  have e := congrArg V.valuation h.metric'
  rw [map_mul,map_pow,h.yu,one_pow,one_mul,map_mul,map_one] at e
  have l := V.valuation.map_sub_le (map_one V.valuation).le h.pu.le
  have r := V.valuation.map_sub_le (map_one V.valuation).le h.qu.le
  exact l.antisymm (e.symm.trans_le (mul_le_of_le_one_right zero_le r))

end
end Six.Midpoint
#print axioms Six.Midpoint.Test.work

import CrossResidue
import CyclicTest
import Mathlib.Algebra.CharP.Algebra
/-! A bounded expression and its actual residue. In this argument
comparison takes place in the residue field, without any map back to ℂ. -/
namespace Six.Cancellation
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y z' : K} {r s : ResidueField V}

def Rep (V : ValuationSubring K) (x : K) (r : ResidueField V) :=
  ∃ t : V, t.val = x ∧ residue V t = r

lemma ratio (p : 0 < V.valuation x) (l : V.valuation y ≤ V.valuation x) :
    ∃ r : ResidueField V, Rep V (y/x) r := by
  have m : y/x ∈ V := by rwa [← V.valuation_le_one_iff,V.valuation.map_div,div_le_one₀ p]
  exact ⟨_,⟨_,m⟩,rfl,rfl⟩

lemma Rep.one (V : ValuationSubring K) : Rep V 1 1 := ⟨1,rfl,map_one _⟩
lemma Rep.two (V : ValuationSubring K) : Rep V 2 2 := by
  exact ⟨1+1,by change (1:K)+1=2; norm_num,by rw [map_add,map_one]; norm_num⟩

lemma Rep.add (h : Rep V x r) (g : Rep V y s) : Rep V (x+y) (r+s) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p+q,rfl,map_add ..⟩

lemma Rep.sub (h : Rep V x r) (g : Rep V y s) : Rep V (x-y) (r-s) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p-q,rfl,map_sub ..⟩

lemma Rep.mul (h : Rep V x r) (g : Rep V y s) : Rep V (x*y) (r*s) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p*q,rfl,map_mul ..⟩

lemma Rep.pow (h : Rep V x r) (n : ℕ) : Rep V (x^n) (r^n) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨p^n,rfl,map_pow ..⟩

lemma Rep.zero_iff (h : Rep V x r) : r = 0 ↔ V.valuation x < 1 := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact res_zero p

lemma Rep.unique (h : Rep V x r) (g : Rep V x s) : r = s := by
  apply sub_eq_zero.mp
  exact (h.sub g).zero_iff.mpr (by simp)

lemma Rep.negligible (h : Rep V (y/x) r) (p : 0 < V.valuation x)
    (d : V.valuation y < V.valuation x) : r = 0 :=
  h.zero_iff.mpr (by rwa [V.valuation.map_div,div_lt_one₀ p])

lemma Rep.sum_zero (h : Rep V (y/x) r) (g : Rep V (z'/x) s)
    (p : 0 < V.valuation x) (lt : V.valuation (x+y+z') < V.valuation x) :
    1+r+s = 0 := by
  apply Rep.negligible (x := x) (y := x+y+z') _ p lt
  rw [add_div,add_div,div_self (V.valuation.pos_iff.mp p)]
  exact ((Rep.one V).add h).add g

def Net (V : ValuationSubring K) (F G H : K) (a : V.ValueGroup) :=
  V.valuation (G+H-2*F) < a ∨ V.valuation (2*G-F-H) < a ∨ V.valuation (2*H-F-G) < a

lemma Rep.net (h : Rep V (y/x) r) (g : Rep V (z'/x) s)
    (p : 0 < V.valuation x) (n : Net V x y z' (V.valuation x)) : EqualNet r s := by
  have nx := V.valuation.pos_iff.mp p
  rcases n with e|e|e
  · left
    apply sub_eq_zero.mp
    apply Rep.negligible _ p e
    rw [sub_div,add_div,mul_div_cancel_right₀ _ nx]
    exact (h.add g).sub (Rep.two V)
  · right; left
    apply sub_eq_zero.mp
    rw [← sub_sub]
    apply Rep.negligible _ p e
    rw [sub_div,sub_div,div_self nx,mul_div_assoc]
    exact (((Rep.two V).mul h).sub (Rep.one V)).sub g
  · right; right
    apply sub_eq_zero.mp
    rw [← sub_sub]
    apply Rep.negligible _ p e
    rw [sub_div,sub_div,div_self nx,mul_div_assoc]
    exact (((Rep.two V).mul g).sub (Rep.one V)).sub h

end
end Six.Cancellation
#print axioms Six.Cancellation.Rep.net

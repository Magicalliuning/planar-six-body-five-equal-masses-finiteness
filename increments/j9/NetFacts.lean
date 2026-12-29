import CyclicReduction
import UnequalGaps
/-! If one edge strictly dominates, the three vertex imbalances
have distinct leading values. Rotating the three cyclic edges gives
the same test at each edge. -/
namespace Six.Cancellation
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y t : K}

def peak (V : ValuationSubring K) (x y t : K) :=
  max (V.valuation x) (max (V.valuation y) (V.valuation t))

lemma peak_cycle (V : ValuationSubring K) (x y t : K) :
    peak V y t x = peak V x y t := by
  unfold peak; rw [← max_assoc,max_comm]

lemma Net.rotate (h : Net V x y t a) : Net V y t x a := by
  rcases h with h|h|h
  · right; right
    rwa [show 2*x-y-t = -(y+t-2*x) by ring,V.valuation.map_neg]
  · left
    rwa [show t+x-2*y = -(2*y-x-t) by ring,V.valuation.map_neg]
  · right; left
    rwa [show 2*t-y-x = 2*t-x-y by ring]

lemma Net.cycle (h : Net V x y t (peak V x y t)) : Net V y t x (peak V y t x) := by
  rw [peak_cycle]; exact h.rotate

lemma Net.no_lone (h : Net V x y t (peak V x y t)) (hv : underC V)
    (hy : V.valuation y < V.valuation x) (ht : V.valuation t < V.valuation x) : False := by
  have tw : V.valuation 2 = 1 := by rw [← map_ofNat constC 2]; exact const_unit hv _ (by norm_num)
  have h2 (p : K) : V.valuation (2*p) = V.valuation p := by rw [map_mul,tw,one_mul]
  rw [peak,max_eq_left (max_le hy.le ht.le)] at h
  rcases h with h|h|h
  · rw [V.valuation.map_sub_eq_of_lt_right
      ((V.valuation.map_add_lt hy ht).trans_eq (h2 x).symm),h2] at h
    exact lt_irrefl _ h
  · rw [show 2*y-x-t = (2*y-t)-x by ring,V.valuation.map_sub_eq_of_lt_right
      (V.valuation.map_sub_lt ((h2 y).trans_lt hy) ht)] at h
    exact lt_irrefl _ h
  · rw [show 2*t-x-y = (2*t-y)-x by ring,V.valuation.map_sub_eq_of_lt_right
      (V.valuation.map_sub_lt ((h2 t).trans_lt ht) hy)] at h
    exact lt_irrefl _ h

end
end Six.Cancellation
#print axioms Six.Cancellation.Net.no_lone

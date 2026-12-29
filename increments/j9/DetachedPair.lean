import LinkTest
/-! An exterior pair separated from all four corner labels in both
directions either disappears in the potential or contributes a binary
at its own scale. This does not assume bounded exterior coordinates. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

def Detached (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :=
  ∀ i ∈ corners V z w a b, ∀ j ∉ corners V z w a b,
    a ≤ V.valuation (z i-z j) ∧ b ≤ V.valuation (w i-w j)

lemma Detached.swap (g : Detached V z w a b) : Detached V w z b a := by
  unfold Detached
  rw [corners_swap V z w]
  exact fun i hi j hj => (g i hi j hj).symm

lemma slope_error (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (ap : 0 < a) (ne : i ≠ j)
    (h : Solo V u z a i j) (g : Solo V u z a j i) :
    V.valuation (1 - realK (mass μ i + mass μ j) * u i j ^ 3) * V.valuation (z i-z j) < a := by
  have eq : (1 - realK (mass μ i + mass μ j) * u i j ^ 3) * (z i-z j) =
      (z i-m μ j*force u z i j) - (z j-m μ i*force u z j i) := by
    rw [force,force,E.symm j i,map_add,real_mass,real_mass]
    ring
  rw [← map_mul,eq]
  exact V.valuation.map_sub_lt (h.error E hm hv ap ne) (g.error E hm hv ap ne.symm)

lemma Detached.tail (g : Detached V z w a b) (H : Window μ c u z w V a b)
    (pair : (corners V z w a b)ᶜ = {i,j}) : Solo V u z b⁻¹ i j := by
  intro k ki kj
  have hi : i ∉ corners V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have hk : k ∈ corners V z w a b := Finset.notMem_compl.mp (by simp [pair,ki,kj])
  have h := g k hk i hi
  rw [force_flip H.E V k i]
  exact H.far_force h.1 h.2

lemma Detached.binary (g : Detached V z w a b) (H : Window μ c u z w V a b)
    (pair : (corners V z w a b)ᶜ = {i,j}) (ne : i ≠ j)
    (live : 1 ≤ V.valuation (u i j)) :
    V.valuation (1 - realK (mass μ i + mass μ j) * u i j ^ 3) < 1 := by
  have pair' : (corners V z w a b)ᶜ = {j,i} := by rw [pair,Finset.pair_comm]
  have s := slope_error H.E H.hm H.hv (inv_pos.mpr H.bp) ne (g.tail H pair) (g.tail H pair')
  have t := slope_error H.E.swap H.hm H.hv (inv_pos.mpr H.ap) ne
    (g.swap.tail H.swap (by rw [corners_swap V z w]; exact pair))
    (g.swap.tail H.swap (by rw [corners_swap V z w]; exact pair'))
  have e := congrArg V.valuation (H.E.dist i j ne)
  rw [map_mul,map_pow,map_mul,map_one] at e
  let l := V.valuation (1 - realK (mass μ i + mass μ j) * u i j ^ 3)
  have q : l^2 * (V.valuation (z i-z j) * V.valuation (w i-w j)) < 1 := by
    have f : b⁻¹*a⁻¹ < 1 := by rw [← mul_inv_rev]; exact inv_lt_one_of_one_lt₀ H.large
    rw [sq,mul_mul_mul_comm]
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos s t.le zero_le (inv_pos.mpr H.ap)).trans f
  have lt : l < V.valuation (u i j) := by
    by_contra! le
    exact q.not_ge (e.symm.trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le le 2) zero_le))
  rcases live.eq_or_lt with h|h
  · exact lt.trans_eq h.symm
  have big : V.valuation (u i j) ≤ V.valuation (realK (mass μ i+mass μ j)*u i j^3) := by
    rw [map_mul,map_pow,const_val H.hv
      (add_pos (mass_pos H.hm i) (mass_pos H.hm j)).ne',one_mul,pow_succ]
    exact le_mul_of_one_le_left zero_le (one_le_pow₀ live)
  have eq : l = V.valuation (realK (mass μ i+mass μ j)*u i j^3) :=
    V.valuation.map_sub_eq_of_lt_right ((map_one V.valuation).trans_lt (h.trans_le big))
  exact (lt.not_ge (big.trans_eq eq.symm)).elim

end
end Six.Radial
#print axioms Six.Radial.Detached.binary

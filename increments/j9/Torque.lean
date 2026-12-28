import SevenTriangle
/-! Crossed torque in the multiplicative valuation convention.
Compare Chen–Tong § No. 88, arXiv:2610.23329, and the earlier
closure_20261227/j9_no88/verified/FIRST_LIMIT.md. -/
namespace Six
open Cut
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {b : V.ValueGroup} {S : Finset I}

def torque (μ : ℝ) (u : Edges) (z w : Point) (i j : I) : K :=
  m μ i * m μ j * (w i * force u z i j - z i * force u w i j)

lemma torque_rows (h : Equations μ c u z w) (i : I) :
    ∑ j, torque μ u z w i j = 0 := by
  calc
    _ = ∑ j, (m μ i * w i * (m μ j * u i j ^ 3 * (z i - z j)) -
              m μ i * z i * (m μ j * u i j ^ 3 * (w i - w j))) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold torque force
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,h.left.2,h.right.2]
      ring

theorem torque_cut (h : Equations μ c u z w) (S : Finset I) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, torque μ u z w i j = 0 := by
  let T := torque μ u z w
  have flip (i j : I) : T i j = -(T j i) := by
    unfold T torque force
    rw [h.symm j i]
    ring
  have zero : ∑ i ∈ S, ∑ j ∈ S, T i j = 0 := by
    have e : (∑ i ∈ S, ∑ j ∈ S, T i j) = -(∑ i ∈ S, ∑ j ∈ S, T i j) := by
      conv => lhs; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => flip j i
    have hn : (2 : K) ≠ 0 := by
      rw [← map_ofNat constC 2,map_ne_zero]
      norm_num
    apply mul_left_cancel₀ hn
    rw [two_mul,mul_zero]
    exact eq_neg_iff_add_eq_zero.mp e
  change ∑ i ∈ S, ∑ j ∈ Sᶜ, T i j = 0
  conv => lhs; rw [← zero_add (∑ i ∈ S, ∑ j ∈ Sᶜ, T i j),← zero,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_add_sum_compl]
  exact torque_rows h i

/-- This includes the crossed part of diagram 88 and does not require
complete subgraphs, a particular cardinality or an assumption on rank. -/
structure Cross (V : ValuationSubring K) (b : V.ValueGroup) (S : Finset I)
    (z w : Point) : Prop where
  pos : 0 < b
  core : ∀ i ∈ S, V.valuation (z i) < b ∧ V.valuation (w i) = b
  wing : ∀ j ∈ Sᶜ, V.valuation (w j) < b ∧ V.valuation (z j) = b

lemma Cross.sizes (g : Cross V b S z w) (h : Equations μ c u z w)
    {i j} (hi : i ∈ S) (hj : j ∈ Sᶜ) :
    V.valuation (z i - z j) = b ∧ V.valuation (w i - w j) = b ∧
    V.valuation (u i j) * b = 1 := by
  obtain ⟨zi,wi⟩ := g.core i hi
  obtain ⟨wj,zj⟩ := g.wing j hj
  have Z := (V.valuation.map_sub_eq_of_lt_right (zi.trans_eq zj.symm)).trans zj
  have W := (V.valuation.map_sub_eq_of_lt_left (wj.trans_eq wi.symm)).trans wi
  have ne : i ≠ j := by rintro rfl; exact zi.ne zj
  have hh := congrArg V.valuation (h.dist i j ne)
  rw [map_mul,map_pow,map_mul,Z,W,map_one] at hh
  refine ⟨Z,W,(sq_eq_sq₀ zero_le zero_le).mp ?_⟩
  rw [mul_pow,one_pow,sq b,hh]

lemma Cross.error (g : Cross V b S z w) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) {i j} (hi : i ∈ S) (hj : j ∈ Sᶜ)
    {a : K} (ha : V.valuation a = b) :
    V.valuation (a * (pair (m μ) u i j - torque μ u z w i j)) < 1 := by
  have ne : i ≠ j := by rintro rfl; exact (Finset.mem_compl.mp hj) hi
  obtain ⟨Z,W,U⟩ := g.sizes h hi hj
  have hL : Laws (m μ) z w u := cut_laws h (Equiv.refl _)
  have E : pair (m μ) u i j - torque μ u z w i j =
      m μ i * m μ j * (z i * force u w i j - w j * force u z i j) := by
    unfold torque pair
    linear_combination -(m μ i * m μ j) * hL.work i j ne
  have mass1 (k : I) : V.valuation (m μ k) = 1 :=
    const_unit hv _ (Complex.ofReal_ne_zero.mpr (mass_pos hm k).ne')
  have uu : b * (b * (V.valuation (u i j) ^ 3 * b)) = 1 := by
    calc
      _ = (V.valuation (u i j) * b) ^ 3 := by
        simp only [pow_succ,pow_zero]
        ac_rfl
      _ = 1 := by rw [U,one_pow]
  have pos : 0 < V.valuation (u i j) :=
    pos_of_ne_zero (by intro e; rw [e,zero_mul] at U; exact zero_ne_one U)
  rw [E,mul_left_comm,map_mul,map_mul,mass1,mass1,one_mul,one_mul,mul_sub]
  apply V.valuation.map_sub_lt
  · rw [map_mul,ha,map_mul,force,map_mul,map_pow,W]
    exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (g.core i hi).1
      (mul_pos (pow_pos pos 3) g.pos)) g.pos).trans_eq uu
  · rw [map_mul,ha,map_mul,force,map_mul,map_pow,Z]
    exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (g.wing j hj).1
      (mul_pos (pow_pos pos 3) g.pos)) g.pos).trans_eq uu

theorem cross_cancellation (g : Cross V b S z w) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) {a : K} (ha : V.valuation a = b) :
    V.valuation (∑ i ∈ S, ∑ j ∈ Sᶜ, m μ i * m μ j * (a * u i j)) < 1 := by
  have e : V.valuation (∑ i ∈ S, ∑ j ∈ Sᶜ,
      a * (pair (m μ) u i j - torque μ u z w i j)) < 1 :=
    smallSum zero_lt_one fun i hi => smallSum zero_lt_one fun j hj => g.error h hm hv hi hj ha
  simp_rw [← Finset.mul_sum,Finset.sum_sub_distrib] at e
  rw [torque_cut h,sub_zero] at e
  simp_rw [mul_left_comm (m μ _ * m μ _) a,← Finset.mul_sum]
  exact e

end
end Six
#print axioms Six.torque_cut
#print axioms Six.cross_cancellation

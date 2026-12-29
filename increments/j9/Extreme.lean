import CenterCross
/-! On an extreme two-label level the centre and its force row
supply two constant-weight sums in the large column. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

structure TopPair (V : ValuationSubring K) (z : Point) (i j : I) : Prop where
  ne : i ≠ j
  eq : V.valuation (z j) = V.valuation (z i)
  less : ∀ k, k ≠ i → k ≠ j → V.valuation (z k) < V.valuation (z i)

lemma TopPair.flip (B : TopPair V z i j) : TopPair V z j i :=
  ⟨B.ne.symm,B.eq.symm,fun t tj ti => (B.less t ti tj).trans_eq B.eq.symm⟩

lemma TopPair.off (B : TopPair V z i j) (D : Centered μ q o z w u) : i ≠ o := by
  intro h
  have e := B.eq
  rw [h,D.left,map_zero] at e
  exact D.nonzero (i := j) (by rintro rfl; exact B.ne h) (V.valuation.zero_iff.mp e)

lemma TopPair.leading (B : TopPair V z i j) (p : 0 < V.valuation (z i))
    (a : I → K) (le : ∀ k, V.valuation (a k) ≤ 1) (s : ∑ k, a k * z k = 0) :
    V.valuation (a i * z i + a j * z j) < V.valuation (z i) := by
  have small : V.valuation (∑ k ∈ (Finset.univ.erase i).erase j, a k * z k) <
      V.valuation (z i) := by
    apply smallSum p
    intro t ht
    simp only [Finset.mem_erase] at ht
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (le t)).trans_lt (B.less t ht.2.1 ht.1)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [B.ne.symm])] at s
  rw [show a i*z i + a j*z j = -∑ k ∈ (Finset.univ.erase i).erase j, a k*z k by
    linear_combination s,V.valuation.map_neg]
  exact small

lemma TopPair.center (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : V.valuation (lin μ z i j) < V.valuation (z i) :=
  B.leading (D.pos hv (B.off D)) (m μ) (fun k => (mval hv D.hm k).le) D.E.left.1

lemma TopPair.equal_radii (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : ‖q i‖ = ‖q j‖ := by
  have le (k : I) : V.valuation (realK (invCube q k)) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (hv _)
  have sm := B.leading (D.pos hv (B.off D)) (fun k => m μ k * realK (invCube q k))
    (fun k => by rw [map_mul,mval hv D.hm,one_mul]; exact le k) D.central_sum
  have e : invCube q i - invCube q j = 0 := by
    by_contra h
    have lt : V.valuation (realK (invCube q i - invCube q j) * m μ i * z i) <
        V.valuation (z i) := by
      have id : realK (invCube q i - invCube q j) * m μ i * z i =
          (m μ i*realK (invCube q i)*z i + m μ j*realK (invCube q j)*z j) -
            realK (invCube q j)*lin μ z i j := by rw [map_sub,lin]; ring
      rw [id]
      apply V.valuation.map_sub_lt sm
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (le j)).trans_lt (B.center D hv)
    rw [map_mul,map_mul,const_val hv h,mval hv D.hm,one_mul,one_mul] at lt
    exact lt_irrefl _ lt
  exact inv_injective ((pow_left_inj₀ (inv_nonneg.mpr (norm_nonneg _))
    (inv_nonneg.mpr (norm_nonneg _)) (by decide : 3 ≠ 0)).mp (sub_eq_zero.mp e))

lemma TopPair.gap (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : V.valuation (z i-z j) = V.valuation (z i) := by
  have id : m μ j * (z i-z j) = (m μ i + m μ j) * z i - lin μ z i j := by
    unfold lin; ring
  have unit : V.valuation (m μ i + m μ j) = 1 := by
    rw [← real_mass,← real_mass,← map_add]
    exact const_val hv (add_pos (mass_pos D.hm i) (mass_pos D.hm j)).ne'
  have e := congrArg V.valuation id
  rw [map_mul,mval hv D.hm,one_mul,V.valuation.map_sub_eq_of_lt_left
    (show V.valuation (lin μ z i j) < V.valuation ((m μ i + m μ j)*z i) by
      rw [map_mul,unit,one_mul]; exact B.center D hv),map_mul,unit,one_mul] at e
  exact e

end
end Six.Center
#print axioms Six.Center.TopPair.equal_radii

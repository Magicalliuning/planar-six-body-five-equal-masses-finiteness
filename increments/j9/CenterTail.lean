import CenterTriangle
/-! An external force is smaller even on the scale of the other
endpoint. Summing over the binary leaves its weighted centre strictly
below a common upper bound for the three exterior coordinates. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma Duo.tail (P : Duo V z o i j) (D : Centered μ q o z w u) :
    ∑ k ∈ rest o i j, m μ k * force u z i k =
      realK (coeff μ q o i)*z i - m μ j * force u z i j := by
  have h := D.off_row i
  rw [← Finset.sum_erase_add _ _ (show i ∈ Finset.univ.erase o by simp [P.ioff]),
      ← Finset.sum_erase_add _ _
        (show j ∈ (Finset.univ.erase o).erase i by simp [P.joff,P.ne.symm]),
      show force u z i i = 0 by simp [force],mul_zero,add_zero] at h
  exact eq_sub_of_add_eq h

lemma Duo.tail_lt (P : Duo V z o i j) (D : Centered μ q o z w u) (hv : underC V)
    (bp : 0 < b) (bound : ∀ t ∈ rest o i j, V.valuation (z t) ≤ b) :
    V.valuation (realK (coeff μ q o i)*z i - m μ j * force u z i j) < b := by
  rw [← P.tail D]
  apply smallSum bp
  intro t ht
  obtain ⟨to',ti,tj⟩ := in_rest.mp ht
  rw [map_mul,mval hv D.hm,one_mul,force_flip D.E V t i]
  exact (D.cross_force hv to' P.ioff (P.sep t ti tj).symm).trans_le (bound t ht)

lemma TopPair.tail_lt (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) (bp : 0 < b) (bound : ∀ t ∈ rest o i j, V.valuation (z t) ≤ b) :
    V.valuation (lin μ z i j) < b := by
  have P := B.duo D
  have e : coeff μ q o j = coeff μ q o i := by
    rw [coeff,coeff,invCube,invCube,B.equal_radii D hv]
  have L : Laws (m μ) z w u := cut_laws D.E (Equiv.refl _)
  have id : realK (coeff μ q o i) * lin μ z i j =
      m μ i * (realK (coeff μ q o i) * z i - m μ j * force u z i j) +
      m μ j * (realK (coeff μ q o j) * z j - m μ i * force u z j i) := by
    rw [L.flip j i,e,lin]; ring
  rw [← one_mul (V.valuation (lin μ z i j)),← const_val hv (P.nonresonant D hv),← map_mul,id]
  apply V.valuation.map_add_lt
  · rw [map_mul,mval hv D.hm,one_mul]
    exact P.tail_lt D hv bp bound
  · rw [map_mul,mval hv D.hm,one_mul]
    exact P.flip.tail_lt D hv bp (by
      intro t ht
      obtain ⟨h,htj,hti⟩ := in_rest.mp ht
      exact bound t (in_rest.mpr ⟨h,hti,htj⟩))

end
end Six.Center
#print axioms Six.Center.TopPair.tail_lt

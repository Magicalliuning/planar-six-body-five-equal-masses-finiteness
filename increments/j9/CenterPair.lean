import Extreme
/-! An isolated two-label level with a fixed centre satisfies the
binary row identities up to strictly smaller terms in each column. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

structure Duo (V : ValuationSubring K) (z : Point) (o i j : I) : Prop where
  ioff : i ≠ o
  joff : j ≠ o
  ne : i ≠ j
  eq : V.valuation (z j) = V.valuation (z i)
  sep : ∀ k, k ≠ i → k ≠ j → V.valuation (z i) ≠ V.valuation (z k)

lemma TopPair.duo (B : TopPair V z i j) (D : Centered μ q o z w u) :
    Duo V z o i j := ⟨B.off D,B.flip.off D,B.ne,B.eq,fun _ ki kj => (B.less _ ki kj).ne'⟩

lemma Duo.flip (P : Duo V z o i j) : Duo V z o j i :=
  ⟨P.joff,P.ioff,P.ne.symm,P.eq.symm,fun _ kj ki => P.eq.trans_ne (P.sep _ ki kj)⟩

lemma Duo.reverse (P : Duo V z o i j) (D : Centered μ q o z w u)
    (hv : underC V) : Duo V w o i j := by
  refine ⟨P.ioff,P.joff,P.ne,?_,?_⟩
  · rw [D.rev hv,D.rev hv,P.eq]
  · intro t ti tj
    rw [D.rev hv,D.rev hv]; exact inv_injective.ne (P.sep _ ti tj)

lemma Duo.row (P : Duo V z o i j) (D : Centered μ q o z w u) (hv : underC V) :
    V.valuation (realK (coeff μ q o i) * z i - m μ j * force u z i j) < V.valuation (z i) := by
  let S := (Finset.univ.erase o).erase i
  have small := D.external hv P.ioff (S := S.erase j) (by
    intro k hk
    simp only [S,Finset.mem_erase] at hk
    exact ⟨hk.2.2.1,P.sep _ hk.2.1 hk.1⟩)
  have h := D.off_row i
  rw [← Finset.sum_erase_add _ _ (show i ∈ Finset.univ.erase o by simp [P.ioff]),
      ← Finset.sum_erase_add _ _ (show j ∈ S by simp [S,P.joff,P.ne.symm])] at h
  rw [show force u z i i = 0 by simp [force],mul_zero,add_zero] at h
  rw [← eq_sub_of_add_eq h]
  exact small

lemma Duo.nonresonant (P : Duo V z o i j) (D : Centered μ q o z w u)
    (hv : underC V) : coeff μ q o i ≠ 0 := by
  intro zero
  have lt := P.row D hv
  rw [zero,map_zero,zero_mul,zero_sub,V.valuation.map_neg,map_mul,mval hv D.hm,one_mul] at lt
  have le : V.valuation (w i-w j) ≤ V.valuation (w i) :=
    V.valuation.map_sub_le le_rfl (P.reverse D hv).eq.le
  have L : Laws (m μ) z w u := cut_laws D.E (Equiv.refl _)
  have sm : V.valuation (u i j) < 1 := by
    rw [← L.work i j P.ne,map_mul]
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt le zero_le
      (D.swap.pos hv P.ioff)).trans_eq (D.unit hv P.ioff)
  have gd : V.valuation ((z i-z j)*(w i-w j)) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul (V.valuation.map_sub_le le_rfl P.eq.le) le
      zero_le zero_le).trans_eq (D.unit hv P.ioff)
  have e := congrArg V.valuation (D.E.dist i j P.ne)
  rw [map_mul,map_pow,map_one] at e
  exact ((mul_le_of_le_one_right zero_le gd).trans_lt
    (pow_lt_one₀ zero_le sm (by decide : 2 ≠ 0))).ne e

lemma Duo.center (P : Duo V z o i j) (D : Centered μ q o z w u)
    (hv : underC V) (eq : ‖q i‖ = ‖q j‖) :
    V.valuation (lin μ z i j) < V.valuation (z i) := by
  have e : coeff μ q o j = coeff μ q o i := by rw [coeff,coeff,invCube,invCube,eq]
  have L : Laws (m μ) z w u := cut_laws D.E (Equiv.refl _)
  have id : realK (coeff μ q o i) * lin μ z i j =
      m μ i * (realK (coeff μ q o i) * z i - m μ j * force u z i j) +
      m μ j * (realK (coeff μ q o j) * z j - m μ i * force u z j i) := by
    rw [L.flip j i,e,lin]; ring
  rw [← one_mul (V.valuation (lin μ z i j)),← const_val hv (P.nonresonant D hv),← map_mul,id]
  apply V.valuation.map_add_lt
  · rw [map_mul,mval hv D.hm,one_mul]
    exact P.row D hv
  · rw [map_mul,mval hv D.hm,one_mul]
    exact (P.flip.row D hv).trans_eq P.eq

end
end Six.Center
#print axioms Six.Center.Duo.center

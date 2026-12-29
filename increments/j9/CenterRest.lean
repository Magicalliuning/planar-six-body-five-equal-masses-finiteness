import CenterEnds
/-! After deleting a central label and an extreme binary, three labels
remain. Subtract the two weighted sums to annihilate the binary exactly. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

def rest (o i j : I) : Finset I := ((Finset.univ.erase o).erase i).erase j

@[simp] lemma in_rest : k ∈ rest o i j ↔ k ≠ o ∧ k ≠ i ∧ k ≠ j := by
  simp [rest]
  tauto

lemma Duo.rest_size (P : Duo V z o i j) : (rest o i j).card = 3 := by
  unfold rest
  rw [Finset.card_erase_of_mem (by simp [P.ne.symm,P.joff]),
    Finset.card_erase_of_mem (by simp [P.ioff]),Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

lemma Duo.sum_rest (P : Duo V z o i j) {f : I → K} (zero : f o = 0) :
    ∑ l, f l = f i + f j + ∑ l ∈ rest o i j, f l := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o),
      ← Finset.sum_erase_add _ _ (show i ∈ Finset.univ.erase o by simp [P.ioff]),
      ← Finset.sum_erase_add _ _
        (show j ∈ (Finset.univ.erase o).erase i by simp [P.joff,P.ne.symm]),zero,rest]
  ring

lemma Duo.bary (P : Duo V z o i j) (D : Centered μ q o z w u) :
    lin μ z i j + ∑ t ∈ rest o i j, m μ t * z t = 0 := by
  rw [lin,← P.sum_rest (f := fun t => m μ t * z t) (by rw [D.left,mul_zero]),D.E.left.1]

def factor (μ : ℝ) (q : Config) (i k : I) := mass μ k * (invCube q k - invCube q i)

lemma Duo.eliminate (P : Duo V z o i j) (D : Centered μ q o z w u) (e : ‖q i‖ = ‖q j‖) :
    ∑ t ∈ rest o i j, realK (factor μ q i t) * z t = 0 := by
  let f t := realK (factor μ q i t) * z t
  have zero : ∑ t, f t = 0 := by
    have id (t) : f t =
        m μ t * realK (invCube q t) * z t - realK (invCube q i)*(m μ t * z t) := by
      unfold f factor
      rw [map_mul,map_sub,real_mass]
      ring
    simp_rw [id]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,D.central_sum,D.E.left.1,mul_zero,sub_zero]
  rw [P.sum_rest (by unfold f; rw [D.left,mul_zero]),show f i = 0 by simp [f,factor],
      show f j = 0 by simp [f,factor,invCube,e],zero_add,zero_add] at zero
  exact zero

lemma TopPair.outer (B : TopPair V z i j) (D : Centered μ q o z w u) (hv : underC V) :
    ∃ k ∈ rest o i j, factor μ q i k ≠ 0 := by
  obtain ⟨t,to',ht⟩ := large_radius D.hm D.phys D.origin
  have ti : t ≠ i := by rintro rfl; exact ht.not_ge (B.small D hv)
  have tj : t ≠ j := by rintro rfl; exact ht.not_ge (B.flip.small D hv)
  refine ⟨t,in_rest.mpr ⟨to',ti,tj⟩,mul_ne_zero (mass_pos D.hm _).ne' (sub_ne_zero.mpr ?_)⟩
  intro eq
  unfold invCube at eq
  rw [inv_pow,inv_pow,inv_inj] at eq
  rw [eq] at ht
  exact ht.not_ge (B.small D hv)

end
end Six.Center
#print axioms Six.Center.TopPair.outer

import Moments
/-! Fixed squared distances to any marked body. Translate the columns
to that body and estimate the force across different angular levels. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

def Spokes (o : I) (z w : Point) := ∀ i, Fixed ((z i-z o)*(w i-w o))

lemma Spokes.swap (H : Spokes o z w) : Spokes o w z :=
  fun i => by rw [mul_comm]; exact H i

lemma Spokes.unit (H : Spokes o z w) (E : Equations μ c u z w)
    (hv : underC V) (hi : i ≠ o) :
    V.valuation (z i-z o) * V.valuation (w i-w o) = 1 := by
  rw [← map_mul]
  apply (H i).unit hv
  intro e
  have h := E.dist i o hi
  rw [e,mul_zero] at h
  exact zero_ne_one h

lemma Spokes.rev (H : Spokes o z w) (E : Equations μ c u z w) (hv : underC V) (i : I) :
    V.valuation (w i-w o) = (V.valuation (z i-z o))⁻¹ := by
  by_cases eq : i = o
  · simp [eq]
  exact (inv_eq_of_mul_eq_one_right (H.unit E hv eq)).symm

lemma Spokes.pos (H : Spokes o z w) (E : Equations μ c u z w)
    (hv : underC V) (hi : i ≠ o) : 0 < V.valuation (z i-z o) := by
  apply pos_of_ne_zero
  intro e
  have h := H.unit E hv hi
  rw [e,zero_mul] at h
  exact zero_ne_one h

lemma hub_lower {x y a : K} (ne : V.valuation (x-a) ≠ V.valuation (y-a)) :
    V.valuation (x-a) ≤ V.valuation (x-y) := by
  rcases lt_or_gt_of_ne ne with h|h
  · have e := V.valuation.map_sub_eq_of_lt_right h
    rw [sub_sub_sub_cancel_right] at e
    exact h.le.trans_eq e.symm
  · have e := V.valuation.map_sub_eq_of_lt_left h
    rw [sub_sub_sub_cancel_right] at e
    exact e.ge

lemma Spokes.cross (H : Spokes o z w) (E : Equations μ c u z w)
    (hv : underC V) (hi : i ≠ o)
    (ne : V.valuation (z i-z o) ≠ V.valuation (z j-z o)) :
    V.valuation (force u z i j) ≤ V.valuation (z i-z o) := by
  have ij : i ≠ j := by rintro rfl; contradiction
  have nw : V.valuation (w i-w o) ≠ V.valuation (w j-w o) := by
    rw [H.rev E hv,H.rev E hv]; exact inv_injective.ne ne
  have ge : 1 ≤ V.valuation (z i-z j) * V.valuation (w i-w j) :=
    (H.unit E hv hi).symm.trans_le (mul_le_mul (hub_lower ne) (hub_lower nw) zero_le zero_le)
  have eq := congrArg V.valuation (E.dist i j ij)
  rw [map_mul,map_mul,map_pow,map_one] at eq
  have le : V.valuation (u i j) ≤ 1 :=
    (pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
      ((le_mul_of_one_le_right zero_le ge).trans_eq eq)
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  apply le_of_mul_le_mul_right _ (H.swap.pos E.swap hv hi)
  rw [H.unit E hv hi]
  exact (mul_le_mul_of_nonneg_left (hub_lower nw) zero_le).trans
    (by rw [← map_mul,L.work i j ij]; exact le)

def spokeLevel (V : ValuationSubring K) (z : Point) (o : I) (b : V.ValueGroup) :=
  Finset.univ.filter fun i => V.valuation (z i-z o) = b

@[simp] lemma spoke_mem : i ∈ spokeLevel V z o b ↔ V.valuation (z i-z o) = b :=
  by simp [spokeLevel]

theorem Spokes.bound (H : Spokes o z w) (E : Equations μ c u z w) (hm : 0 < μ)
    (hv : underC V) (hi : i ≠ o) :
    V.valuation (z o) ≤ V.valuation (z i-z o) := by
  let p := V.valuation (z i-z o)
  let S := spokeLevel V z o p
  have msum : V.valuation (∑ l ∈ S, m μ l) = 1 := by
    have pos : 0 < ∑ l ∈ S, mass μ l := Finset.sum_pos (fun l _ => mass_pos hm l)
      ⟨i,spoke_mem.mpr rfl⟩
    simpa only [m,Complex.ofReal_sum,map_sum] using
      const_unit hv _ (Complex.ofReal_ne_zero.mpr pos.ne')
  have id : (∑ l ∈ S, m μ l)*z o =
      (∑ l ∈ S, m μ l * outsideForce μ u z S l) -
      (∑ l ∈ S, m μ l * (z l-z o)) := by
    rw [← center_cut E]
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  have tail (l : I) (hl : l ∈ S) : V.valuation (outsideForce μ u z S l) ≤ p := by
    have e : V.valuation (z l-z o) = p := spoke_mem.mp hl
    have lo' : l ≠ o := by
      intro he; rw [he,sub_self,map_zero] at e
      exact (H.pos E hv hi).ne e
    apply V.valuation.map_sum_le
    intro t ht
    rw [map_mul,mval hv hm,one_mul]
    exact (H.cross E hv lo' (fun h => Finset.mem_compl.mp ht
      (spoke_mem.mpr (h.symm.trans e)))).trans_eq e
  change V.valuation (z o) ≤ p
  rw [← one_mul (V.valuation (z o)),← msum,← map_mul,id]
  apply V.valuation.map_sub_le
  · apply V.valuation.map_sum_le
    intro l hl
    rw [map_mul,mval hv hm,one_mul]; exact tail l hl
  · apply V.valuation.map_sum_le
    intro l hl
    rw [map_mul,mval hv hm,one_mul]; exact (spoke_mem.mp hl).le

end
end Six
#print axioms Six.Spokes.bound

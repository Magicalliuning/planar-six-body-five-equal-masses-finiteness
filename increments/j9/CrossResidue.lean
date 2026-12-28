import Torque

/-! The first crossed-torque system in the residue field of the selected
valuation. The entries of C carry the signed square roots. -/
namespace Six
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {b : V.ValueGroup} {S : Finset I}

def baseMap {V : ValuationSubring K} (hv : underC V) : ℂ →+* ResidueField V :=
  (residue V).comp (constC.codRestrict V hv)

lemma res_zero (x : V) : residue V x = 0 ↔ V.valuation (x : K) < 1 :=
  (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)

theorem cross_system (g : Cross V b S z w) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) {a : K} (ha : V.valuation a = b) :
    ∃ (Z W : I → ResidueField V) (C : I → I → ResidueField V),
      (∑ i, baseMap hv (mass μ i) * Z i) = 0 ∧
      (∑ i, baseMap hv (mass μ i) * W i) = 0 ∧
      (∀ i ∈ S, Z i = 0 ∧ W i ≠ 0) ∧
      (∀ j ∈ Sᶜ, W j = 0 ∧ Z j ≠ 0) ∧
      (∀ i ∈ S, ∀ j ∈ Sᶜ, C i j ^ 2 * (Z j * W i) = -1) ∧
      (∑ i ∈ S, ∑ j ∈ Sᶜ, baseMap hv (mass μ i) * baseMap hv (mass μ j) * C i j) = 0 := by
  have ap : 0 < V.valuation a := ha.symm ▸ g.pos
  have an : a ≠ 0 := V.valuation.pos_iff.mp ap
  have bz (i : I) : z i / a ∈ V := by
    rw [← V.valuation_le_one_iff,V.valuation.map_div,div_le_one₀ ap,ha]
    by_cases hi : i ∈ S
    · exact (g.core i hi).1.le
    exact (g.wing i (Finset.mem_compl.mpr hi)).2.le
  have bw (i : I) : w i / a ∈ V := by
    rw [← V.valuation_le_one_iff,V.valuation.map_div,div_le_one₀ ap,ha]
    by_cases hi : i ∈ S
    · exact (g.core i hi).2.le
    exact (g.wing i (Finset.mem_compl.mpr hi)).1.le
  let Z : I → V := fun i => ⟨z i / a, bz i⟩
  let W : I → V := fun i => ⟨w i / a, bw i⟩
  let m' : I → V := fun i => ⟨m μ i,hv _⟩
  let C : I → I → V := fun i j =>
    if e : i ∈ S ∧ j ∈ Sᶜ then
      ⟨a * u i j, by
        rw [← V.valuation_le_one_iff,map_mul,ha,mul_comm,(g.sizes h e.1 e.2).2.2]⟩
    else 0
  have cval {i j : I} (hi : i ∈ S) (hj : j ∈ Sᶜ) : (C i j : K) = a * u i j := by
    simp [C,hi,Finset.mem_compl.mp hj]
  have zi (i : I) : residue V (Z i) = 0 ↔ V.valuation (z i) < b := by
    rw [res_zero]
    change V.valuation (z i / a) < 1 ↔ _
    rw [V.valuation.map_div,div_lt_one₀ ap,ha]
  have wi (i : I) : residue V (W i) = 0 ↔ V.valuation (w i) < b := by
    rw [res_zero]
    change V.valuation (w i / a) < 1 ↔ _
    rw [V.valuation.map_div,div_lt_one₀ ap,ha]
  have center (x : Point) (X : I → V) (e : ∀ i, (X i : K) = x i / a)
      (mx : ∑ i, m μ i * x i = 0) :
      (∑ i, baseMap hv (mass μ i) * residue V (X i)) = 0 := by
    have me : (∑ i, m' i * X i) = 0 := by
      apply Subtype.ext
      change (SubringClass.subtype V) (∑ i, m' i * X i) = (SubringClass.subtype V) 0
      simp only [map_sum,map_mul,map_zero,SubringClass.subtype_apply,e]
      change (∑ i, m μ i * (x i / a)) = 0
      simp_rw [← mul_div_assoc, ← Finset.sum_div,mx,zero_div]
    have ee := congrArg (residue V) me
    simp only [map_sum,map_mul,map_zero] at ee
    exact ee
  refine ⟨fun i => residue V (Z i), fun i => residue V (W i),fun i j => residue V (C i j),
    center z Z (fun _ => rfl) h.left.1, center w W (fun _ => rfl) h.right.1,
    fun i hi => ⟨(zi i).mpr (g.core i hi).1, fun e => ((wi i).mp e).ne (g.core i hi).2⟩,
    fun j hj => ⟨(wi j).mpr (g.wing j hj).1, fun e => ((zi j).mp e).ne (g.wing j hj).2⟩,?_,?_⟩
  · intro i hi j hj
    have eq : C i j ^ 2 * ((Z i - Z j) * (W i - W j)) = 1 := by
      apply Subtype.ext
      change (C i j : K) ^ 2 * ((z i / a - z j / a) * (w i / a - w j / a)) = 1
      rw [cval hi hj,← sub_div,← sub_div,mul_pow,div_mul_div_comm,← sq]
      have ij : i ≠ j := by rintro rfl; exact (Finset.mem_compl.mp hj) hi
      calc
        _ = u i j ^ 2 * ((z i - z j) * (w i - w j)) := by field_simp
        _ = 1 := h.dist i j ij
    have t := congrArg (residue V) eq
    simp only [map_mul,map_pow,map_sub,map_one,(zi i).mpr (g.core i hi).1,
      (wi j).mpr (g.wing j hj).1,zero_sub,sub_zero,neg_mul,mul_neg] at t
    exact neg_eq_iff_eq_neg.mp t
  · have e : residue V (∑ i ∈ S, ∑ j ∈ Sᶜ, m' i * m' j * C i j) = 0 := by
      rw [res_zero]
      have E : ((∑ i ∈ S, ∑ j ∈ Sᶜ, m' i * m' j * C i j : V) : K) =
          ∑ i ∈ S, ∑ j ∈ Sᶜ, m μ i * m μ j * (a * u i j) := by
        change (SubringClass.subtype V) _ = _
        simp only [map_sum,map_mul,SubringClass.subtype_apply]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [cval hi hj]
      rw [E]
      exact cross_cancellation g h hm hv ha
    simp only [map_sum,map_mul] at e
    exact e

end
end Six
#print axioms Six.cross_system

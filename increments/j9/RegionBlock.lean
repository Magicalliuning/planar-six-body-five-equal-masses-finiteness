import SmallRegion
import BinaryAllowance
/-! Specialize a region to a genuine complex block. The distinguished
label can be missing its z row before specialization. -/
namespace Six.Angle
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {V : ValuationSubring K} {z w : Point} {u : Edges}
  {S : Finset I} {o i : I} {q : Config}

lemma region_row (E : Equations μ c u z w) (hv : underC V)
    {X : I → V} {D : I → I → V}
    (hx : ∀ j ∈ S, (X j : K) = z j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, (D i j : K) = u i j) (hi : i ∈ S)
    (small : V.valuation (outsideForce μ u z S i) < 1) :
    ∑ j ∈ S, baseMap hv (mass μ j) * residue V (D i j)^3 *
        (residue V (X i)-residue V (X j)) = residue V (X i) := by
  have exactRow : ((∑ j ∈ S, coeffs hv μ j * D i j^3 * (X i-X j) : V) : K) =
      ∑ j ∈ S, m μ j * force u z i j := by
    change (SubringClass.subtype V) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [map_mul,map_pow,map_sub,SubringClass.subtype_apply,hx i hi,hx j hj,hd i hi j hj]
    change m μ j * u i j^3 * (z i-z j) = _
    rw [mul_assoc,force]
  have v : residue V (X i - ∑ j ∈ S, coeffs hv μ j * D i j^3 * (X i-X j)) = 0 := by
    rw [res_zero]
    change V.valuation ((X i : K) - ((∑ j ∈ S, coeffs hv μ j * D i j^3 * (X i-X j) : V) : K)) < 1
    rw [exactRow,hx i hi,show z i - (∑ j ∈ S, m μ j * force u z i j) =
      outsideForce μ u z S i from sub_eq_of_eq_add' (cut_identity E S i).symm]
    exact small
  simp only [map_sub,map_sum,map_mul,map_pow,sub_eq_zero] at v
  exact v.symm

theorem Region.localized (G : Region μ V u z w S o)
    (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ)
    (r : radii q z w) : Local μ q S := by
  let X : I → V := fun i => if hi : i ∈ S then
    ⟨z i,(V.valuation_le_one_iff _).mp (G.boundZ hi)⟩ else 0
  let Y : I → V := fun i => if hi : i ∈ S then
    ⟨w i,(V.valuation_le_one_iff _).mp (G.bound i hi)⟩ else 0
  let D : I → I → V := fun i j =>
    if h : i ∈ S ∧ j ∈ S then
      ⟨u i j,(V.valuation_le_one_iff _).mp (G.regular E hv hm h.1 h.2)⟩ else 0
  have hx (i) (hi : i ∈ S) : (X i : K) = z i := by simp [X,hi]
  have hy (i) (hi : i ∈ S) : (Y i : K) = w i := by simp [Y,hi]
  have hd (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (D i j : K) = u i j := by simp [D,hi,hj]
  have block : Block (fun i => baseMap hv (mass μ i)) (fun i => baseMap hv (‖q i‖^2 : ℝ))
      S (fun i => residue V (X i)) (fun i => residue V (Y i))
      (fun i j => residue V (D i j)) := by
    apply complete_block (o := o)
    · intro i
      exact (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr (mass_pos hm i).ne')
    · intro i j
      apply congrArg (residue V)
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · exact Subtype.ext ((hd i hi j hj).trans ((E.symm i j).trans (hd j hj i hi).symm))
        · simp [D,hj]
      · simp [D,hi]
    · intro i
      rw [show D i i = 0 from ?_,map_zero]
      by_cases hi : i ∈ S
      · exact Subtype.ext ((hd i hi i hi).trans (E.diag i))
      · simp [D,hi]
    · intro i hi
      rw [← map_mul]
      apply congrArg (residue V)
      apply Subtype.ext
      change (X i : K)*(Y i : K) = constC ((‖q i‖^2 : ℝ):ℂ)
      rw [hx i hi,hy i hi,r i]
    · intro i hi j hj ij
      have eq : D i j^2*((X i-X j)*(Y i-Y j)) = 1 := by
        apply Subtype.ext
        change (D i j : K)^2*(((X i : K)-X j)*((Y i : K)-Y j)) = 1
        rw [hd i hi j hj,hx i hi,hx j hj,hy i hi,hy j hj,E.dist i j ij]
      simpa only [map_mul,map_pow,map_sub,map_one] using congrArg (residue V) eq
    · exact fun i hi io => region_row E hv hx hd hi (G.extZ i hi io)
    · exact fun i hi => region_row E.swap hv hy hd hi (G.extW i hi)
    · intro ho
      have zo : X o = 0 := Subtype.ext ((hx o ho).trans (G.special ho).1)
      exact ⟨by rw [zo,map_zero],(G.special ho).2⟩
    · intro i hi io eq
      have low := (res_zero _).mp eq
      rw [hy i hi,G.right i hi io] at low
      exact lt_irrefl _ low
  exact block_specialize (baseMap hv) (M := fun i => (mass μ i : ℂ))
    (P := fun i => ((‖q i‖^2 : ℝ) : ℂ)) block

end
end Six.Angle
#print axioms Six.Angle.region_row
#print axioms Six.Angle.Region.localized

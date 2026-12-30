import BoundedPair
/-! Use reciprocal scaling for either a pole level or its
bounded three-label complement. Both give local complex equations. -/
namespace Six.Angle
open Cut
noncomputable section
variable {μ c : ℝ} {q : Config} {V : ValuationSubring K} {z w : Point} {u : Edges}
  {S : Finset I} {o i j : I} {a : K}

lemma rescale_outside (hv : underC V) (hm : 0 < μ) {b : V.ValueGroup}
    (scale : V.valuation a*b = 1)
    (low : ∀ k ∉ S, V.valuation (force u z i k) < b) :
    V.valuation (outsideForce μ u (rescale a z) S i) < 1 := by
  have ap : 0 < V.valuation a := pos_of_mul_pos_left (one_pos.trans_eq scale.symm) zero_le
  apply smallSum one_pos
  intro k hk
  rw [map_mul,mval hv hm,one_mul]
  unfold force rescale
  rw [← mul_sub,mul_left_comm,map_mul]
  exact (mul_lt_mul_of_pos_left (low k (Finset.mem_compl.mp hk)) ap).trans_eq scale

namespace OneZero
variable (P : OneZero μ q o z w u) (hv : underC V)
include P hv

theorem local_group (si : i ∈ S) (io : i ≠ o) (card : S.card ≤ 3)
    (same : ∀ j ∈ S, j ≠ o → V.valuation (z j) = V.valuation (z i))
    (different : ∀ j ∉ S, V.valuation (z j) ≠ V.valuation (z i))
    (inner : o ∈ S → V.valuation (z i) ≤ 1 ∧ S.card = 3 ∧
      ∀ j ∉ S, 1 < V.valuation (z j))
    (outer : o ∉ S → 1 < V.valuation (z i)) :
    Local μ q S ∧ 2 ≤ S.card := by
  let b := V.valuation (z i)
  let X := rescale (z i)⁻¹ z
  let Y := rescale (z i) w
  have bp : 0 < b := P.posZ hv io
  have nz : z i ≠ 0 := V.valuation.pos_iff.mp bp
  have E : Equations μ (inertia μ q) u X Y := by
    have e := P.E.rotate (inv_ne_zero nz)
    rw [inv_inv] at e
    exact e
  have rad : radii q X Y := by
    intro k
    unfold X Y rescale
    rw [mul_mul_mul_comm,inv_mul_cancel₀ nz,one_mul,P.rad k]
  have yl (j : I) (sj : j ∈ S) (jo : j ≠ o) : V.valuation (Y j) = 1 := by
    unfold Y rescale
    rw [map_mul,P.rev hv jo,same j sj jo,mul_inv_cancel₀ bp.ne']
  have cross (j : I) (sj : j ∈ S) (jo : j ≠ o) (k : I) (hk : k ∉ S) :
      V.valuation (force u z j k) < b ∧ V.valuation (force u w j k) < b⁻¹ := by
    have h := P.cross hv jo ((same j sj jo).trans_ne (different k hk).symm)
      (fun ko => (outer (ko ▸ hk)).trans_eq (same j sj jo).symm)
    rw [P.rev hv jo,same j sj jo] at h
    exact h
  have region : Region μ V u X Y S o := by
    refine ⟨card,?_,?_,yl,?_,?_,?_⟩
    · intro so
      exact ⟨by simp [X,rescale,P.zero],(inner so).2.1⟩
    · intro j sj jo
      unfold X rescale
      rw [map_mul,map_inv₀,same j sj jo,inv_mul_cancel₀ bp.ne']
    · intro j sj
      by_cases jo : j = o
      · subst j; simpa only [Y,rescale,P.one,mul_one] using (inner sj).1
      exact (yl _ sj jo).le
    · intro j sj jo
      exact rescale_outside hv P.hm (b := b) (a := (z i)⁻¹)
        (by rw [map_inv₀];exact inv_mul_cancel₀ bp.ne') (fun k hk => (cross j sj jo k hk).1)
    · intro j sj
      refine rescale_outside hv P.hm (b := b⁻¹) (a := z i) (mul_inv_cancel₀ bp.ne') ?_
      intro k hk
      by_cases jo : j = o
      · subst j
        have small := (P.center_weak hv ((inner sj).2.2 k hk)).2
        have ge : 1 ≤ b⁻¹ := by
          calc 1 = b*b⁻¹ := (mul_inv_cancel₀ bp.ne').symm
               _ ≤ b⁻¹ := mul_le_of_le_one_left zero_le (inner sj).1
        exact small.trans_le ge
      exact (cross j sj jo k hk).2
  refine ⟨region.localized E hv P.hm rad,?_⟩
  obtain ⟨j,sj,far⟩ := region_far E.swap hv P.hm region.bound region.extW si (yl i si io)
  have ij : i ≠ j := by rintro rfl; simp at far
  have sub : ({i,j} : Finset I) ⊆ S := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨si,sj⟩
  simpa only [Finset.card_pair ij] using Finset.card_le_card sub

end OneZero
end
end Six.Angle
#print axioms Six.Angle.OneZero.local_group

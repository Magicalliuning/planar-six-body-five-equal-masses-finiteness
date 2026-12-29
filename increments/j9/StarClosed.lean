import FullCover
/-! The heavy star in the fixed-radius argument of Jandhyala §15
would have a regular equal-mass quadruple. Its complementary force
graphs contradict the independently checked equal-core energy bound. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {b : V.ValueGroup}

lemma gap_single (sub : A ⊆ S) (h3 : A.card = 3) (h4 : S.card = 4) :
    ∀ i ∈ S, i ∉ A → ∀ j ∈ S, j ∉ A → i = j := by
  intro i hi ni j hj nj
  have t : (S \ A).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset sub,h4,h3]
  exact Finset.card_le_one.mp t i (Finset.mem_sdiff.mpr ⟨hi,ni⟩)
    j (Finset.mem_sdiff.mpr ⟨hj,nj⟩)

lemma Setting.same_leaf (s : Setting μ q z w u) (ei : Edge z 5 i) (ej : Edge z 5 j) :
    z i*w i = z j*w j := by
  have e := ei.symm.radius s.hm s.F s.rad s.off
  have f := ej.symm.radius s.hm s.F s.rad s.off
  rw [ordinary μ ei.ne.symm] at e
  rw [ordinary μ ej.ne.symm] at f
  have same := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 6 ≠ 0)).mp
    (e.trans f.symm)
  rw [s.rad i,s.rad j,same]

theorem Setting.no_star (s : Setting μ q z w u) : ¬ Star z := by
  rintro ⟨a,i,j,k,⟨V,hv,B⟩,ei,ej,ek,ai,aj,ak,ij,ik,jk⟩
  let S := ({5,a} : Finset I)ᶜ
  let A : Finset I := {i,j,k}
  have edge : ∀ t ∈ A, Edge z 5 t := by
    intro t ht
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have sub : A ⊆ S := by
    simp only [A,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    simp [S,ei.ne.symm,ej.ne.symm,ek.ne.symm,ai.symm,aj.symm,ak.symm]
  have h3 : A.card = 3 := by simp [A,ij,ik,jk]
  have h4 : S.card = 4 := by
    unfold S
    rw [Finset.card_compl,
      show ({5,a} : Finset I).card = 2 by simp [B.distinct]]
    decide
  have no : (5:I) ∉ S := by simp [S]
  have H := s.units hv
  have hE := s.F.eqs
  obtain ⟨d,ne,core⟩ := B.rest
  have wing : level V z (V.valuation (z 5)) = Sᶜ := by simp [S,B.pair]
  have rc : Internal V u S :=
    four_regular H hE hv s.hm core h4
      (fun t ht => ordinary μ (by rintro rfl; contradiction))
      sub (fun l hl m hm => s.same_leaf (edge l hl) (edge m hm)) (gap_single sub h3 h4)
  have rw' : Internal V u Sᶜ := by
    intro l hl m hm
    exact H.regular hE hv s.hm (b := V.valuation (z 5)) (by simp [B.pair,B.distinct])
      (by rwa [wing]) (by rwa [wing])
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact no (unequal_at_split H hE s.hm hv s.F.positive s.F.lower lt h4 core wing rc rw')
  have dp : 0 < d := by
    obtain ⟨l,hl⟩ : S.Nonempty := Finset.card_pos.mp (by rw [h4]; decide)
    exact (H.left l).trans_eq (mem_level.mp (by rwa [core]))
  exact no (unequal_at_split H.swap hE.swap s.hm hv s.F.positive s.F.lower
    ((inv_lt_inv₀ dp (H.left 5)).mpr lt) h4
    (by rw [H.inverse_level,core]) (by rw [H.inverse_level,wing]) rc rw')

theorem angular_central (hm : 0 < μ) (F : FamilyPoint μ q z w u) (hs : PhysicalSigns u)
    (A : AngularCase q z w) : ∃ k, q k = 0 := by
  by_contra! off
  exact Setting.no_star ⟨hm,F,A.1,off⟩ (only_star hm F hs A off).2

end
end Six.Angle

namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
theorem radial_or_center {μ : ℝ} (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, FamilyPoint μ q z w u ∧ PhysicalSigns u ∧
      (RadialCase q z w u ∨ (AngularCase q z w ∧ ∃ i, q i = 0)) := by
  obtain ⟨q,z,w,u,F,hs,h⟩ := signed_radius_split hm hi
  exact ⟨q,z,w,u,F,hs,h.imp_right (fun a => ⟨a,Angle.angular_central hm F hs a⟩)⟩
end Six
#print axioms Six.Angle.Setting.no_star
#print axioms Six.Angle.angular_central
#print axioms Six.radial_or_center

import PairMotion
/-! A single binary cannot be the whole graph. At a place forming it,
the four complementary labels have constant mutual angular ratios. Their
external forces would therefore vanish exactly in both columns. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {i j k : I} {b : V.ValueGroup}

lemma constant_other (E : Equations μ c u z w) (hm : 0 < μ)
    (hv : underC V) (H : Units V z w) (B : Binary V z i j)
    (ki : k ≠ i) (kj : k ≠ j)
    (hu : ∀ l ∈ ({i,j} : Finset I)ᶜ, Fixed (u k l))
    (hz : ∀ l ∈ ({i,j} : Finset I)ᶜ, Fixed (z l/z k)) :
    m μ i * force u z k i + m μ j * force u z k j = 0 := by
  let S := ({i,j} : Finset I)ᶜ
  obtain ⟨b,_,hb⟩ := B.rest
  have hk : k ∈ S := Finset.mem_compl.mpr (by simp [ki,kj])
  have hlevel : k ∈ level V z b := by rwa [hb]
  have zk := V.valuation.pos_iff.mp (H.left k)
  have sm : V.valuation (outsideForce μ u z S k / z k) < 1 := by
    rw [V.valuation.map_div,div_lt_one₀ (H.left k),mem_level.mp hlevel]
    have t := H.external E hv hm hlevel
    rwa [hb] at t
  have fixed : Fixed (outsideForce μ u z S k / z k) := by
    have e : outsideForce μ u z S k / z k =
        1 - ∑ l ∈ S, m μ l * u k l ^ 3 * (1 - z l/z k) := by
      rw [show outsideForce μ u z S k = z k - ∑ l ∈ S, m μ l * force u z k l from
        (sub_eq_of_eq_add' (cut_identity E S k).symm).symm,sub_div,div_self zk,Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold force
      field_simp
    rw [e]
    exact fix_sub fixed_one (fix_sum fun l hl => fix_mul
      (fix_mul (show Fixed (m μ l) from ⟨_,rfl⟩) (fix_pow (hu l hl) 3))
      (fix_sub fixed_one (hz l hl)))
  have zero : outsideForce μ u z S k = 0 := by
    by_contra ne
    exact sm.ne (fixed.unit hv (div_ne_zero ne zk))
  rw [outsideForce,show Sᶜ = {i,j} from compl_compl _,Finset.sum_pair B.distinct] at zero
  exact zero

theorem Setting.second (s : Setting μ q z w u) (mt : Matching z) (e : Edge z i j) :
    ∃ k l, Edge z k l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
  classical
  by_contra! only
  have none (k) (ki : k ≠ i) (kj : k ≠ j) : ∀ l, ¬Edge z k l := by
    intro l f
    have li : l ≠ i := by rintro rfl; exact kj (mt _ _ _ f.symm e)
    have lj : l ≠ j := by rintro rfl; exact ki (mt _ _ _ f.symm e.symm)
    exact lj (only k l f ki kj li)
  obtain ⟨hz,hw⟩ := s.isolated mt e
  obtain ⟨v,hv,B⟩ := e
  have H := s.units hv
  have size : ({i,j} : Finset I).card = 2 := by simp [B.distinct]
  obtain ⟨k,hk⟩ : ({i,j} : Finset I)ᶜ.Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_compl,size]; decide)
  have out (l) (hl : l ∈ ({i,j} : Finset I)ᶜ) : l ≠ i ∧ l ≠ j := by simpa using hl
  obtain ⟨ki,kj⟩ := out k hk
  have n (l) (hl : l ∈ ({i,j} : Finset I)ᶜ) := none l (out _ hl).1 (out _ hl).2
  have hu (l) (hl : l ∈ ({i,j} : Finset I)ᶜ) : Fixed (u k l) :=
    inverse_fixed s.F.eqs s.rad (v.valuation.pos_iff.mp (H.left k))
      (v.valuation.pos_iff.mp (H.left l))
      (s.ratio_fixed (n k hk) (n l hl)).1 (s.ratio_fixed (n l hl) (n k hk)).1
  exact two_forces s.hm H s.F.eqs (B.separates ki kj) hz hw
    (constant_other s.F.eqs s.hm hv H B ki kj hu
      (fun l hl => (s.ratio_fixed (n l hl) (n k hk)).1))
    (constant_other s.F.eqs.swap s.hm hv H.swap (B.reverse H) ki kj hu
      (fun l hl => (s.ratio_fixed (n l hl) (n k hk)).2))

end
end Six.Angle
#print axioms Six.Angle.Setting.second

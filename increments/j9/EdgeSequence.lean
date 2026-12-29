import LimitTest
/-! Failure of any single-edge criterion gives an actual convergent
sequence, at one fixed squared angular speed, with pairwise distinct
edge values. The physical limit is collision-free. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Filter Topology

def moving (μ : ℝ) (f : Config → ℝ) : Prop :=
  ∃ (a : ℝ) (q : Config) (Q : ℕ → Config), 0 < a ∧ q ∈ rateSlice μ a ∧
    (∀ n, Q n ∈ rateSlice μ a) ∧ Tendsto Q atTop (𝓝 q) ∧ Function.Injective (f ∘ Q)

lemma infinite_level {f : Config → ℝ} (h : (values μ f).Infinite) :
    ∃ a : ℝ, 0 < a ∧ (f '' (rateSlice μ a)).Infinite := by
  by_contra! small
  let T := {w : ℝ | ∃ q, IsCentralConfig μ q ∧ Bal μ w q}
  have fin : T.Finite := Jobiweiss.finiteSquared μ
  apply h
  apply ((fin.inter_of_left (Set.Ioi (0:ℝ))).biUnion fun t ht => small t ht.2).subset
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨a,ha,eq⟩ := hr.2.2.2
  exact Set.mem_iUnion₂.mpr ⟨a^2,⟨⟨r,hr,erase_iff.mpr eq⟩,pow_pos ha _⟩,r,
    ⟨hr,erase_iff.mpr eq⟩,rfl⟩

theorem moving_iff (hm : 0 < μ) (f : Config → ℝ) :
    (values μ f).Infinite ↔ moving μ f := by
  classical
  constructor
  · intro hi
    obtain ⟨a,ap,h⟩ := infinite_level hi
    have compact : IsCompact (rateSlice μ a) :=
      (compact_original hm).of_isClosed_subset (closed_slice hm ap) (fun _ g => g.1)
    let e := Set.Infinite.natEmbedding _ h
    choose r hr he using fun n => (e n).property
    obtain ⟨x,hx,s,hs,lim⟩ := compact.tendsto_subseq hr
    refine ⟨a,x,r ∘ s,ap,hx,fun n => hr _,lim,?_⟩
    intro n k en
    apply hs.injective
    apply e.injective
    exact Subtype.ext ((he _).symm.trans (en.trans (he _)))
  · rintro ⟨_,_,Q,_,_,h,_,inj⟩
    exact (Set.infinite_range_of_injective inj).mono (by
      rintro _ ⟨n,rfl⟩
      exact ⟨Q n,(h n).1,rfl⟩)

theorem edge_sequence_iff (hm : 0 < μ) (i j : I) (ne : i ≠ j) :
    (distanceSet μ).Infinite ↔ moving μ (fun q => ‖q i-q j‖^2) :=
  (not_congr (single_edge_iff hm i j ne)).trans (moving_iff hm _)

theorem radius_sequence_iff (hm : 0 < μ) :
    (distanceSet μ).Infinite ↔ moving μ (fun q => ‖q 0‖^2) :=
  (not_congr (one_radius_iff hm)).trans (moving_iff hm _)

end
end Six
#print axioms Six.moving_iff
#print axioms Six.edge_sequence_iff
#print axioms Six.radius_sequence_iff

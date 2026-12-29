import EveryEdge
/-! Compactness at unit inertia via finitely many speed levels.
Compare the test-vector compactness proof of @jobiweiss (#395691).
The diagonal terms in Bal are zero and all off-diagonal terms in
the limit are controlled by the virial lower bound on distance. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Filter Topology

def rateSlice (μ b : ℝ) : Set Config := {q | IsCentralConfig μ q ∧ Bal μ b q}

variable {a : ℝ}

lemma slice_gap (hm : 0 < μ) (h : q ∈ rateSlice μ a) (ne : i ≠ j) :
    mass μ i * mass μ j ≤ 2 * a * ‖q j-q i‖ := by
  have p := norm_sub_pos_iff.mpr (h.1.1.ne ne.symm)
  let g (i j : I) := mass μ i * mass μ j / ‖q j-q i‖
  have nn (i j) : 0 ≤ g i j :=
    div_nonneg (mul_pos (mass_pos hm i) (mass_pos hm j)).le (norm_nonneg _)
  have tot : ∑ i, ∑ j, g i j = 2*a := by
    have e := virial h.2
    rw [show inertia μ q = 1 from h.1.2.2.1,mul_one,potential] at e
    simp_rw [len_dist] at e
    unfold g
    linarith only [e]
  rw [← div_le_iff₀ p,← tot]
  exact (Finset.single_le_sum (f := g i) (fun t _ => nn i t) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun s => ∑ t, g s t)
      (fun s _ => Finset.sum_nonneg fun t _ => nn s t) (Finset.mem_univ i))

theorem closed_slice (hm : 0 < μ) (ap : 0 < a) : IsClosed (rateSlice μ a) := by
  apply isClosed_of_closure_subset
  intro r hr
  let L := 𝓝[rateSlice μ a] r
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  have ev : ∀ᶠ q in L, q ∈ rateSlice μ a := self_mem_nhdsWithin
  have pos (i : I) : Tendsto (fun q => q i) L (𝓝 (r i)) :=
    (continuous_apply i).continuousAt.continuousWithinAt
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    have e : mass μ i * mass μ j ≤ 2*a*‖r j-r i‖ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_const_nhds.mul ((pos j).sub (pos i)).norm) (ev.mono fun _ h => slice_gap hm h ne)
    rw [eq,sub_self,norm_zero,mul_zero] at e
    exact (mul_pos (mass_pos hm i) (mass_pos hm j)).not_ge e
  have bal : Bal μ a r := by
    apply erase_iff.mpr
    intro i
    have lim : Tendsto (fun q : Config => ∑ j ∈ Finset.univ.erase i,
        (mass μ j / ‖q j-q i‖^3) • (q j-q i)) L
        (𝓝 (∑ j ∈ Finset.univ.erase i, (mass μ j / ‖r j-r i‖^3) • (r j-r i))) := by
      apply tendsto_finsetSum
      intro j hj
      have p := norm_sub_pos_iff.mpr (inj.ne (Finset.mem_erase.mp hj).1)
      have v := (pos j).sub (pos i)
      exact (tendsto_const_nhds.div (v.norm.pow 3) (pow_pos p _).ne').smul v
    exact tendsto_nhds_unique_of_eventuallyEq lim (tendsto_const_nhds.smul (pos i))
      (ev.mono fun _ h => erase_iff.mp h.2 i)
  refine ⟨⟨inj,?_,?_,Real.sqrt a,Real.sqrt_pos.mpr ap,?_⟩,bal⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (pos i))
      tendsto_const_nhds (ev.mono fun _ h => h.1.2.1)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((pos i).norm.pow 2))
      tendsto_const_nhds (ev.mono fun _ h => h.1.2.2.1)
  · rw [Real.sq_sqrt ap.le]; exact erase_iff.mp bal

theorem closed_original (hm : 0 < μ) : IsClosed (original μ) := by
  let T := {w : ℝ | ∃ q, IsCentralConfig μ q ∧ Bal μ w q}
  have fin : T.Finite := Jobiweiss.finiteSquared μ
  have e : original μ = ⋃ a ∈ T ∩ Set.Ioi 0, rateSlice μ a := by
    ext q
    rw [Set.mem_iUnion₂]
    constructor
    · intro h
      obtain ⟨w,p,e⟩ := h.2.2.2
      exact ⟨w^2,⟨⟨q,h,erase_iff.mpr e⟩,pow_pos p 2⟩,h,erase_iff.mpr e⟩
    · rintro ⟨_,_,h⟩; exact h.1
  rw [e]
  exact (fin.inter_of_left _).isClosed_biUnion (fun _ ha => closed_slice hm ha.2)

theorem compact_original (hm : 0 < μ) : IsCompact (original μ) := by
  apply (isCompact_closedBall (0 : Config) (Real.sqrt (1/min 1 μ))).of_isClosed_subset
    (closed_original hm)
  intro q hq
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have le : mass μ i * ‖q i‖^2 ≤ 1 := by
    rw [← hq.2.2.1]
    exact Finset.single_le_sum (f := fun j => mass μ j*‖q j‖^2)
      (fun j _ => mul_nonneg (mass_pos hm j).le (sq_nonneg _)) (Finset.mem_univ _)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀' (lt_min zero_lt_one hm)]
  have bound : min 1 μ ≤ mass μ i := by
    unfold mass
    split
    · exact min_le_left ..
    · exact min_le_right ..
  exact (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans le

end
end Six
#print axioms Six.slice_gap
#print axioms Six.compact_original

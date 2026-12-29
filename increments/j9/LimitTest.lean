import LocalCriteria
/-! Local constancy away from one exceptional point of a compact set
does not by itself imply a finite image. The example tests the logical
implication only and does not satisfy the gravitational equations. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Filter Topology

def discreteTail (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
def convergentSet := insert (0:ℝ) (Set.range discreteTail)

lemma tail_iff (n : ℕ) : (discreteTail n)⁻¹ = (n:ℝ)+1 := by
  simp [discreteTail]

lemma tail_local : LocalOn (Set.range discreteTail) id := by
  rintro _ ⟨n,rfl⟩
  have tn : discreteTail n ≠ 0 := by unfold discreteTail; positivity
  have near : ∀ᶠ x in 𝓝[Set.range discreteTail] (discreteTail n),
      |x⁻¹ - (discreteTail n)⁻¹| < 1 := by
    have h : Tendsto (fun x : ℝ => |x⁻¹ - (discreteTail n)⁻¹|)
        (𝓝[Set.range discreteTail] (discreteTail n)) (𝓝 0) := by
      have l : Tendsto (fun x : ℝ => x) (𝓝[Set.range discreteTail] (discreteTail n))
          (𝓝 (discreteTail n)) := nhdsWithin_le_nhds
      simpa only [sub_self,abs_zero] using ((l.inv₀ tn).sub_const (discreteTail n)⁻¹).abs
    exact h.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [near,self_mem_nhdsWithin] with x h hx
  obtain ⟨m,rfl⟩ := hx
  rw [tail_iff,tail_iff,abs_lt] at h
  have less : (m:ℝ) < n+1 := by linarith
  have more : (n:ℝ) < m+1 := by linarith
  have ml : m < n+1 := by exact_mod_cast less
  have nl : n < m+1 := by exact_mod_cast more
  rw [show m = n by omega]

theorem compact_exception_test : IsCompact convergentSet ∧
    LocalOn (convergentSet \ {0}) id ∧ (id '' convergentSet).Infinite := by
  have nz : (0:ℝ) ∉ Set.range discreteTail := by
    rintro ⟨n,h⟩
    exact (show discreteTail n ≠ 0 by unfold discreteTail; positivity) h
  have inj : Function.Injective discreteTail := by
    intro i j e
    have a := congrArg Inv.inv e
    rw [tail_iff,tail_iff] at a
    exact_mod_cast add_right_cancel a
  refine ⟨(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range,?_,?_⟩
  · have e : convergentSet \ {0} = Set.range discreteTail := by
      ext x
      by_cases h : x = 0
      · rw [h]
        simp [nz]
      · simp [convergentSet,h]
    rw [e]
    exact tail_local
  · rw [Set.image_id]
    exact (Set.infinite_range_of_injective inj).mono (Set.subset_insert _ _)

end
end Six
#print axioms Six.compact_exception_test

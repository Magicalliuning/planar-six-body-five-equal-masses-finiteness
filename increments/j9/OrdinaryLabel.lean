import RadiusFiber
/-! Relabel the ordinary masses, preserving the original normalization.
Compare the relabelling in @jobiweiss's reduction #395691. Here the
balance identity is summed over all labels including the zero term. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma relabel_ordinary (h : IsCentralConfig μ q) (π : Equiv.Perm I) (p : π 5 = 5) :
    IsCentralConfig μ (q ∘ π) := by
  have mπ (i) : mass μ (π i) = mass μ i := by
    by_cases hi : i = 5
    · rw [hi,p]
    · exact (ordinary μ (show π i ≠ 5 by rw [← p]; exact π.injective.ne hi)).trans
        (ordinary μ hi).symm
  obtain ⟨inj,cm,moi,a,ha,h⟩ := h
  refine ⟨inj.comp π.injective,?_,?_,a,ha,erase_iff.mp ?_⟩
  · simpa only [Function.comp_apply,mπ] using (Equiv.sum_comp π
      (fun j => mass μ j • q j)).trans cm
  · simpa only [Function.comp_apply,mπ] using (Equiv.sum_comp π
      (fun j => mass μ j * ‖q j‖ ^ 2)).trans moi
  · intro i
    simpa only [Function.comp_apply,mπ] using (Equiv.sum_comp π
      (fun j => (mass μ j/‖q j-q (π i)‖^3) • (q j-q (π i)))).trans
        ((erase_iff.mpr h) (π i))

def plainRadii (μ : ℝ) := {x | ∃ q, IsCentralConfig μ q ∧ ‖q 0‖^2 = x}

def oneSpoke (μ : ℝ) := {x | ∃ q, IsCentralConfig μ q ∧ ‖q 0-q 5‖^2 = x}

lemma ordinary_radius (h : IsCentralConfig μ q) (hi : i ≠ 5) : ‖q i‖^2 ∈ plainRadii μ := by
  have f : Equiv.swap (0:I) i 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  exact ⟨_,relabel_ordinary h _ f,by rw [Function.comp_apply,Equiv.swap_apply_left]⟩

lemma ordinary_spoke (h : IsCentralConfig μ q) (hi : i ≠ 5) : ‖q i-q 5‖^2 ∈ oneSpoke μ := by
  have f : Equiv.swap (0:I) i 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  exact ⟨_,relabel_ordinary h _ f,by simp only [Function.comp_apply,Equiv.swap_apply_left,f]⟩

lemma all_distances (μ : ℝ) :
    restrictedDistances μ (fun _ => True) = distanceSet μ := by
  ext d
  constructor
  · rintro ⟨q,⟨h,_⟩,rfl⟩
    exact ⟨q,h,rfl⟩
  · rintro ⟨q,h,rfl⟩
    exact ⟨q,⟨h,trivial⟩,rfl⟩

theorem one_spoke_iff (hm : 0 < μ) : (distanceSet μ).Finite ↔ (oneSpoke μ).Finite := by
  constructor
  · intro h
    let e : PairIdx := ⟨(0,5),by decide⟩
    apply (h.image (fun d => d e)).subset
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,rfl⟩
  · intro h
    rw [← all_distances]
    apply fixed_spokes_finite hm _ 5
    intro i
    apply (h.insert 0).subset
    rintro _ ⟨q,hq,_,rfl⟩
    by_cases hi : i = 5
    · simp [hi]
    · exact Set.mem_insert_of_mem _ (ordinary_spoke hq hi)

end
end Six
#print axioms Six.one_spoke_iff

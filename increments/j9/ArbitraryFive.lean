import Representatives
/-! Rescaling all masses and moving the exceptional label are both
invertible. No normalization of a geometric representative is imposed
on the statement about complex similarities. -/
namespace Six.Format
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open C133N6
noncomputable section
variable {μ : ℝ} {q : Config} {f g : Conf 6}

variable {m n : Fin 6 → ℝ}

lemma cc_change (π : Equiv.Perm (Fin 6)) (a : ℝ)
    (hn : ∀ i, n i = a * m (π i)) (h : IsCC m f) : IsCC n (f ∘ π) := by
  obtain ⟨inj,b,c,h⟩ := h
  refine ⟨fun i j ne => inj _ _ (π.injective.ne ne),a*b,c,?_⟩
  intro i
  let t (j : Fin 6) := ((m (π i)*m j / ‖f (π i)-f j‖^3:ℝ):ℂ)*(f (π i)-f j)
  have sums : ∑ j ∈ Finset.univ.erase i, t (π j) = ∑ j ∈ Finset.univ.erase (π i), t j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Finset.sum_erase_eq_sub (Finset.mem_univ _),Equiv.sum_comp π t]
  calc
    _ = ((a:ℂ)^2)*(((b*m (π i):ℝ):ℂ)*(f (π i)-c)) := by
      rw [hn,Function.comp_apply]; push_cast; ring
    _ = (a:ℂ)^2 * ∑ j ∈ Finset.univ.erase i, t (π j) := by rw [sums,h]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hn,hn,Function.comp_apply,Function.comp_apply]
      unfold t
      push_cast
      ring

lemma fin_change (π : Equiv.Perm (Fin 6)) (a : ℝ) (ha : a ≠ 0)
    (hn : ∀ i, n i = a*m (π i)) (h : FinitelyManyCC m) : FinitelyManyCC n := by
  classical
  have hm (i) : m i = a⁻¹ * n (π.symm i) := by
    rw [hn,π.apply_symm_apply,inv_mul_cancel_left₀ ha]
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image (fun q => q ∘ π),?_⟩
  intro r hr
  obtain ⟨q,hq,z,w,nz,sim⟩ := hS _ (cc_change π.symm a⁻¹ hm hr)
  refine ⟨q ∘ π,Finset.mem_image.mpr ⟨q,hq,rfl⟩,z,w,nz,?_⟩
  rcases sim with eq|eq
  · left; intro i
    simpa only [Function.comp_apply,π.symm_apply_apply] using eq (π i)
  · right; intro i
    simpa only [Function.comp_apply,π.symm_apply_apply] using eq (π i)

def FiveEqual : Prop :=
  ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) →
    (∃ i : Fin 6, ∃ a : ℝ, ∀ j, j ≠ i → m j = a) → FinitelyManyCC m

lemma all_labels (h : ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) : FiveEqual := by
  intro m pos hyp
  obtain ⟨k,a,eq⟩ := hyp
  have ap : 0 < a := by
    obtain ⟨j,hj⟩ := exists_ne k
    exact (pos j).trans_eq (eq j hj)
  let π : Equiv.Perm (Fin 6) := Equiv.swap k 5
  have pk : π k = 5 := Equiv.swap_apply_left _ _
  have change (i) : m i = a*mass (m k / a) (π i) := by
    by_cases hi : i = k
    · rw [hi,pk,show mass (m k / a) 5 = m k/a by simp [mass],
        mul_div_cancel₀ _ ap.ne']
    · have t : π i ≠ 5 := fun e => hi (π.injective (e.trans pk.symm))
      have val : (π i).val < 5 := by omega
      rw [eq i hi,mass,if_pos val,mul_one]
  have mp := div_pos (pos k) ap
  exact fin_change π a ap.ne' change (to_representatives mp (h _ mp))

theorem exact_iff :
    (∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) ↔ FiveEqual := by
  refine ⟨all_labels,?_⟩
  intro h μ hm
  apply of_representatives hm
  apply h _ (mass_pos hm)
  refine ⟨5,1,?_⟩
  intro i hi
  unfold mass
  exact if_pos (by omega)

end
end Six.Format
#print axioms Six.Format.cc_change
#print axioms Six.Format.fin_change
#print axioms Six.Format.exact_iff

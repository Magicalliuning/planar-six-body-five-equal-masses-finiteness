import Partners
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {q : Config}

lemma mass_uniform (i : I) : mass 1 i = 1 := by simp [mass]

lemma perm_config (h : UnitForce 1 q) (σ : Equiv.Perm I) : UnitForce 1 (q ∘ σ) := by
  refine ⟨h.1.comp σ.injective,?_,?_⟩
  · have t := h.2.1
    simp only [mass_uniform,one_smul,Function.comp_apply] at t ⊢
    exact (Equiv.sum_comp σ q).trans t
  · intro i
    have t := h.2.2 (σ i)
    simp only [mass_uniform,Function.comp_apply] at t ⊢
    exact (Equiv.sum_comp σ (fun j => (1 / ‖q j - q (σ i)‖ ^ 3) •
      (q j - q (σ i)))).trans t

def allTiny (q : Config) : Finset I := Finset.univ.filter fun i => ‖q i‖ ≤ 63/100

theorem allTiny_card (h : UnitForce 1 q) : (allTiny q).card ≤ 3 := by
  classical
  by_contra! big
  obtain ⟨S,_,sub,card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (allTiny q)) (by simp : (∅:Finset I).card ≤ 4)
    (show 4 ≤ (allTiny q).card from big)
  have ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl,card]; decide)
  obtain ⟨j,hj⟩ := ne
  let σ := Equiv.swap j (5:I)
  let T := S.image σ
  have ht : T.card = 4 := (Finset.card_image_of_injective _ σ.injective).trans card
  have lift (i : I) (hi : i ∈ T) : σ i ∈ S := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    simpa [σ] using hk
  have ex : (5:I) ∉ T := by
    intro e
    have m := lift _ e
    exact (Finset.mem_compl.mp hj) (by simpa [σ] using m)
  have few := Disk.small_card one_pos (perm_config h σ) ex
    (fun i hi => (Finset.mem_filter.mp (sub (lift _ hi))).2)
  rw [ht] at few
  omega

end
end Six.Angle
#print axioms Six.Angle.allTiny_card

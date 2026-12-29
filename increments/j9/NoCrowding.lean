import DiskBound
import Energy
namespace Six.Disk
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ : ℝ} {q : Config} {S : Finset (Fin 6)} {i : Fin 6}

/-- The distance from the outer ordinary label to the sixth is at least
its distance from the centre. The estimate only uses centering. -/
lemma FourIn.outer_far (g : FourIn q S) (hm : 0 < μ) (h : UnitForce μ q)
    (ne : i ≠ 5) (ext : Sᶜ = {i,5}) (r : 3 < ‖q i‖) :
    ‖q i‖ ≤ ‖q 5 - q i‖ := by
  have tri : (1+μ) * ‖q i‖ ≤ moment q S + μ * ‖q 5 - q i‖ := by
    calc
      _ = ‖(1+μ) • q i‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+μ)]
      _ = ‖q i + μ • q 5 - μ • (q 5-q i)‖ := by
        rw [smul_sub,add_smul,one_smul,sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right]
      _ ≤ ‖q i + μ • q 5‖ + ‖μ • (q 5-q i)‖ := norm_sub_le _ _
      _ = _ := by rw [g.outer_sum h ne ext,norm_smul,Real.norm_eq_abs,abs_of_pos hm]
  have m := g.moment_le
  unfold s at m
  apply le_of_mul_le_mul_left _ hm
  linarith only [m,tri,r]

lemma outer_force (hm : 0 < μ) (h : UnitForce μ q) (ne : i ≠ 5)
    (sep : ∀ j, j ≠ i → 5 ≤ ‖q j - q i‖ ^ 2) :
    5 * ‖q i‖ ≤ 4+μ := by
  have row := erase_iff.mp h.2.2 i
  let f := fun j => (mass μ j / ‖q j-q i‖ ^ 3) • (q j-q i)
  have t := norm_sum_le (Finset.univ.erase i) f
  have eq : ‖∑ j ∈ Finset.univ.erase i, f j‖ = ‖q i‖ := by
    unfold f; rw [row]; simp
  rw [eq] at t
  have est (j) (hj : j ∈ Finset.univ.erase i) :
      5 * ‖f j‖ ≤ mass μ j := by
    have ji := (Finset.mem_erase.mp hj).1
    have pos := norm_sub_pos_iff.mpr (h.1.ne ji)
    have hp := mass_pos hm j
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < mass μ j/‖q j-q i‖^3)]
    field_simp
    exact sep j ji
  have sum := Finset.sum_le_sum est
  rw [← Finset.mul_sum,Finset.sum_erase_eq_sub (f := mass μ) (Finset.mem_univ i),sum_mass,
    show mass μ i = 1 from if_pos ((by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i ne)] at sum
  linarith only [t,sum]

theorem no_four (hm : 0 < μ) (h : UnitForce μ q) (g : FourIn q S) : False := by
  obtain ⟨i,ne,ext⟩ := g.outer
  obtain ⟨r,gt⟩ := g.radius_large hm h ne ext
  apply gt.not_ge (outer_force hm h ne ?_)
  intro j ji
  have gap : 9/4 ≤ ‖q j - q i‖ := by
    by_cases hj : j ∈ S
    · have e := g.small j hj
      have le := norm_sub_norm_le (q i) (q j)
      rw [norm_sub_rev] at le
      unfold s at e
      linarith
    have mem := Finset.mem_compl.mpr hj
    rw [ext,Finset.mem_insert,Finset.mem_singleton] at mem
    rw [mem.resolve_left ji]
    exact (by linarith : 9/4 ≤ ‖q i‖).trans (g.outer_far hm h ne ext r)
  exact (by norm_num : (5:ℝ) ≤ (9/4)^2).trans (pow_le_pow_left₀ (by norm_num) gap _)

theorem small_card (hm : 0 < μ) (h : UnitForce μ q)
    (only : (5:Fin 6) ∉ S) (small : ∀ i ∈ S, ‖q i‖ ≤ 63/100) :
    S.card ≤ 3 := by
  by_contra! big
  obtain ⟨U,_,sub,card⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset S) (by simp : (∅ : Finset (Fin 6)).card ≤ 4)
    (show 4 ≤ S.card from big)
  exact no_four hm h (S := U) ⟨card,fun h5 => only (sub h5),fun i hi => small i (sub hi)⟩

end
end Six.Disk
#print axioms Six.Disk.no_four
#print axioms Six.Disk.small_card

import Matching
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {i j k : I}

lemma fixed_zero : Fixed 0 := ⟨0,(map_zero constC).symm⟩
lemma fixed_one : Fixed 1 := ⟨1,(map_one constC).symm⟩
lemma fix_add {x y : K} (a : Fixed x) (b : Fixed y) : Fixed (x+y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨_,(map_add constC s t).symm⟩
lemma fix_sub {x y : K} (a : Fixed x) (b : Fixed y) : Fixed (x-y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨_,(map_sub constC s t).symm⟩
lemma fix_mul {x y : K} (a : Fixed x) (b : Fixed y) : Fixed (x*y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨_,(map_mul constC s t).symm⟩
lemma fix_pow {x : K} (a : Fixed x) (n : ℕ) : Fixed (x^n) := by
  obtain ⟨s,rfl⟩ := a
  exact ⟨_,(map_pow constC s n).symm⟩
lemma fix_inv {x : K} (a : Fixed x) : Fixed x⁻¹ := by
  obtain ⟨s,rfl⟩ := a
  exact ⟨_,(map_inv₀ constC s).symm⟩
lemma fix_sum {f : I → K} {S : Finset I} (h : ∀ i ∈ S, Fixed (f i)) : Fixed (∑ i ∈ S, f i) := by
  rw [fixed_iff_bounded]
  intro v hv
  exact sum_mem fun i hi => (fixed_iff_bounded _).mp (h i hi) v hv

lemma fix_square {x : K} (h : Fixed (x^2)) : Fixed x := by
  rw [fixed_iff_bounded] at *
  intro v hv
  rw [← v.valuation_le_one_iff,← pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0),
      ← map_pow,v.valuation_le_one_iff]
  exact h v hv

lemma inverse_fixed (E : Equations μ c u z w) (r : radii q z w)
    (zi : z i ≠ 0) (zj : z j ≠ 0) (rij : Fixed (z i/z j)) (rji : Fixed (z j/z i)) :
    Fixed (u i j) := by
  by_cases ne : i = j
  · rw [ne,E.diag]; exact fixed_zero
  have id : (z i-z j)*(w i-w j) =
      (z i*w i + z j*w j) - ((z i/z j)*(z j*w j) + (z j/z i)*(z i*w i)) := by
    field_simp
    ring
  have p : Fixed (z i * w i) := ⟨_,r i⟩
  have q' : Fixed (z j * w j) := ⟨_,r j⟩
  apply fix_square
  rw [← inv_eq_of_mul_eq_one_left (E.dist i j ne),id]
  exact fix_inv (fix_sub (fix_add p q') (fix_add (fix_mul rij q') (fix_mul rji p)))

lemma Units.independent (H : Units V z w)
    (ne : V.valuation (z i) ≠ V.valuation (z k)) : z i*w k - w i*z k ≠ 0 := by
  intro e
  have x := congrArg V.valuation (sub_eq_zero.mp e)
  rw [map_mul,map_mul,H.rev,H.rev] at x
  apply ne
  apply (sq_eq_sq₀ zero_le zero_le).mp
  rw [mul_comm _ (V.valuation (z k)),← div_eq_mul_inv,← div_eq_mul_inv,
    div_eq_div_iff (H.left k).ne' (H.left i).ne'] at x
  simpa only [sq] using x

lemma mass_nz (hm : 0 < μ) (i : I) : m μ i ≠ 0 :=
  (map_ne_zero constC).mpr (Complex.ofReal_ne_zero.mpr (mass_pos hm i).ne')

lemma mass_pair_nz (hm : 0 < μ) (i j : I) : m μ i + m μ j ≠ 0 := by
  unfold m
  rw [← map_add,← Complex.ofReal_add]
  exact (map_ne_zero constC).mpr (Complex.ofReal_ne_zero.mpr
    (add_pos (mass_pos hm i) (mass_pos hm j)).ne')

lemma two_forces (hm : 0 < μ) (H : Units V z w) (E : Equations μ c u z w)
    (ne : V.valuation (z i) ≠ V.valuation (z k))
    (cz : lin μ z i j = 0) (cw : lin μ w i j = 0)
    (fz : m μ i * force u z k i + m μ j * force u z k j = 0)
    (fw : m μ i * force u w k i + m μ j * force u w k j = 0) : False := by
  have ik : i ≠ k := by rintro rfl; contradiction
  have un : u k i ≠ 0 := by
    intro e
    have t := E.dist k i ik.symm
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul] at t
    exact zero_ne_one t
  have zk := V.valuation.pos_iff.mp (H.left k)
  unfold lin at cz cw
  unfold force at fz fw
  have diff : m μ i * (z i*w k - w i*z k) * (u k i ^ 3 - u k j ^ 3) = 0 := by
    linear_combination z k * fw - w k * fz - u k j ^ 3 * w k * cz + u k j ^ 3 * z k * cw
  have same := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left
    (mul_ne_zero (mass_nz hm i) (H.independent ne)))
  rw [← same] at fz
  have no : (m μ i + m μ j)*u k i ^ 3*z k = 0 := by
    linear_combination fz + u k i ^ 3 * cz
  exact mul_ne_zero (mul_ne_zero (mass_pair_nz hm i j) (pow_ne_zero _ un)) zk no

end
end Six.Angle
#print axioms Six.Angle.two_forces

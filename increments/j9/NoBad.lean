import RadiusPole
/-! All valuation rings here contain the complex constants, and
need not have rank one. These tests use products, not an order on complex
numbers or a choice of roots in a residue field. -/
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {x y : K} {d : PairIdx → K}

lemma Fixed.add (h : Fixed x) (g : Fixed y) : Fixed (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,(map_add ..).symm⟩

lemma Fixed.sub (h : Fixed x) (g : Fixed y) : Fixed (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,(map_sub ..).symm⟩

lemma Fixed.mul (h : Fixed x) (g : Fixed y) : Fixed (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,(map_mul ..).symm⟩

lemma Fixed.inv (h : Fixed x) : Fixed x⁻¹ := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a⁻¹,(map_inv₀ ..).symm⟩

lemma Fixed.div (h : Fixed x) (g : Fixed y) : Fixed (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

lemma Fixed.of_pow {n : ℕ} (hn : n ≠ 0) (h : Fixed (x^n)) : Fixed x := by
  rw [fixed_iff_bounded] at h ⊢
  intro V hv
  have hp := (V.valuation_le_one_iff _).mpr (h V hv)
  rw [map_pow] at hp
  exact (V.valuation_le_one_iff _).mp ((pow_le_one_iff_of_nonneg zero_le hn).mp hp)

lemma fixed_of_sum_and_product (hs : Fixed (x+y)) (hp : Fixed (x*y)) : Fixed x := by
  rw [fixed_iff_bounded] at hs hp ⊢
  intro V hv
  by_contra hn
  have hi := (V.mem_or_inv_mem _).resolve_left hn
  have nx : x ≠ 0 := fun e => hn (e.symm ▸ V.zero_mem)
  have hy : y ∈ V := by
    have t := mul_mem (hp V hv) hi
    rwa [mul_comm x y,mul_inv_cancel_right₀ nx] at t
  exact hn (by simpa only [add_sub_cancel_right] using sub_mem (hs V hv) hy)

theorem no_bad_iff (hd : ∀ e, d e ≠ 0) :
    (∀ V : ValuationSubring K, underC V → ¬Bad V d) ↔ ∀ e, Fixed (d e) := by
  constructor
  · intro good
    have nz : delta d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
    have fd : Fixed (delta d) := (fixed_iff_bounded _).mpr (fun V hv =>
      by_contra fun he => good V hv (delta_bad he))
    intro e
    apply Fixed.of_pow (n := 4) (by decide)
    rw [fixed_iff_bounded]
    intro V hv
    have inv := (fixed_iff_bounded _).mp fd.inv V hv
    have mem (p : PairIdx) : seven d p ∈ V :=
      by_contra fun he => good V hv ⟨inv,p,he⟩
    have twice : seven (seven d) e ∈ V := prod_mem (fun i _ => mem i)
    rw [seven_twice] at twice
    have h := mul_mem (pow_mem inv 3) twice
    rwa [← mul_assoc,← mul_pow,inv_mul_cancel₀ nz,one_pow,one_mul] at h
  · rintro all V hv ⟨_,e,h⟩
    exact h (prod_mem fun i _ => (fixed_iff_bounded _).mp (all i) V hv)

end
end Six
#print axioms Six.fixed_of_sum_and_product
#print axioms Six.no_bad_iff

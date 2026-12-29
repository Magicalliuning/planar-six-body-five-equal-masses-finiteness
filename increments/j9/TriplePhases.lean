import TripleWork
/-! In the bounded case, compare the endpoint equations to determine
the ratio of the two attachments up to a cube root of unity. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
namespace Tri
variable {m : ℝ} {d e U p q : K}

lemma Data.error (h : Data V m d e U p q) (hu : V.valuation U ≤ 1) :
    V.valuation (1 - 2*U^3-realK m*p^3) < 1 := by
  have row := h.row
  have dl := h.dl
  unfold Lead at row dl
  rw [map_one,V.valuation.map_sub_swap] at row
  rw [map_ofNat] at dl
  have sm : V.valuation ((d-2)*U^3) < 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hu)).trans_lt dl
  convert V.valuation.map_add_lt row sm using 2
  unfold F
  ring

lemma Data.same_cube (h : Data V m d e U p q) (hu : V.valuation U ≤ 1) :
    V.valuation (p^3-q^3) < 1 := by
  have e := V.valuation.map_sub_lt (h.swap.error hu) (h.error hu)
  rw [sub_sub_sub_cancel_left,← mul_sub,map_mul,const_val h.constants h.pos.ne',one_mul] at e
  exact e

lemma Data.other_small (h : Data V m d e U p q) (hu : V.valuation U ≤ 1)
    (hp : V.valuation p < 1) : V.valuation q < 1 := by
  have sm : V.valuation (p^3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hp (by decide)
  have eq := V.valuation.map_sub_lt sm (h.same_cube hu)
  rw [sub_sub_cancel,map_pow] at eq
  exact (pow_lt_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp eq

lemma Data.lone (h : Data V m d e U p q) (hu : V.valuation U ≤ 1)
    (hp : V.valuation p < 1) : Estimate V (total m U p q) 1 := by
  have sm : V.valuation (realK m*p^3) < 1 := by
    rw [map_mul,map_pow,const_val h.constants h.pos.ne',one_mul]
    exact pow_lt_one₀ zero_le hp (by decide)
  have err := V.valuation.map_add_lt (h.error hu) sm
  rw [sub_add_cancel] at err
  obtain ⟨r,rp,r3⟩ := positive_cube_root (by norm_num : (0:ℝ) < 2)
  have bin := cube_bound (x := U) h.constants rp r3 (by rw [map_ofNat]; exact err)
  have pair : V.valuation (realK m*(p+q)) < 1 := by
    rw [map_mul,const_val h.constants h.pos.ne',one_mul]
    exact V.valuation.map_add_lt hp (h.other_small hu hp)
  apply (bin.add (Estimate.small pair)).mono
  rw [add_zero]
  apply inv_le_one_of_one_le₀
  exact (pow_le_pow_iff_left₀ zero_le_one rp.le (by decide : 3 ≠ 0)).mp (by rw [r3]; norm_num)

lemma Data.phases (h : Data V m d e U p q) (hu : V.valuation U ≤ 1)
    (hp : V.valuation p = 1) :
    ∃ z r : ℂ, z^3 = 1 ∧ r^2 = 2+2*z^2 ∧ Lead V (p/U) r := by
  have hq : V.valuation q = 1 := (h.swap.le hu).eq_of_not_lt
    (fun lt => (h.swap.other_small hu lt).ne hp)
  have l : Lead V ((p/q)^3) 1 := by
    unfold Lead
    rw [map_one,div_pow,div_sub_one (pow_ne_zero _ h.qn),V.valuation.map_div,
      map_pow,hq,one_pow,div_one]
    exact h.same_cube hu
  obtain ⟨z,hz,pz⟩ := l.root3
  have e2 : (p/U)^2 = d+e*(p/q)^2 := by
    have pn := h.pn
    have qn := h.qn
    have un := h.un
    have eq := h.metric
    field_simp at eq ⊢
    simpa only [mul_comm,mul_left_comm,mul_assoc,add_comm] using eq.symm
  have ap : Lead V ((p/U)^2) (2+2*z^2) := by
    rw [e2]
    exact h.dl.add (h.el.mul (pz.pow h.constants 2) h.constants)
  obtain ⟨r,hr,pr⟩ := ap.root2
  exact ⟨z,r,hz,hr,pr⟩

end Tri
end
end Six.Radial
#print axioms Six.Radial.Tri.Data.phases

import CenterTail
/-! Bound the remaining three positions relative to a rigid pair.
The product of the two weighted sums on that pair is a constant. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

variable {t : I}

lemma Trio.balance (T : Trio o i j k l t) (P : Duo V z o i j) (D : Centered μ q o z w u) :
    lin μ z i j + (lin μ z k l + m μ t*z t) = 0 := by
  have e := P.bary D
  rw [T.sum] at e
  exact e

lemma Centered.level_eq (D : Centered μ q o z w u) (hv : underC V)
    (hk : k ≠ o) (hl : l ≠ o) (h : Fixed (z k/z l)) :
    V.valuation (z k) = V.valuation (z l) := by
  have e := h.unit hv (div_ne_zero (D.nonzero hk) (D.nonzero hl))
  rw [V.valuation.map_div] at e
  exact (div_eq_one_iff_eq (D.pos hv hl).ne').mp e

lemma TopPair.opp (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) (hk : k ∈ rest o i j) : V.valuation (w i) < V.valuation (w k) := by
  obtain ⟨ho,hi,hj⟩ := in_rest.mp hk
  rw [D.rev hv,D.rev hv]
  exact (inv_lt_inv₀ (D.pos hv (B.off D)) (D.pos hv ho)).mpr (B.less _ hi hj)

lemma Trio.order (T : Trio o i j k l t) (B : TopPair V z i j)
    (D : Centered μ q o z w u) (hv : underC V)
    (fw : Fixed (w k/w l)) :
    V.valuation (z k) ≤ V.valuation (z t) := by
  obtain ⟨hk,hl,ht⟩ := T.members
  have ko := (in_rest.mp hk).1
  have lo' := (in_rest.mp hl).1
  have to' := (in_rest.mp ht).1
  have P := (B.duo D).reverse D hv
  have ew := D.swap.level_eq hv ko lo' fw
  have sum := T.balance P D.swap
  have bound : V.valuation (m μ t*w t) ≤ V.valuation (w k) := by
    rw [show m μ t*w t = -(lin μ w i j + lin μ w k l) by linear_combination sum,
      V.valuation.map_neg]
    apply V.valuation.map_add_le
    · exact (P.center D.swap hv (B.equal_radii D hv)).le.trans (B.opp D hv hk).le
    · exact (lin_le hv D.hm w k l).trans (max_le le_rfl ew.ge)
  rw [map_mul,mval hv D.hm,one_mul,D.rev hv,D.rev hv] at bound
  exact (inv_le_inv₀ (D.pos hv to') (D.pos hv ko)).mp bound

lemma lin_fixed_product (D : Centered μ q o z w u) (hl : l ≠ o)
    (fz : Fixed (z k/z l)) (fw : Fixed (w k/w l)) :
    Fixed (lin μ z k l * lin μ w k l) := by
  have nz := D.nonzero hl
  have nw := D.swap.nonzero hl
  have h : lin μ z k l * lin μ w k l =
      (m μ k * (z k/z l) + m μ l) * (m μ k * (w k/w l) + m μ l) * (z l*w l) := by
    unfold lin
    field_simp
  have fm (a) : Fixed (m μ a) := ⟨_,rfl⟩
  rw [h]
  exact fix_mul (fix_mul (fix_add (fix_mul (fm _) fz) (fm _))
    (fix_add (fix_mul (fm _) fw) (fm _))) ⟨_,D.rad _⟩

end
end Six.Center
#print axioms Six.Center.Trio.order

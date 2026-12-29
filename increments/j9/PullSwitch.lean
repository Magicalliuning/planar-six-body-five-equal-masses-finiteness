import SignedPull
/-! Compare two retained labels. If one missing distance changes,
the two distances at every other retained label must be interchanged. -/
namespace Six.Extension
noncomputable section

variable {t x y a u v : ℝ}

structure Compare (t x y u v a : ℝ) : Prop where
  up : 0 < u
  vp : 0 < v
  ap : 0 < a
  same : signed t u ^ 2 = signed t v ^ 2
  tu : (x-u)^2 ≤ a^2
  tv : (y-v)^2 ≤ a^2
  fwd : pull t x * (x^2+a^2-u^2) = pull t y * (y^2+a^2-v^2)
  bwd : pull t u * (u^2+a^2-x^2) = pull t v * (v^2+a^2-y^2)

lemma Switch.propagate (h : Switch t x y) (ht : 0 ≤ t)
    (C : Compare t x y u v a) : Switch t u v := by
  refine switched ht C.up C.vp ?_ C.same
  intro hv
  subst v
  have ne : u^2+a^2-x^2 ≠ u^2+a^2-y^2 := by
    intro e
    exact h.ne ((sq_eq_sq₀ h.xp.le h.yp.le).mp (by linarith only [e]))
  have zero : pull t u = 0 := by_contra fun nz => ne (mul_left_cancel₀ nz C.bwd)
  have e : t*u^3 = 1 := by
    rw [pull,sub_eq_zero] at zero
    exact (eq_div_iff (pow_pos C.up 3).ne').mp zero
  have max := h.sum_le ht C.fwd C.tu C.tv
  have le := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_pos h.xp h.yp).le max 3) ht
  linarith only [h.separation,e,le]

lemma Switch.same_product (h : Switch t x y) (ht : 0 ≤ t)
    (g : Switch t u v) (eq : x+y = u+v) : x*y = u*v := by
  have p : 0 < x*y := mul_pos h.xp h.yp
  have q : 0 < u*v := mul_pos g.xp g.yp
  have r := add_pos h.xp h.yp
  have pos : 0 < t*(x+y)*(x*y+u*v) + 2 := by positivity
  have e := g.product
  rw [← eq] at e
  apply mul_left_cancel₀ pos.ne'
  linear_combination h.product - e

theorem Switch.interchange (h : Switch t x y) (ht : 0 ≤ t)
    (C : Compare t x y u v a) : u = y ∧ v = x := by
  have g := h.propagate ht C
  have sum : x+y = u+v := by
    apply le_antisymm (h.sum_le ht C.fwd C.tu C.tv)
    apply g.sum_le ht C.bwd
    · linarith only [C.tu]
    · linarith only [C.tv]
  have prod := h.same_product ht g sum
  have quad : (u-x)*(u-y) = 0 := by linear_combination prod - u*sum
  rcases mul_eq_zero.mp quad with e|e
  · have hx := sub_eq_zero.mp e
    have hy : v = y := by linarith only [hx,sum]
    have e' := h.reversed ht C.fwd
    rw [hx,hy] at e'
    have pos := mul_pos (add_pos h.xp h.yp) (pow_pos C.ap 2)
    linarith only [e',pos]
  · exact ⟨sub_eq_zero.mp e,by linarith only [e,sum]⟩

end
end Six.Extension
#print axioms Six.Extension.Switch.interchange

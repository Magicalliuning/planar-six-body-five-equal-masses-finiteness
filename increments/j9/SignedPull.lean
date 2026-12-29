import Scale
/-! The scalar remaining after deleting one body is the signed
quantity t x − x⁻² for distance x > 0. Keeping both possible signs
allows a comparison without introducing spurious roots by squaring. -/
namespace Six.Extension
noncomputable section

def pull (t x : ℝ) := t - 1/x^3
def signed (t x : ℝ) := pull t x * x

variable {t x y a u v : ℝ}

lemma formula (t : ℝ) (xp : 0 < x) : signed t x = t*x-1/x^2 := by
  unfold signed pull
  field_simp

lemma increasing (ht : 0 ≤ t) (xp : 0 < x) (lt : x < y) : signed t x < signed t y := by
  rw [formula _ xp,formula _ (xp.trans lt)]
  have r := one_div_lt_one_div_of_lt (pow_pos xp 2) (pow_lt_pow_left₀ lt xp.le (by decide))
  linarith only [r,mul_le_mul_of_nonneg_left lt.le ht]

structure Switch (t x y : ℝ) : Prop where
  xp : 0 < x
  yp : 0 < y
  ne : x ≠ y
  opp : signed t x = -signed t y

lemma switched (ht : 0 ≤ t) (xp : 0 < x) (yp : 0 < y) (ne : x ≠ y)
    (same : signed t x ^ 2 = signed t y ^ 2) : Switch t x y := by
  refine ⟨xp,yp,ne,(sq_eq_sq_iff_eq_or_eq_neg.mp same).resolve_left ?_⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact (increasing ht xp h).ne
  · exact (increasing ht yp h).ne'

lemma Switch.nz (h : Switch t x y) (ht : 0 ≤ t) : signed t x ≠ 0 := by
  intro e
  have same : signed t x = signed t y := by linarith only [h.opp,e]
  rcases lt_or_gt_of_ne h.ne with z|z
  · exact (increasing ht h.xp z).ne same
  · exact (increasing ht h.yp z).ne' same

lemma Switch.product (h : Switch t x y) :
    t*(x+y)*(x*y)^2 + 2*(x*y) = (x+y)^2 := by
  have xp := h.xp
  have yp := h.yp
  have e := h.opp
  rw [formula _ xp,formula _ yp] at e
  field_simp at e
  linarith only [e]

lemma Switch.separation (h : Switch t x y) : 8 < t*(x+y)^3 := by
  have prod : 0 < x*y := mul_pos h.xp h.yp
  have e : t*(x+y)*(x*y)^2 = x^2 + y^2 := by linarith only [h.product]
  have gap := sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)
  apply lt_of_mul_lt_mul_right _ (pow_pos prod 2).le
  calc
    _ = (2*x*y)*(4*x*y) := by ring
    _ < (x^2+y^2)*(x+y)^2 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith only [gap])
        (by linarith only [gap]) (by linarith only [prod]) (by nlinarith only [gap,prod])
    _ = _ := by rw [← e]; ring

lemma Switch.reversed (h : Switch t x y) (ht : 0 ≤ t)
    (eq : pull t x * (x^2+a^2-u^2) = pull t y * (y^2+a^2-v^2)) :
    y*(x^2+a^2-u^2) + x*(y^2+a^2-v^2) = 0 := by
  have opp := h.opp
  have nz := h.nz ht
  apply mul_left_cancel₀ nz
  unfold signed at opp ⊢
  linear_combination x*y*eq + x*(y^2+a^2-v^2)*opp

lemma Switch.sum_le (h : Switch t x y) (ht : 0 ≤ t)
    (eq : pull t x * (x^2+a^2-u^2) = pull t y * (y^2+a^2-v^2))
    (tu : (x-u)^2 ≤ a^2) (tv : (y-v)^2 ≤ a^2) : x+y ≤ u+v := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*x*y by
    have := h.xp; have := h.yp; positivity)
  linarith only [h.reversed ht eq,mul_le_mul_of_nonneg_left tu h.yp.le,
    mul_le_mul_of_nonneg_left tv h.xp.le]

end
end Six.Extension
#print axioms Six.Extension.Switch.sum_le
#print axioms Six.Extension.Switch.separation

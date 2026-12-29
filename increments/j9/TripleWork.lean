import LeadingValues
/-! Scale-free three-label calculation. The two ordinary endpoints
have a common leading projection in one column and opposite projections
in the other. U is their inverse distance, p and q link them to the
third label of mass m. No boundedness of those three inverses is assumed. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

namespace Tri
variable {m : ℝ} {d e U p q : K}

def F (m : ℝ) (d U p : K) := d * U^3 + realK m * p^3
def total (m : ℝ) (U p q : K) := U + realK m * (p+q)

structure Data (V : ValuationSubring K) (m : ℝ) (d e U p q : K) : Prop where
  constants : underC V
  pos : 0 < m
  un : U ≠ 0
  pn : p ≠ 0
  qn : q ≠ 0
  metric : U^2 * (d/p^2 + e/q^2) = 1
  dl : Lead V d 2
  el : Lead V e 2
  row : Lead V (F m d U p) 1
  row' : Lead V (F m e U q) 1

lemma Data.swap (h : Data V m d e U p q) : Data V m e d U q p := by
  exact ⟨h.constants,h.pos,h.un,h.qn,h.pn,by rw [add_comm]; exact h.metric,
    h.el,h.dl,h.row',h.row⟩

lemma Data.work (h : Data V m d e U p q) :
    total m U p q = F m d U p / p^2 + F m e U q / q^2 := by
  have hp := h.pn
  have hq := h.qn
  have eq := h.metric
  calc
    _ = U * (U^2*(d/p^2 + e/q^2)) + realK m*(p+q) := by rw [eq]; simp [total]
    _ = _ := by unfold F; field_simp; ring

lemma Data.le (h : Data V m d e U p q) (hu : V.valuation U ≤ 1) :
    V.valuation p ≤ 1 := by
  have t := V.valuation.map_sub_le (h.row.bound h.constants)
    (show V.valuation (d*U^3) ≤ 1 by
      rw [map_mul,map_pow]
      exact mul_le_one₀ (h.dl.bound h.constants) zero_le (pow_le_one₀ zero_le hu))
  rw [F,add_sub_cancel_left,map_mul,map_pow,const_val h.constants h.pos.ne',one_mul] at t
  exact (pow_le_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp t

lemma Data.big (h : Data V m d e U p q) (hu : 1 < V.valuation U) :
    1 < V.valuation p := by
  by_contra! le
  have t := V.valuation.map_sub_le (h.row.bound h.constants)
    (show V.valuation (realK m*p^3) ≤ 1 by
      rw [map_mul,map_pow,const_val h.constants h.pos.ne',one_mul]
      exact pow_le_one₀ zero_le le)
  rw [F,add_sub_cancel_right,map_mul,map_pow,h.dl.unit h.constants (by norm_num),one_mul] at t
  exact (one_lt_pow₀ hu (by decide : 3 ≠ 0)).not_ge t

theorem Data.collapse (h : Data V m d e U p q) (hu : 1 < V.valuation U) :
    V.valuation (total m U p q) < 1 := by
  rw [h.work]
  apply V.valuation.map_add_lt
  · rw [V.valuation.map_div,map_pow,div_lt_one₀ (pow_pos (V.valuation.pos_iff.mpr h.pn) 2)]
    exact (h.row.bound h.constants).trans_lt (one_lt_pow₀ (h.big hu) (by decide))
  · rw [V.valuation.map_div,map_pow,div_lt_one₀ (pow_pos (V.valuation.pos_iff.mpr h.qn) 2)]
    exact (h.row'.bound h.constants).trans_lt (one_lt_pow₀ (h.swap.big hu) (by decide))

end Tri
end
end Six.Radial
#print axioms Six.Radial.Tri.Data.collapse

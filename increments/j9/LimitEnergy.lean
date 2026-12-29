import WindowSplit
/-! Complex representatives for bounded energy terms. A cube close
to a nonzero constant has a representative on one of three branches,
without selecting a physical sign at the valuation. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {x y : K} {p r s : ℝ}

def Estimate (V : ValuationSubring K) (x : K) (p : ℝ) :=
  ∃ u : ℂ, V.valuation (x-constC u) < 1 ∧ ‖u‖ ≤ p

lemma Estimate.small (h : V.valuation x < 1) : Estimate V x 0 :=
  ⟨0,by simpa using h,by simp⟩

lemma Estimate.mono (h : Estimate V x p) (le : p ≤ r) : Estimate V x r := by
  obtain ⟨u,hu,hp⟩ := h
  exact ⟨u,hu,hp.trans le⟩

lemma Estimate.add (h : Estimate V x p) (g : Estimate V y r) : Estimate V (x+y) (p+r) := by
  obtain ⟨u,hu,up⟩ := h
  obtain ⟨v,hv,vp⟩ := g
  refine ⟨u+v,?_,(norm_add_le _ _).trans (add_le_add up vp)⟩
  rw [map_add,show x+y-(constC u+constC v) = (x-constC u)+(y-constC v) by ring]
  exact V.valuation.map_add_lt hu hv

lemma Estimate.scale (h : Estimate V x p) (hv : underC V) (hr : 0 ≤ r) :
    Estimate V (realK r*x) (r*p) := by
  obtain ⟨u,hu,up⟩ := h
  refine ⟨r*u,?_,?_⟩
  · rw [map_mul]
    change V.valuation (realK r*x-realK r*constC u) < 1
    rw [← mul_sub]
    exact scale_small hv r hu
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left up hr

lemma Estimate.sum {f : I → K} {g : I → ℝ} (h : ∀ i ∈ S, Estimate V (f i) (g i)) :
    Estimate V (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .small (by simp)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Estimate.bound (hv : underC V) (h : Estimate V (realK r) p) : r ≤ p := by
  obtain ⟨u,hu,up⟩ := h
  have e : realK r = constC u := sub_eq_zero.mp
    (small_const hv (fix_sub (fixed_real r) ⟨_,rfl⟩) hu)
  have eq : (r:ℂ) = u := constC.injective e
  rw [← eq,Complex.norm_real,Real.norm_eq_abs] at up
  exact (le_abs_self _).trans up

lemma cube_specialize {R : ℂ} (e : V.valuation (x^3 - constC R ^ 3) < 1) :
    ∃ z : ℂ, z^3 = R^3 ∧ V.valuation (x-constC z) < 1 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0 < 2)
  let w := (v-1)/2
  have q : w^2 + w + 1 = 0 := by unfold w; linear_combination hv/4
  have cube : w^3 = 1 := by linear_combination (w-1)*q
  have qq := congrArg constC q
  rw [map_add,map_add,map_one,map_zero,map_pow] at qq
  have id : x^3 - constC R ^ 3 =
      (x-constC R)*(x-constC (R*w))*(x-constC (R*w^2)) := by
    rw [map_mul,map_mul,map_pow]
    linear_combination (x-constC R)*(x*constC R-constC R^2*(constC w-1))*qq
  rw [id,map_mul,map_mul] at e
  by_contra! no
  exact e.not_ge (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (no R rfl) (no (R*w) (by rw [mul_pow,cube,mul_one])))
    (no (R*w^2) (by rw [mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,cube,one_pow,mul_one])))

lemma cube_bound (hv : underC V) (rp : 0 < r) (cube : r^3 = s)
    (e : V.valuation (1 - realK s*x^3) < 1) : Estimate V x r⁻¹ := by
  have sp := (pow_pos rp 3).trans_eq cube
  have unit : realK s * realK r⁻¹ ^ 3 = 1 := by
    rw [← map_pow,← map_mul,inv_pow,cube,mul_inv_cancel₀ sp.ne',map_one]
  have sm : V.valuation (x^3 - realK r⁻¹ ^ 3) < 1 := by
    have eq : realK s*(x^3-realK r⁻¹ ^ 3) = -(1-realK s*x^3) := by
      rw [mul_sub,unit,neg_sub]
    have h := congrArg V.valuation eq
    rw [map_mul,const_val hv sp.ne',one_mul,V.valuation.map_neg] at h
    exact h.trans_lt e
  obtain ⟨z,hz,eq⟩ := cube_specialize (R := (r⁻¹:ℝ)) sm
  refine ⟨z,eq,?_⟩
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.mpr rp).le
    (by decide : 3 ≠ 0)).mp
  rw [← norm_pow,hz,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]

end
end Six.Radial
#print axioms Six.Radial.cube_bound

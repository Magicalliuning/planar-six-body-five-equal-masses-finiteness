import TomarToPlatform
/-! Recover the centroid, multiplier and scale for the reverse
implication. The complex statement allows an unspecified real multiplier
and complex centre. The force identity forces positivity and centering. -/
namespace Six.Format
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open C133N6
noncomputable section
variable {μ : ℝ} {q : Config} {f g : Conf 6}

def decode : ℂ →ₗ[ℝ] Vec2 where
  toFun v := WithLp.toLp 2 ![v.re,v.im]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp [Complex.real_smul]

lemma encode_decode (v : ℂ) : planar Complex.I (decode v) = v := by
  apply Complex.ext
  · rw [coord_re];rfl
  · rw [coord_im];rfl

lemma coord_injective : Function.Injective (planar Complex.I) := by
  intro x y eq
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← norm_coord,map_sub,eq,sub_self,norm_zero]

lemma potential_pos (hm : 0 < μ) (inj : Function.Injective q) :
    0 < potential μ (squaredDistanceVector q) := by
  unfold potential
  simp_rw [len_dist]
  have nn (i j : Fin 6) :
      0 ≤ mass μ i*mass μ j / ‖q j-q i‖ :=
    div_nonneg (mul_pos (mass_pos hm i) (mass_pos hm j)).le (norm_nonneg _)
  apply half_pos
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => nn i j) ?_
  refine ⟨0,Finset.mem_univ _,Finset.sum_pos' (fun j _ => nn 0 j) ?_⟩
  exact ⟨1,Finset.mem_univ _,div_pos (mul_pos (mass_pos hm _) (mass_pos hm _))
    (norm_sub_pos_iff.mpr (inj.ne (by decide)))⟩

lemma bal_center {a : ℝ} (ha : 0 < a) (h : Bal μ a q) :
    ∑ i, mass μ i • q i = 0 := by
  let F (i j : Fin 6) := mass μ i • ((mass μ j/‖q j-q i‖^3) • (q j-q i))
  have anti (i j) : F i j = -F j i := by
    unfold F
    rw [smul_smul,smul_smul,norm_sub_rev (q i),
      ← neg_sub (q i) (q j),smul_neg,neg_inj]
    congr 1
    ring
  have e : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    conv => lhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => anti _ _
  have zero : (∑ i, ∑ j, F i j) = 0 := by
    have e' : (2:ℝ) • (∑ i, ∑ j, F i j) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
    exact (smul_eq_zero.mp e').resolve_left (by norm_num)
  have row (i : Fin 6) : (∑ j, F i j) = -a • (mass μ i • q i) := by
    unfold F
    rw [← Finset.smul_sum,h i,smul_comm]
  simp_rw [row,← Finset.smul_sum] at zero
  exact (smul_eq_zero.mp zero).resolve_left (neg_ne_zero.mpr ha.ne')

lemma move_complex (hm : 0 < μ) (h : IsCC (mass μ) f) :
    ∃ q : Config, IsCentralConfig μ q ∧
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, f i = a*encode q i + b := by
  obtain ⟨inj,lam,c,row⟩ := h
  let Q : Config := fun i => decode (f i-c)
  have form (i) : planar Complex.I (Q i) = f i-c := encode_decode _
  have dist (i j) : ‖Q j-Q i‖ = ‖f i-f j‖ := by
    rw [← norm_coord,map_sub,form,form,sub_sub_sub_cancel_right,norm_sub_rev]
  have hi : Function.Injective Q := by
    intro i j e
    exact by_contra fun ne => inj i j ne ((sub_left_inj).mp
      ((form i).symm.trans ((congrArg (planar Complex.I) e).trans (form j))))
  have bal : Bal μ lam Q := by
    apply erase_iff.mpr
    intro i
    apply coord_injective
    rw [map_sum,map_smul,Complex.real_smul,form]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mass_pos hm i).ne')
    rw [show (mass μ i:ℂ)*(↑(-lam)*(f i-c)) = -((↑(lam * mass μ i : ℝ):ℂ)*(f i-c)) by
      push_cast; ring,row i,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,Complex.real_smul,map_sub,form,form,dist i j]
    push_cast
    ring
  have pos := inertia_pos hm hi
  have rate := potential_pos hm hi
  rw [virial bal] at rate
  have lp := pos_of_mul_pos_left rate pos.le
  let r := (Real.sqrt (inertia μ Q))⁻¹
  have rp : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have speed : 0 < lam/r^3 := div_pos lp (pow_pos rp _)
  refine ⟨dil r Q,⟨scale_inj rp hi,scale_center _ (bal_center lp bal),?_,
    Real.sqrt (lam/r^3),Real.sqrt_pos.mpr speed,?_⟩,((r⁻¹ : ℝ):ℂ),c,
    Complex.ofReal_ne_zero.mpr (inv_ne_zero rp.ne'),?_⟩
  · change inertia μ (dil r Q) = 1
    rw [scale_inertia rp]
    unfold r
    rw [inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  · rw [Real.sq_sqrt speed.le]
    exact erase_iff.mp (scale_bal rp bal)
  · intro i
    rw [encode,dil,map_smul,Complex.real_smul,form,Complex.ofReal_inv,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr rp.ne'),sub_add_cancel]

end
end Six.Format
#print axioms Six.Format.move_complex

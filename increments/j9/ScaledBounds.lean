import Magnitude
namespace Six.EqualCore
open Link
noncomputable section
variable {A B C D R : ℂ} {d : Link → ℂ}

lemma Data.complement (H : Data A B C D d R) :
    change d ab - change d cd = -(R*(C+D)) ∧
    change d ac - change d bd = R*(A+C) ∧
    change d ad - change d bc = R*(A+D) ∧
    change d ab + change d ac + change d bc = -(R*D) := by
  have eq : add6 (change d) = 0 := by
    have hh := H.eq
    unfold add6 at *
    unfold change
    linear_combination hh
  unfold add6 at eq
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination eq - H.row₂ - H.row₃
  · linear_combination H.row₀ + H.row₂ - eq
  · linear_combination H.row₀ + H.row₃ - eq
  · linear_combination eq - H.row₃

lemma Data.lower_ab (H : Data A B C D d R) {t r : ℝ} (tp : 0 < t)
    (he : r = ‖prod6 A B C D ab‖ * t^3) :
    r^3 ≤ (t*‖change d ab‖)^3 * (r+t^3)^2 := by
  have ee : change d ab * d ab ^ 2 = prod6 A B C D ab := by
    unfold change dual
    rw [sub_mul,inv_mul_cancel₀ (pow_ne_zero 2 (H.nz ab)),← pow_succ',H.tie,sub_sub_cancel]
  have e := congrArg norm ee
  rw [norm_mul,norm_pow] at e
  have tr : t^3*‖d ab‖^3 ≤ r+t^3 := by
    rw [← norm_pow,H.tie,he]
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (1:ℂ) (prod6 A B C D ab)) (pow_pos tp 3).le
    rw [norm_one] at h
    linarith only [h]
  calc
    _ = (t*‖change d ab‖)^3 * (t^3*‖d ab‖^3)^2 := by rw [he,← e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) tr _) (by positivity)

set_option maxHeartbeats 1400000 in
theorem Data.bounds (H : Data A B C D d R) :
    ∃ r p q t c a b k, Bounds r p q t c a b k := by
  have dp := H.pos
  have cp := dp.trans_le H.ord₃
  have bp := cp.trans_le H.ord₂
  have ap := bp.trans_le H.ord₁
  let r := ‖A‖ / ‖B‖
  let p := ‖C‖ / ‖B‖
  let q := ‖D‖ / ‖C‖
  have er : r * ‖B‖ = ‖A‖ := div_mul_cancel₀ _ bp.ne'
  have ep : p * ‖B‖ = ‖C‖ := div_mul_cancel₀ _ bp.ne'
  have eq : p*q * ‖B‖ = ‖D‖ := by
    rw [mul_comm p,mul_assoc,ep]
    exact div_mul_cancel₀ _ cp.ne'
  have rp : 1 ≤ r := (one_le_div bp).mpr H.ord₁
  have pp : 0 < p := div_pos cp bp
  have qp : 0 < q := div_pos dp cp
  have rhi : r ≤ 1 + p + p*q := by
    apply le_of_mul_le_mul_right _ bp
    rw [add_mul,add_mul,er,ep,eq,one_mul]
    have ha : A = -(B+C+D) := by linear_combination H.sum
    rw [ha,norm_neg]
    exact norm3 B C D
  obtain ⟨t,tp,et⟩ := positive_cube_root (show 0 < (‖B‖ ^ 2)⁻¹ by positivity)
  have mag (j : Link) : g r p q j / t^3 = ‖prod6 A B C D j‖ := by
    rw [et,div_inv_eq_mul]
    cases j <;> simp only [g,six,prod6,norm_mul] <;>
      simp only [← er,← ep,← eq] <;> ring
  let a := fun j => ‖d j‖
  let b := fun j => ‖dual d j‖
  let k := fun j => t * ‖change d j‖
  let c := t * (‖R‖ * ‖B‖)
  have c₀ : c * r = t * (‖R‖ * ‖A‖) := by rw [← er]; unfold c; ring
  have c₂ : c * p = t * (‖R‖ * ‖C‖) := by rw [← ep]; unfold c; ring
  have c₃ : c * (p*q) = t * (‖R‖ * ‖D‖) := by rw [← eq]; unfold c; ring
  have ph : 847/1000*(‖A‖+‖B‖) ≤ ‖C‖+‖D‖ → phaseBound r p q := by
    intro h
    apply le_of_mul_le_mul_right _ bp
    rw [mul_assoc (847/1000:ℝ),add_mul r,one_mul,er,add_mul,ep,eq]
    exact h
  refine ⟨r,p,q,t,c,a,b,k,rp,pp,qp,(div_le_one bp).mpr H.ord₂,
    (div_le_one cp).mpr H.ord₃,rhi,tp,by unfold c; positivity,
    fun j => norm_pos_iff.mpr (H.nz j),?_,fun _ => mul_nonneg tp.le (norm_nonneg _),
    ?_,?_,?_,?_,?_,H.lower_ab tp ((div_eq_iff (pow_pos tp 3).ne').mp (mag ab)),
    (H.high.trans_le (Complex.re_le_norm _)).trans_le (norm6 _),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    exact norm_pos_iff.mpr (inv_ne_zero (pow_ne_zero 2 (H.nz j)))
  · intro j
    unfold b dual a
    rw [norm_inv,norm_pow,inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.nz _)))]
  · intro j
    unfold a
    rw [mag,← norm_pow,H.tie]
    simpa only [norm_one] using norm_sub_le (1:ℂ) (prod6 A B C D j)
  · intro j
    unfold a
    rw [mag,← norm_pow,H.tie]
    simpa only [norm_one] using norm_sub_norm_le (1:ℂ) (prod6 A B C D j)
  · intro j
    unfold a
    rw [mag,← norm_pow,H.tie,norm_sub_rev]
    simpa only [norm_one] using norm_sub_norm_le (prod6 A B C D j) (1:ℂ)
  · intro j
    unfold k a b change
    rw [← mul_add,add_comm]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) tp.le
  · have lb := H.high
    rw [← H.eq] at lb
    exact (lb.trans_le (Complex.re_le_norm _)).trans_le (norm6 _)
  · rw [← mul_div_assoc,c₃,mul_div_cancel_left₀ _ tp.ne']
    exact H.mix
  · rw [c₀,← norm_mul,← H.row₀]
    unfold k
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm3 ..) tp.le
  · unfold c k
    rw [← norm_mul,← H.row₁,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm3 ..) tp.le
  · rw [mul_sub,c₀,c₂,← mul_sub,← mul_sub]
    unfold k
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ tp.le
    have hh : ‖A‖ - ‖C‖ ≤ ‖A+C‖ := by
      simpa only [sub_neg_eq_add,norm_neg] using norm_sub_norm_le A (-C)
    apply (mul_le_mul_of_nonneg_left hh (norm_nonneg R)).trans
    rw [← norm_mul,← H.complement.2.1]
    exact norm_sub_le ..
  · rw [mul_sub,c₀,c₃,← mul_sub,← mul_sub]
    unfold k
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ tp.le
    have hh : ‖A‖ - ‖D‖ ≤ ‖A+D‖ := by
      simpa only [sub_neg_eq_add,norm_neg] using norm_sub_norm_le A (-D)
    apply (mul_le_mul_of_nonneg_left hh (norm_nonneg R)).trans
    rw [← norm_mul,← H.complement.2.2.1]
    exact norm_sub_le ..
  · have e : change d ab = change d cd - R*(C+D) := by linear_combination H.complement.1
    rw [mul_add c,c₂,c₃]
    unfold k
    rw [e,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ tp.le
    apply (norm_sub_le ..).trans
    rw [norm_mul,← mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg R))
  · have e : change d ab = -(change d ac + change d bc + R*D) := by
      linear_combination H.complement.2.2.2
    rw [c₃]
    unfold k
    rw [e,norm_neg,← mul_add,← mul_add,← norm_mul]
    exact mul_le_mul_of_nonneg_left (norm3 ..) tp.le
  · exact H.phase₂.imp_right (fun h => h.imp_right ph)
  · exact H.phase₃.imp_right (fun h => h.imp_right ph)

end
end Six.EqualCore
#print axioms Six.EqualCore.Data.bounds

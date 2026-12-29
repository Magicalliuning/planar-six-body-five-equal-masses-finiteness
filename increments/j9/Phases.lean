import Anchor
/-! Compress the two signed ties incident to each core vertex to one
coefficient. The modulus law also works for unequal exterior masses. -/
namespace Six
open Cut Gap
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {D T : I → I → ℂ} {e : ℂ}
    {p q : I}

def phase (m : I → ℝ) (T : I → I → ℂ) (p q i : I) : ℂ :=
  (m p : ℂ) * T i p + (m q : ℂ) * T i q

lemma Chart.phase_zero (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (pq : p ≠ q) (ext : Sᶜ = {p,q}) :
    ∑ i ∈ S, (m i : ℂ) * phase m T p q i = 0 := by
  have eq := h.torque
  simp_rw [ext,Finset.sum_pair pq,mul_assoc] at eq
  simpa only [phase,mul_add] using eq

lemma Chart.tie_relation (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (pq : p ≠ q) (ext : Sᶜ = {p,q}) {i} (hi : i ∈ S) :
    (m p : ℂ) * T i q ^ 2 = -(m q : ℂ) * T i p ^ 2 := by
  have e := (h.other x h.xrow).centered h.symm
  rw [ext, Finset.sum_pair pq] at e
  have hp := h.ties i hi p (by simp [ext])
  have hq := h.ties i hi q (by simp [ext])
  have nz : x p * y i ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hp
    exact (neg_ne_zero.mpr one_ne_zero) hp.symm
  apply mul_right_cancel₀ nz
  linear_combination (T i q)^2*y i*e + (m q : ℂ)*hp - (m q : ℂ)*hq

lemma Chart.equal_phase (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (pq : p ≠ q) (ext : Sᶜ = {p,q}) (mp : m p = 1) (mq : m q = 1)
    {i} (hi : i ∈ S) :
    phase m T p q i ^ 4 * (x p * y i)^2 = -4 := by
  have rel := h.tie_relation pq ext hi
  simp only [mp,mq,Complex.ofReal_one,one_mul,neg_one_mul] at rel
  have H := h.ties i hi p (by simp [ext])
  have eq : phase m T p q i ^ 2 = 2 * T i p * T i q := by
    simp only [phase,mp,mq,Complex.ofReal_one,one_mul]
    linear_combination rel
  rw [show (4:ℕ) = 2*2 by decide, pow_mul,eq,mul_pow,mul_pow,rel]
  linear_combination -4 * (T i p ^ 2*(x p * y i)-1) * H

private lemma quadrature {A B : ℝ} {U W : ℂ}
    (ha : 0 < A) (hb : 0 < B) (rel : (A : ℂ)*W^2 = -(B : ℂ)*U^2) :
    A * ‖U+W‖^2 = (A+B)*‖U‖^2 := by
  have dif : (A : ℂ) * ((U+W)*(U-W)) = ((A+B : ℝ) : ℂ) * U^2 := by
    rw [Complex.ofReal_add]
    linear_combination -rel
  have p := congrArg norm dif
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    abs_of_pos (add_pos ha hb)] at p
  have q := congrArg norm rel
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    abs_of_pos hb] at q
  have same : ‖U+W‖ = ‖U-W‖ := by
    have h1 := parallelogram_law_with_norm ℂ U W
    have eq : A * (‖U+W‖ - ‖U-W‖)^2 = 0 := by
      linear_combination A * h1 + 2 * q - 2 * p
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left ha.ne'))
  rw [← same,← sq] at p
  exact p

theorem Chart.phase_modulus (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (hm : ∀ i, 0 < m i) (pq : p ≠ q) (ext : Sᶜ = {p,q}) {i} (hi : i ∈ S) :
    m p * ‖x p‖ * (‖phase m T p q i‖ ^ 2 * ‖y i‖) = m p ^ 3 + m q ^ 3 := by
  have eq := h.tie_relation pq ext hi
  have tr : ((m p ^ 3 : ℝ) : ℂ) * ((m q : ℂ)*T i q)^2 =
      -((m q ^ 3 : ℝ) : ℂ) * ((m p : ℂ)*T i p)^2 := by
    rw [Complex.ofReal_pow,Complex.ofReal_pow]
    linear_combination (m p : ℂ)^2 * (m q : ℂ)^2 * eq
  have H := quadrature (pow_pos (hm p) 3) (pow_pos (hm q) 3) tr
  rw [norm_mul (m p : ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hm p),mul_pow] at H
  have tie := congrArg norm (h.ties i hi p (by simp [ext]))
  simp only [norm_mul,norm_pow,norm_neg,norm_one] at tie
  unfold phase
  apply mul_left_cancel₀ (pow_ne_zero 2 (hm p).ne')
  linear_combination (‖x p‖*‖y i‖)*H + (m p ^ 3 + m q ^ 3)*m p^2*tie

/-- Weighted polygon inequality for either mass placement. No individual
choice of signs for the complex square roots is assumed. -/
theorem Chart.phase_polygon (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (hm : ∀ i, 0 < m i) (pq : p ≠ q) (ext : Sᶜ = {p,q}) {i} (hi : i ∈ S) :
    m i ≤ ∑ j ∈ S.erase i, m j * Real.sqrt (‖y i‖ / ‖y j‖) := by
  have pos (j) (hj : j ∈ S) : 0 < ‖phase m T p q j‖ ∧ 0 < ‖y j‖ := by
    have H := h.phase_modulus hm pq ext hj
    have hp := add_pos (pow_pos (hm p) 3) (pow_pos (hm q) 3)
    have hn := (H.trans_gt hp).ne'
    exact ⟨lt_of_le_of_ne (norm_nonneg _) (fun e => hn (by rw [← e]; ring)),
      lt_of_le_of_ne (norm_nonneg _) (fun e => hn (by rw [← e]; ring))⟩
  have ratio (j) (hj : j ∈ S) :
      Real.sqrt (‖y i‖ / ‖y j‖) * ‖phase m T p q i‖ = ‖phase m T p q j‖ := by
    have he := (h.phase_modulus hm pq ext hi).trans (h.phase_modulus hm pq ext hj).symm
    have xp : x p ≠ 0 := by
      intro ex
      have ht := h.ties i hi p (by simp [ext])
      rw [ex,zero_mul,mul_zero] at ht
      exact (neg_ne_zero.mpr one_ne_zero) ht.symm
    have eq := mul_left_cancel₀ (mul_ne_zero (hm p).ne' (norm_ne_zero_iff.mpr xp)) he
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
      div_eq_iff (pos j hj).2.ne',mul_comm]
    exact eq
  have le := norm_sum_le (S.erase i) (fun j => (m j : ℂ) * phase m T p q j)
  rw [Finset.sum_erase_eq_sub hi,h.phase_zero pq ext,zero_sub,norm_neg] at le
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hm _)] at le
  apply le_of_mul_le_mul_right _ (pos i hi).1
  rw [Finset.sum_mul]
  exact le.trans_eq (Finset.sum_congr rfl fun j hj => by
    rw [mul_assoc,ratio j (Finset.mem_erase.mp hj).2])

end
end Six
#print axioms Six.Chart.phase_polygon
#print axioms Six.Chart.equal_phase

import EqualReduction

/-! Necessary real inequalities for a hypothetical high-energy equal
core. All variables allowed in the certificate may include limiting
endpoints, but every division in the mathematical argument has a
strictly positive denominator. -/
namespace Six.EqualCore
open Link
noncomputable section

def g (r p q : ℝ) := six r (r*p) (r*p*q) p (p*q) (p*p*q)
def safe (a : Link → ℝ) (j : Link) : Prop := 53/100 ≤ a j ^ 3
def phaseBound (r p q : ℝ) : Prop := (847/1000)*(r+1) ≤ p + p*q

/-- The positive scale has t³ = 1/|B|² in the notation of Data.
The six arrays are in the order ab,ac,ad,bc,bd,cd. -/
structure Bounds (r p q t C : ℝ) (a b k : Link → ℝ) : Prop where
  rlo : 1 ≤ r
  plo : 0 < p
  qlo : 0 < q
  phi : p ≤ 1
  qhi : q ≤ 1
  rhi : r ≤ 1 + p + p*q
  tpos : 0 < t
  cpos : 0 ≤ C
  apos : ∀ j, 0 < a j
  bpos : ∀ j, 0 < b j
  kpos : ∀ j, 0 ≤ k j
  inv : ∀ j, b j * (a j)^2 = 1
  lenHi : ∀ j, (a j)^3 ≤ 1 + g r p q j / t^3
  lenLo : ∀ j, 1 - g r p q j / t^3 ≤ (a j)^3
  lenLo' : ∀ j, g r p q j / t^3 - 1 ≤ (a j)^3
  kub : ∀ j, k j ≤ t * a j + t * b j
  klb : r^3 ≤ (k ab)^3 * (r+t^3)^2
  sumA : 46/5 < add6 a
  sumB : 46/5 < add6 b
  sumMix : 46/5 < a ad + a bd + a cd + b ab + b ac + b bc + C * (p*q/t)
  c₀ : C*r ≤ k ab + k ac + k ad
  c₁ : C ≤ k ab + k bc + k bd
  c₂ : C*(r-p) ≤ k ac + k bd
  c₃ : C*(r-p*q) ≤ k ad + k bc
  lower₁ : k ab ≤ k cd + C*(p+p*q)
  lower₂ : k ab ≤ k ac + k bc + C*(p*q)
  phase₂ : safe a ac ∨ safe a bc ∨ phaseBound r p q
  phase₃ : safe a ad ∨ safe a bd ∨ phaseBound r p q

variable {A B C D R : ℂ} {d : Link → ℂ}

lemma proj_re {z : ℂ} (h : ‖1-z‖ < 53/100) :
    (847/1000) * ‖z‖ ≤ z.re := by
  have H := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,one_mul,
      Complex.conj_re,Complex.normSq_eq_norm_sq] at H
  linarith only [H,sq_nonneg (‖z‖-847/1000)]

lemma proj_pair {X Y U W : ℂ} (hp : 0 < ‖U‖)
    (zero : X + Y + U + W = 0)
    (hx : ‖1-X*U‖ < 53/100) (hy : ‖1-Y*U‖ < 53/100) :
    847/1000 * (‖X‖+‖Y‖) ≤ ‖U‖ + ‖W‖ := by
  have h := add_le_add (proj_re hx) (proj_re hy)
  rw [← Complex.add_re,← add_mul,norm_mul,norm_mul,← mul_add,← add_mul,← mul_assoc] at h
  have e : X+Y = -(U+W) := by linear_combination zero
  have r := h.trans (Complex.re_le_norm _)
  rw [e,norm_mul,norm_neg] at r
  exact (le_of_mul_le_mul_right r hp).trans (norm_add_le _ _)

lemma norm6 (d : Link → ℂ) : ‖add6 d‖ ≤ add6 (fun i => ‖d i‖) := by
  unfold add6
  exact (norm_add_le ..).trans (add_le_add_left ((norm_add_le ..).trans
    (add_le_add_left ((norm_add_le ..).trans (add_le_add_left ((norm_add_le ..).trans
    (add_le_add_left (norm_add_le ..) _)) _)) _)) _)

lemma Data.phase₂ (H : Data A B C D d R) :
    safe (fun j => ‖d j‖) ac ∨ safe (fun j => ‖d j‖) bc ∨
      847/1000 * (‖A‖+‖B‖) ≤ ‖C‖ + ‖D‖ := by
  apply or_iff_not_imp_left.mpr
  intro x
  apply or_iff_not_imp_left.mpr
  intro y
  unfold safe at x y
  apply proj_pair (H.pos.trans_le H.ord₃) H.sum
  · simpa only [← norm_pow,H.tie,prod6,six] using lt_of_not_ge x
  · simpa only [← norm_pow,H.tie,prod6,six] using lt_of_not_ge y

lemma Data.phase₃ (H : Data A B C D d R) :
    safe (fun j => ‖d j‖) ad ∨ safe (fun j => ‖d j‖) bd ∨
      847/1000 * (‖A‖+‖B‖) ≤ ‖C‖ + ‖D‖ := by
  apply or_iff_not_imp_left.mpr
  intro x
  apply or_iff_not_imp_left.mpr
  intro y
  unfold safe at x y
  rw [add_comm ‖C‖]
  apply proj_pair H.pos (show A+B+D+C=0 by linear_combination H.sum)
  · simpa only [← norm_pow,H.tie,prod6,six] using lt_of_not_ge x
  · simpa only [← norm_pow,H.tie,prod6,six] using lt_of_not_ge y

lemma norm3 (x y z : ℂ) : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
  (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)

lemma Data.mix (H : Data A B C D d R) :
    46/5 < ‖d ad‖ + ‖d bd‖ + ‖d cd‖ + ‖dual d ab‖ + ‖dual d ac‖ +
      ‖dual d bc‖ + ‖R‖ * ‖D‖ := by
  have eq : add6 d = d ad + d bd + d cd + dual d ab + dual d ac + dual d bc + R*D := by
    have h := H.row₃
    have t := H.eq
    unfold change at h
    unfold add6 at *
    linear_combination h - t
  have gt := H.high.trans_le (Complex.re_le_norm _)
  rw [eq] at gt
  apply gt.trans_le
  rw [← norm_mul]
  exact (norm_add_le ..).trans (add_le_add_left (norm6
    (six (d ad) (d bd) (d cd) (dual d ab) (dual d ac) (dual d bc))) _)

end
end Six.EqualCore

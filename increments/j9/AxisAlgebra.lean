import AxisThree
/-! If two nonzero complex numbers have the same negative real cube,
a positive weighted sum of them can be negative real only if the two
numbers agree. This is applied to signed inverse-distance ratios. -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c M N L : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k l : I} {a b d : V.ValueGroup} {x y p q : K}

lemma third_root {Z : ℂ} (h : Z^3=1) (hn : Z ≠ 1) :
    Z^2+Z+1=0 ∧ Z.im ≠ 0 := by
  have f : (Z-1)*(Z^2+Z+1)=0 := by linear_combination h
  have poly := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨poly,?_⟩
  intro real
  have eq := congrArg Complex.re poly
  simp only [sq,Complex.add_re,Complex.mul_re,real,Complex.one_re,Complex.zero_re] at eq
  nlinarith only [eq,sq_nonneg (2*Z.re+1)]

lemma phase_unique {Z : ℂ} {r : ℝ} (mp : 0 < M) (np : 0 < N) (rp : 0 < r)
    (hz : Z^3=1) (real : ((M:ℂ)+N*Z)^3 = r) : Z = 1 := by
  by_contra hn
  obtain ⟨poly,im⟩ := third_root hz hn
  have value : ((M:ℂ)^3+N^3-3*M*N^2) + 3*M*N*(M-N)*Z = r := by
    linear_combination real - (N:ℂ)^3*hz - 3*(M:ℂ)*N^2*poly
  have constraint : Complex.ofReal (M^3+N^3-3*M*N^2) + Complex.ofReal (3*M*N*(M-N))*Z = r := by
    push_cast
    exact value
  have eq := congrArg Complex.im constraint
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    zero_add] at eq
  have same := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right im)).resolve_left
    (show 3*M*N ≠ 0 by positivity))
  subst N
  have t := congrArg Complex.re constraint
  simp only [sub_self,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_re] at t
  linarith only [t,rp,pow_pos mp 3]

lemma ratio_equal {X Y : ℂ} (mp : 0 < M) (np : 0 < N) (lp : 0 < L)
    (hx : (L:ℂ)*X^3 = -((M:ℂ)+N)) (hy : (L:ℂ)*Y^3 = -((M:ℂ)+N))
    (sum : (M:ℂ)*N+(L:ℂ)*(M*X+N*Y)=0) : X=Y := by
  have ln : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lp.ne'
  have plus : (M:ℂ)+N ≠ 0 := by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (add_pos mp np).ne'
  have xn : X ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 3 ≠ 0),mul_zero] at hx
    exact (neg_ne_zero.mpr plus) hx.symm
  let Z := Y/X
  have hz : Z^3=1 := by
    unfold Z
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ xn)]
    exact mul_left_cancel₀ ln (hy.trans hx.symm)
  have e : (L:ℂ)*X*((M:ℂ)+N*Z) = -(M*N:ℂ) := by
    unfold Z
    field_simp
    linear_combination sum
  have real : ((M:ℂ)+N*Z)^3 = (↑((M*N)^3/(L^2*(M+N))):ℂ) := by
    push_cast
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ln) plus)]
    calc
      _ = -((L:ℂ)*X*((M:ℂ)+N*Z))^3 := by
        linear_combination (L:ℂ)^2*((M:ℂ)+N*Z)^3*hx
      _ = _ := by rw [e]; ring
  have one := phase_unique mp np (by positivity : 0 < (M*N)^3/(L^2*(M+N))) hz real
  exact ((div_eq_one_iff_eq xn).mp one).symm

lemma mass_rule {X Y : ℂ} (mp : 0 < M) (np : 0 < N) (lp : 0 < L)
    (hx : (L:ℂ)*X^3 = -((M:ℂ)+N)) (hy : (L:ℂ)*Y^3 = -((M:ℂ)+N))
    (sum : (M:ℂ)*N+(L:ℂ)*(M*X+N*Y)=0) :
    (M*N)^3=L^2*(M+N)^4 ∧ X=Y := by
  have same := ratio_equal mp np lp hx hy sum
  refine ⟨?_,same⟩
  subst Y
  have e : (M:ℂ)*N = -((L:ℂ)*(M+N)*X) := by linear_combination sum
  apply Complex.ofReal_injective
  push_cast
  rw [e]
  linear_combination -(L:ℂ)^2*(M+N)^3*hx

end
end Six.Midpoint
#print axioms Six.Midpoint.mass_rule

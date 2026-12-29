import CyclicObstruction
/-! A pair of equal net forces in each column contradicts leading
cancellation of the signed potential on three ordinary labels. -/
namespace Six.Cancellation
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {x y r s R S : F}

lemma mid_cases (sum : 1+r+s=0) (m : Mid r s) :
    (r = -1/2 ∧ s = -1/2) ∨ (r = 1 ∧ s = -2) ∨ (r = -2 ∧ s = 1) := by
  rcases m with e|e|e
  · have two : (2:F) ≠ 0 := by norm_num
    have h : r = -1/2 := by
      apply (eq_div_iff two).mpr
      linear_combination sum+e
    exact .inl ⟨h,e.symm.trans h⟩
  · exact .inr (.inl ⟨e,by linear_combination sum-e⟩)
  · exact .inr (.inr ⟨by linear_combination sum-e,e⟩)

omit [CharZero F] in
lemma signed_discriminant {A B : F} (sum : 1+x+y=0)
    (h : x^2*A=1) (g : y^2*B=1) : (A*B-A-B)^2=4*A*B := by
  have sq : x^2+y^2+2*x*y=1 := by linear_combination (x+y-1)*sum
  have e : A*B-A-B = 2*x*y*A*B := by linear_combination B*h + A*g - A*B*sq
  rw [e]
  linear_combination 4*y^2*A*B^2*h + 4*A*B*g

lemma no_mids (sum : 1+x+y=0) (cz : 1+r+s=0) (cw : 1+R+S=0)
    (hx : x^2*(r*R)=1) (hy : y^2*(s*S)=1) (m : Mid r s) (n : Mid R S) : False := by
  have h := signed_discriminant sum hx hy
  rcases mid_cases cz m with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases mid_cases cw n with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;> rw [a,b,c,d] at h <;> norm_num at h

lemma force_mid (sum : 1+x+y=0) (cz : 1+r+s=0) (cw : 1+R+S=0)
    (hx : x^2*(r*R)=1) (hy : y^2*(s*S)=1)
    (p : EqualNet (x^3*r) (y^3*s)) (q : EqualNet (x^3*R) (y^3*S)) : Mid R S := by
  have work : 1+x^3*r*R+y^3*s*S=0 := by linear_combination sum+x*hx+y*hy
  rcases equal_or_mid p cw work with ⟨e,f⟩|m
  · have a : R = x := by linear_combination x*hx-R*e
    have b : S = y := by linear_combination y*hy-S*f
    have nx : x ≠ 0 := fun h => by rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at hx; exact zero_ne_one hx
    have ny : y ≠ 0 := fun h => by rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at hy; exact zero_ne_one hy
    have cub : x^3*y^3+x^3+y^3=0 := by linear_combination x^3*y^3*cz-y^3*e-x^3*f
    rw [a,b,← pow_succ,← pow_succ] at q
    exact (no_net nx ny sum cub q).elim
  · exact m

theorem impossible (sum : 1+x+y=0) (cz : 1+r+s=0) (cw : 1+R+S=0)
    (hx : x^2*(r*R)=1) (hy : y^2*(s*S)=1)
    (p : EqualNet (x^3*r) (y^3*s)) (q : EqualNet (x^3*R) (y^3*S)) : False := by
  have n := force_mid sum cz cw hx hy p q
  have m := force_mid sum cw cz (by rw [mul_comm R]; exact hx) (by rw [mul_comm S]; exact hy) q p
  exact no_mids sum cz cw hx hy m n

end
end Six.Cancellation
#print axioms Six.Cancellation.impossible

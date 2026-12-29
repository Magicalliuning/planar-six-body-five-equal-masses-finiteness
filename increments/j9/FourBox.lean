import ScaledBounds

namespace Six.EqualCore
open Link
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

structure State where
  r : ℝ
  p : ℝ
  q : ℝ
  t : ℝ
  c : ℝ
  a : Link → ℝ
  b : Link → ℝ
  k : Link → ℝ
  J : Link
  H : Bounds r p q t c a b k
  small : a J ^ 3 < 53/100

def State.h (s : State) := g s.r s.p s.q s.J / s.t^3

lemma State.hlo (s : State) : 47/100 ≤ s.h := by
  unfold h
  linarith only [s.H.lenLo s.J,s.small]

lemma State.hhi (s : State) : s.h ≤ 153/100 := by
  unfold h
  linarith only [s.H.lenLo' s.J,s.small]

lemma State.hp (s : State) : 0 < s.h :=
  (by norm_num : (0:ℝ)<47/100).trans_le s.hlo

lemma State.rmax (s : State) : s.r ≤ 3 := by
  have h := mul_le_mul_of_nonneg_left s.H.qhi s.H.plo.le
  linarith only [s.H.rhi,s.H.phi,h]

lemma Bounds.has_small {r p q t c : ℝ} {a b k : Link → ℝ} (H : Bounds r p q t c a b k) :
    ∃ j, a j ^ 3 < 53/100 := by
  by_contra! he
  have bound (j : Link) : b j ≤ 153/100 := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h (by norm_num) (by decide : 3 ≠ 0)
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 53/100) (he j) 2
    have bad := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁ h₂
      (by norm_num) (pow_pos (pow_pos (H.apos j) 3) 2)
    have eq : b j ^ 3 * (a j ^ 3) ^ 2 = 1 := by
      calc
        _ = (b j * a j ^ 2)^3 := by ring
        _ = 1 := by rw [H.inv j,one_pow]
    rw [eq] at bad
    norm_num at bad
  have sum := H.sumB
  unfold add6 at sum
  linarith only [sum,bound ab,bound ac,bound ad,bound bc,bound bd,bound cd]

theorem Data.state {A B C D R : ℂ} {d : Link → ℂ} (H : Data A B C D d R) :
    Nonempty State := by
  obtain ⟨r,p,q,t,c,a,b,k,H⟩ := H.bounds
  obtain ⟨j,hj⟩ := H.has_small
  exact ⟨⟨r,p,q,t,c,a,b,k,j,H,hj⟩⟩

/-- An equal-mass four-body core necessarily maps into one of six
four-dimensional boxes. The remaining two scalar scales and edge
arrays in State are quantified and bounded by the rows in Bounds. -/
theorem equal_core_box {μ c : ℝ} {S : Finset Cut.I} {x y p : Cut.I → ℂ}
    {D T : Cut.I → Cut.I → ℂ} {a : ℝ}
    (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (st : CoreStress S (mass μ) x y D p)
    (ap : 0 < a) (ha : a^3 = total S (mass μ)) (eq : total S (mass μ) = 4)
    (large : 4*(23/5) < a*(Gap.pairSum S (mass μ) D).re) :
    Nonempty State := by
  obtain ⟨A,B,C,D',d,R,H⟩ := data_of_chart hm card h st ap ha eq large
  exact H.state

end
end Six.EqualCore
#print axioms Six.EqualCore.equal_core_box

import Cut
namespace Six.Cut
noncomputable section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {m z w : Coords F} {u : Matrix6 F} {v : Valuation F Γ} {a b : Γ}

/- Only a subset of the incidence data is needed. The large scale b
is the maximum modulus of the w forces. A double edge has both force
moduli b and a pure w edge has strictly smaller z force. -/
structure Picture (v : Valuation F Γ) (z w : Coords F) (u : Matrix6 F) (b : Γ) : Prop where
  large : 1 < b
  cap : ∀ i j, v (force u w i j) ≤ b
  off : v (w 0) < b
  on : ∀ i, i ≠ 0 → v (w i) = b
  stroke13 : v (force u w 0 2) = b
  stroke16 : v (force u w 0 5) = b
  stroke36 : v (force u w 2 5) = b
  stroke25 : v (force u w 1 4) = b
  pure25 : v (force u z 1 4) < b
  triangle : ∀ i j, 3 ≤ i → 3 ≤ j → i ≠ j →
    v (force u z i j) = b ∧ v (force u w i j) = b

lemma Laws.dual (h : Laws m z w u) (i j : I) (ij : i ≠ j) :
    force u w i j * (z i - z j) = u i j := by
  unfold force
  linear_combination u i j * (h.metric i j ij)

lemma double (h : Laws m z w u) (hb : 1 < b) {i j : I} (ij : i ≠ j)
    (hf : v (force u z i j) = b ∧ v (force u w i j) = b) :
    v (w i - w j) = v (z i - z j) ∧ v (z i - z j) ^ 2 * b = 1 := by
  have hp := zero_lt_one.trans hb
  have hz := congrArg v (h.dual i j ij)
  have hw := congrArg v (h.work i j ij)
  rw [map_mul, hf.2] at hz
  rw [map_mul, hf.1] at hw
  have e := mul_left_cancel₀ hp.ne' (hw.trans hz.symm)
  have H := congrArg v (h.metric i j ij)
  rw [map_mul,map_mul,map_one,map_pow,e,← hz] at H
  refine ⟨e, (sq_eq_sq₀ zero_le zero_le).mp ?_⟩
  calc
    _ = (b * v (z i - z j)) ^ 2 * (v (z i - z j) * v (z i - z j)) := by simp only [sq]; ac_rfl
    _ = 1 ^ 2 := by rw [H,one_pow]

lemma pure (h : Laws m z w u) (hb : 1 < b) (ha : a ^ 2 * b = 1)
    {i j : I} (ij : i ≠ j)
    (hz : v (force u z i j) < b) (hw : v (force u w i j) = b) :
    v (z i - z j) < a ∧ a < v (w i - w j) := by
  have hbp := zero_lt_one.trans hb
  have eq := congrArg v (h.dual i j ij)
  rw [map_mul, hw] at eq
  have anchor : (b * a) ^ 3 * a = b := by
    calc
      _ = (a ^ 2 * b) ^ 2 * b := by simp only [pow_succ,pow_zero]; ac_rfl
      _ = b := by rw [ha,one_pow,one_mul]
  rw [force,map_mul,map_pow,← eq] at hz hw
  have small : v (z i - z j) < a := by
    by_contra! he
    have t := mul_le_mul_of_nonneg_left he hbp.le
    have le := mul_le_mul (pow_le_pow_left₀ zero_le t 3) he zero_le zero_le
    exact hz.not_ge (anchor.symm.trans_le le)
  refine ⟨small, ?_⟩
  have ap : 0 < a := lt_of_le_of_lt zero_le small
  by_contra! he
  have lt := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left small hbp) zero_le (by decide : 3 ≠ 0)
  have le := mul_le_mul_of_nonneg_left he (show 0 ≤ (b * v (z i - z j)) ^ 3 from zero_le)
  exact (le.trans_lt (mul_lt_mul_of_pos_right lt ap)).ne (hw.trans anchor.symm)

lemma shift {x y z : F} (h : v (x - y) < v (y - z)) :
    v (x - z) = v (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact v.map_add_eq_of_lt_right h

lemma shift' {x y z : F} (h : v (y - z) < v (x - y)) :
    v (x - z) = v (x - y) := by
  rw [← sub_add_sub_cancel x y z]
  exact v.map_add_eq_of_lt_left h

lemma first (h : Laws m z w u) (g : Picture v z w u b) :
    ∃ a, 0 < a ∧ a < 1 ∧ 1 < a * b ∧
      (∀ i j, 3 ≤ i → 3 ≤ j → i ≠ j →
        v (z i - z j) = a ∧ v (w i - w j) = a) ∧
      v (z 1 - z 4) < a ∧ a < v (w 1 - w 4) ∧
      v (z 0 - z 2) < a ∧ v (z 0 - z 5) < a ∧ v (w 2 - w 5) = b := by
  let a := v (z 3 - z 5)
  have ha : a ^ 2 * b = 1 :=
    (double h g.large (by decide) (g.triangle 3 5 (by decide) (by decide) (by decide))).2
  have bp := zero_lt_one.trans g.large
  have ap : 0 < a := pos_of_ne_zero (by intro e; simp [e] at ha)
  have al : a < 1 := by
    by_contra! he
    have hh : 1 ≤ a ^ 2 := one_le_pow₀ he
    exact g.large.not_ge ((le_mul_of_one_le_left bp.le hh).trans_eq ha)
  have ab : 1 < a * b := by
    rw [← ha]
    exact mul_lt_mul_of_pos_right (by simpa [sq] using mul_lt_mul_of_pos_left al ap) bp
  obtain ⟨p,q⟩ := pure h g.large ha (by decide) g.pure25 g.stroke25
  have e (i : I) (ne : i ≠ 0) (hf : v (force u w 0 i) = b) :
      b * v (z 0 - z i) ≤ 1 := by
    have hw : v (w 0 - w i) = b := by
      rw [v.map_sub_eq_of_lt_right (g.off.trans_eq (g.on i ne).symm), g.on i ne]
    rw [← hf, ← map_mul,h.dual 0 i ne.symm]
    exact (h.far 0 i ne.symm ab hw (g.cap ..)).1
  have x := e 2 (by decide) g.stroke13
  have y := e 5 (by decide) g.stroke16
  have ba : 1 < b * a := mul_comm a b ▸ ab
  refine ⟨a,ap,al,ab,?_,p,q,lt_of_mul_lt_mul_left (x.trans_lt ba) bp.le,
    lt_of_mul_lt_mul_left (y.trans_lt ba) bp.le,?_⟩
  · intro i j hi hj ne
    obtain ⟨hw,hz⟩ := double h g.large ne (g.triangle i j hi hj ne)
    have ee := (sq_eq_sq₀ zero_le zero_le).mp (mul_right_cancel₀ bp.ne' (hz.trans ha.symm))
    exact ⟨ee,hw.trans ee⟩
  · have E : v (u 2 5) ≤ 1 := by
      rw [← h.dual 2 5 (by decide),map_mul,g.stroke36,← sub_add_sub_cancel (z 2) (z 0) (z 5)]
      apply (mul_le_mul_of_nonneg_left (v.map_add ..) bp.le).trans
      rw [v.map_sub_swap (z 2)]
      rcases le_total (v (z 0 - z 2)) (v (z 0 - z 5)) with hx|hx
      · rwa [max_eq_right hx]
      · rwa [max_eq_left hx]
    apply le_antisymm
    · apply (v.map_sub ..).trans
      simp [g.on 2 (by decide),g.on 5 (by decide)]
    · have H := g.stroke36
      rw [force,map_mul,map_pow] at H
      exact H.symm.trans_le (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le E))

end
end Six.Cut
#print axioms Six.Cut.first

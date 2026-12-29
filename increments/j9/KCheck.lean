import EdgeCheck

namespace Six.EqualCore
open Link

def Box.G (b : Box) :=
  six b.cap (b.cap*b.P) (b.cap*b.P*b.W) b.P (b.P*b.W) (b.P*b.P*b.W)

def Box.checkT (b : Box) (J : Link) (t : Q) : Bool :=
  (0:Q).lt b.h && (b.G J).le (t.cube * b.h)

def Box.checkK (b : Box) (J i : Link) (t y k : Q) : Bool :=
  b.checkB J i y && (t * y).le k && (t.cube + b.G i).le (k - t*y).cube

variable {s : State} {b : Box} {i : Link} {t y k : Q}

lemma Fits.G (f : Fits s b) (i : Link) : g s.r s.p s.q i ≤ (b.G i).val := by
  have hr := f.cap
  have hp := f.P
  have hq := f.W
  have h₀ := s.rpos
  have h₁ := s.H.plo
  have h₂ := s.H.qlo
  have h₃ := b.cap.nonneg
  have h₄ := b.P.nonneg
  have h₅ := b.W.nonneg
  cases i <;> simp only [g,Box.G,six,Q.val_mul] <;> gcongr

lemma Fits.t_upper (f : Fits s b) (v : b.checkT s.J t = true) : s.t ≤ t.val := by
  simp only [Box.checkT,Bool.and_eq_true,Q.lt_iff,Q.le_iff,Q.val_zero,Q.val_mul,Q.val_cube] at v
  apply (pow_le_pow_iff_left₀ s.H.tpos.le t.nonneg (by decide : 3 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ v.1
  calc
    _ ≤ s.t ^ 3 * s.h := mul_le_mul_of_nonneg_left f.h (pow_pos s.H.tpos _).le
    _ = g s.r s.p s.q s.J := mul_div_cancel₀ _ (pow_pos s.H.tpos 3).ne'
    _ ≤ _ := (f.G _).trans v.2

lemma Fits.k_upper (f : Fits s b) (ht : s.t ≤ t.val)
    (v : b.checkK s.J i t y k = true) : s.k i ≤ k.val := by
  simp only [Box.checkK,Bool.and_eq_true] at v
  have hy := f.checkB v.1.1
  have ty := (Q.le_iff ..).mp v.1.2
  have bound := (Q.le_iff ..).mp v.2
  rw [Q.val_add,Q.val_cube,Q.val_cube,Q.val_sub _ _ ty,Q.val_mul] at bound
  rw [Q.val_mul] at ty
  have w : s.t * s.a i ≤ k.val - t.val * y.val := by
    apply (pow_le_pow_iff_left₀ (mul_pos s.H.tpos (s.H.apos i)).le
      (sub_nonneg.mpr ty) (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    have upper := mul_le_mul_of_nonneg_left (s.H.lenHi i) (pow_pos s.H.tpos 3).le
    rw [mul_add,mul_one,mul_div_cancel₀ _ (pow_pos s.H.tpos 3).ne'] at upper
    exact upper.trans ((add_le_add (pow_le_pow_left₀ s.H.tpos.le ht 3) (f.G i)).trans bound)
  exact (s.H.kub i).trans ((add_le_add w
    (mul_le_mul ht hy (s.H.bpos i).le t.nonneg)).trans_eq (sub_add_cancel ..))

inductive Via | rowA | rowB | ac | ad

structure KBound where
  t : Q
  y : Link → Q
  k : Link → Q
  c : Q
  via : Via

def KBound.valid (d : KBound) (b : Box) (J i : Link) : Bool :=
  b.checkK J i d.t (d.y i) (d.k i)

def KBound.check (d : KBound) (b : Box) (J : Link) : Bool :=
  let k := d.k
  let ok := d.valid b J
  b.checkT J d.t &&
  match d.via with
  | .rowA => ok ab && ok ac && ok ad && (k ab + k ac + k ad).le (d.c*b.r)
  | .rowB => ok ab && ok bc && ok bd && (k ab + k bc + k bd).le d.c
  | .ac => ok ac && ok bd && b.P.lt b.r && (k ac + k bd).le (d.c*(b.r-b.P))
  | .ad => ok ad && ok bc && (b.P*b.W).lt b.r &&
      (k ad+k bc).le (d.c*(b.r-b.P*b.W))

lemma Fits.c_upper (f : Fits s b) {d : KBound} (h : d.check b s.J = true) :
    s.t ≤ d.t.val ∧ s.c ≤ d.c.val := by
  simp only [KBound.check,Bool.and_eq_true] at h
  have ht := f.t_upper h.1
  have ok (j) (hj : d.valid b s.J j = true) := f.k_upper ht hj
  have H := h.2
  refine ⟨ht,?_⟩
  cases e : d.via <;> rw [e] at H <;> simp only [Bool.and_eq_true,Q.le_iff,Q.lt_iff] at H
  · obtain ⟨⟨⟨ha,hb⟩,hc⟩,w⟩ := H
    simp only [Q.val_add,Q.val_mul] at w
    apply le_of_mul_le_mul_right _ s.rpos
    exact s.H.c₀.trans ((add_le_add (add_le_add (ok ab ha) (ok ac hb)) (ok ad hc)).trans
      (w.trans (mul_le_mul_of_nonneg_left f.r d.c.nonneg)))
  · obtain ⟨⟨⟨ha,hb⟩,hc⟩,w⟩ := H
    simp only [Q.val_add] at w
    exact s.H.c₁.trans ((add_le_add (add_le_add (ok ab ha) (ok bc hb)) (ok bd hc)).trans w)
  · obtain ⟨⟨⟨ha,hb⟩,sep⟩,w⟩ := H
    rw [Q.val_add,Q.val_mul,Q.val_sub _ _ sep.le] at w
    apply le_of_mul_le_mul_right _ (sub_pos.mpr sep)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub f.r f.P) s.H.cpos).trans
      (s.H.c₂.trans ((add_le_add (ok ac ha) (ok bd hb)).trans w))
  · obtain ⟨⟨⟨ha,hb⟩,sep⟩,w⟩ := H
    rw [Q.val_add,Q.val_mul,Q.val_sub _ _ sep.le] at w
    apply le_of_mul_le_mul_right _ (sub_pos.mpr sep)
    have e : s.p*s.q ≤ (b.P*b.W).val := by
      rw [Q.val_mul]
      exact mul_le_mul f.P f.W s.H.qlo.le b.P.nonneg
    exact (mul_le_mul_of_nonneg_left (sub_le_sub f.r e) s.H.cpos).trans
      (s.H.c₃.trans ((add_le_add (ok ad ha) (ok bc hb)).trans w))

end Six.EqualCore
#print axioms Six.EqualCore.Fits.c_upper

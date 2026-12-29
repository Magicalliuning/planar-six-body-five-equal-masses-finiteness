import Ranges

namespace Six.EqualCore

def cutoff : Q := ⟨53,100,by decide⟩
def goal : Q := ⟨46,5,by decide⟩
def phaseCut : Q := ⟨847,1000,by decide⟩

@[simp] lemma cutoff_val : cutoff.val = 53/100 := by norm_num [cutoff,Q.val]
@[simp] lemma goal_val : goal.val = 46/5 := by norm_num [goal,Q.val]
@[simp] lemma phaseCut_val : phaseCut.val = 847/1000 := by norm_num [phaseCut,Q.val]

def Box.checkA (b : Box) (J i : Link) (x : Q) : Bool :=
  let d := b.lo J i
  let n := b.H * b.hi i J
  if i = J then cutoff.le x.cube
  else (0:Q).lt d && (d+n).le (x.cube * d)

def away (x l h : Q) : Bool :=
  (0:Q).lt h && h.le l && h.sq.le (x.cube * (l-h).sq)

def Box.checkB (b : Box) (J i : Link) (x : Q) : Bool :=
  (b.mask i && (1:Q).le (x.cube * cutoff.sq)) ||
    away x (b.h * b.lo i J) (b.hi J i) ||
    ((0:Q).lt (b.lo J i) && (b.H * b.hi i J).le (b.lo J i) &&
      (b.lo J i).sq.le (x.cube * (b.lo J i - b.H * b.hi i J).sq))

variable {s : State} {b : Box} {i : Link} {x : Q}

lemma Fits.checkA (f : Fits s b) (v : b.checkA s.J i x = true) : s.a i ≤ x.val := by
  apply (pow_le_pow_iff_left₀ (s.H.apos i).le x.nonneg (by decide : 3 ≠ 0)).mp
  by_cases e : i = s.J
  · subst i
    simp [Box.checkA] at v
    exact s.small.le.trans v
  simp [Box.checkA,e] at v
  have ha : s.a i ^ 3 ≤ 1 + s.mag i := s.H.lenHi i
  apply le_of_mul_le_mul_right _ v.1
  apply (mul_le_mul_of_nonneg_right ha v.1.le).trans
  rw [add_mul,one_mul]
  have rh := f.ratio_hi i
  rw [Q.val_mul] at rh
  exact (add_le_add le_rfl rh).trans v.2

lemma inverse_bound {i : Link} (s : State) (x : Q) {h l : ℝ} (hp : 0 < h) (lp : 0 ≤ l)
    (hl : l ≤ (s.a i)^3*h) (cert : h^2 ≤ x.val^3*l^2) : s.b i ≤ x.val := by
  have pos := s.H.apos i
  have f : 1 ≤ x.val^3 * ((s.a i)^3)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [one_mul,mul_assoc]
    rw [← mul_pow]
    exact cert.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp hl 2) (pow_nonneg x.nonneg _))
  have one : 1 ≤ x.val * (s.a i)^2 := by
    apply (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg x.nonneg (sq_nonneg _)) (by decide : 3 ≠ 0)).mp
    rw [one_pow,mul_pow,← pow_mul,show 2*3 = (3:ℕ)*2 by decide,pow_mul]
    exact f
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  rw [s.H.inv i]
  exact one

lemma away_sound {l h : Q} (s : State) (v : away x l h = true)
    (e : l.val - h.val ≤ (s.a i)^3 * h.val) : s.b i ≤ x.val := by
  simp only [away,Bool.and_eq_true,Q.lt_iff,Q.le_iff,Q.val_zero,Q.val_sq,
    Q.val_cube,Q.val_mul] at v
  rw [Q.val_sub _ _ v.1.2] at v
  exact inverse_bound s x v.1.1 (sub_nonneg.mpr v.1.2) e v.2

lemma Fits.checkB (f : Fits s b) (v : b.checkB s.J i x = true) : s.b i ≤ x.val := by
  simp only [Box.checkB,Bool.or_eq_true,Bool.and_eq_true] at v
  rcases v with ((⟨mark,ok⟩ | ok) | ok)
  · apply inverse_bound s x (h := 1) (l := 53/100) one_pos (by norm_num)
    · rw [mul_one]; exact f.mark i mark
    · simpa only [Q.le_iff,Q.val_mul,Q.val_cube,Q.val_sq,Q.val_one,cutoff_val,one_pow] using ok
  · apply away_sound s ok
    have x : s.mag i - 1 ≤ (s.a i)^3 := s.H.lenLo' i
    have t := mul_le_mul_of_nonneg_right x (b.hi s.J i).nonneg
    rw [sub_mul,one_mul] at t
    exact (sub_le_sub (f.ratio_lo i) le_rfl).trans t
  · have t := mul_le_mul_of_nonneg_right
      (show 1 - s.mag i ≤ (s.a i)^3 from s.H.lenLo i) (b.lo s.J i).nonneg
    rw [sub_mul,one_mul] at t
    have e := (sub_le_sub le_rfl (f.ratio_hi i)).trans t
    let n := b.H * b.hi i s.J
    let d := b.lo s.J i
    have dn : n.val ≤ d.val := (Q.le_iff ..).mp ok.1.2
    refine inverse_bound s x (by simpa using (Q.lt_iff ..).mp ok.1.1 : 0 < d.val)
      (sub_nonneg.mpr dn) e ?_
    have cert := (Q.le_iff ..).mp ok.2
    change d.sq.val ≤ (x.cube * (d-n).sq).val at cert
    rwa [Q.val_sq,Q.val_mul,Q.val_cube,Q.val_sq,Q.val_sub _ _ dn] at cert

end Six.EqualCore

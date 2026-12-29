import PositiveRat
/-! Factored stress-product ratios. All divisions by small real
parameters are eliminated from the Boolean checker. -/
namespace Six.EqualCore
open Link

def Q.pow (a : Q) (n : ℕ) : Q := ⟨a.num^n,a.den^n,pow_pos a.pos _⟩
@[simp] lemma Q.val_pow (a : Q) (n : ℕ) : (a.pow n).val = a.val ^ n := by
  simp only [Q.pow,Q.val,Nat.cast_pow,div_pow]

@[simp] lemma Q.val_one : (1:Q).val=1 := by simpa using Q.val_num 1
@[simp] lemma Q.val_zero : (0:Q).val=0 := by simpa using Q.val_num 0
@[simp] lemma Q.val_three : (3:Q).val=3 := by simpa using Q.val_num 3

def er := six 1 1 1 0 0 (0:ℕ)
def ep := six 0 1 1 1 1 (2:ℕ)
def eq₀ := six 0 0 1 0 1 (1:ℕ)

def monoQ (i j : Link) (r p q : Q) :=
  r.pow (er i - er j) * p.pow (ep i - ep j) * q.pow (eq₀ i - eq₀ j)
noncomputable def mon (i j : Link) (r p q : ℝ) :=
  r^(er i - er j) * p^(ep i - ep j) * q^(eq₀ i - eq₀ j)

@[simp] lemma eval_mon (i j : Link) (r p q : Q) :
    (monoQ i j r p q).val = mon i j r.val p.val q.val := by simp [monoQ,mon]

lemma mon_le {r p q R P W : ℝ} (i j : Link) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (rR : r ≤ R) (pP : p ≤ P) (qW : q ≤ W) :
    mon i j r p q ≤ mon i j R P W := by
  have hR := hr.trans rR
  have hP := hp.trans pP
  unfold mon
  gcongr

lemma mon_pos {r p q : ℝ} (i j : Link) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    0 < mon i j r p q := by unfold mon; positivity

set_option maxHeartbeats 1000000 in
lemma cancel (i j : Link) (r p q : ℝ) :
    g r p q i * mon j i r p q = g r p q j * mon i j r p q := by
  cases i <;> cases j <;> simp [mon,g,er,ep,eq₀,six] <;> ring

structure Box where
  r : Q
  R : Q
  p : Q
  P : Q
  q : Q
  W : Q
  h : Q
  H : Q
  mask : Link → Bool

def Box.cap (b : Box) := Q.smaller b.R (1 + b.P + b.P*b.W)
def Box.lo (b : Box) (i j : Link) := monoQ i j b.r b.p b.q
def Box.hi (b : Box) (i j : Link) := monoQ i j b.cap b.P b.W

structure Fits (s : State) (b : Box) : Prop where
  r : b.r.val ≤ s.r
  R : s.r ≤ b.R.val
  p : b.p.val ≤ s.p
  P : s.p ≤ b.P.val
  q : b.q.val ≤ s.q
  W : s.q ≤ b.W.val
  h : b.h.val ≤ s.h
  H : s.h ≤ b.H.val
  mark : ∀ i, b.mask i = true → safe s.a i

variable {s : State} {b : Box}

lemma State.rpos (s : State) : 0 < s.r := zero_lt_one.trans_le s.H.rlo
lemma State.gpos (s : State) (j : Link) : 0 < g s.r s.p s.q j := by
  have h₁ := s.rpos
  have h₂ := s.H.plo
  have h₃ := s.H.qlo
  cases j <;> simp only [g,six] <;> positivity

noncomputable def State.mag (s : State) (i : Link) := g s.r s.p s.q i / s.t^3
lemma State.mag_pos (s : State) (i : Link) : 0 < s.mag i :=
  div_pos (s.gpos i) (pow_pos s.H.tpos 3)

lemma State.ratio (s : State) (i : Link) :
    s.mag i * mon s.J i s.r s.p s.q = s.h * mon i s.J s.r s.p s.q := by
  unfold State.mag State.h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,cancel]

lemma Fits.cap (f : Fits s b) : s.r ≤ b.cap.val := by
  simp only [Box.cap,Q.val_smaller,Q.val_add,Q.val_mul,Q.val_one]
  refine le_min f.R (s.H.rhi.trans ?_)
  exact add_le_add (add_le_add le_rfl f.P) (mul_le_mul f.P f.W s.H.qlo.le b.P.nonneg)

lemma Fits.lo (f : Fits s b) (i j : Link) : (b.lo i j).val ≤ mon i j s.r s.p s.q := by
  rw [Box.lo,eval_mon]
  exact mon_le _ _ b.r.nonneg b.p.nonneg b.q.nonneg f.r f.p f.q
lemma Fits.hi (f : Fits s b) (i j : Link) : mon i j s.r s.p s.q ≤ (b.hi i j).val := by
  rw [Box.hi,eval_mon]
  exact mon_le _ _ s.rpos.le s.H.plo.le s.H.qlo.le f.cap f.P f.W

lemma Fits.hi_pos (f : Fits s b) (i j : Link) : 0 < (b.hi i j).val :=
  (mon_pos _ _ s.rpos s.H.plo s.H.qlo).trans_le (f.hi i j)

lemma Fits.ratio_lo (f : Fits s b) (i : Link) :
    (b.h * b.lo i s.J).val ≤ s.mag i * (b.hi s.J i).val := by
  rw [Q.val_mul]
  calc
    _ ≤ s.h * mon i s.J s.r s.p s.q := mul_le_mul f.h (f.lo ..) (Q.nonneg _) s.hp.le
    _ = _ := (s.ratio i).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (f.hi ..) (s.mag_pos i).le

lemma Fits.ratio_hi (f : Fits s b) (i : Link) :
    s.mag i * (b.lo s.J i).val ≤ (b.H * b.hi i s.J).val := by
  rw [Q.val_mul]
  calc
    _ ≤ s.mag i * mon s.J i s.r s.p s.q :=
      mul_le_mul_of_nonneg_left (f.lo ..) (s.mag_pos i).le
    _ = _ := s.ratio i
    _ ≤ _ := mul_le_mul f.H (f.hi ..) (mon_pos _ _ s.rpos s.H.plo s.H.qlo).le b.H.nonneg

def start : Box :=
  ⟨1,3,0,1,0,1,⟨47,100,by decide⟩,⟨153,100,by decide⟩,fun _ => false⟩

lemma initial (s : State) : Fits s start := by
  constructor
  · simp only [start]; simpa using s.H.rlo
  · simp only [start]; simpa using s.rmax
  · simp only [start]; simpa using s.H.plo.le
  · simp only [start]; simpa using s.H.phi
  · simp only [start]; simpa using s.H.qlo.le
  · simp only [start]; simpa using s.H.qhi
  · change (↑(47:ℕ) : ℝ) / ↑(100:ℕ) ≤ _
    push_cast; exact s.hlo
  · change _ ≤ (↑(153:ℕ) : ℝ) / ↑(100:ℕ)
    push_cast; exact s.hhi
  · intro i; simp [start]

end Six.EqualCore

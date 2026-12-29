import LeafCheck

/-! Certificate language. Each scalar split uses two closed boxes. A phase
split is allowed only after proving a strict separation throughout the box.
A mark means the corresponding normalized distance has cube at least 53/100.
No leaf vote, volume or completion count is used as a proof. -/
namespace Six.EqualCore
open Link

def Box.mark (b : Box) (j : Link) : Box :=
  { b with mask := fun i => if i = j then true else b.mask i }

def Box.phase (b : Box) : Bool :=
  (b.P+b.P*b.W).lt (phaseCut*(b.r+1))

variable {s : State} {b : Box}

lemma Fits.marked (f : Fits s b) {j : Link} (h : safe s.a j) : Fits s (b.mark j) := by
  refine ⟨f.r,f.R,f.p,f.P,f.q,f.W,f.h,f.H,?_⟩
  intro i hi
  by_cases e : i = j
  · exact e.symm ▸ h
  · exact f.mark i (by simpa [Box.mark,e] using hi)

lemma Fits.no_phase (f : Fits s b) (test : b.phase = true) : ¬phaseBound s.r s.p s.q := by
  simp only [Box.phase,Q.lt_iff,Q.val_add,Q.val_mul,Q.val_one,phaseCut_val] at test
  intro h
  have l := add_le_add f.P (mul_le_mul f.P f.W s.H.qlo.le b.P.nonneg)
  have r := mul_le_mul_of_nonneg_left (add_le_add f.r (le_refl (1:ℝ)))
    (by norm_num : (0:ℝ) ≤ 847/1000)
  exact test.not_ge ((r.trans h).trans l)

inductive Tree where
  | leaf (l : Leaf)
  | splitR (cut : Q) (low high : Tree)
  | splitP (cut : Q) (low high : Tree)
  | splitQ (cut : Q) (low high : Tree)
  | splitH (cut : Q) (low high : Tree)
  | phaseC (left right : Tree)
  | phaseD (left right : Tree)

def Tree.check (J : Link) : Tree → Box → Bool
  | .leaf l, b => Leaf.check J b l
  | .splitR x l r, b => l.check J { b with R := x } && r.check J { b with r := x }
  | .splitP x l r, b => l.check J { b with P := x } && r.check J { b with p := x }
  | .splitQ x l r, b => l.check J { b with W := x } && r.check J { b with q := x }
  | .splitH x l r, b => l.check J { b with H := x } && r.check J { b with h := x }
  | .phaseC l r, b => b.phase && l.check J (b.mark ac) && r.check J (b.mark bc)
  | .phaseD l r, b => b.phase && l.check J (b.mark ad) && r.check J (b.mark bd)

theorem Tree.sound (f : Fits s b) (t : Tree) (v : t.check s.J b = true) : False := by
  induction t generalizing b with
  | leaf l => exact l.sound f v
  | splitR x l r L R =>
    rw [check,Bool.and_eq_true] at v
    rcases le_total s.r x.val with e|e
    · exact L (b := {b with R := x}) ⟨f.r,e,f.p,f.P,f.q,f.W,f.h,f.H,f.mark⟩ v.1
    · exact R (b := {b with r := x}) ⟨e,f.R,f.p,f.P,f.q,f.W,f.h,f.H,f.mark⟩ v.2
  | splitP x l r L R =>
    rw [check,Bool.and_eq_true] at v
    rcases le_total s.p x.val with e|e
    · exact L (b := {b with P := x}) ⟨f.r,f.R,f.p,e,f.q,f.W,f.h,f.H,f.mark⟩ v.1
    · exact R (b := {b with p := x}) ⟨f.r,f.R,e,f.P,f.q,f.W,f.h,f.H,f.mark⟩ v.2
  | splitQ x l r L R =>
    rw [check,Bool.and_eq_true] at v
    rcases le_total s.q x.val with e|e
    · exact L (b := {b with W := x}) ⟨f.r,f.R,f.p,f.P,f.q,e,f.h,f.H,f.mark⟩ v.1
    · exact R (b := {b with q := x}) ⟨f.r,f.R,f.p,f.P,e,f.W,f.h,f.H,f.mark⟩ v.2
  | splitH x l r L R =>
    rw [check,Bool.and_eq_true] at v
    rcases le_total s.h x.val with e|e
    · exact L (b := {b with H := x}) ⟨f.r,f.R,f.p,f.P,f.q,f.W,f.h,e,f.mark⟩ v.1
    · exact R (b := {b with h := x}) ⟨f.r,f.R,f.p,f.P,f.q,f.W,e,f.H,f.mark⟩ v.2
  | phaseC l r L R =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
    rcases s.H.phase₂ with e|e|e
    · exact L (f.marked e) v.1.2
    · exact R (f.marked e) v.2
    · exact f.no_phase v.1.1 e
  | phaseD l r L R =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
    rcases s.H.phase₃ with e|e|e
    · exact L (f.marked e) v.1.2
    · exact R (f.marked e) v.2
    · exact f.no_phase v.1.1 e

theorem no_state (cert : ∀ j : Link, ∃ t : Tree, t.check j start = true) :
    ¬ Nonempty State := by
  rintro ⟨s⟩
  obtain ⟨t,v⟩ := cert s.J
  exact t.sound (initial s) v

/-- Public constructors for the fixed-denominator hints. -/
def tick (v : ℕ) : Q := ⟨v,1000000,by decide⟩
def vals (a b c d e f : ℕ) : Link → Q :=
  six (tick a) (tick b) (tick c) (tick d) (tick e) (tick f)
def witness (via : Via) (t c : ℕ) (y k : Link → Q) : KBound :=
  ⟨tick t,y,k,tick c,via⟩

end Six.EqualCore
#print axioms Six.EqualCore.no_state

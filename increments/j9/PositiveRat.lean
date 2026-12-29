import FourBox
/-! Arithmetic for the checker. A fraction has natural numerator and positive
denominator. Products, sums and comparisons do not need fraction reduction.
All numerical tests are performed by kernel reduction on naturals. -/
namespace Six.EqualCore

structure Q where
  num : ℕ
  den : ℕ
  pos : 0 < den

namespace Q

noncomputable def val (a : Q) : ℝ := (a.num : ℝ) / (a.den : ℝ)
instance (n : ℕ) : OfNat Q n where ofNat := ⟨n,1,by decide⟩
instance : Add Q := ⟨fun a b =>
  ⟨a.num*b.den + b.num*a.den, a.den*b.den, Nat.mul_pos a.pos b.pos⟩⟩
instance : Mul Q := ⟨fun a b =>
  ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.pos b.pos⟩⟩
instance : Sub Q := ⟨fun a b =>
  ⟨a.num*b.den - b.num*a.den, a.den*b.den, Nat.mul_pos a.pos b.pos⟩⟩

def sq (a : Q) : Q := ⟨a.num ^ 2, a.den ^ 2, pow_pos a.pos 2⟩
def cube (a : Q) : Q := ⟨a.num ^ 3, a.den ^ 3, pow_pos a.pos 3⟩
def le (a b : Q) : Bool := decide (a.num*b.den ≤ b.num*a.den)
def lt (a b : Q) : Bool := decide (a.num*b.den < b.num*a.den)
def smaller (a b : Q) := if a.le b then a else b

theorem nonneg (a : Q) : 0 ≤ a.val := by unfold val; positivity
theorem den_pos (a : Q) : (0:ℝ) < a.den := by exact_mod_cast a.pos

@[simp] lemma val_num (n : ℕ) : (OfNat.ofNat n : Q).val = (n : ℝ) := by
  change (n : ℝ)/(↑(1:ℕ) : ℝ) = _
  simp

@[simp] lemma val_add (a b : Q) : (a+b).val = a.val+b.val := by
  change (↑(a.num*b.den+b.num*a.den : ℕ) : ℝ) / ↑(a.den*b.den : ℕ) = (a.num:ℝ) / a.den + (b.num:ℝ) / b.den
  push_cast
  have x := a.den_pos
  have y := b.den_pos
  field_simp

@[simp] lemma val_mul (a b : Q) : (a*b).val = a.val*b.val := by
  change (↑(a.num*b.num : ℕ) : ℝ) / ↑(a.den*b.den : ℕ) = (a.num:ℝ) / a.den * ((b.num:ℝ) / b.den)
  push_cast
  rw [div_mul_div_comm]

@[simp] lemma val_sq (a : Q) : a.sq.val = a.val ^ 2 := by simp [val,sq,div_pow]
@[simp] lemma val_cube (a : Q) : a.cube.val = a.val ^ 3 := by simp [val,cube,div_pow]

@[simp] lemma le_iff (a b : Q) : a.le b = true ↔ a.val ≤ b.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ a.den_pos b.den_pos]
  norm_cast

@[simp] lemma lt_iff (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  rw [lt,decide_eq_true_eq,val,val,div_lt_div_iff₀ a.den_pos b.den_pos]
  norm_cast

@[simp] lemma val_smaller (a b : Q) : (smaller a b).val = min a.val b.val := by
  unfold smaller
  split
  next e => exact (min_eq_left ((le_iff ..).mp e)).symm
  next e => exact (min_eq_right (le_of_not_ge (mt (le_iff ..).mpr e))).symm

lemma val_sub (a b : Q) (h : b.val ≤ a.val) : (a-b).val = a.val-b.val := by
  have hh := (le_iff b a).mpr h
  rw [le,decide_eq_true_eq] at hh
  change (↑(a.num*b.den - b.num*a.den : ℕ) : ℝ) / ↑(a.den*b.den : ℕ) = (a.num:ℝ) / a.den - (b.num:ℝ) / b.den
  rw [Nat.cast_sub hh]
  push_cast
  have x := a.den_pos
  have y := b.den_pos
  field_simp

end Q
end Six.EqualCore

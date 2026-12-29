import Specialize
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-! A four-point version of the cut argument in Peng, ENERGY.md §8.
Scale the cumulative squared gaps by 6/5, so that the *same* edge
budget works for a span of one, two or three successive gaps. -/
namespace Six.Gap
open Cut
noncomputable section

def Good (x y : ℝ) := 0 ≤ x ∧ (2/5 : ℝ)*x^2 ≤ y ∧ y ≤ (6/5 : ℝ)*x^2

private lemma gaps {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Good (p+q+r) ((6/5 : ℝ)*(p^2+q^2+r^2)) := by
  refine ⟨by positivity,?_,?_⟩
  · linarith only [sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (p-r)]
  · linarith only [mul_nonneg hp hq,mul_nonneg hp hr,mul_nonneg hq hr]

private lemma gaps2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Good (p+q) ((6/5 : ℝ)*(p^2+q^2)) := by simpa using gaps hp hq (le_refl 0)

private lemma gaps1 {p : ℝ} (hp : 0 ≤ p) : Good p ((6/5 : ℝ)*p^2) := by
  simpa using gaps2 hp (le_refl 0)

private lemma sorted (x : Fin 4 → ℝ) (h : Monotone x) :
    ∃ g : Fin 4 → ℝ, ∀ i j, i ≤ j → Good (x j - x i) (g j - g i) := by
  let p := x 1 - x 0
  let q := x 2 - x 1
  let r := x 3 - x 2
  have hp : 0 ≤ p := sub_nonneg.mpr (h (by decide : (0 : Fin 4) ≤ 1))
  have hq : 0 ≤ q := sub_nonneg.mpr (h (by decide : (1 : Fin 4) ≤ 2))
  have hr : 0 ≤ r := sub_nonneg.mpr (h (by decide : (2 : Fin 4) ≤ 3))
  let g : Fin 4 → ℝ := ![0, 6/5*p^2,6/5*(p^2+q^2),6/5*(p^2+q^2+r^2)]
  refine ⟨g,?_⟩
  have single (i : Fin 4) : Good (x i - x i) (g i - g i) := by simp [Good]
  have a : Good (x 1 - x 0) (g 1 - g 0) := by
    change Good p (6/5*p^2-0)
    rw [sub_zero]
    exact gaps1 hp
  have b : Good (x 2 - x 1) (g 2 - g 1) := by
    change Good q (6/5*(p^2+q^2)-6/5*p^2)
    convert gaps1 hq using 1
    ring
  have c : Good (x 3 - x 2) (g 3 - g 2) := by
    change Good r (6/5*(p^2+q^2+r^2)-6/5*(p^2+q^2))
    convert gaps1 hr using 1
    ring
  have d : Good (x 2 - x 0) (g 2 - g 0) := by
    change Good _ (6/5*(p^2+q^2)-0)
    rw [sub_zero,show x 2 - x 0 = p + q by unfold p q; ring]
    exact gaps2 hp hq
  have e : Good (x 3 - x 1) (g 3 - g 1) := by
    change Good _ (6/5*(p^2+q^2+r^2)-6/5*p^2)
    rw [show x 3 - x 1 = q + r by unfold q r; ring]
    convert gaps2 hq hr using 1
    ring
  have f : Good (x 3 - x 0) (g 3 - g 0) := by
    change Good _ (6/5*(p^2+q^2+r^2)-0)
    rw [sub_zero,show x 3 - x 0 = p+q+r by unfold p q r; ring]
    exact gaps hp hq hr
  intro i j le
  rcases le.eq_or_lt with h|h
  · subst i; exact single _
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact d | exact e | exact f | (exfalso; revert h; decide)

theorem test_function {S : Finset I} (hS : S.card = 4) (x : I → ℝ) :
    ∃ g : I → ℝ, ∀ i ∈ S, ∀ j ∈ S,
      Good (x i - x j) (g i - g j) ∨ Good (x j - x i) (g j - g i) := by
  classical
  let f : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq (show Fintype.card S = 4 by simpa)).symm
  let p := Tuple.sort (fun i => x (f i))
  let e := p.trans f
  have mon : Monotone (fun i => x (e i)) := Tuple.monotone_sort (fun i => x (f i))
  obtain ⟨g,hg⟩ := sorted _ mon
  refine ⟨fun i => if h : i ∈ S then g (e.symm ⟨i,h⟩) else 0, ?_⟩
  intro i hi j hj
  simp only [dif_pos hi,dif_pos hj]
  rcases le_total (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩) with l|l
  · right; simpa using hg _ _ l
  · left; simpa using hg _ _ l

lemma budget {x y : ℝ} (h : Good x y) {f : ℝ} (hf : f * x^2 ≤ 1) :
    x^2 + y * (f-x) ≤ 4/3 := by
  obtain ⟨hp,lo,hi⟩ := h
  rcases le_total x f with l|l
  · have t := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr l)
    have z := mul_nonneg (sq_nonneg (x-5/9)) (show 0 ≤ 6/5*x+1/3 by positivity)
    linarith only [t,z,hf]
  · have t := mul_le_mul_of_nonpos_right lo (sub_nonpos.mpr l)
    have z := mul_nonneg (sq_nonneg (x-5/3)) (show 0 ≤ 2/5*x+1/3 by positivity)
    linarith only [t,z,hf]

end
end Six.Gap
#print axioms Six.Gap.test_function
#print axioms Six.Gap.budget

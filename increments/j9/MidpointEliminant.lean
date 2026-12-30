import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elimination for the three finite links in the midpoint branch.
The symmetric equations come from the configuration in V. Jandhyala,
Zenodo 25688389, §§23 and 26. We keep the two moments and weights
arbitrary. No sign, nonvanishing or reality of the three links is
needed in the polynomial identity. -/
namespace Six.Eliminant
open Polynomial
noncomputable section

def obstruction {R : Type*} [CommRing R] (s t u : R) : R :=
  let d := s^3 - t
  u^2 * (9*s^4 - 6*s*d) - 2*d^2

lemma elimination {R : Type*} [CommRing R] {x y u : R}
    (h : (y*u)^2 + (x*u)^2 - 2*(x*y)^2 = 0) :
    obstruction (x+y) (x^3+y^3) u = 0 := by
  unfold obstruction
  linear_combination 9 * (x+y)^2 * h

def poly (A B a b : ℂ) : Polynomial ℂ :=
  obstruction (C A - C a*X) (C B - C b*X^3) X

theorem degree_le (A B a b : ℂ) : (poly A B a b).natDegree ≤ 6 := by
  unfold poly obstruction
  dsimp only
  compute_degree

theorem eliminate {R : Type*} [CommRing R] (f : ℂ →+* R)
    {A B a b : ℂ} {x y u : R}
    (hs : x+y + f a*u = f A) (ht : x^3+y^3 + f b*u^3 = f B)
    (hm : (y*u)^2 + (x*u)^2 - 2*(x*y)^2 = 0) :
    (poly A B a b).eval₂ f u = 0 := by
  have s : f A - f a*u = x+y := by rw [← hs,add_sub_cancel_right]
  have t : f B - f b*u^3 = x^3+y^3 := by rw [← ht,add_sub_cancel_right]
  have hx := elimination hm
  simp only [poly, obstruction, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_ofNat, s, t]
  exact hx

lemma gap {s t : ℂ} (hs : 4 < ‖s‖) (ht : ‖t‖ ≤ 16) :
    3*‖s‖^2 < ‖s^3-t‖ := by
  have hsq : 16 < ‖s‖^2 := by nlinarith only [hs]
  have le := norm_sub_norm_le (s^3) t
  rw [norm_pow] at le
  nlinarith only [hsq, ht, le, mul_lt_mul_of_pos_right hs (by linarith only [hsq] : 0 < ‖s‖^2)]

lemma dominates {s d : ℂ} (hs : 4 < ‖s‖) (hd : 3*‖s‖^2 < ‖d‖) :
    ‖9*s^4 - 6*s*d‖ < ‖2*d^2‖ := by
  have bound := norm_sub_le ((9:ℂ)*s^4) (6*s*d)
  rw [norm_mul,norm_pow,norm_mul,norm_mul,show ‖(9:ℂ)‖=9 by norm_num,
    show ‖(6:ℂ)‖=6 by norm_num] at bound
  rw [norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  have small : 6*‖s‖ < ‖d‖ := by nlinarith only [hs,hd]
  have big : 9*‖s‖^4 < ‖d‖^2 := by
    have h := pow_lt_pow_left₀ hd (by positivity) (by decide : 2 ≠ 0)
    nlinarith only [h]
  have pos : 0 < ‖d‖ := by linarith only [small,hs]
  nlinarith only [bound,big,mul_lt_mul_of_pos_right small pos]

theorem root_large {A B a b u : ℂ}
    (hA : 4 + ‖a‖ < ‖A‖) (hB : ‖B‖ + ‖b‖ ≤ 16)
    (hz : (poly A B a b).eval u = 0) : 1 < ‖u‖ := by
  by_contra! hu
  let s := A - a*u
  let t := B - b*u^3
  let d := s^3 - t
  have hs : 4 < ‖s‖ := by
    have h := norm_sub_norm_le A (a*u)
    rw [norm_mul] at h
    unfold s
    linarith only [h,hA,mul_le_of_le_one_right (norm_nonneg a) hu]
  have ht : ‖t‖ ≤ 16 := by
    refine (norm_sub_le B (b*u^3)).trans ?_
    rw [norm_mul,norm_pow]
    exact (add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg b)
      (pow_le_one₀ (norm_nonneg _) hu))).trans hB
  have eq : u^2 * (9*s^4 - 6*s*d) = 2*d^2 := by
    apply sub_eq_zero.mp
    simpa only [poly,obstruction,eval_sub,eval_mul,eval_pow,eval_C,eval_X,
      eval_ofNat,s,t,d] using hz
  have bd : ‖u^2 * (9*s^4 - 6*s*d)‖ ≤ ‖9*s^4 - 6*s*d‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  rw [eq] at bd
  exact (dominates hs (gap hs ht)).not_ge bd

theorem nonzero {A B a b : ℂ}
    (hA : 4 + ‖a‖ < ‖A‖) (hB : ‖B‖ + ‖b‖ ≤ 16) : poly A B a b ≠ 0 := by
  intro h
  have k := root_large (u := 0) hA hB (by rw [h,eval_zero])
  norm_num at k

theorem card_le (A B a b : ℂ) :
    (poly A B a b).roots.toFinset.card ≤ 6 :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (degree_le ..))

/- Factor over the ground field before looking at a possibly much
larger residue field. This generalizes the lifting step in HeavyTriangle. -/
theorem finite_projection {F : Type*} [Field F] (f : ℂ →+* F)
    {A B a b : ℂ} {x y u : F}
    (hA : 4 + ‖a‖ < ‖A‖) (hB : ‖B‖ + ‖b‖ ≤ 16)
    (hs : x+y + f a*u = f A) (ht : x^3+y^3 + f b*u^3 = f B)
    (hm : (y*u)^2 + (x*u)^2 - 2*(x*y)^2 = 0) :
    ∃ r ∈ (poly A B a b).roots.toFinset, u = f r ∧ 1 < ‖r‖ := by
  let p := poly A B a b
  have hp : p ≠ 0 := nonzero hA hB
  have hv : p.eval₂ f u = 0 := eliminate f hs ht hm
  have fac : p = C p.leadingCoeff * (p.roots.map fun r => X-C r).prod :=
    (IsAlgClosed.splits p).eq_prod_roots
  have prod : f p.leadingCoeff * (p.roots.map fun r => u-f r).prod = 0 := by
    have e := congrArg (Polynomial.eval₂ f u) fac
    rw [hv, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map] at e
    simpa only [Function.comp_def, eval₂_sub, eval₂_X, eval₂_C] using e.symm
  have nz := (map_ne_zero f).mpr (leadingCoeff_ne_zero.mpr hp)
  have h0 := (mul_eq_zero.mp prod).resolve_left nz
  obtain ⟨r,hr,er⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  exact ⟨r,Multiset.mem_toFinset.mpr hr,sub_eq_zero.mp er,root_large hA hB ((mem_roots hp).mp hr)⟩

end
end Six.Eliminant
#print axioms Six.Eliminant.eliminate
#print axioms Six.Eliminant.root_large
#print axioms Six.Eliminant.nonzero
#print axioms Six.Eliminant.card_le
#print axioms Six.Eliminant.finite_projection

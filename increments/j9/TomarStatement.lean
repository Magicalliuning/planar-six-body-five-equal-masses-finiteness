import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# C133N6.StatementV1: the statement of the main theorem

Planar configurations of `n` bodies, central configurations, similarity, and the sentence `MainTheorem6`. The full proof proves this sentence;
this file only states it. The two small theorems at the end say how it is related to finiteness for generic masses.
-/

namespace C133N6

open Finset

/-- A planar configuration of `n` bodies. -/
abbrev Conf (n : ℕ) := Fin n → ℂ

/-- The bodies are at distinct points. -/
def CollisionFree {n : ℕ} (q : Conf n) : Prop := ∀ i j, i ≠ j → q i ≠ q j

/-- `q` is a central configuration for the masses `m`. -/
def IsCC {n : ℕ} (m : Fin n → ℝ) (q : Conf n) : Prop :=
  CollisionFree q ∧ ∃ (lam : ℝ) (c : ℂ), ∀ i,
    ((lam * m i : ℝ) : ℂ) * (q i - c) =
      ∑ j ∈ univ.erase i, ((m i * m j / ‖q i - q j‖ ^ 3 : ℝ) : ℂ) * (q i - q j)

/-- `q'` is the image of `q` under a similarity `z ↦ a z + b` (`a ≠ 0`), possibly composed with `z ↦ z̄`. -/
def Similar {n : ℕ} (q q' : Conf n) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ((∀ i, q' i = a * q i + b) ∨ (∀ i, q' i = a * starRingEnd ℂ (q i) + b))

/-- Finitely many central configurations up to similarity. -/
def FinitelyManyCC {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ F : Finset (Conf n), ∀ q, IsCC m q → ∃ q' ∈ F, Similar q' q

/-- Finiteness for generic masses: outside the zero set of one polynomial. -/
def GenericFiniteness (n : ℕ) : Prop :=
  ∃ F : MvPolynomial (Fin n) ℤ, F ≠ 0 ∧
    ∀ m : Fin n → ℝ, (∀ i, 0 < m i) → MvPolynomial.aeval m F ≠ 0 → FinitelyManyCC m

/-- **The sentence of the main theorem**: for every positive mass vector, the planar six-body problem has finitely many central
configurations up to similarity (Smale's sixth problem for six bodies in the plane). -/
def MainTheorem6 : Prop := ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → FinitelyManyCC m

/-- a proof for the masses with `F(m) ≠ 0` and one for the masses with `F(m) = 0` give the theorem -/
theorem mainTheorem6_of_split (F : MvPolynomial (Fin 6) ℤ)
    (hgen : ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → MvPolynomial.aeval m F ≠ 0 → FinitelyManyCC m)
    (hspec : ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → MvPolynomial.aeval m F = 0 → FinitelyManyCC m) : MainTheorem6 := by
  intro m hm
  by_cases h : MvPolynomial.aeval m F = 0
  · exact hspec m hm h
  · exact hgen m hm h

/-- the theorem implies finiteness for generic masses (with `F = 1`) -/
theorem generic_of_mainTheorem6 (h : MainTheorem6) : GenericFiniteness 6 :=
  ⟨1, one_ne_zero, fun m hm _ => h m hm⟩

end C133N6

#print axioms C133N6.mainTheorem6_of_split
#print axioms C133N6.generic_of_mainTheorem6

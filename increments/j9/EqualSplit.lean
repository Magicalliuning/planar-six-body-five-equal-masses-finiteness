import FirstSplit
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Complex.Basic

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H1.R2 of can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H1
-- Credit: @Magicalliuning, with OpenAI Codex and earlier Gemini assistance.
-- The valuation argument follows V. Jandhyala, Zenodo 25688389, Part I.
-- Compare the normalization in Dr.Jo, Zenodo 25166170, and the heavy
-- mass split by @Magicalliuning. Here the grid at equality needs its
-- own argument. This is a reduction of a previously studied case.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R2
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter

-- A putative injective sequence yields algebraic data with two global maxima.
def H1 : Prop :=
  (ℕ ↪ distanceSet 1) →
  let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
  let m : Fin 6 → K := fun i => Germ.const (mass 1 i : ℂ)
  ∃ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c ∧ (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3 ∧
      (∀ i j, u i j = u j i) ∧ (∀ i, u i i = 0) ∧
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) ∧
      (∑ i, m i * z i = 0) ∧ (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) ∧
      (∑ i, m i * w i = 0) ∧ (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) ∧
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) ∧
      (∀ x : ℂ, Germ.const x ∈ V) ∧
      0 < a ∧ 0 < b ∧ 1 < a * b ∧
      (∀ i, V.valuation (z i) ≤ a) ∧ (∀ i, V.valuation (w i) ≤ b) ∧
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b)

-- With equal masses the quiet alternatives are the grid and the repeated row.
-- Their exclusion leaves a crossing attaining the product of the two scales.
def H2 : Prop :=
  let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
  let m : Fin 6 → K := fun i => Germ.const (mass 1 i : ℂ)
  ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      (∃ i j, (V.valuation (z i - z j) = a ∨ V.valuation (w i - w j) = b) ∧
        a * b ≤ V.valuation (u i j))

-- A large crossing forces at least four labels in a separated group.
def H3 : Prop :=
  let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
  let m : Fin 6 → K := fun i => Germ.const (mass 1 i : ℂ)
  ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      (∃ i j, (V.valuation (z i - z j) = a ∨ V.valuation (w i - w j) = b) ∧
        a * b ≤ V.valuation (u i j)) →
      ∃ (D : V.ValueGroup), a * b ≤ D ∧
        ((∃ U : Finset (Fin 6), 4 ≤ U.card ∧
            (∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹) ∧
            (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b) ∧
            (∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * b)⁻¹ < V.valuation (z p - z q))) ∨
         (∃ U : Finset (Fin 6), 4 ≤ U.card ∧
            (∀ p ∈ U, ∀ q ∈ U, V.valuation (w p - w q) ≤ (D ^ 2 * a)⁻¹) ∧
            (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (z p - z q) = a) ∧
            (∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * a)⁻¹ < V.valuation (w p - w q))))

-- Such a group is impossible. The opposite orientation follows by symmetry.
def H4 : Prop :=
  let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
  let m : Fin 6 → K := fun i => Germ.const (mass 1 i : ℂ)
  ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      ¬∃ (D : V.ValueGroup) (U : Finset (Fin 6)), a * b ≤ D ∧ 4 ≤ U.card ∧
        (∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹) ∧
        (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b) ∧
        (∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * b)⁻¹ < V.valuation (z p - z q))

theorem main : H1 → H2 → H3 → H4 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H1 := by
  intro h1 h2 h3 h4
  change (distanceSet 1).Finite
  by_contra hi
  have hinf : (distanceSet 1).Infinite := hi
  obtain ⟨c,z,w,u,V,a,b,hc,strict,hsym,hdiag,hdist,hcz,hrz,hcw,hrw,hen,hv,ha,hb,
    hab,gz,gw,hatt⟩ := h1 (Set.Infinite.natEmbedding _ hinf)
  have hdis := h2 c z w u V a b hc strict hsym hdiag hdist
    hcz hrz hcw hrw hen hv ha hb hab gz gw hatt
  obtain ⟨D,hD,hU|hU⟩ := h3 c z w u V a b hc strict hsym hdiag hdist
    hcz hrz hcw hrw hen hv ha hb hab gz gw hatt hdis
  · obtain ⟨U,hU4,hcl,hsep,hout⟩ := hU
    exact h4 c z w u V a b hc strict hsym hdiag hdist
      hcz hrz hcw hrw hen hv ha hb hab gz gw hatt ⟨D,U,hD,hU4,hcl,hsep,hout⟩
  · obtain ⟨U,hU4,hcl,hsep,hout⟩ := hU
    obtain ⟨i,hiz,hiw⟩ := hatt
    exact h4 c w z u V b a hc strict hsym hdiag
      (fun i j hij => by rw [mul_comm (w i-w j)]; exact hdist i j hij)
      hcw hrw hcz hrz hen hv hb ha (by rw [mul_comm]; exact hab)
      gw gz ⟨i,hiw,hiz⟩ ⟨D,U,by rw [mul_comm]; exact hD,hU4,hcl,hsep,hout⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R2

#print axioms OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R2.main

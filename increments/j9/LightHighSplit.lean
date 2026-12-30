import LightSplit
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Complex.Basic

-- Credit: @Magicalliuning with OpenAI Codex (GPT-6). Valuation approach
-- following V. Jandhyala, Zenodo 25688389.
-- H1 uses no small-gap scale D or exterior separation.
-- H2 is the top-level projection obstruction.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R3_H4_R1
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter

def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 →
    let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
    let m : Fin 6 → K := fun i => Germ.const (mass μ i : ℂ)
    ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      ∀ U : Finset (Fin 6), 4 ≤ U.card →
      (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p-w q) = b) →
      (∀ p ∈ U, V.valuation (z p) < a) → False

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 →
    let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
    let m : Fin 6 → K := fun i => Germ.const (mass μ i : ℂ)
    ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      ∀ (D : V.ValueGroup) (U : Finset (Fin 6)), a*b ≤ D → 4 ≤ U.card →
      (∀ p ∈ U, ∀ q ∈ U, V.valuation (z p-z q) ≤ (D^2*b)⁻¹) →
      (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p-w q) = b) →
      (∀ p ∈ U, V.valuation (z p) = a) →
      (∀ p ∈ U, ∀ q ∉ U, (D^2*b)⁻¹ < V.valuation (z p-z q)) → False

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R3.H4 := by
  intro below atTop μ hp lt
  dsimp only
  intro c z w u V a b hc strict sym diag dist cz rz cw rwx en hv ha hb big gz gw hit
  rintro ⟨D,U,hd,n,cl,ap,out⟩
  have gt : 1 < D := big.trans_le hd
  have small : (D^2*b)⁻¹ < a := by
    apply (inv_lt_iff_one_lt_mul₀ (mul_pos (pow_pos (zero_lt_one.trans gt) 2) hb)).mpr
    calc
      1 < a*b := big
      _ ≤ D^2*(a*b) := le_mul_of_one_le_left zero_le (one_le_pow₀ gt.le)
      _ = _ := by ac_rfl
  refine atTop μ hp lt c z w u V a b hc strict sym diag dist cz rz cw rwx en hv ha hb big gz gw hit D U hd n cl ap ?_ out
  intro p hpU
  apply (gz p).eq_of_not_lt
  intro low
  apply below μ hp lt c z w u V a b hc strict sym diag dist cz rz cw rwx en hv ha hb big gz gw hit U n ap
  intro q hq
  have near := (cl q hq p hpU).trans_lt small
  rw [show z q = z q - z p + z p by rw [sub_add_cancel]]
  exact V.valuation.map_add_lt near low

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R3_H4_R1

#print axioms OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R3_H4_R1.main

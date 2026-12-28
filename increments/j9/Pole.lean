import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! An algebraic substitute for the Nash arc and compactification in
Dr.Jo §1. No analyticity, dimension or Puiseux hypotheses are assumed. -/
namespace Six
open Filter
noncomputable section

abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev K := Germ U ℂ

def seqC : (ℕ → ℂ) →+* K := Germ.coeRingHom U
def constC : ℂ →+* K := seqC.comp (Pi.constRingHom ℕ ℂ)
def seqR : (ℕ → ℝ) →+* K := seqC.comp (RingHom.pi fun n : ℕ =>
  Complex.ofRealHom.comp (Pi.evalRingHom (fun _ : ℕ => ℝ) n))

lemma seqR_as_C (f : ℕ → ℝ) : seqR f = seqC (fun n => (f n : ℂ)) := rfl

lemma seqC_const_iff {f : ℕ → ℂ} {z : ℂ} :
    seqC f = constC z ↔ ∀ᶠ n in U, f n = z :=
  Germ.coe_eq (f := f) (g := fun _ => z)

lemma finite_constant {f : ℕ → ℂ} (hf : (Set.range f).Finite) :
    ∃ z, seqC f = constC z := by
  by_contra! h
  have ne (z : ℂ) : ∀ᶠ n in U, f n ≠ z :=
    ((hyperfilter ℕ).em (fun n => f n = z)).resolve_left
      (fun H => h z (seqC_const_iff.mpr H))
  have hh : ∀ᶠ n in U, ∀ z ∈ Set.range f, f n ≠ z :=
    (eventually_all_finite hf).mpr fun z _ => ne z
  obtain ⟨n,hn⟩ := hh.exists
  exact hn _ ⟨n,rfl⟩ rfl

lemma varying {f : ℕ → ℂ} (hf : Function.Injective f) (z : ℂ) :
    seqC f ≠ constC z := by
  intro h
  have ne : ∀ᶠ n in U, f n ≠ z := by
    apply Eventually.filter_mono hyperfilter_le_cofinite
    rw [eventually_cofinite]
    simp only [ne_eq, not_not]
    exact (Set.finite_singleton z).preimage hf.injOn
  obtain ⟨_, he, hn⟩ := ((seqC_const_iff.mp h).and ne).exists
  exact hn he

def underC (V : ValuationSubring K) : Prop := ∀ z : ℂ, constC z ∈ V

lemma exists_place {x : K} (hx : ∀ z, x ≠ constC z) :
    ∃ V : ValuationSubring K, underC V ∧ x ∉ V := by
  let : Algebra ℂ K := constC.toAlgebra
  let A := integralClosure ℂ K
  have out : x ∉ A.toSubring := by
    intro h
    obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := A)).2 ⟨x,h⟩
    exact hx z (congrArg (fun a : A => (a : K)) hz.symm)
  have : IsIntegrallyClosedIn A.toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn A K)
  obtain ⟨V,hv,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  exact ⟨V, fun z => hv (A.algebraMap_mem z), hn⟩

theorem infinite_place {T : Set ℝ} (h : T.Infinite) :
    ∃ f : ℕ → ℝ, (∀ n, f n ∈ T) ∧ ∃ V : ValuationSubring K, underC V ∧ seqR f ∉ V := by
  let g := h.natEmbedding T
  exact ⟨fun n => (g n : ℝ), fun n => (g n).property,
    exists_place (varying (Complex.ofReal_injective.comp (Subtype.val_injective.comp g.injective)))⟩

lemma finite_constantR {T : Set ℝ} (h : T.Finite) {f : ℕ → ℝ} (hf : ∀ n, f n ∈ T) :
    ∃ z, seqR f = constC z := by
  apply finite_constant (f := fun n => (f n : ℂ))
  apply (h.image Complex.ofReal).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨_, hf n, rfl⟩

end
end Six
#print axioms Six.infinite_place
#print axioms Six.finite_constantR

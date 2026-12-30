import SimilarDistances
import Mathlib.Tactic.FinCases
/-! Regression checks for the scope of the two-reference calculation.
The four-point example has no central-configuration hypothesis. -/
namespace Six.Format.Checks
open C133N6
noncomputable section

def original : Conf 4 := ![0,1,Complex.I,2*Complex.I]
def reflectedOne : Conf 4 := ![0,1,-Complex.I,2*Complex.I]

theorem two_references (k : Fin 4) :
    ‖original k-original 0‖^2 = ‖reflectedOne k-reflectedOne 0‖^2 ∧
    ‖original k-original 1‖^2 = ‖reflectedOne k-reflectedOne 1‖^2 := by
  fin_cases k <;>
    norm_num [original,reflectedOne,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem different_classes : ¬ Similar original reflectedOne := by
  intro h
  obtain ⟨r,_,e⟩ := similar_factor h
  have scale := e 1 0
  have across := e 2 3
  change ‖(1:ℂ)-0‖^2 = r*‖(1:ℂ)-0‖^2 at scale
  change ‖-Complex.I-2*Complex.I‖^2 = r*‖Complex.I-2*Complex.I‖^2 at across
  norm_num [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at scale across
  linarith

theorem collapsed {n : ℕ} (u v : ℂ) :
    Similar (fun _ : Fin n => u) (fun _ => v) :=
  similar_iff_scaled.mpr ⟨1,zero_lt_one,fun _ _ => by simp⟩

end
end Six.Format.Checks
#print axioms Six.Format.Checks.two_references
#print axioms Six.Format.Checks.different_classes
#print axioms Six.Format.Checks.collapsed

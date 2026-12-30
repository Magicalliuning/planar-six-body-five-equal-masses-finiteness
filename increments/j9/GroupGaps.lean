import ExtremeBox

/-! A separated group is described purely by two lists of gaps. Its
definition includes neither equations nor a chosen maximum edge.
The same geometric exclusion handles every sixth mass at least one. -/
namespace Six.Radial
open Cut
noncomputable section
variable {μ c : ℝ} {V : ValuationSubring K} {z w : Point} {u : Edges}
  {a b d : V.ValueGroup} {U : Finset I} {i j : I}

structure Separated (V : ValuationSubring K) (z w : Point) (b d : V.ValueGroup)
    (U : Finset I) : Prop where
  size : 4 ≤ U.card
  close : ∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (d^2*b)⁻¹
  apart : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p-w q) = b
  outside : ∀ p ∈ U, ∀ q ∉ U, (d^2*b)⁻¹ < V.valuation (z p-z q)

end
end Six.Radial

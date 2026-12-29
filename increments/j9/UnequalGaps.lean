import WindowSplit
/-! A three-edge cancellation in one column forces all its gaps
in that column to have equal valuation. This holds without hypothesis
on the signs or residues and at every rank. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma reverse_gap (E : Equations μ c u z w)
    (ij : i ≠ j) (ik : i ≠ k)
    (eq : V.valuation (force u z i j) = V.valuation (force u z i k))
    (lt : V.valuation (z i-z k) < V.valuation (z i-z j)) :
    V.valuation (w i-w j) < V.valuation (w i-w k) := by
  have up : 0 < V.valuation (u i j) := V.valuation.pos_iff.mpr (by
    intro e
    have h := E.dist i j ij
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
    exact zero_ne_one h)
  have inv : V.valuation (u i j) < V.valuation (u i k) := by
    by_contra! le
    rw [force,force,map_mul,map_mul,map_pow,map_pow] at eq
    exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_left₀ zero_le le 3) lt zero_le (pow_pos up 3)).ne eq.symm
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  rw [← L.work i j ij,← L.work i k ik,map_mul,map_mul,eq] at inv
  exact lt_of_mul_lt_mul_left inv zero_le

lemma triangle_gaps (E : Equations μ c u z w) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e₁ : V.valuation (force u z i j) = V.valuation (force u z i k))
    (e₂ : V.valuation (force u z j i) = V.valuation (force u z j k)) :
    V.valuation (z i-z k) ≤ V.valuation (z i-z j) := by
  by_contra! lt
  have left := reverse_gap E ik ij e₁.symm lt
  have e : V.valuation (z j-z i) < V.valuation (z j-z k) := by
    rw [V.valuation.map_sub_swap (z j) (z i),shift
      (show V.valuation (z j-z i) < V.valuation (z i-z k) by
        rw [V.valuation.map_sub_swap]; exact lt)]
    exact lt
  have right := reverse_gap E jk ij.symm e₂.symm e
  rw [V.valuation.map_sub_swap (w j) (w i)] at right
  have z := V.valuation.map_sub_lt left right
  rw [sub_sub_sub_cancel_right] at z
  exact lt_irrefl _ z

lemma big_double_impossible (E : Equations μ c u z w)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e₁ : V.valuation (force u z i j) = V.valuation (force u z i k))
    (e₂ : V.valuation (force u z j i) = V.valuation (force u z j k))
    (small : V.valuation (z i-z j) < a)
    (far : V.valuation (z i-z k) = a) : False :=
  small.not_ge (far.symm.trans_le (triangle_gaps E ij ik jk e₁ e₂))

end
end Six.Radial
#print axioms Six.Radial.big_double_impossible

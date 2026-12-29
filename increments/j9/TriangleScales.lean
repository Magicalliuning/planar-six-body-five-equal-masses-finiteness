import NetFacts
/-! Metric comparisons for a triangle with signed inverse distances.
If two inverses tie for a largest magnitude and the third is smaller,
one force in each column strictly dominates the other two. -/
namespace Six.Cancellation
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma metric (E : Equations μ c u z w) (V : ValuationSubring K) (ij : i ≠ j) :
    V.valuation (u i j)^2 * V.valuation (z i-z j) * V.valuation (w i-w j) = 1 := by
  rw [mul_assoc,← map_mul,← map_pow,← map_mul,E.dist i j ij,map_one]

lemma inverse_pos (E : Equations μ c u z w) (V : ValuationSubring K) (ij : i ≠ j) :
    0 < V.valuation (u i j) := by
  apply pos_of_ne_zero
  intro zero
  have h := metric E V ij
  rw [zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul] at h
  exact zero_ne_one h

lemma gap_pos (E : Equations μ c u z w) (V : ValuationSubring K) (ij : i ≠ j) :
    0 < V.valuation (z i-z j) := by
  apply pos_of_ne_zero
  intro zero
  have h := metric E V ij
  rw [zero,mul_zero,zero_mul] at h
  exact zero_ne_one h

lemma metric_lt {p q : V.ValueGroup} (ep : p * a = 1) (eq : q * b = 1)
    (lt : p < q) : b < a := by
  have ap : 0 < a := pos_of_ne_zero (by intro h; rw [h,mul_zero] at ep; exact zero_ne_one ep)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ q from zero_le)
  rw [eq]
  exact ep.symm.trans_lt (mul_lt_mul_of_pos_right lt ap)

lemma short_opp (E : Equations μ c u z w) (ij : i ≠ j) (kl : k ≠ l)
    (same : V.valuation (u i j) = V.valuation (u k l))
    (lt : V.valuation (z i-z j) < V.valuation (z k-z l)) :
    V.valuation (w k-w l) < V.valuation (w i-w j) := by
  apply metric_lt (metric E V ij) (metric E V kl)
  rw [same]
  exact mul_lt_mul_of_pos_left lt (pow_pos (inverse_pos E V kl) 2)

lemma uniform_gap_le (E : Equations μ c u z w) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (p : V.valuation (u j k) = V.valuation (u i j))
    (q : V.valuation (u k i) = V.valuation (u i j)) :
    V.valuation (z j-z k) ≤ V.valuation (z i-z j) := by
  by_contra! lt
  have weak := short_opp E ij jk p.symm lt
  have eq : V.valuation (z k-z i) = V.valuation (z j-z k) := by
    rw [V.valuation.map_sub_swap,shift lt]
  have weak' := short_opp E ij ik.symm q.symm (lt.trans_eq eq.symm)
  have d := V.valuation.map_add_lt weak weak'
  rw [sub_add_sub_cancel,V.valuation.map_sub_swap (w j)] at d
  exact lt_irrefl _ d

lemma uniform_gaps (E : Equations μ c u z w) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (p : V.valuation (u j k) = V.valuation (u i j))
    (q : V.valuation (u k i) = V.valuation (u i j)) :
    V.valuation (z j-z k) = V.valuation (z i-z j) ∧
    V.valuation (z k-z i) = V.valuation (z i-z j) := by
  have one := uniform_gap_le E ij jk ik p q
  have two := uniform_gap_le E jk ik.symm ij.symm (q.trans p.symm) p.symm
  have three := uniform_gap_le E ik.symm ij jk.symm q.symm (p.trans q.symm)
  exact ⟨one.antisymm (three.trans two),(two.trans one).antisymm three⟩

def ForceNet (V : ValuationSubring K) (u : Edges) (z : Point) (i j k : I) :=
  Net V (force u z i j) (force u z j k) (force u z k i)
    (peak V (force u z i j) (force u z j k) (force u z k i))

lemma ForceNet.rotate (h : ForceNet V u z i j k) : ForceNet V u z j k i := Net.cycle h

lemma ForceNet.no_short (h : ForceNet V u z i j k) (E : Equations μ c u z w)
    (hv : underC V) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (p : V.valuation (u j k) = V.valuation (u i j))
    (q : V.valuation (u k i) < V.valuation (u i j)) : False := by
  by_cases e : V.valuation (z i-z j) = V.valuation (z j-z k)
  · have eq : V.valuation (w i-w j) = V.valuation (w j-w k) := by
      have t := metric E V jk
      rw [p,← e] at t
      exact mul_left_cancel₀ (mul_pos (pow_pos (inverse_pos E V ij) 2)
        (gap_pos E V ij)).ne' ((metric E V ij).trans t.symm)
    have small : V.valuation (z k-z i) ≤ V.valuation (z i-z j) := by
      rw [V.valuation.map_sub_swap,← sub_add_sub_cancel (z i) (z j) (z k)]
      exact V.valuation.map_add_le le_rfl e.ge
    have big := metric_lt (metric E V ik.symm) (metric E V ij)
      (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (pow_lt_pow_left₀ q zero_le (by decide))
        small zero_le (gap_pos E V ij))
    have clash := V.valuation.map_add_lt big (eq.symm.trans_lt big)
    rw [sub_add_sub_cancel,V.valuation.map_sub_swap (w i)] at clash
    exact lt_irrefl _ clash
  rcases lt_or_gt_of_ne e with lt|gt
  · have gap : V.valuation (z k-z i) = V.valuation (z j-z k) := by
      rw [V.valuation.map_sub_swap,shift lt]
    apply Net.no_lone h.rotate hv
    · rw [force,force,map_mul,map_mul,map_pow,map_pow,p,gap]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ q zero_le (by decide)) (gap_pos E V jk)
    · rw [force,force,map_mul,map_mul,map_pow,map_pow,p]
      exact mul_lt_mul_of_pos_left lt (pow_pos (inverse_pos E V ij) 3)
  · have gap : V.valuation (z k-z i) = V.valuation (z i-z j) := by
      rw [V.valuation.map_sub_swap,shift' gt]
    apply Net.no_lone h hv
    · rw [force,force,map_mul,map_mul,map_pow,map_pow,p]
      exact mul_lt_mul_of_pos_left gt (pow_pos (inverse_pos E V ij) 3)
    · rw [force,force,map_mul,map_mul,map_pow,map_pow,gap]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ q zero_le (by decide)) (gap_pos E V ij)

end
end Six.Cancellation
#print axioms Six.Cancellation.ForceNet.no_short

import FourCorners
/-! A crossing force large enough to interrupt a level sum
produces a large inverse distance and a still larger force in the
opposite column. Both endpoints need a second force at least as large. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

structure Active (V : ValuationSubring K) (u : Edges) (z w : Point)
    (a b : V.ValueGroup) (i j : I) : Prop where
  wi : V.valuation (w i) = b
  cross : b ≤ V.valuation (w i-w j)
  high : a ≤ V.valuation (force u z i j)

lemma fails_quiet : ¬ Quiet V z w u a b ↔ ∃ i j, Active V u z w a b i j := by
  unfold Quiet
  push Not
  exact ⟨fun ⟨i,hi,j,hw,hz⟩ => ⟨i,j,hi,hw,hz⟩,
    fun ⟨i,j,g⟩ => ⟨i,g.wi,j,g.cross,g.high⟩⟩

lemma Active.distinct (X : Active V u z w a b i j) (H : Window μ c u z w V a b) : i ≠ j := by
  intro e
  have h := X.cross
  rw [e,sub_self,map_zero] at h
  exact H.bp.not_ge h

lemma Active.inverse (X : Active V u z w a b i j) (H : Window μ c u z w V a b) :
    a*b ≤ V.valuation (u i j) := by
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  rw [← L.work i j (X.distinct H),map_mul]
  exact mul_le_mul X.high X.cross zero_le zero_le

lemma Active.tiny (X : Active V u z w a b i j) (H : Window μ c u z w V a b) :
    V.valuation (z i-z j) < a := by
  have e := congrArg V.valuation (H.E.dist i j (X.distinct H))
  rw [map_mul,map_mul,map_pow,map_one] at e
  by_contra! ge
  apply H.large.not_ge
  exact (mul_le_mul ge X.cross zero_le zero_le).trans
    ((le_mul_of_one_le_left zero_le (one_le_pow₀ (H.large.le.trans (X.inverse H)))).trans_eq e)

lemma Active.strong (X : Active V u z w a b i j) (H : Window μ c u z w V a b) :
    max (V.valuation (w i)) (V.valuation (w j)) < V.valuation (force u w i j) := by
  have p := H.bp.trans_le X.cross
  have le : V.valuation (w j) ≤ V.valuation (w i-w j) := by
    have t := V.valuation.map_sub_le (X.wi.trans_le X.cross)
      (le_refl (V.valuation (w i-w j)))
    rwa [sub_sub_cancel] at t
  rw [force,map_mul,map_pow]
  exact (max_le (X.wi.trans_le X.cross) le).trans_lt
    (lt_mul_of_one_lt_left p (one_lt_pow₀ (H.large.trans_le (X.inverse H)) (by decide)))

lemma second_force (H : Window μ c u z w V a b) (hi :
    V.valuation (w i) < V.valuation (force u w i j)) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ V.valuation (force u w i j) ≤ V.valuation (force u w i k) := by
  have p := zero_le.trans_lt hi
  let f := fun t => m μ t * force u w i t
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  by_contra! no
  have tail : V.valuation (∑ t ∈ Finset.univ.erase j, f t) <
      V.valuation (force u w i j) := by
    apply smallSum p
    intro t ht
    unfold f
    rw [map_mul,mval H.hv H.hm,one_mul]
    by_cases e : t = i
    · rw [e,show force u w i i = 0 by simp [force],map_zero]; exact p
    exact no t e (Finset.mem_erase.mp ht).1
  have e : f j = w i - ∑ t ∈ Finset.univ.erase j, f t := by
    rw [← L.row i]
    exact eq_sub_of_add_eq (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _))
  have t := V.valuation.map_sub_lt hi tail
  rw [← e] at t
  unfold f at t
  rw [map_mul,mval H.hv H.hm,one_mul] at t
  exact lt_irrefl _ t

theorem Active.neighbors (X : Active V u z w a b i j) (H : Window μ c u z w V a b) :
    (∃ k, k ≠ i ∧ k ≠ j ∧ V.valuation (force u w i j) ≤ V.valuation (force u w i k)) ∧
    (∃ l, l ≠ j ∧ l ≠ i ∧ V.valuation (force u w i j) ≤ V.valuation (force u w j l)) := by
  have e := X.strong H
  refine ⟨second_force H ((le_max_left ..).trans_lt e),?_⟩
  have h := (le_max_right ..).trans_lt e
  rw [← force_flip H.E.swap V i j] at h ⊢
  exact second_force H h

end
end Six.Radial
#print axioms Six.Radial.Active.inverse
#print axioms Six.Radial.Active.neighbors

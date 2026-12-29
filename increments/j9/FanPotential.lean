import ThreeAgainstOne
/-! The potential of a three-label cluster with wide w gaps and
large inverse distances is strictly small. Test against the short
z gaps and use only bounds for the external w forces. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint
variable {d : V.ValueGroup} {x y r s : I}

open Center

lemma work_sum (E : Equations μ c u z w) (T : Finset I) (z₀ : K) :
    sectionEnergy μ u T T = 2 * ∑ i ∈ T, m μ i*(z i-z₀) *
      (∑ j ∈ T, m μ j*force u w i j) := by
  have L : Laws (m μ) w z u := cut_laws E.swap (Equiv.refl _)
  let f (i j) := m μ i*(z i-z₀)*(m μ j*force u w i j)
  have fold : (∑ i ∈ T, m μ i*(z i-z₀)*(∑ j ∈ T, m μ j*force u w i j)) =
      ∑ i ∈ T, ∑ j ∈ T, f i j :=
    Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
  rw [fold,two_mul]
  conv => rhs; rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases ne : i=j
  · subst j; simp [f,Cut.pair,force,E.diag]
  unfold f Cut.pair
  rw [L.flip j i]
  linear_combination -m μ i*m μ j*L.work i j ne

lemma work_bound (H : Window μ c u z w V a b) (T : Finset I) (z₀ : K)
    (sm : ∀ i ∈ T, V.valuation (z i-z₀)*b < 1)
    (net : ∀ i ∈ T, V.valuation (∑ j ∈ T, m μ j*force u w i j) ≤ b) :
    V.valuation (sectionEnergy μ u T T) < 1 := by
  rw [work_sum H.E T z₀,map_mul,val_two H.hv,one_mul]
  apply smallSum one_pos
  intro i hi
  rw [map_mul,map_mul,mval H.hv H.hm,one_mul]
  exact (mul_le_mul_of_nonneg_left (net _ hi) zero_le).trans_lt (sm _ hi)

lemma Fan.inverse_le (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (hx : x ∈ ({i,j,k}:Finset I)) : V.valuation (u r x) ≤ 1 := by
  obtain ⟨s,_,e,_,out⟩ := F.link H G
  by_cases h : x = s
  · exact (h.symm ▸ e).le
  exact (out _ hx h).le

lemma Fan.energy_small (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) : V.valuation (sectionEnergy μ u {i,j,k} {i,j,k}) < 1 := by
  apply work_bound H _ (z i)
  · intro x hx
    by_cases ne : x = i
    · simp [ne]
    obtain ⟨far,gt⟩ := F.vertical x hx i (by simp) (show x ≠ i from ne)
    have e := metric H.E V (show x ≠ i from ne)
    rw [far,mul_assoc] at e
    have pos := mul_pos (gap_pos H.E V (show x ≠ i from ne)) H.bp
    exact (lt_mul_of_one_lt_left pos (one_lt_pow₀ gt (by decide : 2 ≠ 0))).trans_eq e
  · intro x hx
    have mem := F.frame.inside hx
    have h := cut_identity H.E.swap {i,j,k} x
    rw [eq_sub_of_add_eq h]
    apply V.valuation.map_sub_le (G.swap.bound mem)
    apply V.valuation.map_sum_le
    intro t ht
    rw [map_mul,mval H.hv H.hm,one_mul]
    by_cases hs : t ∈ S
    · rw [F.frame.cut,Finset.mem_insert] at hs
      rw [hs.resolve_right (Finset.mem_compl.mp ht),force,map_mul,map_pow,H.E.symm x r]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (F.inverse_le H G hx))).trans
        (V.valuation.map_sub_le (G.swap.bound mem) (G.swap.bound F.frame.mem.2.2.2))
    exact (G.ext _ mem _ hs).2.le

end
end Six.Radial
#print axioms Six.Radial.Fan.energy_small

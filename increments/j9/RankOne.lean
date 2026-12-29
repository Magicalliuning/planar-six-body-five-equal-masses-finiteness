import Stress

/-! The noncollinear case of the two-clique system. A single affine
dependence controls all stress rows. No division by an untested entry. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {D T : I → I → ℂ} {e : ℂ}

lemma Chart.minors (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) (notLine : ¬ OneSlope S m x y D)
    {i j k l : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
    stress S m D i k * stress S m D j l = stress S m D j k * stress S m D i l := by
  let A := stress S m D
  let r := fun p => A i k * A j p - A j k * A i p
  have rel : Relation S x y r := by
    intro a b
    unfold r
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    unfold A
    rw [h.relation hi a b,h.relation hj a b,mul_zero,mul_zero,sub_self]
  have zero : r k = 0 := by unfold r; ring
  exact sub_eq_zero.mp (h.full_support card hm notLine rel hk zero l hl)

lemma Chart.all_entries (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) (notLine : ¬ OneSlope S m x y D)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) : stress S m D i j ≠ 0 := by
  intro zero
  have row := h.full_support card hm notLine (h.relation hi) hj zero
  apply notLine
  refine ⟨0,?_⟩
  intro p hp q hq pq act
  have pi : stress S m D p i = 0 := by rw [stress_symm h.symm]; exact row p hp
  exact (stress_nonzero hm pq act (h.full_support card hm notLine (h.relation hp) hi pi q hq)).elim

def stress_form (S : Finset I) (m : I → ℝ) (x y : I → ℂ) (D : I → I → ℂ)
    (u : I → ℂ) : Prop :=
  (∀ i ∈ S, u i ≠ 0) ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    1 - (total S m : ℂ) * D i j ^ 3 = u i * u j) ∧
  (∑ i ∈ S, (m i : ℂ) * u i) = 0 ∧ (∑ i ∈ S, (m i : ℂ) * u i * x i) = 0 ∧
  (∑ i ∈ S, (m i : ℂ) * u i * y i) = 0

lemma Chart.rank_one (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) (notLine : ¬ OneSlope S m x y D) :
    ∃ u, stress_form S m x y D u := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by rw [card]; decide)
  let A := stress S m D
  have nz {i j} (hi : i ∈ S) (hj : j ∈ S) : A i j ≠ 0 := h.all_entries card hm notLine hi hj
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (A p p) (by decide : 0 < 2)
  have rn : r ≠ 0 := by intro eq; apply nz hp hp; rw [← hr,eq]; norm_num
  have mp (i : I) := Complex.ofReal_ne_zero.mpr (hm i).ne'
  let u : I → ℂ := fun i => A p i / (r * m i)
  have ru (i : I) : r * (m i * u i) = A p i := by
    rw [← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero rn (mp i))]
  have zero (f : I → ℂ) (hh : (∑ i ∈ S, A p i * f i) = 0) :
      (∑ i ∈ S, (m i : ℂ) * u i * f i) = 0 := by
    apply mul_left_cancel₀ rn
    rw [Finset.mul_sum,mul_zero]
    simpa only [← mul_assoc,ru] using
      (show (∑ i ∈ S, r * (m i * u i) * f i) = 0 by simp_rw [ru]; exact hh)
  refine ⟨u,fun i hi => div_ne_zero (nz hp hi) (mul_ne_zero rn (mp i)),?_,?_,
    zero x (stress_equilibrium (h.part x h.xrow) h.symm hp),
    zero y (stress_equilibrium (h.part y h.yrow) h.symm hp)⟩
  · intro i hi j hj ne
    have e : A p p * A i j = A p i * A p j := by
      have H := h.minors card hm notLine hp hi hp hj
      rw [stress_symm h.symm i p] at H
      exact H
    rw [← hr,← ru i,← ru j] at e
    have he : A i j = (m i : ℂ) * m j * (u i * u j) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 rn)
      rw [e]
      ring
    apply mul_left_cancel₀ (mul_ne_zero (mp i) (mp j))
    exact (stress_off ne).symm.trans he
  · have hh : ∑ i ∈ S, A p i * (1 : ℂ) = 0 := by
      unfold A
      rw [stress_apply (fun _ => 1) hp]; simp
    simpa using zero (fun _ => 1) hh

end
end Six
#print axioms Six.Chart.rank_one

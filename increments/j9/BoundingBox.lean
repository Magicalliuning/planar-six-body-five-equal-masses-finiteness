import UnequalCrossing
/-! The selected individual maximum always reaches a global maximum
in at least one column. A corner's force from outside the box is small
in both columns. Two labels inside the box cannot balance each other. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

def box (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :=
  Finset.univ.filter fun i => V.valuation (z i) ≤ a ∧ V.valuation (w i) ≤ b

@[simp] lemma box_mem : i ∈ box V z w a b ↔ V.valuation (z i) ≤ a ∧ V.valuation (w i) ≤ b :=
  by simp [box]

lemma box_swap (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :
    box V w z b a = box V z w a b := by ext; simp [and_comm]

lemma corner_in (hi : i ∈ corners V z w a b) : i ∈ box V z w a b :=
  box_mem.mpr ⟨(corner_iff.mp hi).1.le,(corner_iff.mp hi).2.le⟩

lemma Window.cross_cap (H : Window μ c u z w V a b) (lt : a < V.valuation (z i)) :
    V.valuation (w i) < b := by
  by_contra! ge
  exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt ge zero_le
    (H.bp.trans_le ge)).not_ge (H.bound i)

lemma Window.out_gap (H : Window μ c u z w V a b) (hi : i ∈ corners V z w a b)
    (out : j ∉ box V z w a b) :
    a ≤ V.valuation (z i-z j) ∧ b ≤ V.valuation (w i-w j) := by
  obtain ⟨zi,wi⟩ := corner_iff.mp hi
  by_cases lt : a < V.valuation (z j)
  · rw [V.valuation.map_sub_eq_of_lt_right (zi.trans_lt lt),
      V.valuation.map_sub_eq_of_lt_left ((H.cross_cap lt).trans_eq wi.symm),wi]
    exact ⟨lt.le,le_rfl⟩
  have gt : b < V.valuation (w j) :=
    lt_of_not_ge (fun h => out (box_mem.mpr ⟨le_of_not_gt lt,h⟩))
  rw [V.valuation.map_sub_eq_of_lt_left ((H.swap.cross_cap gt).trans_eq zi.symm),
    V.valuation.map_sub_eq_of_lt_right (wi.trans_lt gt),zi]
  exact ⟨le_rfl,gt.le⟩

lemma Window.external (H : Window μ c u z w V a b) (hi : i ∈ corners V z w a b)
    (out : j ∉ box V z w a b) : V.valuation (force u z i j) < a := by
  have e := H.out_gap hi out
  apply (H.far_force e.1 e.2).trans
  apply lt_of_mul_lt_mul_right _ H.bp.le
  rw [inv_mul_cancel₀ H.bp.ne']
  exact H.large

lemma Window.in_box (H : Window μ c u z w V a b) (hi : i ∈ corners V z w a b) :
    ∃ j ∈ box V z w a b, i ≠ j ∧ a ≤ V.valuation (force u z i j) := by
  by_contra! weak
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  have low : V.valuation (z i) < a := by
    rw [← L.row i]
    apply smallSum H.ap
    intro j _
    rw [map_mul,mval H.hv H.hm,one_mul]
    by_cases ij : i = j
    · simpa [ij,force] using H.ap
    by_cases mem : j ∈ box V z w a b
    · exact weak j mem ij
    exact H.external hi mem
  exact low.ne (corner_iff.mp hi).1

lemma Window.lone (H : Window μ c u z w V a b) (hi : i ∈ corners V z w a b)
    (ij : i ≠ j) (both : box V z w a b = {i,j}) :
    V.valuation (force u z i j) = a := by
  have p : Solo V u z a i j := fun k ki kj =>
    H.external hi (by simp [both,ki,kj])
  have lt := p.error H.E H.hm H.hv H.ap ij
  have e := (corner_iff.mp hi).1
  have s := V.valuation.map_sub_eq_of_lt_left (lt.trans_eq e.symm)
  rwa [sub_sub_cancel,map_mul,mval H.hv H.hm,one_mul,e] at s

lemma Window.lone_gap (H : Window μ c u z w V a b) (hi : i ∈ corners V z w a b)
    (ij : i ≠ j) (both : box V z w a b = {i,j}) :
    V.valuation (z i-z j) < a := by
  have f := H.lone hi ij both
  have g := H.swap.lone (i := i) (by rwa [corners_swap V z w]) ij (by rwa [box_swap])
  have e := congrArg V.valuation (Triangle.product H.E ij)
  rw [map_mul,map_pow,f,g] at e
  have big := (one_lt_pow_iff_of_nonneg zero_le (by decide : 4 ≠ 0)).mp
    (H.large.trans_eq e)
  rw [force,map_mul,map_pow] at f
  have pos := gap_pos H.E V ij
  exact (lt_mul_of_one_lt_left pos (one_lt_pow₀ big (by decide : 3 ≠ 0))).trans_eq f

theorem Window.box_three (H : Window μ c u z w V a b) : 3 ≤ (box V z w a b).card := by
  obtain ⟨i,hi⟩ := H.corner
  obtain ⟨j,hj,ij,_⟩ := H.in_box hi
  by_contra! small
  have sub : ({i,j} : Finset I) ⊆ box V z w a b := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨corner_in hi,hj⟩
  have both : box V z w a b = {i,j} :=
    (Finset.eq_of_subset_of_card_le sub (by rw [show ({i,j}:Finset I).card = 2 by simp [ij]]; omega)).symm
  have zclose := H.lone_gap hi ij both
  have wclose := H.swap.lone_gap (i := i) (by rwa [corners_swap V z w]) ij (by rwa [box_swap])
  rw [V.valuation.map_sub_swap] at zclose wclose
  have top : j ∈ corners V z w a b := corner_iff.mpr
    ⟨fibre_value (corner_iff.mp hi).1 (fibre_iff.mpr zclose),
     fibre_value (corner_iff.mp hi).2 (fibre_iff.mpr wclose)⟩
  have e : Solo V u z a i j := fun k ki kj => H.external hi (by simp [both,ki,kj])
  have f : Solo V u z a j i := fun k kj ki => H.external top (by simp [both,ki,kj])
  have r := e.error H.E H.hm H.hv H.ap ij
  have s := f.error H.E H.hm H.hv H.ap ij.symm
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  rw [L.flip j i] at s
  have bad : V.valuation ((m μ i+m μ j)*z i) < a := by
    convert V.valuation.map_sub_lt
      (V.valuation.map_add_lt (scale_small H.hv (mass μ i) r) (scale_small H.hv (mass μ j) s))
        (scale_small H.hv (mass μ j) zclose) using 2
    simp only [Center.real_mass]
    ring
  have unit := mass_unit (S := {i,j}) H.hm H.hv (by simp)
  rw [Finset.sum_pair ij] at unit
  rw [map_mul,unit,one_mul,(corner_iff.mp hi).1] at bad
  exact lt_irrefl _ bad

end
end Six.Radial
#print axioms Six.Radial.Window.box_three

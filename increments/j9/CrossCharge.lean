import Attach
/-! Across the two three-label rows only three opposite-column
links can contribute. Their inverse cubes are controlled by differencing
two endpoint equations. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {x y : I} {r : ℝ}

lemma Axis.close_z (A : Axis V z w a b x y) : fibre V z a x = {x,y} := by
  ext t
  rw [fibre_iff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro lt
    have sm : V.valuation (z t) < a := by
      simpa only [sub_add_cancel] using V.valuation.map_add_lt lt A.zx
    have h : t ∈ (corners V z w a b)ᶜ :=
      Finset.mem_compl.mpr fun e => sm.ne (corner_iff.mp e).1
    rwa [A.out,Finset.mem_insert,Finset.mem_singleton] at h
  · rintro (rfl|rfl)
    · exact V.valuation.map_sub_lt A.zx A.zx
    · exact V.valuation.map_sub_lt A.zy A.zx

lemma Axis.excludes (A : Axis V z w a b x y) (hi : i ∈ corners V z w a b) :
    Free V w z b a i := by
  intro t ht
  rw [corners_swap V z w] at ht
  have h := Finset.mem_compl.mpr ht
  rw [A.out,Finset.mem_insert,Finset.mem_singleton] at h
  have sm : V.valuation (z t) < a := h.elim (fun e => e.symm ▸ A.zx) (fun e => e.symm ▸ A.zy)
  have e := (corner_iff.mp hi).1
  rw [V.valuation.map_sub_eq_of_lt_left (sm.trans_eq e.symm),e]

lemma Axis.single (A : Axis V z w a b x y) (H : Window μ c u z w V a b)
    (Q : Quiet V w z u b a) : Solo V u w b x y := by
  intro t tx ty
  have ht : t ∈ corners V z w a b := Finset.notMem_compl.mp (by simp [A.out,tx,ty])
  rw [force_flip H.E.swap V t x]
  exact Q t (corner_iff.mp ht).1 x (A.excludes ht x (by rw [corners_swap]; exact A.outer))

lemma Axis.price (A : Axis V z w a b x y) (H : Window μ c u z w V a b)
    (Q : Quiet V w z u b a) (ns : (5:I) ∉ corners V z w a b)
    (rp : 0 < r) (rc : r^3 = 1+μ) :
    Estimate V (Cut.pair (m μ) u x y) (μ*r⁻¹) := by
  have e := solo_cube H.E.swap H.hm H.hv H.bp A.gap (A.single H Q) (A.flip.single H Q)
  obtain ⟨sm,mp⟩ := exterior_masses (μ := μ) A.out A.ne ns
  rw [sm] at e
  rw [Cut.pair,← real_mass,← real_mass,← map_mul,mp]
  exact (cube_bound H.hv rp rc e).scale H.hv H.hm.le

lemma transversal_bound (H : Window μ c u z w V a b) (rp : 0 ≤ r)
    (match' : fibre V z a i = {i,j}) (price : Estimate V (Cut.pair (m μ) u i j) r)
    (far : ∀ t ∈ S, b ≤ V.valuation (w i-w t)) :
    Estimate V (∑ t ∈ S, Cut.pair (m μ) u i t) r := by
  let f (t : I) := if t = j then r else 0
  have le : ∑ t ∈ S, f t ≤ r := by
    simp [f]
    split <;> simp [rp]
  apply Estimate.mono _ le
  apply Estimate.sum
  intro t ht
  by_cases e : t = j
  · subst t; simpa [f] using price
  rw [show f t = 0 from if_neg e]
  by_cases ti : t = i
  · subst t; exact Estimate.small (by simp [Cut.pair,H.E.diag])
  exact pair_free H (outside_gap match' ti e) (far t ht)

lemma Axis.across (A : Axis V z w a b x y) (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (Q : Quiet V w z u b a) (n : (corners V z w a b).card = 4)
    (ns : (5:I) ∉ corners V z w a b) (hi : i ∈ corners V z w a b)
    (far : ∀ t ∈ S, b ≤ V.valuation (w i-w t)) :
    Estimate V (∑ t ∈ S, Cut.pair (m μ) u i t) 1 := by
  obtain ⟨_,_,_,f,p⟩ := free_link H.swap D C Q (by rwa [corners_swap V z w])
    (by rwa [corners_swap V z w]) (i := i) (by rwa [corners_swap V z w]) (A.excludes hi)
  exact transversal_bound H zero_le_one f p far

end
end Six.Radial
#print axioms Six.Radial.Axis.across
#print axioms Six.Radial.Axis.price

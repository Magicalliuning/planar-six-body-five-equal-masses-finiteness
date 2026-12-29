import OuterRadius
/-! Remove the centre from the two force rows. Its inverse distances
are positive real constants from the physical representative. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

def invCube (q : Config) (i : I) : ℝ := (‖q i‖⁻¹)^3
def coeff (μ : ℝ) (q : Config) (o i : I) : ℝ := 1 - mass μ o * invCube q i
def realK : ℝ →+* K := constC.comp Complex.ofRealHom

lemma const_val (hv : underC V) {r : ℝ} (hr : r ≠ 0) : V.valuation (realK r) = 1 :=
  const_unit hv _ (Complex.ofReal_ne_zero.mpr hr)

lemma real_mass (μ : ℝ) (i : I) : realK (mass μ i) = m μ i := rfl

structure Centered (μ : ℝ) (q : Config) (o : I) (z w : Point) (u : Edges) : Prop where
  hm : 0 < μ
  phys : UnitForce μ q
  E : Equations μ (inertia μ q) u z w
  rad : radii q z w
  origin : q o = 0
  left : z o = 0
  right : w o = 0
  central : ∀ i, u i o = realK ‖q i‖⁻¹

lemma of_point (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (rad : radii q z w) (ho : q o = 0) : Centered μ q o z w u := by
  have zo := (center_iff F.trace rad o).mpr ho
  have wo := (F.trace.1 o).mp zo
  refine ⟨hm,F.physical,F.eqs,rad,ho,zo,wo,?_⟩
  intro i
  by_cases ne : i = o
  · subst i; rw [ho,norm_zero,inv_zero,map_zero,F.eqs.diag]
  have d := F.eqs.dist i o ne
  rw [zo,wo,sub_zero,sub_zero,rad] at d
  have f : Fixed (u i o) := fix_square (by
    rw [← inv_eq_of_mul_eq_one_left d]
    exact fix_inv ⟨_,rfl⟩)
  obtain ⟨a,ha⟩ := f
  have eq := F.trace.2.2.1 i o a ha
  rw [ho,zero_sub,norm_neg] at eq
  rw [ha,← eq]
  rfl

lemma Centered.swap (D : Centered μ q o z w u) : Centered μ q o w z u :=
  ⟨D.hm,D.phys,D.E.swap,fun i => by rw [mul_comm,D.rad],D.origin,D.right,D.left,D.central⟩

lemma Centered.away (D : Centered μ q o z w u) (hi : i ≠ o) : 0 < ‖q i‖ :=
  norm_pos_iff.mpr fun h => hi (D.phys.1 (h.trans D.origin.symm))

lemma Centered.unit (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o) :
    V.valuation (z i) * V.valuation (w i) = 1 := by
  rw [← map_mul,D.rad]
  exact const_val hv (pow_pos (D.away hi) 2).ne'

lemma Centered.pos (D : Centered μ q o z w u) (hv : underC V) (hi : i ≠ o) :
    0 < V.valuation (z i) := by
  apply pos_of_ne_zero
  intro e
  have h := D.unit hv hi
  rw [e,zero_mul] at h
  exact zero_ne_one h

lemma Centered.rev (D : Centered μ q o z w u) (hv : underC V) (i : I) :
    V.valuation (w i) = (V.valuation (z i))⁻¹ := by
  by_cases h : i = o
  · rw [h,D.left,D.right,map_zero,inv_zero]
  exact (inv_eq_of_mul_eq_one_right (D.unit hv h)).symm

lemma Centered.nonzero (D : Centered μ q o z w u) (hi : i ≠ o) : z i ≠ 0 := by
  intro h
  have e := D.rad i
  rw [h,zero_mul] at e
  exact (map_ne_zero constC).mpr (Complex.ofReal_ne_zero.mpr (pow_pos (D.away hi) 2).ne') e.symm

lemma Centered.central_sum (D : Centered μ q o z w u) :
    ∑ i, m μ i * realK (invCube q i) * z i = 0 := by
  have h := D.E.left.2 o
  rw [D.left] at h
  simp_rw [D.E.symm o,D.central,zero_sub,mul_neg,Finset.sum_neg_distrib,neg_eq_zero] at h
  simp_rw [invCube,map_pow]
  exact h

lemma Centered.off_row (D : Centered μ q o z w u) (i : I) :
    ∑ j ∈ Finset.univ.erase o, m μ j * force u z i j = realK (coeff μ q o i) * z i := by
  have L : Laws (m μ) z w u := cut_laws D.E (Equiv.refl _)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ o),L.row,force,D.left,sub_zero,D.central,
    coeff,invCube,map_sub,map_one,map_mul,map_pow,real_mass]
  ring

end
end Six.Center
#print axioms Six.Center.Centered.off_row

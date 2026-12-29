import RadiusTrace
/-! Split by squared radii as in Theorem B of V. Jandhyala,
https://zenodo.org/records/25688389 . We use the complex ultrapower and
all valuation subrings containing the constants. No curve-selection theorem
or assumption of rank one is needed for the reduction. -/
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}

def radii (q : Config) (z w : Point) : Prop :=
  ∀ i, z i * w i = constC ((‖q i‖ ^ 2 : ℝ) : ℂ)

lemma radii_of_fixed (h : evals q z w u) {i} (e : Fixed (z i * w i)) :
    z i * w i = constC ((‖q i‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨r,hr⟩ := e
  rw [h.2.1 i r hr,hr]

lemma center_iff (h : evals q z w u) (r : radii q z w) (i) :
    z i = 0 ↔ q i = 0 := by
  have H := r i
  constructor
  · intro he
    rw [he,zero_mul] at H
    have p : ((‖q i‖ ^ 2 : ℝ) : ℂ) = 0 := constC.injective (H.symm.trans (map_zero constC).symm)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp p))
  · intro he
    simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0),Complex.ofReal_zero,map_zero] at H
    exact (mul_eq_zero.mp H).elim id (h.1 i).mpr

lemma radii.units (r : radii q z w) (hv : underC V) (i : I) :
    V.valuation (z i) * V.valuation (w i) ≤ 1 := by
  rw [← map_mul,r i]
  exact (V.valuation_le_one_iff _).mpr (hv _)

lemma angle_pole (tr : evals q z w u) (r : radii q z w)
    (hv : underC V) (bad : Bad V (sep z w)) :
    ∃ i j, q i ≠ 0 ∧ q j ≠ 0 ∧ V.valuation (z i) < V.valuation (z j) := by
  by_contra! h
  have cross (i j : I) : V.valuation (z i) * V.valuation (w j) ≤ 1 := by
    by_cases hi : q i = 0
    · rw [(center_iff tr r i).mpr hi,map_zero,zero_mul]; exact zero_le
    by_cases hj : q j = 0
    · rw [(tr.1 j).mp ((center_iff tr r j).mpr hj),map_zero,mul_zero]; exact zero_le
    exact (mul_le_mul_of_nonneg_right (h j i hj hi) zero_le).trans (r.units hv j)
  obtain ⟨e,he⟩ := bad.2
  apply he
  apply prod_mem
  intro f _
  rw [← V.valuation_le_one_iff,sep,map_mul]
  apply (mul_le_mul (V.valuation.map_sub ..) (V.valuation.map_sub ..) zero_le zero_le).trans
  rcases le_total (V.valuation (z f.val.1)) (V.valuation (z f.val.2)) with a|a <;>
    rcases le_total (V.valuation (w f.val.1)) (V.valuation (w f.val.2)) with d|d
  · rw [max_eq_right a,max_eq_right d]; exact cross _ _
  · rw [max_eq_right a,max_eq_left d]; exact cross _ _
  · rw [max_eq_left a,max_eq_right d]; exact cross _ _
  · rw [max_eq_left a,max_eq_left d]; exact cross _ _

/-- The special radius is tested first. If it has no pole at any
valuation, its value can be taken from the same physical configuration. -/
lemma choose_radius (tr : evals q z w u) (h : ¬radii q z w) :
    ∃ V : ValuationSubring K, underC V ∧ (∃ i, z i * w i ∉ V) ∧
      (z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  by_cases e : Fixed (z 5 * w 5)
  · have nf : ¬ ∀ i, Fixed (z i * w i) := fun l => h (fun i => radii_of_fixed tr (l i))
    obtain ⟨i,hi⟩ := not_forall.mp nf
    obtain ⟨v,hv,p⟩ := exists_place (x := z i * w i) (fun t eq => hi ⟨t,eq⟩)
    exact ⟨v,hv,⟨i,p⟩,.inr (radii_of_fixed tr e)⟩
  · obtain ⟨v,hv,p⟩ := exists_place (x := z 5 * w 5) (fun t eq => e ⟨t,eq⟩)
    exact ⟨v,hv,⟨5,p⟩,.inl p⟩

/-- The valuation may change when a pole of an individual squared
radius is selected. The previous seven-product pole is not assumed there. -/
def RadialCase (q : Config) (z w : Point) (u : Edges) : Prop :=
  ∃ V : ValuationSubring K, underC V ∧ (∃ i, z i * w i ∉ V) ∧
    (z 5 * w 5 ∉ V ∨ z 5 * w 5 = constC ((‖q 5‖ ^ 2 : ℝ) : ℂ)) ∧
    ¬ Covered V z w u ∧ ¬ Covered V w z u

def AngularCase (q : Config) (z w : Point) : Prop :=
  radii q z w ∧ ∃ V : ValuationSubring K, underC V ∧ Bad V (sep z w) ∧
    ∃ i j, q i ≠ 0 ∧ q j ≠ 0 ∧ V.valuation (z i) < V.valuation (z j)

structure FamilyPoint (μ : ℝ) (q : Config) (z w : Point) (u : Edges) : Prop where
  physical : UnitForce μ q
  eqs : Equations μ (inertia μ q) u z w
  trace : evals q z w u
  positive : 0 < inertia μ q
  lower : (5 * (2 + μ)) ^ 3 < (5 + μ) * inertia μ q ^ 3
  upper : EnergyCap μ (inertia μ q)

theorem radius_split (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, FamilyPoint μ q z w u ∧ (RadialCase q z w u ∨ AngularCase q z w) := by
  classical
  obtain ⟨q,Z,W,D,v,hq,E,tr,hv,bad⟩ := radial_source hm hi
  refine ⟨q,Z,W,D,⟨hq,E,tr,inertia_pos hm hq.1,energy_cube hm hq,
    fun _ ha hs => physical_upper hm hq ha hs⟩,?_⟩
  by_cases hr : radii q Z W
  · exact .inr ⟨hr,v,hv,bad,angle_pole tr hr hv bad⟩
  obtain ⟨V,hV,⟨i,p⟩,special⟩ := choose_radius tr hr
  exact .inl ⟨V,hV,⟨i,p⟩,special,radius_no_cover E hm hV p⟩

theorem sufficient_radii
    (radial : ∀ μ : ℝ, 0 < μ → ∀ q z w u, FamilyPoint μ q z w u → ¬ RadialCase q z w u)
    (angles : ∀ μ : ℝ, 0 < μ → ∀ q z w u, FamilyPoint μ q z w u → ¬ AngularCase q z w) :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  intro μ hm
  by_contra hi
  obtain ⟨q,Z,W,D,F,h⟩ := radius_split hm hi
  exact h.elim (radial μ hm q Z W D F) (angles μ hm q Z W D F)

end
end Six
#print axioms Six.radius_split
#print axioms Six.sufficient_radii

import RadiusSplit
/-! Preserve the sign implication at the original ultrapower point.
No analogous implication is claimed in arbitrary residue fields. -/
namespace Six
open Cut Filter
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def PhysicalSigns (u : Edges) : Prop :=
  ∀ i j k l, u i j ^ 2 = u k l ^ 2 → u i j = u k l

lemma invdist_signs (q : ℕ → Config) : PhysicalSigns (invdist q) := by
  intro i j k l eq
  let f := fun (i j : I) (n : ℕ) => ‖q n j - q n i‖⁻¹
  have he : seqR (fun n => f i j n ^ 2) = seqR (fun n => f k l n ^ 2) := by
    change seqR (f i j ^ 2) = seqR (f k l ^ 2)
    rw [map_pow,map_pow]
    exact eq
  have ev : ∀ᶠ n in U, ((f i j n ^ 2 : ℝ) : ℂ) = ((f k l n ^ 2 : ℝ) : ℂ) :=
    (Germ.coe_eq (f := fun n => ((f i j n ^ 2 : ℝ) : ℂ))
      (g := fun n => ((f k l n ^ 2 : ℝ) : ℂ))).mp he
  apply (Germ.coe_eq (f := fun n => (f i j n : ℂ)) (g := fun n => (f k l n : ℂ))).mpr
  exact ev.mono fun n h => congrArg Complex.ofReal
    ((sq_eq_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))).mp
      (Complex.ofReal_injective h))

theorem signed_radius_split {μ : ℝ} (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, FamilyPoint μ q z w u ∧ PhysicalSigns u ∧
      (RadialCase q z w u ∨ AngularCase q z w) := by
  classical
  obtain ⟨d,V,hD,hV,hb⟩ := (pole_iff hm).mp hi
  choose q hq he using hD
  let f := fun n => potential μ (squaredDistanceVector (q n))
  obtain ⟨a,ha⟩ := finite_constantR (energy_finite hm) (f := f)
    (fun n => ⟨_, ⟨q n,hq n,rfl⟩, rfl⟩)
  obtain ⟨n,hn,tr⟩ := ((seqC_const_iff (f := fun n => (f n : ℂ)) |>.mp ha).and
    (physical_trace q)).exists
  have H : seqR f = constC (inertia μ (q n)) := by
    rw [ha, ← hn]
    simp only [f, virial (hq n).2.2, one_mul]
  have E := produce_equations hq _ H
  refine ⟨q n,_,_,_,⟨hq n,E,tr,inertia_pos hm (hq n).1,energy_cube hm (hq n),
    fun _ hp hs => physical_upper hm (hq n) hp hs⟩,invdist_signs q,?_⟩
  let Z := lifts q Complex.I
  let W := lifts q (-Complex.I)
  by_cases hr : radii (q n) Z W
  · have e : sep Z W = lifted d := by
      funext i
      unfold Z W
      rw [sep,lift_sep,lifted]
      congr 1
      funext k
      rw [he k]
      rfl
    rw [← e] at hb
    exact .inr ⟨hr,V,hV,hb,angle_pole tr hr hV hb⟩
  obtain ⟨v,hv,⟨i,p⟩,special⟩ := choose_radius tr hr
  exact .inl ⟨v,hv,⟨i,p⟩,special,radius_no_cover E hm hv p⟩

end
end Six
#print axioms Six.signed_radius_split

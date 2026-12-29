import RadiusPole

/-! Transport constants back to a *single* real representative, including
all reciprocal-distance signs and angular ratios that are constant. -/
namespace Six
open Cut Filter
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def evals (q : Config) (z w : Point) (u : Edges) : Prop :=
  (∀ i, z i = 0 ↔ w i = 0) ∧
  (∀ i r, z i * w i = constC r → (‖q i‖^2 : ℝ) = r) ∧
  (∀ i j r, u i j = constC r → ((‖q j - q i‖⁻¹ : ℝ) : ℂ) = r) ∧
  (∀ i j r, z i / z j = constC r →
    planar Complex.I (q i) / planar Complex.I (q j) = r) ∧
  (∀ i j r, w i / w j = constC r →
    planar (-Complex.I) (q i) / planar (-Complex.I) (q j) = r)

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}

lemma simultaneous {ι : Type} [Finite ι] (g : ι → ℕ → ℂ) :
    ∀ᶠ n in U, ∀ i r, seqC (g i) = constC r → g i n = r := by
  apply eventually_all.mpr
  intro i
  by_cases e : Fixed (seqC (g i))
  · obtain ⟨a,ha⟩ := e
    exact (seqC_const_iff.mp ha).mono fun _ hn r hr =>
      hn.trans (constC.injective (ha.symm.trans hr))
  · exact Eventually.of_forall fun n r hr => (e ⟨r,hr⟩).elim

lemma simultaneous_pair {ι : Type} [Finite ι] (g : ι → ι → ℕ → ℂ) :
    ∀ᶠ n in U, ∀ i j r, seqC (g i j) = constC r → g i j n = r := by
  exact (simultaneous (Function.uncurry g)).mono fun n h i j => h (i,j)

lemma planar_zero (x : Vec2) (a : ℂ) (h : a = Complex.I ∨ a = -Complex.I) :
    planar a x = 0 ↔ x = 0 := by
  constructor
  · intro e
    have t := planar_mul x
    have E : (0 : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rcases h with rfl|rfl
      · rwa [e,zero_mul] at t
      · rwa [e,mul_zero] at t
    have H : ‖x‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp E.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp H)
  · intro e
    rw [e,map_zero]

lemma physical_trace (q : ℕ → Config) :
    ∀ᶠ n in U, evals (q n) (lifts q Complex.I) (lifts q (-Complex.I)) (invdist q) := by
  have rad := simultaneous (fun (i : I) n => ((‖q n i‖ ^ 2 : ℝ) : ℂ))
  have inv := simultaneous_pair (fun (i j : I) n => ((‖q n j-q n i‖⁻¹ : ℝ) : ℂ))
  have ang (a : ℂ) := simultaneous_pair
    (fun (i j : I) n => planar a (q n i)/planar a (q n j))
  have eq (i : I) : lifts q Complex.I i * lifts q (-Complex.I) i =
      seqC (fun n => ((‖q n i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [lifts,lifts,← map_mul]
    congr 1
    funext n
    exact planar_mul _
  have zero (i : I) (a : ℂ) (ha : a = Complex.I ∨ a = -Complex.I) :
      lifts q a i = 0 ↔ ∀ᶠ n in U, q n i = 0 := by
    change seqC (fun n => planar a (q n i)) = constC 0 ↔ _
    rw [seqC_const_iff]
    simp only [planar_zero _ _ ha]
  filter_upwards [rad, inv, ang Complex.I, ang (-Complex.I)] with n h₀ h₁ h₂ h₃
  refine ⟨fun i => (zero i _ (.inl rfl)).trans (zero i _ (.inr rfl)).symm,
    fun i r h => h₀ i r ((eq i).symm.trans h),?_,?_,?_⟩
  · exact h₁
  · exact h₂
  · exact h₃

/-- Every infinite physical family yields a complex point with a genuine
distance pole at some valuation. Its constants specialize simultaneously. -/
theorem radial_source (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ (q : Config) (z w : Point) (u : Edges) (V : ValuationSubring K),
      UnitForce μ q ∧ Equations μ (inertia μ q) u z w ∧ evals q z w u ∧
      underC V ∧ Bad V (sep z w) := by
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
  refine ⟨_,_,_,_,V,hq n,produce_equations hq _ H,tr,hV,?_⟩
  have E : sep (lifts q Complex.I) (lifts q (-Complex.I)) = lifted d := by
    funext e
    rw [sep,lift_sep,lifted]
    congr 1
    funext j
    rw [he j]
    rfl
  rw [E]
  exact hb

end
end Six
#print axioms Six.radial_source

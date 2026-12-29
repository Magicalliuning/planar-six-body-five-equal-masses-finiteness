import HubFixed
/-! Transport a prescribed family in the platform normalization to the
force normalization. Its common scale in the ultrapower is a nonzero
constant, by the finite angular-speed theorem. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

def forceScale (μ : ℝ) (q : Config) := potential μ (squaredDistanceVector q) ^ ((3:ℝ)⁻¹)

def asForce (μ : ℝ) (q : Config) : Config := dil (forceScale μ q) q

lemma asForce_spec (h : IsCentralConfig μ q) :
    UnitForce μ (asForce μ q) ∧ 0 < forceScale μ q ∧
    inertia μ (asForce μ q) = forceScale μ q ^ 2 := by
  obtain ⟨hi,cm,moi,a,ap,h⟩ := h
  have hi1 : inertia μ q = 1 := moi
  have hb : Bal μ (a^2) q := erase_iff.mpr h
  have hv : potential μ (squaredDistanceVector q) = a^2 := by
    rw [virial hb,hi1,mul_one]
  have rp : 0 < forceScale μ q := by
    rw [forceScale,hv]
    exact Real.rpow_pos_of_pos (pow_pos ap _) _
  have cube : forceScale μ q ^ 3 = a^2 := by
    rw [forceScale,hv]
    simpa using Real.rpow_inv_natCast_pow (sq_nonneg a) (by decide : (3:ℕ) ≠ 0)
  have h' := scale_bal rp hb
  rw [cube,div_self (pow_pos ap _).ne'] at h'
  exact ⟨⟨scale_inj rp hi,scale_center _ cm,h'⟩,rp,by rw [asForce,scale_inertia rp,hi1,mul_one]⟩

def normal (μ : ℝ) (Q : ℕ → Config) := fun n => asForce μ (Q n)

variable {Q : ℕ → Config}

lemma normalized_sequence (hm : 0 < μ) (h : ∀ n, IsCentralConfig μ (Q n)) :
    ∃ q, FamilyPoint μ q (lifts (normal μ Q) Complex.I)
      (lifts (normal μ Q) (-Complex.I)) (invdist (normal μ Q)) ∧
      seqR (fun n => forceScale μ (Q n)^2) = constC (inertia μ q) := by
  let A := normal μ Q
  have hA (n) : UnitForce μ (A n) := (asForce_spec (h n)).1
  let f := fun n => potential μ (squaredDistanceVector (A n))
  obtain ⟨a,ha⟩ := finite_constantR (energy_finite hm) (f := f)
    (fun n => ⟨_, ⟨A n,hA n,rfl⟩, rfl⟩)
  obtain ⟨n,hn,tr⟩ := ((seqC_const_iff (f := fun n => (f n : ℂ)) |>.mp ha).and
    (physical_trace A)).exists
  have H : seqR f = constC (inertia μ (A n)) := by
    rw [ha, ← hn]
    simp only [f, virial (hA n).2.2, one_mul]
  refine ⟨A n,⟨hA n,produce_equations hA _ H,tr,inertia_pos hm (hA n).1,
    energy_cube hm (hA n),fun _ hp hs => physical_upper hm (hA n) hp hs⟩,?_⟩
  have eq : (fun n => forceScale μ (Q n)^2) = f := by
    funext l
    unfold f
    rw [virial (hA l).2.2,one_mul]
    exact (asForce_spec (h l)).2.2.symm
  rwa [eq]

lemma norm_lift (h : ∀ n, IsCentralConfig μ (Q n)) (i : I) :
    lifts (normal μ Q) Complex.I i * lifts (normal μ Q) (-Complex.I) i =
      seqR (fun n => forceScale μ (Q n)^2) * seqR (fun n => ‖Q n i‖^2) := by
  rw [lifts,lifts,← map_mul,← map_mul,seqR_as_C]
  congr 1
  funext n
  rw [Pi.mul_apply,planar_mul,normal,asForce,dil,norm_smul,Real.norm_eq_abs,
    abs_of_pos (asForce_spec (h n)).2.1,mul_pow]
  rfl

lemma dist_lift (h : ∀ n, IsCentralConfig μ (Q n)) (i j : I) :
    (lifts (normal μ Q) Complex.I i - lifts (normal μ Q) Complex.I j) *
      (lifts (normal μ Q) (-Complex.I) i - lifts (normal μ Q) (-Complex.I) j) =
      seqR (fun n => forceScale μ (Q n)^2) * seqR (fun n => ‖Q n i-Q n j‖^2) := by
  rw [lift_sep,← map_mul]
  congr 1
  funext n
  rw [normal,asForce,dil,dil,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (asForce_spec (h n)).2.1,mul_pow]
  rfl

end
end Six
#print axioms Six.normalized_sequence

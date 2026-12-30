import LinearReduction
import Representatives
/-! Exact GL-orbit test for any subfamily at fixed positive mass.
The pointwise implication from a real linear equivalence to equality of
all distances is @jobiweiss's theorem in PR 394841. We add the reverse
map, including degenerate affine spans, and the restricted equivalence. -/
namespace Six.Format
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ : ℝ} {p q : Config}

def transform (a t : ℂ) : Vec2 →ₗ[ℝ] Vec2 where
  toFun x := decode (a * planar t x)
  map_add' x y := by rw [map_add,mul_add,map_add]
  map_smul' r x := by
    change decode (a*planar t (r • x)) = r • decode (a*planar t x)
    rw [map_smul,← map_smul decode]
    simp only [Complex.real_smul]
    rw [mul_left_comm]

lemma transform_injective {a t : ℂ} (ha : a ≠ 0) (ht : t = Complex.I ∨ t = -Complex.I) :
    Function.Injective (transform a t) := by
  intro x y e
  have h : transform a t (x-y) = 0 := by rw [map_sub,e,sub_self]
  change decode (a*planar t (x-y)) = 0 at h
  have eq := congrArg (planar Complex.I) h
  rw [encode_decode,map_zero] at eq
  have zero := (mul_eq_zero.mp eq).resolve_left ha
  have hxy := planar_mul (x-y)
  have prod : planar Complex.I (x-y) * planar (-Complex.I) (x-y) = 0 := by
    rcases ht with rfl | rfl
    · exact mul_eq_zero.mpr (.inl zero)
    · exact mul_eq_zero.mpr (.inr zero)
  rw [prod] at hxy
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hxy.symm)))

lemma centered_translation (hm : 0 < μ) (hp : IsCentralConfig μ p) (hq : IsCentralConfig μ q)
    (B : Vec2 →ₗ[ℝ] Vec2) (v : Vec2) (e : ∀ i, q i = B (p i) + v) : v = 0 := by
  have eq := hq.2.1
  simp_rw [e,smul_add,← map_smul] at eq
  rw [Finset.sum_add_distrib,← map_sum,hp.2.1,map_zero,zero_add,← Finset.sum_smul,sum_mass] at eq
  exact (smul_eq_zero.mp eq).resolve_left (by positivity)

lemma linear_of_affine (hm : 0 < μ) (hp : IsCentralConfig μ p) (hq : IsCentralConfig μ q)
    {a b t : ℂ} (ha : a ≠ 0) (ht : t = Complex.I ∨ t = -Complex.I)
    (aff : ∀ i, encode q i = a*planar t (p i)+b) :
    ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (p i) = q i := by
  have inj := transform_injective ha ht
  have e (i : Fin 6) : q i = transform a t (p i) + decode b := by
    apply coord_injective
    change planar Complex.I (q i) = planar Complex.I (decode (a*planar t (p i))+decode b)
    rw [map_add,encode_decode,encode_decode]
    exact aff i
  have zero := centered_translation hm hp hq _ _ e
  refine ⟨LinearEquiv.ofBijective (transform a t)
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,?_⟩
  intro i
  change transform a t (p i) = q i
  rw [e,zero,add_zero]

theorem linear_iff (hm : 0 < μ) (hp : IsCentralConfig μ p) (hq : IsCentralConfig μ q) :
    (∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (p i) = q i) ↔
      squaredDistanceVector p = squaredDistanceVector q := by
  constructor
  · rintro ⟨A,h⟩
    exact OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.rigid hm hp hq A h
  intro h
  obtain ⟨a,b,ha,e|e⟩ := (encode_iff hm hp hq).mpr h
  · exact linear_of_affine hm hp hq ha (.inl rfl) e
  · apply linear_of_affine hm hp hq (b := b) ha (.inr rfl)
    intro i
    rw [e]
    simp [encode,planar]

def restricted (μ : ℝ) (P : Config → Prop) : Set Data15 :=
  {d | ∃ q, IsCentralConfig μ q ∧ P q ∧ d = squaredDistanceVector q}

def linearCover (μ : ℝ) (P : Config → Prop) : Prop :=
  ∃ S : Set Config, S.Finite ∧ ∀ q, IsCentralConfig μ q → P q →
    ∃ p ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (p i) = q i

theorem linear_cover_iff (hm : 0 < μ) (P : Config → Prop) :
    linearCover μ P ↔ (restricted μ P).Finite := by
  classical
  constructor
  · rintro ⟨S,fin,hit⟩
    let D (v : Config) := {d : Data15 | ∃ q, IsCentralConfig μ q ∧
      d = squaredDistanceVector q ∧ ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (v i) = q i}
    have one (v) : (D v).Subsingleton := by
      rintro _ ⟨p,hp,rfl,A,ha⟩ _ ⟨q,hq,rfl,B,hb⟩
      apply (linear_iff hm hp hq).mp
      exact ⟨A.symm.trans B,fun i => by simp [← ha i,hb]⟩
    apply (fin.biUnion (fun v _ => (one v).finite)).subset
    rintro _ ⟨q,hq,pq,rfl⟩
    obtain ⟨p,hp,h⟩ := hit q hq pq
    exact Set.mem_biUnion hp ⟨q,hq,rfl,h⟩
  · intro fin
    let := fin.fintype
    let r : restricted μ P → Config := fun d => Classical.choose d.property
    refine ⟨Set.range r,Set.finite_range _,?_⟩
    intro q hq pq
    let d : restricted μ P := ⟨_,q,hq,pq,rfl⟩
    have good : IsCentralConfig μ (r d) ∧ P (r d) ∧ d.val = squaredDistanceVector (r d) :=
      Classical.choose_spec d.property
    exact ⟨r d,Set.mem_range_self _,(linear_iff hm good.1 hq).mpr good.2.2.symm⟩

theorem linear_split_iff :
    (∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite) ↔
      OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.H1 ∧ OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.H2 := by
  have pass {μ : ℝ} (hm : 0 < μ) (h : (distanceSet μ).Finite) (P : Config → Prop) :
      linearCover μ P := by
    apply (linear_cover_iff hm P).mpr
    apply h.subset
    rintro _ ⟨q,hq,_,eq⟩
    exact ⟨q,hq,eq⟩
  exact ⟨fun f => ⟨fun m hm => pass hm (f m hm) (fun q => q 5 = 0),
                    fun m hm => pass hm (f m hm) (fun q => q 5 ≠ 0)⟩,
    fun h => OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3.main h.1 h.2⟩

end
end Six.Format
#print axioms Six.Format.linear_iff
#print axioms Six.Format.linear_cover_iff
#print axioms Six.Format.linear_split_iff

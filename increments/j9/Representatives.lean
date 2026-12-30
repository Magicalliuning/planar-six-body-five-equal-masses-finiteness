import NormalizeComplex
import SimilarDistances
/-! Exact agreement between the labelled, unit-inertia platform problem
and finiteness modulo complex similarities for these masses. An individual
distance vector gives exactly one similarity class. Representatives can be
taken to be actual configurations, one per realized distance vector. -/
namespace Six.Format
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open C133N6
noncomputable section
variable {μ : ℝ} {q p : Config} {f g : Conf 6}

lemma encode_iff (hm : 0 < μ) (hp : IsCentralConfig μ p) (hq : IsCentralConfig μ q) :
    Similar (encode p) (encode q) ↔ squaredDistanceVector p = squaredDistanceVector q := by
  constructor
  · intro h
    have self : Similar (encode p) (encode p) :=
      ⟨1,0,one_ne_zero,.inl (fun i => by simp)⟩
    exact (read_similar hm hp self).symm.trans (read_similar hm hq h)
  · intro h
    apply similar_iff_scaled.mpr
    refine ⟨1,zero_lt_one,?_⟩
    intro i j
    rw [one_mul,encode_dist,encode_dist,← len_dist q j i,← len_dist p j i,h]

def representative (d : distanceSet μ) : Conf 6 := encode (Classical.choose d.property)

lemma chosen (d : distanceSet μ) :
    IsCentralConfig μ (Classical.choose d.property) ∧
      d.val = squaredDistanceVector (Classical.choose d.property) :=
  Classical.choose_spec d.property

lemma exhaustive (hm : 0 < μ) (h : IsCC (mass μ) f) :
    ∃ d : distanceSet μ, Similar (representative d) f := by
  obtain ⟨q,hq,a,b,ha,eq⟩ := move_complex hm h
  let d : distanceSet μ := ⟨squaredDistanceVector q, q,hq,rfl⟩
  have ed : squaredDistanceVector q = squaredDistanceVector (Classical.choose d.property) :=
    (chosen d).2
  refine ⟨d,similar_iff_scaled.mpr ⟨‖a‖^2,pow_pos (norm_pos_iff.mpr ha) 2,?_⟩⟩
  intro i j
  rw [eq i,eq j,add_sub_add_right_eq_sub,← mul_sub,norm_mul,mul_pow,representative,
    encode_dist,encode_dist,← len_dist q j i,← len_dist (Classical.choose d.property) j i,ed]

lemma unique_class (hm : 0 < μ) (d e : distanceSet μ) :
    Similar (representative d) (representative e) ↔ d = e := by
  rw [representative,representative,encode_iff hm (chosen d).1 (chosen e).1,
    ← (chosen d).2,← (chosen e).2, Subtype.val_inj]

theorem to_representatives (hm : 0 < μ) (finite : (distanceSet μ).Finite) :
    FinitelyManyCC (mass μ) := by
  classical
  let := finite.fintype
  refine ⟨Finset.univ.image (@representative μ),?_⟩
  intro f hf
  obtain ⟨d,hd⟩ := exhaustive hm hf
  exact ⟨representative d,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩,hd⟩

theorem five_equal_iff (hm : 0 < μ) :
    FinitelyManyCC (mass μ) ↔ (distanceSet μ).Finite :=
  ⟨of_representatives hm,to_representatives hm⟩

end
end Six.Format
#print axioms Six.Format.encode_iff
#print axioms Six.Format.exhaustive
#print axioms Six.Format.unique_class
#print axioms Six.Format.five_equal_iff

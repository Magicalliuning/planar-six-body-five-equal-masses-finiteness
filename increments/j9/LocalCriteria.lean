import RateCompact
import Mathlib.Topology.LocallyConstant.Basic
/-! Local-to-global criteria for actual configurations and for a
finite cover by connected pieces. The compact argument follows the
finite-image construction of @jobiweiss in reduction #395691. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Filter Topology

def LocalOn {X : Type*} [TopologicalSpace X] (S : Set X) (f : X → ℝ) :=
  ∀ q ∈ S, ∀ᶠ r in 𝓝[S] q, f r = f q

lemma LocalOn.finite {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (h : LocalOn S f) (k : IsCompact S) : (f '' S).Finite := by
  apply k.induction_on (p := fun t => (f '' t).Finite)
  · simp
  · exact fun _ _ sub fin => fin.subset (Set.image_mono sub)
  · intro u v hu hv
    rw [Set.image_union]
    exact hu.union hv
  intro q hq
  refine ⟨{r | f r = f q},h q hq,?_⟩
  apply (Set.finite_singleton (f q)).subset
  rintro _ ⟨r,hr,rfl⟩
  exact hr

lemma LocalOn.constant {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (h : LocalOn S f) (k : IsPreconnected S) : (f '' S).Subsingleton := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp k
  have loc : IsLocallyConstant (fun x : S => f x.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have lim : Tendsto (fun y : S => y.val) (𝓝 x) (𝓝[S] x.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall (fun z => z.property)⟩
    exact lim.eventually (h _ x.property)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact loc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

theorem finite_with_exceptions {X J : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → ℝ} {T : Set ℝ} {I : Set J} {U : J → Set X}
    (finite : T.Finite) (indices : I.Finite)
    (cover : ∀ x ∈ S, f x ∉ T → ∃ j ∈ I, x ∈ U j)
    (conn : ∀ j ∈ I, IsPreconnected (U j))
    (loc : ∀ j ∈ I, LocalOn (U j) f) : (f '' S).Finite := by
  apply (finite.union (indices.biUnion (fun j hj =>
    ((loc j hj).constant (conn j hj)).finite))).subset
  rintro _ ⟨x,hx,rfl⟩
  by_cases mem : f x ∈ T
  · exact .inl mem
  obtain ⟨j,hj,h⟩ := cover x hx mem
  exact .inr (Set.mem_iUnion₂.mpr ⟨j,hj,x,h,rfl⟩)

theorem compact_local_iff {S : Set Config} {f : Config → ℝ}
    (hc : Continuous f) (k : IsCompact S) : (f '' S).Finite ↔ LocalOn S f :=
  ⟨fun h q _ => local_of_finite hc h q,fun h => h.finite k⟩

lemma values_image (μ : ℝ) (f : Config → ℝ) : values μ f = f '' original μ := by
  ext
  rfl

theorem local_edge_iff (hm : 0 < μ) (i j : I) (ne : i ≠ j) :
    (distanceSet μ).Finite ↔ LocalOn (original μ) (fun q => ‖q i-q j‖^2) := by
  rw [single_edge_iff hm i j ne,values_image]
  exact compact_local_iff (by fun_prop) (compact_original hm)

theorem local_radius_iff (hm : 0 < μ) :
    (distanceSet μ).Finite ↔ LocalOn (original μ) (fun q => ‖q 0‖^2) := by
  rw [one_radius_iff hm]
  change ((fun q : Config => ‖q 0‖^2) '' original μ).Finite ↔ _
  exact compact_local_iff (by fun_prop) (compact_original hm)

theorem pinned_local (hm : 0 < μ) (o : I) (v : I → ℝ) (i j : I) :
    LocalOn {q | IsCentralConfig μ q ∧ pinned o v q} (fun q => ‖q i-q j‖^2) := by
  intro q _
  apply local_of_finite (by fun_prop)
  apply ((pinned_finite hm o v).image (fun d => len d j i ^ 2)).subset
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨_,⟨r,hr,rfl⟩,by simp only [len_dist]⟩

end
end Six
#print axioms Six.finite_with_exceptions
#print axioms Six.local_edge_iff
#print axioms Six.local_radius_iff
#print axioms Six.pinned_local

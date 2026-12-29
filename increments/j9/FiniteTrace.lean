import NormalizedTrace
/-! A family may impose any additional conditions at inertia one.
It suffices for the two-column distances to be constant along each
ultrapower point of the corresponding unit-force family. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

def restrictedDistances (μ : ℝ) (P : Config → Prop) : Set Data15 :=
  squaredDistanceVector '' {q | IsCentralConfig μ q ∧ P q}

theorem finite_of_trace (hm : 0 < μ) (P : Config → Prop)
    (h : ∀ (Q : ℕ → Config), (∀ n, IsCentralConfig μ (Q n)) → (∀ n, P (Q n)) →
      ∀ q, FamilyPoint μ q (lifts (normal μ Q) Complex.I)
        (lifts (normal μ Q) (-Complex.I)) (invdist (normal μ Q)) →
      seqR (fun n => forceScale μ (Q n)^2) = constC (inertia μ q) →
      ∀ i j, Fixed ((lifts (normal μ Q) Complex.I i - lifts (normal μ Q) Complex.I j) *
        (lifts (normal μ Q) (-Complex.I) i - lifts (normal μ Q) (-Complex.I) j))) :
    (restrictedDistances μ P).Finite := by
  classical
  let R (e : PairIdx) : Set ℝ :=
    {x | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q e.val.1 - q e.val.2‖ ^ 2 = x}
  have each (e : PairIdx) : (R e).Finite := by
    by_contra hi
    obtain ⟨f,hf,v,hv,po⟩ := infinite_place (T := R e) hi
    choose Q hq hp he using hf
    obtain ⟨q,F,s⟩ := normalized_sequence hm hq
    have fix := h Q hq hp q F s e.val.1 e.val.2
    have fe : (fun n => ‖Q n e.val.1-Q n e.val.2‖^2) = f := funext he
    rw [dist_lift hq,s,fe] at fix
    have nz := (map_ne_zero constC).mpr (Complex.ofReal_ne_zero.mpr F.positive.ne')
    have fx := fix_mul (fix_inv (show Fixed (constC (inertia μ q)) from ⟨_,rfl⟩)) fix
    rw [inv_mul_cancel_left₀ nz] at fx
    exact po ((fixed_iff_bounded _).mp fx v hv)
  apply (Set.Finite.pi' each).subset
  rintro _ ⟨q,⟨hq,hp⟩,rfl⟩ e
  exact ⟨q,hq,hp,rfl⟩

theorem fixed_spokes_finite (hm : 0 < μ) (P : Config → Prop) (o : I)
    (fin : ∀ i : I, {r | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q i-q o‖^2 = r}.Finite) :
    (restrictedDistances μ P).Finite := by
  apply finite_of_trace hm P
  intro Q hq hp q F s
  apply Spokes.all_fixed (o := o) _ F hm
  intro i
  rw [dist_lift hq,s]
  exact fix_mul (show Fixed (constC (inertia μ q)) from ⟨_,rfl⟩)
    (finite_constantR (fin i) (f := fun n => ‖Q n i-Q n o‖^2) (fun n => ⟨_,hq n,hp n,rfl⟩))

def pinned (o : I) (r : I → ℝ) (q : Config) := ∀ i, ‖q i-q o‖^2 = r i

theorem pinned_finite (hm : 0 < μ) (o : I) (r : I → ℝ) :
    (restrictedDistances μ (pinned o r)).Finite := by
  apply fixed_spokes_finite hm _ o
  intro i
  apply (Set.finite_singleton (r i)).subset
  rintro _ ⟨q,_,hp,rfl⟩
  exact hp i

theorem pinned_chord (hm : 0 < μ) (o : I) (r : I → ℝ) :
    {x | ∃ q, IsCentralConfig μ q ∧ pinned o r q ∧ ‖q 0-q 1‖^2 = x}.Finite := by
  let e : PairIdx := ⟨(0,1),by decide⟩
  apply ((pinned_finite hm o r).image (fun d => d e)).subset
  rintro _ ⟨q,hq,hp,rfl⟩
  exact ⟨_,⟨q,⟨hq,hp⟩,rfl⟩,rfl⟩

end
end Six
#print axioms Six.finite_of_trace
#print axioms Six.fixed_spokes_finite
#print axioms Six.pinned_finite
#print axioms Six.pinned_chord

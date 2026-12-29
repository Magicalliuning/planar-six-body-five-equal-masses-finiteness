import PhysicalUpper
/-! Select the pole and the energy on the same physical sequence. In the
constant-product case a single physical point realizes both constants. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {V : ValuationSubring K} {u : Edges} {z w : Point}
  {b : V.ValueGroup}

def EnergyCap (μ c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t^3 = 5+μ → t*c ≤ 21/10 * (5*(2+μ))

lemma Balanced.swap (B : Balanced μ c u z w V b) :
    Balanced μ c u w z V b := by
  have ep : sep w z = sep z w := funext fun _ => mul_comm _ _
  exact ⟨B.positive,B.strict,B.eqs.swap,B.constants,ep.symm ▸ B.poles,B.large,
    B.right,B.left,B.exc',B.exc⟩

lemma sequence_choice (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ (d : ℕ → Data15) (V : ValuationSubring K),
      (∀ n, d n ∈ shapes μ) ∧ underC V ∧ Bad V (lifted d) ∧
      (delta (lifted d) ∉ V ∨ (delta '' shapes μ).Finite) := by
  classical
  by_cases h : (delta '' shapes μ).Finite
  · obtain ⟨d,V,hd,hV,hb⟩ := (pole_iff hm).mp hi
    exact ⟨d,V,hd,hV,hb,.inr h⟩
  obtain ⟨f,hf,V,hV,hx⟩ := infinite_place (T := delta '' shapes μ) h
  choose d hd he using hf
  have out : delta (lifted d) ∉ V := by
    rw [delta,prod_lift,show (fun n => ∏ i, d n i) = f from funext he]
    exact hx
  exact ⟨d,V,hd,hV,delta_bad out,.inl out⟩

/-- The original energy and either a strict pole or an attained physical
value of Δ. All information is for the same witness. -/
theorem physical_split (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ (q : Config) (u : Edges) (z w : Point) (V : ValuationSubring K) (b : V.ValueGroup),
      UnitForce μ q ∧ Balanced μ (inertia μ q) u z w V b ∧ EnergyCap μ (inertia μ q) ∧
      (delta (sep z w) ∉ V ∨
        (delta (sep z w) = constC (delta (squaredDistanceVector q) : ℝ) ∧ ¬ Covered V z w u)) := by
  obtain ⟨d,V,hD,hV,hbad,alt⟩ := sequence_choice hm hi
  have hmemb := hD
  choose q hq he using hD
  let f := fun n => potential μ (squaredDistanceVector (q n))
  obtain ⟨a,ha⟩ := finite_constantR (energy_finite hm) (f := f)
    (fun n => ⟨_, ⟨q n,hq n,rfl⟩, rfl⟩)
  have choice : ∃ n, (f n : ℂ) = a ∧
      (delta (lifted d) ∉ V ∨ delta (lifted d) = constC (delta (d n) : ℝ)) := by
    have ev := (seqC_const_iff (f := fun n => (f n : ℂ)) |>.mp ha)
    rcases alt with h|h
    · obtain ⟨n,hn⟩ := ev.exists
      exact ⟨n,hn,.inl h⟩
    obtain ⟨s,hs⟩ := finite_constantR h (f := fun j => delta (d j))
      (fun j => ⟨d j,hmemb j,rfl⟩)
    have ED := (seqC_const_iff (f := fun j => ((delta (d j) : ℝ) : ℂ)) |>.mp hs)
    obtain ⟨n,hn,e⟩ := (ev.and ED).exists
    refine ⟨n,hn,.inr ?_⟩
    rw [e]
    exact (prod_lift d Finset.univ).trans hs
  obtain ⟨n,hn,hn'⟩ := choice
  have H : seqR f = constC (inertia μ (q n)) := by
    rw [ha,← hn]
    simp only [f,virial (hq n).2.2,one_mul]
  have E : sep (lifts q Complex.I) (lifts q (-Complex.I)) = lifted d := by
    funext e
    rw [sep,lift_sep,lifted]
    congr 1
    funext n
    rw [he n]
    rfl
  have eqs := produce_equations hq _ H
  obtain ⟨Z,W,b,B,eq⟩ := balance hm (inertia_pos hm (hq n).1) (energy_cube hm (hq n))
    eqs hV (by rw [E]; exact hbad)
  refine ⟨q n,_,Z,W,V,b,hq n,B,fun _ ht ht' => physical_upper hm (hq n) ht ht',?_⟩
  rw [← eq.trans E,he n] at hn'
  rcases hn' with out|fixed
  · exact .inl out
  refine .inr ⟨fixed,fun cov => covered_delta_pole hm B.eqs hV B.poles cov ?_⟩
  rw [fixed]
  exact hV _

end
end Six
#print axioms Six.physical_split

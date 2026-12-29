import CoreCap
/-! Assemble the new necessary conditions without assuming that an
arbitrary valuation belongs to the list of 117 diagrams. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def FourTwo (V : ValuationSubring K) (b : V.ValueGroup) (z w : Point) (u : Edges) : Prop :=
  ∃ S : Finset I, S.card = 4 ∧ Cover V z w u b S Sᶜ

/-- Only ordinary complex and real variables remain on this branch. -/
def Residual88 (μ c : ℝ) : Prop :=
  ∃ (S : Finset I) (x y : I → ℂ) (D T : I → I → ℂ) (p : I → ℂ) (a : ℝ),
    S.card = 4 ∧ Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T ∧
    ¬ OneSlope S (mass μ) x y D ∧ CoreStress S (mass μ) x y D p ∧
    0 < a ∧ a^3 = total S (mass μ) ∧
    (∀ i ∈ S, mass μ i ≤ ∑ j ∈ S.erase i, mass μ j * Real.sqrt (‖y i‖ / ‖y j‖)) ∧
    ((total S (mass μ) = μ+3 ∧
      2*(μ+1)*(49/10) < a*(pairSum S (mass μ) D).re ∧
      a*‖pairSum S (mass μ) D‖ < 2*(μ+1)*23) ∨
     (total S (mass μ) = 4 ∧ 4*(23/5) < a*(pairSum S (mass μ) D).re)) ∧
    ((total S (mass μ) = μ+3 ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖1-p i*p j‖ < 12/25) ∨
     (total S (mass μ) = 4 ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖1-p i*p j‖ < 53/100))

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K} {b : V.ValueGroup}

theorem reduce_88 (hm : 0 < μ) (B : Balanced μ c u z w V b) (cap : EnergyCap μ c)
    (four : FourTwo V b z w u) : Residual88 μ c := by
  obtain ⟨S,card,g⟩ := four
  obtain ⟨X,Y,D,T,p,h,nl,st⟩ := rank_one_88 hm B g card
  have pos : 0 < total S (mass μ) := Finset.sum_pos (fun i _ => mass_pos hm i)
    (Finset.card_pos.mp (by rw [card]; decide))
  obtain ⟨a,ap,ha⟩ := positive_cube_root pos
  have cc : Sᶜ.card = 2 := by rw [Finset.card_compl,card]; decide
  obtain ⟨j,k,ne,ext⟩ := Finset.card_eq_two.mp cc
  refine ⟨S,X,Y,D,T,p,a,card,h,nl,st,ap,ha,
    fun i hi => h.phase_polygon (mass_pos hm) ne ext hi,?_,anchor_88 hm card h B.positive B.strict st⟩
  rcases chart_threshold hm card h B.positive B.strict ap ha with ⟨M,_,H⟩|⟨M,_,H⟩
  · exact .inl ⟨M,H,core_cap hm card h B.positive cap M ap ha⟩
  · exact .inr ⟨M,H⟩

/-- Residual alternatives for the original problem. The second alternative
does not silently assume existence of a diagram classification. -/
def Residual (μ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 ∧ EnergyCap μ c ∧
    (Residual88 μ c ∨
      ∃ u z w V b, Balanced μ c u z w V b ∧
        ¬ FourTwo V b z w u ∧ ¬ FourTwo V b w z u ∧
        (∀ i j k, Triangle.Island V b u z w i j k → μ = 1/4 ∧ (i = 5 ∨ j = 5 ∨ k = 5)) ∧
        (delta (sep z w) ∉ V ∨
          ∃ t : ℝ, 0 < t ∧ delta (sep z w) = constC t ∧ ¬ Covered V z w u))

theorem branch_split (hm : 0 < μ) (hi : (distanceSet μ).Infinite) : Residual μ := by
  classical
  obtain ⟨q,u,z,w,V,b,hq,B,cap,alt⟩ := physical_split hm hi
  refine ⟨_,B.positive,B.strict,cap,?_⟩
  by_cases f : FourTwo V b z w u
  · exact .inl (reduce_88 hm B cap f)
  by_cases g : FourTwo V b w z u
  · exact .inl (reduce_88 hm B.swap cap g)
  refine .inr ⟨u,z,w,V,b,B,f,g,fun _ _ _ =>
    Triangle.island_mass B.eqs B.constants hm (zero_lt_one.trans B.large),?_⟩
  rcases alt with out|⟨eq,hg⟩
  · exact .inl out
  have hp : 0 < delta (squaredDistanceVector q) :=
    Finset.prod_pos fun i _ => shape_pos (show squaredDistanceVector q ∈ shapes μ from
      ⟨q,hq,rfl⟩) i
  exact .inr ⟨_,hp,eq,hg⟩

theorem sufficient_branches (h : ∀ μ : ℝ, 0 < μ → ¬ Residual μ) :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  intro μ hm
  by_contra hi
  exact h μ hm (branch_split hm hi)

end
end Six
#print axioms Six.reduce_88
#print axioms Six.sufficient_branches

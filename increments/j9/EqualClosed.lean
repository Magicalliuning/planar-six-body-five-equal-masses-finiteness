import Hintab
import Hintac
import Hintad
import Hintbc
import Hintbd
import Hintcd

/-! Diagram 88, placement B. The six bodies have five unit masses
and one positive mass μ. The two exterior masses may be unequal.
This also excludes placement 88 for μ=1. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace EqualCore

theorem no_high_energy : ¬ Nonempty State := by
  apply no_state
  intro j
  cases j
  · exact ⟨_,checked_ab⟩
  · exact ⟨_,checked_ac⟩
  · exact ⟨_,checked_ad⟩
  · exact ⟨_,checked_bc⟩
  · exact ⟨_,checked_bd⟩
  · exact ⟨_,checked_cd⟩

/-- Tamper tests. The first has an invalid bound on the distinguished
edge. The second has a valid but incomplete cover. -/
example : Tree.check .ab (.leaf (.energy (vals 800000 1362619 1362619 1362619
    1362619 1362619))) start = false := by decide +kernel
example : Tree.check .ac (.splitR (tick 1000000) hint_ac (.leaf .empty)) start = false := by
  decide +kernel

theorem normalized_bound {A B C D R : ℂ} {d : Link → ℂ} (H : Data A B C D d R) : False :=
  no_high_energy H.state

end EqualCore

variable {S : Finset I} {μ c : ℝ} {x y p : I → ℂ} {D T : I → I → ℂ}

theorem chart_not_equal (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    total S (mass μ) ≠ 4 := by
  intro eq
  obtain ⟨a,ap,ha⟩ := positive_cube_root (show 0 < total S (mass μ) by rw [eq]; norm_num)
  obtain ⟨u,st⟩ := h.core_stress card (mass_pos hm) (no_one_slope hm card h hc strict)
  apply EqualCore.no_high_energy
  apply EqualCore.equal_core_box hm card h st ap ha eq
  rcases chart_threshold hm card h hc strict ap ha with ⟨he,_,hb⟩ | ⟨_,_,hb⟩
  · have : μ = 1 := by linarith
    rw [this] at hb ⊢
    linarith
  exact hb

theorem chart_placement (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (hc : 0 < c) (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3) :
    5 ∈ S ∧ μ ≠ 1 ∧ total S (mass μ) = μ + 3 := by
  have not4 := chart_not_equal hm card h hc strict
  have sum : total S (mass μ) = μ+3 := by
    rcases mass_assignments_88 S card μ with a|b
    · exact a.1
    · exact (not4 b.1).elim
  have special : (5:I) ∈ S := by
    by_contra nh
    apply not4
    have eq (i : I) (hi : i ∈ S) : mass μ i = 1 :=
      if_pos ((by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i (by rintro rfl; contradiction))
    unfold total
    rw [Finset.sum_congr rfl eq,Finset.sum_const,card]
    norm_num
  exact ⟨special,fun e => not4 (by rw [sum,e]; norm_num),sum⟩

theorem placement_88 {V : ValuationSubring K} {b : V.ValueGroup}
    {u : Edges} {z w : Point} (hm : 0 < μ) (B : Balanced μ c u z w V b)
    (g : Cover V z w u b S Sᶜ) (card : S.card = 4) :
    5 ∈ S ∧ μ ≠ 1 ∧ total S (mass μ) = μ+3 := by
  obtain ⟨x,y,d,t,h⟩ := complex_chart hm B g
  exact chart_placement hm card h B.positive B.strict

/-- The remaining 4+2 obstruction uses only complex numbers. The
exceptional mass must belong to the four-body core and differ from 1. -/
def UnequalCore (μ c : ℝ) : Prop :=
  μ ≠ 1 ∧ ∃ (S : Finset I) (x y : I → ℂ) (D T : I → I → ℂ) (p : I → ℂ) (a : ℝ),
    S.card = 4 ∧ 5 ∈ S ∧ Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T ∧
    ¬ OneSlope S (mass μ) x y D ∧ CoreStress S (mass μ) x y D p ∧
    0 < a ∧ a^3 = μ + 3 ∧
    (∀ i ∈ S, mass μ i ≤ ∑ j ∈ S.erase i, mass μ j * Real.sqrt (‖y i‖ / ‖y j‖)) ∧
    2*(μ+1)*(49/10) < a*(pairSum S (mass μ) D).re ∧
    a*‖pairSum S (mass μ) D‖ < 2*(μ+1)*23 ∧
    (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖1-p i*p j‖ < 12/25)

theorem unequal_only (hm : 0 < μ) (hc : 0 < c)
    (strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (r : Residual88 μ c) : UnequalCore μ c := by
  obtain ⟨S,x,y,D,T,p,a,card,h,nl,st,ap,ha,polygon,energy,anchor⟩ := r
  obtain ⟨m,ne,total⟩ := chart_placement hm card h hc strict
  have no := chart_not_equal hm card h hc strict
  obtain ⟨_,hl,hu⟩ := energy.resolve_right (fun z => no z.1)
  exact ⟨ne,S,x,y,D,T,p,a,card,m,h,nl,st,ap,ha.trans total,polygon,hl,hu,
    (anchor.resolve_right (fun z => no z.1)).2⟩

theorem after_equal_core (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ c : ℝ, 0 < c ∧ (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 ∧ EnergyCap μ c ∧
      (UnequalCore μ c ∨
        ∃ u z w V b, Balanced μ c u z w V b ∧
          ¬ FourTwo V b z w u ∧ ¬ FourTwo V b w z u ∧
          (∀ i j k, Triangle.Island V b u z w i j k → μ = 1/4 ∧ (i = 5 ∨ j = 5 ∨ k = 5)) ∧
          (delta (sep z w) ∉ V ∨
            ∃ t : ℝ, 0 < t ∧ delta (sep z w) = constC t ∧ ¬ Covered V z w u)) := by
  obtain ⟨c,hc,st,cap,h⟩ := branch_split hm hi
  exact ⟨c,hc,st,cap,h.imp_left (unequal_only hm hc st)⟩

end
end Six
#print axioms Six.EqualCore.no_high_energy
#print axioms Six.chart_not_equal
#print axioms Six.placement_88
#print axioms Six.after_equal_core

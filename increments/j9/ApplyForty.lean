import Forty
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}

lemma const_unit (hV : underC V) (z : ℂ) (hne : z ≠ 0) : V.valuation (constC z) = 1 := by
  have h := (V.valuation_le_one_iff _).mpr (hV z)
  have hi := (V.valuation_le_one_iff _).mpr (hV z⁻¹)
  have he : V.valuation (constC z) * V.valuation (constC z⁻¹) = 1 := by
    rw [← map_mul,← map_mul,mul_inv_cancel₀ hne,map_one,map_one]
  exact le_antisymm h (he.symm.trans_le (mul_le_of_le_one_right zero_le hi))

lemma Equations.swap (H : Equations μ c u z w) : Equations μ c u w z := by
  refine ⟨H.symm,H.diag,?_,H.right,H.left,H.energy⟩
  intro i j ne
  rw [mul_comm (w i - w j), H.dist i j ne]

lemma cut_laws (H : Equations μ c u z w) (σ : Equiv.Perm (Fin 6)) :
    Laws (m μ ∘ σ) (z ∘ σ) (w ∘ σ) (fun i j => u (σ i) (σ j)) := by
  refine ⟨fun i j => H.symm _ _,fun i => H.diag _,fun i j ne => H.dist _ _ (σ.injective.ne ne),?_⟩
  intro i
  have E := Equiv.sum_comp σ (fun j => m μ j * force u z (σ i) j)
  rw [show (∑ j, m μ j * force u z (σ i) j) = z (σ i) by
    simpa only [force,mul_assoc] using H.left.2 (σ i)] at E
  exact E

lemma cut_frame (hm : 0 < μ) (H : Equations μ c u z w) (hV : underC V)
    (σ : Equiv.Perm (Fin 6)) :
    Frame V.valuation (m μ ∘ σ) (fun i j => u (σ i) (σ j)) := by
  constructor
  · intro i
    exact const_unit hV _ (Complex.ofReal_ne_zero.mpr (mass_pos hm (σ i)).ne')
  · have he := (cut_laws H σ).twice
    have reindex :
        (∑ i, ∑ j, Cut.pair (m μ ∘ σ) (fun k l => u (σ k) (σ l)) i j) = 2 * constC c := by
      rw [← H.energy]
      have row (i : Fin 6) : (∑ j, Cut.pair (m μ ∘ σ) (fun k l => u (σ k) (σ l)) i j) =
          (∑ j, m μ (σ i) * m μ j * u (σ i) j) :=
        Equiv.sum_comp σ (fun j => m μ (σ i) * m μ j * u (σ i) j)
      simp_rw [row]
      exact Equiv.sum_comp σ (fun i => ∑ j, m μ i * m μ j * u i j)
    have two : (2 : K) ≠ 0 := by
      rw [← map_ofNat constC 2]
      intro heq
      have ht : (2 : ℂ) = 0 := constC.injective (heq.trans (map_zero constC).symm)
      norm_num at ht
    rw [mul_left_cancel₀ two (he.symm.trans reindex)]
    exact (V.valuation_le_one_iff _).mpr (hV c)

def HasForty (V : ValuationSubring K) (u : Edges) (z w : Point) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 6)), ∃ b, Picture V.valuation
    (z ∘ σ) (w ∘ σ) (fun i j => u (σ i) (σ j)) b

theorem not_forty (hm : 0 < μ) (H : Equations μ c u z w) (hV : underC V) :
    ¬ HasForty V u z w := by
  rintro ⟨σ,_,g⟩
  exact Cut.forty (cut_laws H σ) (cut_frame hm H hV σ) g

def OtherPole (μ : ℝ) : Prop :=
  ∃ (c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K),
    0 < c ∧ (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 ∧ Equations μ c u z w ∧
    underC V ∧ Bad V (sep z w) ∧ ¬ HasForty V u z w ∧ ¬ HasForty V u w z

theorem after_forty (hm : 0 < μ) (h : (distanceSet μ).Infinite) : OtherPole μ := by
  obtain ⟨c,u,z,w,V,hc,hl,H,hV,hb⟩ := algebraic_of_infinite hm h
  exact ⟨c,u,z,w,V,hc,hl,H,hV,hb,not_forty hm H hV,not_forty hm H.swap hV⟩

theorem sufficient_after_forty (h : ∀ μ : ℝ, 0 < μ → ¬ OtherPole μ) :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  intro μ hm
  by_contra hinf
  exact h μ hm (after_forty hm hinf)

end
end Six
#print axioms Six.not_forty
#print axioms Six.sufficient_after_forty

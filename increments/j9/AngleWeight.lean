import EqualDisk
/-! Local inequalities for a divisor-free version of the binary graph
argument in V. Jandhyala, Zenodo 25688389, §15. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {i j : I} {b : V.ValueGroup}

def lin (μ : ℝ) (z : Point) (i j : I) := m μ i * z i + m μ j * z j

def weightFn (μ : ℝ) (z w : Point) (i j : I) := lin μ z i j * lin μ w i j

lemma weight_swap (μ : ℝ) (z w : Point) (i j : I) :
    weightFn μ w z i j = weightFn μ z w i j := mul_comm _ _

lemma weight_flip (μ : ℝ) (z w : Point) (i j : I) :
    weightFn μ z w i j = weightFn μ z w j i := by
  unfold weightFn lin; rw [add_comm (m μ i * z i),add_comm (m μ i * w i)]

lemma Binary.pair_val (B : Binary V z i j) : V.valuation (z j) = V.valuation (z i) :=
  mem_level.mp (show j ∈ level V z (V.valuation (z i)) by simp [B.pair])

lemma Binary.out_val (_B : Binary V z i j) (E : level V z b = ({i,j} : Finset I)ᶜ)
    {k} (hk : k ∈ ({i,j} : Finset I)ᶜ) : V.valuation (z k) = b := by
  exact mem_level.mp (by rwa [E])

lemma Binary.reverse (B : Binary V z i j) (H : Units V z w) : Binary V w i j := by
  obtain ⟨d,nd,ed⟩ := B.rest
  refine ⟨B.distinct,?_,d⁻¹,?_,?_⟩
  · rw [H.rev,H.inverse_level,B.pair]
  · rw [H.rev]; exact inv_injective.ne nd
  · rw [H.inverse_level,ed]

lemma Edge.balanced_lengths (e : Edge z i j) (hm : 0 < μ)
    (F : FamilyPoint μ q z w u) (r : radii q z w) (off : ∀ k, q k ≠ 0) :
    mass μ i ^ 2 * ‖q i‖ ^ 2 = mass μ j ^ 2 * ‖q j‖ ^ 2 := by
  obtain ⟨V,hv,B⟩ := e
  have a := B.radius hm F r off hv
  have b := B.symm.radius hm F r off hv
  rw [add_comm (mass μ j)] at b
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  apply mul_left_cancel₀ (pow_pos (add_pos (mass_pos hm i) (mass_pos hm j)) 4).ne'
  linear_combination (mass μ i)^6 * a - (mass μ j)^6 * b

lemma Edge.alignment (e : Edge z i j) (hm : 0 < μ)
    (F : FamilyPoint μ q z w u) (r : radii q z w) (off : ∀ k, q k ≠ 0) :
    lin μ z i j * (m μ i * w i) = lin μ w i j * (m μ j * z j) := by
  have a := congrArg (fun x : ℝ => constC (x : ℂ)) (e.balanced_lengths hm F r off)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,map_mul,map_pow] at a
  have h : m μ i ^ 2 * (z i * w i) = m μ j ^ 2 * (z j * w j) := by
    rw [r i,r j]
    simp only [Complex.ofReal_pow,map_pow]
    exact a
  unfold lin
  linear_combination h

lemma pair_modulus (H : Units V z w) (hv : underC V) (hm : 0 < μ)
    (al : lin μ z i j * (m μ i * w i) = lin μ w i j * (m μ j * z j))
    (B : Binary V z i j) :
    V.valuation (weightFn μ z w i j) * V.valuation (z i)^2 = V.valuation (lin μ z i j)^2 := by
  have e := congrArg V.valuation al
  simp only [map_mul,mval hv hm,one_mul,B.pair_val] at e
  have e' := congrArg (fun t => t * V.valuation (z i)) e
  rw [mul_assoc,H.swap i,mul_one] at e'
  rw [weightFn,map_mul,sq,sq]
  calc
    _ = V.valuation (lin μ z i j) *
        (V.valuation (lin μ w i j) * V.valuation (z i) * V.valuation (z i)) := by ac_rfl
    _ = _ := by rw [← e']

end
end Six.Angle

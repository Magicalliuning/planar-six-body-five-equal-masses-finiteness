import DetachedPair
/-! Cost of the two exterior rows when all four labelled corners
have mass one. All other interactions from those rows are small. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {r : ℝ}

lemma pair_free (H : Window μ c u z w V a b)
    (h : a ≤ V.valuation (z i-z j)) (g : b ≤ V.valuation (w i-w j)) :
    Estimate V (Cut.pair (m μ) u i j) 0 := by
  apply Estimate.small
  rw [Cut.pair,map_mul,map_mul,mval H.hv H.hm,mval H.hv H.hm,one_mul,one_mul]
  exact small_inv H h g

lemma exterior_masses (pair : (corners V z w a b)ᶜ = {i,j}) (ne : i ≠ j)
    (miss : (5:I) ∉ corners V z w a b) :
    mass μ i+mass μ j = 1+μ ∧ mass μ i*mass μ j = μ := by
  have mem := Finset.mem_compl.mpr miss
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · rw [Disk.last_mass,ordinary μ ne.symm,add_comm,mul_one]
    exact ⟨rfl,rfl⟩
  · rw [Disk.last_mass,ordinary μ ne,one_mul]
    exact ⟨rfl,rfl⟩

lemma Detached.price (g : Detached V z w a b) (H : Window μ c u z w V a b)
    (pair : (corners V z w a b)ᶜ = {i,j}) (ne : i ≠ j) (miss : (5:I) ∉ corners V z w a b)
    (rp : 0 < r) (cube : r^3 = 1+μ) : Estimate V (Cut.pair (m μ) u i j) (μ*r⁻¹) := by
  obtain ⟨sm,mp⟩ := exterior_masses (μ := μ) pair ne miss
  rw [Cut.pair,← real_mass,← real_mass,← map_mul,mp]
  apply Estimate.scale _ H.hv H.hm.le
  rcases lt_or_ge (V.valuation (u i j)) 1 with small|live
  · exact (Estimate.small small).mono (inv_pos.mpr rp).le
  have h := g.binary H pair ne live
  rw [sm] at h
  exact cube_bound H.hv rp cube h

lemma Detached.exterior_row (g : Detached V z w a b) (H : Window μ c u z w V a b)
    (pair : (corners V z w a b)ᶜ = {i,j}) (ne : i ≠ j) (miss : (5:I) ∉ corners V z w a b)
    (rp : 0 < r) (cube : r^3 = 1+μ) :
    Estimate V (∑ t, Cut.pair (m μ) u i t) (μ*r⁻¹) := by
  let f (k : I) := if k = j then μ*r⁻¹ else 0
  have e : ∑ k, f k = μ*r⁻¹ := by simp [f]
  rw [← e]
  apply Estimate.sum
  intro k _
  by_cases kj : k = j
  · subst k
    rw [show f j = μ*r⁻¹ by simp [f]]
    exact g.price H pair ne miss rp cube
  rw [show f k = 0 from if_neg kj]
  by_cases ki : k = i
  · subst k; exact Estimate.small (by simp [Cut.pair,H.E.diag])
  have hk : k ∈ corners V z w a b := Finset.notMem_compl.mp (by simp [pair,ki,kj])
  have hi : i ∉ corners V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have d := g k hk i hi
  rw [V.valuation.map_sub_swap,V.valuation.map_sub_swap (w k)] at d
  exact pair_free H d.1 d.2

end
end Six.Radial
#print axioms Six.Radial.Detached.exterior_row

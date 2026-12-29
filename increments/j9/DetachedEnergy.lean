import ExteriorCost
import SimpleRow
/-! Four unit corners plus a detached pair contradict the physical
energy. The argument applies for every positive value of the sixth mass. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

lemma Detached.row (g : Detached V z w a b) (H : Window μ c u z w V a b)
    (C : Cells μ V u z w a b)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (hi : i ∈ corners V z w a b) :
    Estimate V (∑ t, Cut.pair (m μ) u i t) 2 := by
  obtain ⟨j,_,_,f,p⟩ := free_link H C.rows C.cols C.left n ns hi (fun k hk => (g i hi k hk).2)
  obtain ⟨l,_,_,r,q⟩ := free_link H.swap C.cols C.rows C.right
    (by rwa [corners_swap V z w]) (by rwa [corners_swap V z w])
    (i := i) (by rwa [corners_swap V z w]) (fun k hk =>
      (g.swap i (by rwa [corners_swap V z w]) k hk).2)
  let cost (k : I) : ℝ := (if k=j then 1 else 0) + (if k=l then 1 else 0)
  have e : ∑ k, cost k = 2 := by simp [cost,Finset.sum_add_distrib]; norm_num
  rw [← e]
  apply Estimate.sum
  intro k _
  by_cases kj : k = j
  · subst k
    apply p.mono
    simp [cost]
    split <;> norm_num
  by_cases kl : k = l
  · subst k
    exact q.mono (by simp [cost,kj])
  rw [show cost k = 0 by simp [cost,kj,kl]]
  by_cases ki : k = i
  · subst k; exact Estimate.small (by simp [Cut.pair,H.E.diag])
  exact pair_free H (outside_gap r ki kl) (outside_gap f ki kj)

theorem Detached.upper (g : Detached V z w a b) (H : Window μ c u z w V a b)
    (C : Cells μ V u z w a b) (n : (corners V z w a b).card = 4)
    (ns : (5:I) ∉ corners V z w a b)
    {r : ℝ} (rp : 0 < r) (cube : r^3 = 1+μ) : c ≤ 4 + μ*r⁻¹ := by
  let S := corners V z w a b
  let f (i : I) := ∑ t, Cut.pair (m μ) u i t
  obtain ⟨i,j,ne,ext⟩ := Finset.card_eq_two.mp
    (show Sᶜ.card = 2 by unfold S; rw [Finset.card_compl,n]; decide)
  have inside : Estimate V (∑ i ∈ S, f i) 8 := by
    have e : ∑ _i ∈ S, (2:ℝ) = 8 := by rw [Finset.sum_const,nsmul_eq_mul]; unfold S; rw [n]; norm_num
    rw [← e]
    exact Estimate.sum fun _ hi => g.row H C n ns hi
  have outside : Estimate V (∑ i ∈ Sᶜ, f i) (μ*r⁻¹ + μ*r⁻¹) := by
    rw [ext,Finset.sum_pair ne]
    exact (g.exterior_row H ext ne ns rp cube).add
      (g.exterior_row H (by rw [Finset.pair_comm j i]; exact ext) ne.symm ns rp cube)
  have e : ∑ i, f i = realK (2*c) := by
    rw [map_mul,map_ofNat]
    exact H.E.energy
  have full := inside.add outside
  rw [Finset.sum_add_sum_compl,e] at full
  linarith only [Estimate.bound H.hv full]

lemma binary_energy_gap (hm : 0 < μ) (hc : 0 < c)
    (strict : (5*(2+μ))^3 < (5+μ)*c^3)
    {r : ℝ} (rp : 0 < r) (cube : r^3 = 1+μ) : 4+μ*r⁻¹ < c := by
  obtain ⟨d,dp,dd⟩ := positive_cube_root (by positivity : 0 < 5+μ)
  have large : 5*(2+μ) < d*c := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow d c,dd]
  have dr : d ≤ 2*r := by
    apply (pow_le_pow_iff_left₀ dp.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [dd,mul_pow,cube]; linarith
  have low : d*r⁻¹ ≤ 2 := by rw [← div_eq_mul_inv,div_le_iff₀ rp]; exact dr
  have U : 3*d ≤ 7+μ := by
    linarith only [dd,mul_nonneg (sq_nonneg (d-1)) (show 0 ≤ d+2 by positivity)]
  apply lt_of_mul_lt_mul_left _ dp.le
  linarith only [U,large,mul_le_mul_of_nonneg_left low hm.le,hm]

theorem no_detached (H : Window μ c u z w V a b) (C : Cells μ V u z w a b)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : ¬Detached V z w a b := by
  intro g
  obtain ⟨r,rp,cube⟩ := positive_cube_root (add_pos one_pos H.hm)
  exact (binary_energy_gap H.hm hc strict rp cube).not_ge (g.upper H C n ns rp cube)

end
end Six.Radial
#print axioms Six.Radial.no_detached

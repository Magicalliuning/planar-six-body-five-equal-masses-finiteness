import LevelBudget

/-! Fixed-radius angular places with no label at the origin always
split as 2+4. The physical radii of a participating pair are forced.
No proof of the later global graph argument is assumed. -/
namespace Six.Angle
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}

structure Binary (V : ValuationSubring K) (z : Point) (i j : I) : Prop where
  distinct : i ≠ j
  pair : level V z (V.valuation (z i)) = {i,j}
  rest : ∃ b, b ≠ V.valuation (z i) ∧ level V z b = ({i,j} : Finset I)ᶜ

theorem two_four (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (r : radii q z w) (off : ∀ i, q i ≠ 0) (hv : underC V)
    {l k : I} (ne : V.valuation (z l) ≠ V.valuation (z k)) :
    ∃ i j, Binary V z i j := by
  obtain ⟨b,hb⟩ := large_level hm F r off hv
  have outside : ∃ i, V.valuation (z i) ≠ b := by
    by_contra! h
    exact ne ((h l).trans (h k).symm)
  obtain ⟨a,ha⟩ := outside
  let d := V.valuation (z a)
  have elem : a ∈ level V z d := mem_level.mpr rfl
  have le := (units_of_off_center hv r off).at_least_two F.eqs hv hm
    (show (level V z d).Nonempty from ⟨a,elem⟩)
  have sub : level V z d ⊆ (level V z b)ᶜ := by
    intro t ht
    exact Finset.mem_compl.mpr (fun h => ha ((mem_level.mp ht).symm.trans (mem_level.mp h)))
  have bd : ((level V z b)ᶜ).card ≤ 2 := by
    rw [Finset.card_compl,show Fintype.card I = 6 by decide]
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (bd.trans le)
  obtain ⟨i,j,ij,hij⟩ := Finset.card_eq_two.mp
    (le.antisymm' ((Finset.card_le_card sub).trans bd))
  have ei := mem_level.mp (show i ∈ level V z d by simp [hij])
  refine ⟨i,j,ij,?_,b,?_,?_⟩
  · rwa [ei]
  · rw [ei]; exact ha.symm
  · rw [← hij,eq,compl_compl]

lemma Binary.symm {i j : I} (B : Binary V z i j) : Binary V z j i := by
  obtain ⟨b,hb,hu⟩ := B.rest
  have ej := mem_level.mp (show j ∈ level V z (V.valuation (z i)) by simp [B.pair])
  refine ⟨B.distinct.symm,?_,b,?_,?_⟩
  · rw [ej,B.pair,Finset.pair_comm]
  · rwa [ej]
  · rwa [Finset.pair_comm j i]

lemma pair_distance {i j : I} (hm : 0 < μ) (ij : i ≠ j)
    (h : Local μ q {i,j}) :
    (mass μ i + mass μ j)^4 * (‖q i‖^2)^3 = (mass μ j)^6 := by
  obtain ⟨X,Y,D,h⟩ := h
  have zx : PartRows {i,j} (mass μ) X D := h.zrow
  have wy : PartRows {i,j} (mass μ) Y D := h.wrow
  have cx := zx.centered h.sym
  have cy := wy.centered h.sym
  rw [Finset.sum_pair ij] at cx cy
  have tie := h.tie i (by simp) j (by simp) ij
  have ne : X i - X j ≠ 0 := by
    intro h; rw [h,zero_mul,mul_zero] at tie; exact zero_ne_one tie
  let N := mass μ i + mass μ j
  let J := mass μ j
  have np : 0 < N := add_pos (mass_pos hm i) (mass_pos hm j)
  have tn : total {i,j} (mass μ) = N := Finset.sum_pair ij
  obtain ⟨a,_,ha⟩ := positive_cube_root np
  have ac := zx.net h.sym (ha.trans tn.symm) 1 i (by simp)
  simp only [Finset.sum_pair ij,one_mul,sub_self,mul_zero,zero_add,mul_pow,← Complex.ofReal_pow,
    ha] at ac
  have cube : (N : ℂ) * D i j ^ 3 = 1 := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ac).resolve_right ne)).resolve_left
      (Complex.ofReal_ne_zero.mpr (mass_pos hm j).ne'))
  have ex : (N : ℂ) * X i = J * (X i-X j) := by
    unfold N J
    rw [Complex.ofReal_add]; linear_combination cx
  have ey : (N : ℂ) * Y i = J * (Y i-Y j) := by
    unfold N J
    rw [Complex.ofReal_add]; linear_combination cy
  have matchR : (N : ℂ)^2 * ((‖q i‖^2 : ℝ) : ℂ) * D i j^2 = (J : ℂ)^2 := by
    rw [← h.rad i (by simp)]
    calc
      _ = (N * X i) * (N * Y i) * D i j^2 := by ring
      _ = _ := by rw [ex,ey]; linear_combination (J:ℂ)^2*tie
  change N^4 * (‖q i‖^2)^3 = J^6
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow N,Complex.ofReal_pow (‖q i‖^2),Complex.ofReal_pow J]
  calc
    _ = (N:ℂ)^4 * ((‖q i‖^2:ℝ):ℂ)^3 * ((N:ℂ)*D i j^3)^2 := by rw [cube]; ring
    _ = ((N:ℂ)^2 * ((‖q i‖^2:ℝ):ℂ) * D i j^2)^3 := by ring
    _ = _ := by rw [matchR]; ring

theorem Binary.radius (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (r : radii q z w) (off : ∀ i, q i ≠ 0) (hv : underC V)
    {i j} (B : Binary V z i j) :
    (mass μ i + mass μ j)^4 * (‖q i‖^2)^3 = (mass μ j)^6 := by
  apply pair_distance hm B.distinct
  exact off_center_local hv F.eqs hm r off B.pair.symm (by simp [B.distinct]) (by simp)

end
end Six.Angle
#print axioms Six.Angle.two_four
#print axioms Six.Angle.Binary.radius

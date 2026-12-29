import BlockPoint
/-! A uniform signed-energy estimate for binary and ternary levels.
We apply the same projection method as for four collinear points. -/
namespace Six.Angle
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {d : I → I → ℂ}
  {P : I → ℂ} {μ : ℝ} {q : Config}

lemma Block.nonzeroY (h : Block (fun i => (m i : ℂ)) P S x y d)
    {i j} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) : y i - y j ≠ 0 := by
  intro e
  have eq := h.tie i hi j hj ne
  rw [e,mul_zero,mul_zero] at eq
  exact zero_ne_one eq

/-- Either all stress coefficients vanish or a single active edge
forces a common affine slope for the entire group. -/
lemma Block.small_slope (h : Block (fun i => (m i : ℂ)) P S x y d)
    (hm : ∀ i, 0 < m i) (card : S.card ≤ 3)
    {a : ℝ} (ha : a ^ 3 = total S m) : OneSlope S m x y d := by
  classical
  by_cases act : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (total S m : ℂ)*d i j ^ 3 ≠ 1
  · obtain ⟨i,hi,j,hj,ij,active⟩ := act
    obtain ⟨k,hk⟩ : ∃ k : ℂ, ∀ l ∈ S, l ≠ j → x i - x l = k * (y i - y l) := by
      by_cases third : ∃ l ∈ S, l ≠ i ∧ l ≠ j
      · obtain ⟨l,hl,li,lj⟩ := third
        refine ⟨(x i-x l)/(y i-y l),?_⟩
        intro v hv vj
        rcases three_cover card hi hj hl ij li lj hv with rfl|rfl|rfl
        · simp
        · contradiction
        · exact (div_mul_cancel₀ _ (h.nonzeroY hi hl li.symm)).symm
      · refine ⟨0,?_⟩
        intro v hv vj
        have vi : v = i := by_contra fun ne => third ⟨v,hv,ne,vj⟩
        simp [vi]
    let f := fun l => (m l : ℂ) * ((total S m : ℂ) * d i l ^ 3 - 1) *
        ((x i-x l) - k * (y i-y l))
    have eq : ∑ l ∈ S, f l = 0 := by
      have zx : PartRows S m x d := h.zrow
      have wy : PartRows S m y d := h.wrow
      have ex := zx.net h.sym ha 1 i hi
      have ey := wy.net h.sym ha 1 i hi
      simp only [mul_pow,← Complex.ofReal_pow,ha,one_mul] at ex ey
      calc
        _ = ∑ l ∈ S, ((m l : ℂ) * ((total S m : ℂ) * d i l ^ 3 - 1) * (x i-x l) -
            k * ((m l : ℂ) * ((total S m : ℂ) * d i l ^ 3 - 1) * (y i-y l))) := by
          exact Finset.sum_congr rfl fun l _ => by unfold f; ring
        _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,ex,ey,mul_zero,sub_zero]
    have ez : ∑ l ∈ S.erase j, f l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      obtain ⟨ne,hl'⟩ := Finset.mem_erase.mp hl
      unfold f
      rw [hk l hl' ne,sub_self,mul_zero]
    rw [← Finset.sum_erase_add _ _ hj,ez,zero_add] at eq
    have aj : x i - x j = k * (y i - y j) := by
      have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr (hm j).ne') (sub_ne_zero.mpr active)
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hn)
    have all (l) (hl : l ∈ S) : x i - x l = k * (y i - y l) := by
      by_cases ne : l = j
      · subst l; exact aj
      exact hk l hl ne
    refine ⟨k,fun r hr s hs _ _ => ?_⟩
    linear_combination all s hs - all r hr
  exact ⟨0,fun i hi j hj ne he => (act ⟨i,hi,j,hj,ne,he⟩).elim⟩

lemma scalar_le_four (card : S.card ≤ 4) (hm : ∀ i, 0 < m i)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (h : ScalarRows S m x d)
    (act : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i j ^ 3 ≠ 1 → d i j ^ 2 * (x i-x j)^2 = 1) :
    (pairSum S m d).re ≤ 4/3 * weight S m := by
  obtain ⟨T,st,ct⟩ := Finset.exists_superset_card_eq card (by decide)
  obtain ⟨g,hg⟩ := Gap.test_function ct (fun i => (x i).re)
  rw [← work sym h g]
  unfold pairSum weight
  simp_rw [Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases ij : i = j
  · subst j; simp [adjusted,diag]
  rw [if_neg ij,mul_comm (4/3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hm i) (hm j)).le
  apply either_edge (act i hi j hj ij)
  rw [Complex.sub_re,neg_sub,neg_sub]
  exact hg i (st hi) j (st hj)

theorem Local.small_energy (h : Local μ q S) (hm : 0 < μ)
    (card : S.card ≤ 3) {a : ℝ} (ap : 0 < a) (ha : a^3 = total S (mass μ)) :
    a * (2 * portion S (mass μ) q) ≤ 4/3 * weight S (mass μ) := by
  obtain ⟨x,y,d,h⟩ := h
  obtain ⟨k,hk⟩ := h.small_slope (mass_pos hm) card ha
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  have Y : PartRows S (mass μ) y d := h.wrow
  have H := Y.net h.sym ha (r/a)
  have hs (i j) : (a : ℂ) * d i j = a * d j i := by rw [h.sym]
  have hd (i) : (a : ℂ) * d i i = 0 := by rw [h.diag,mul_zero]
  have eq : pairSum S (mass μ) (fun i j => (a : ℂ) * d i j) =
      (a : ℂ) * pairSum S (mass μ) d := by
    unfold pairSum
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← h.virial,← Complex.re_ofReal_mul,← eq]
  refine scalar_le_four (card.trans (by decide)) (mass_pos hm) hs hd H ?_
  intro i hi j hj ij active
  rw [mul_pow,← Complex.ofReal_pow,ha] at active
  have e := h.tie i hi j hj ij
  rw [hk i hi j hj ij active] at e
  have nz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ap.ne'
  rw [← mul_sub,mul_pow,mul_pow,div_pow,hr]
  calc
    _ = d i j ^ 2 * (k * (y i - y j) * (y i - y j)) := by field_simp
    _ = 1 := e

end
end Six.Angle
#print axioms Six.Angle.Local.small_energy

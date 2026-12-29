import CrossResidue

/-! The two cliques in Chang–Chen 88 have opposite scales. We scale
them separately and keep one and the same inverse-distance array.
Neither a power series nor a choice of square-root signs is used. -/
namespace Six
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {b : V.ValueGroup} {S : Finset I} {a : K}

def factor (S : Finset I) (a : K) (i : I) : K := if i ∈ S then a else a⁻¹
def scaled (S : Finset I) (a : K) (x : Point) (i : I) := factor S a i * x i

lemma Cover.cross (g : Cover V z w u b S Sᶜ) : Cross V b S z w := by
  refine ⟨zero_lt_one.trans g.core.large,?_,?_⟩
  · intro i hi
    have hn : i ∉ Sᶜ := by simp [hi]
    exact ⟨g.wing.outside i hn,g.left i hn⟩
  · intro i hi
    exact ⟨g.core.outside i (Finset.mem_compl.mp hi),g.right i (Finset.mem_compl.mp hi)⟩

lemma Cover.reverse (g : Cover V z w u b S Sᶜ) : Cover V w z u b Sᶜ Sᶜᶜ := by
  rw [compl_compl]
  exact ⟨g.wing,g.core,g.right,g.left⟩

lemma Cover.cross_size (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    {i j : I} (ne : ¬ (i ∈ S ↔ j ∈ S)) : V.valuation (u i j) * b = 1 := by
  by_cases hi : i ∈ S
  · have hj : j ∈ Sᶜ := Finset.mem_compl.mpr fun hj => ne (iff_of_true hi hj)
    exact (g.cross.sizes h hi hj).2.2
  · have hj : j ∈ S := by_contra fun hj => ne (iff_of_false hi hj)
    rw [h.symm]
    exact (g.cross.sizes h hj (Finset.mem_compl.mpr hi)).2.2

lemma Cover.cross_small (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    {i j : I} (ne : ¬ (i ∈ S ↔ j ∈ S)) : V.valuation (u i j) < 1 := by
  have h1 := g.cross_size h ne
  exact lt_of_mul_lt_mul_right (h1.trans_lt (by rw [one_mul]; exact g.core.large)) g.cross.pos.le

lemma Cover.inv_bound (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) (i j : I) : V.valuation (u i j) ≤ 1 := by
  by_cases e : i = j
  · simp [e,h.diag]
  by_cases side : i ∈ S ↔ j ∈ S
  · by_cases hi : i ∈ S
    · exact (separated hm h hv g.core hi (side.mp hi) e).2.1.le
    · exact (separated hm h.swap hv g.wing (Finset.mem_compl.mpr hi)
        (Finset.mem_compl.mpr (mt side.mpr hi)) e).2.1.le
  exact (g.cross_small h side).le

lemma Cover.factor_bound (g : Cover V z w u b S Sᶜ) (ha : V.valuation a = b)
    (i : I) : V.valuation (factor S a i) ≤ b := by
  unfold factor
  split
  · exact ha.le
  · rw [map_inv₀,ha]
    exact (inv_le_one_of_one_le₀ g.core.large.le).trans g.core.large.le

lemma Cover.small_product (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    {i j : I} (ne : ¬ (i ∈ S ↔ j ∈ S)) :
    V.valuation (u i j) ^ 3 * b * b < 1 := by
  have eh := g.cross_size h ne
  calc
    _ = V.valuation (u i j) * (V.valuation (u i j) * b) ^ 2 := by
      simp only [pow_succ,pow_zero]; ac_rfl
    _ < 1 := by rw [eh,one_pow,mul_one]; exact g.cross_small h ne

lemma Cover.scaled_bound (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) (ha : V.valuation a = b) (i : I) :
    V.valuation (scaled S a z i) ≤ 1 := by
  unfold scaled
  rw [← h.left.2 i,Finset.mul_sum]
  apply V.valuation.map_sum_le
  intro j _
  have m1 : V.valuation (m μ j) = 1 :=
    const_unit hv _ (Complex.ofReal_ne_zero.mpr (mass_pos hm j).ne')
  rw [map_mul,map_mul,map_mul,m1,one_mul,map_pow]
  by_cases ij : i = j
  · simp [ij]
  by_cases side : i ∈ S ↔ j ∈ S
  · by_cases hi : i ∈ S
    · obtain ⟨_,he,hf⟩ := separated hm h hv g.core hi (side.mp hi) ij
      rw [factor,if_pos hi,ha,he,one_pow,one_mul,hf]
    · obtain ⟨he,hu,_⟩ := separated hm h.swap hv g.wing (Finset.mem_compl.mpr hi)
        (Finset.mem_compl.mpr (mt side.mpr hi)) ij
      rw [factor,if_neg hi,map_inv₀,ha,hu,one_pow,one_mul,he,inv_mul_cancel₀ g.cross.pos.ne']
  · rw [mul_left_comm,← mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (g.factor_bound ha i) zero_le)
      (V.valuation.map_sub_le (g.wing.bound i) (g.wing.bound j)) zero_le zero_le).trans
      (g.small_product h side).le

lemma Cover.row_error (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) (ha : V.valuation a = b) (i : I) :
    V.valuation ((∑ j, m μ j * u i j ^ 3 *
      (scaled S a z i - scaled S a z j)) - scaled S a z i) < 1 := by
  have hi : scaled S a z i = factor S a i *
      (∑ j, m μ j * u i j ^ 3 * (z i - z j)) := by rw [h.left.2]; rfl
  rw [Finset.mul_sum] at hi
  suffices G : V.valuation ((∑ j, m μ j * u i j ^ 3 *
      (scaled S a z i - scaled S a z j)) -
      ∑ j, factor S a i * (m μ j * u i j ^ 3 * (z i - z j))) < 1 by
    rwa [← hi] at G
  rw [← Finset.sum_sub_distrib]
  apply smallSum zero_lt_one
  intro j _
  have e : m μ j * u i j ^ 3 * (scaled S a z i - scaled S a z j) -
      factor S a i * (m μ j * u i j ^ 3 * (z i - z j)) =
      m μ j * u i j ^ 3 * (factor S a i - factor S a j) * z j := by
    unfold scaled
    ring
  rw [e]
  by_cases side : i ∈ S ↔ j ∈ S
  · simp [factor,side]
  have m1 : V.valuation (m μ j) = 1 :=
    const_unit hv _ (Complex.ofReal_ne_zero.mpr (mass_pos hm j).ne')
  rw [map_mul,map_mul,map_mul,m1,one_mul,map_pow]
  have hsub := V.valuation.map_sub_le (g.factor_bound ha i) (g.factor_bound ha j)
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hsub zero_le)
    (g.wing.bound j) zero_le zero_le) (g.small_product h side)

end
end Six
#print axioms Six.Cover.scaled_bound
#print axioms Six.Cover.row_error

import ApplyForty

/-! An isolated set containing all circles of one colour and forming a
complete set of maximal strokes in that colour. The triangle argument
also appears in Peng's No. 88 FIRST_LIMIT.md, December 27, 2026. -/
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

section Field
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {M z w : Coords F} {u : Matrix6 F} {v : Valuation F Γ} {b : Γ}

structure Clique (v : Valuation F Γ) (w : Coords F) (u : Matrix6 F)
    (b : Γ) (S : Finset I) : Prop where
  large : 1 < b
  bound : ∀ i, v (w i) ≤ b
  outside : ∀ i, i ∉ S → v (w i) < b
  present : ∃ i ∈ S, v (w i) = b
  complete : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v (force u w i j) = b

variable {S : Finset I}

lemma Clique.far_vertex (g : Clique v w u b S)
    (mass : ∀ k, v (M k) = 1) (total : v (∑ k ∈ S, M k) = 1)
    (center : ∑ k, M k * w k = 0) (i : I) :
    ∃ k ∈ S, v (w i - w k) = b := by
  obtain ⟨l,hl,el⟩ := g.present
  rcases (g.bound i).eq_or_lt with ei|ei
  · by_contra! hx
    let f := fun k => (if k ∈ S then M k * w i else 0) - M k * w k
    have sm : v (∑ k, f k) < b := by
      refine smallSum (zero_lt_one.trans g.large) ?_
      intro k _
      unfold f
      split
      next hk =>
        rw [← mul_sub,map_mul,mass,one_mul]
        exact (v.map_sub_le (g.bound i) (g.bound k)).lt_of_ne (hx k hk)
      next hk =>
        rw [zero_sub,v.map_neg,map_mul,mass,one_mul]
        exact g.outside k hk
    unfold f at sm
    rw [Finset.sum_sub_distrib,center,sub_zero,← Finset.sum_filter] at sm
    have es : Finset.univ.filter (fun k => k ∈ S) = S := by ext; simp
    rw [es,← Finset.sum_mul,map_mul,total,one_mul,ei] at sm
    exact (lt_irrefl _ sm)
  · exact ⟨l,hl,(v.map_sub_eq_of_lt_right (ei.trans_eq el.symm)).trans el⟩

lemma Clique.unit_pair (g : Clique v w u b S) (h : Laws M z w u)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (far : v (w i - w j) = b) :
    v (u i j) = 1 ∧ b * v (z i - z j) = 1 := by
  have bp := zero_lt_one.trans g.large
  have ne : i ≠ j := by
    rintro rfl
    rw [sub_self,map_zero] at far
    exact bp.ne far
  have hf := g.complete i hi j hj ne
  have ht := hf
  rw [force,map_mul,map_pow,far] at ht
  have he : v (u i j) = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
    rw [one_pow]
    exact mul_right_cancel₀ bp.ne' (ht.trans (one_mul b).symm)
  exact ⟨he,by rw [← hf,← map_mul,h.dual i j ne,he]⟩

lemma Clique.separation (g : Clique v w u b S) (h : Laws M z w u)
    (mass : ∀ k, v (M k) = 1) (total : v (∑ k ∈ S, M k) = 1)
    (center : ∑ k, M k * w k = 0)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    v (w i - w j) = b ∧ v (u i j) = 1 ∧ b * v (z i - z j) = 1 := by
  suffices E : v (w i - w j) = b from ⟨E,g.unit_pair h hi hj E⟩
  by_contra hn
  have small := (v.map_sub_le (g.bound i) (g.bound j)).lt_of_ne hn
  obtain ⟨k,hk,ek⟩ := g.far_vertex mass total center i
  have jk : v (w j - w k) = b := by
    rw [shift,ek]
    rwa [v.map_sub_swap,ek]
  have e1 := (g.unit_pair h hi hk ek).2
  have e2 := (g.unit_pair h hj hk jk).2
  have le : b * v (z i - z j) ≤ 1 := by
    rw [← sub_add_sub_cancel (z i) (z k) (z j)]
    apply (mul_le_mul_of_nonneg_left (v.map_add ..) (show 0 ≤ b from zero_le)).trans
    rw [v.map_sub_swap (z k),mul_left_cancel₀ (zero_lt_one.trans g.large).ne'
      (e1.trans e2.symm),max_self,e2]
  have hf := g.complete i hi j hj ne
  have hu : v (u i j) ≤ 1 := by
    rw [← h.dual i j ne,map_mul,hf]
    exact le
  rw [force,map_mul,map_pow] at hf
  exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)).not_gt (small.trans_eq hf.symm)

end Field

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}

lemma separated (hm : 0 < μ) (H : Equations μ c u z w) (hV : underC V)
    {b} {S : Finset I} (g : Clique V.valuation w u b S)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    V.valuation (w i - w j) = b ∧ V.valuation (u i j) = 1 ∧
      b * V.valuation (z i - z j) = 1 := by
  have h : Laws (m μ) z w u := cut_laws H (Equiv.refl _)
  have hu (k : I) : V.valuation (m μ k) = 1 :=
    const_unit hV _ (Complex.ofReal_ne_zero.mpr (mass_pos hm k).ne')
  refine g.separation h hu ?_ H.right.1 hi hj ne
  have s : 0 < ∑ k ∈ S, mass μ k :=
    Finset.sum_pos (fun k _ => mass_pos hm k) (by obtain ⟨l,hl,_⟩ := g.present; exact ⟨l,hl⟩)
  simpa only [m,Complex.ofReal_sum,map_sum] using
    const_unit hV _ (Complex.ofReal_ne_zero.mpr s.ne')

end
end Six
#print axioms Six.separated

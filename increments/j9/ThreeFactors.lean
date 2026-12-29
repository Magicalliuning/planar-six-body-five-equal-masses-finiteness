import WeightRules
/-! A product substitute for the order-count step in Jandhyala §15.
The local saving is cubic, whereas each other factor can cost at most
one power. Products of at most three relevant factors have no poles. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {i j k l : I}

lemma Binary.separates (B : Binary V z i j) (ki : k ≠ i) (kj : k ≠ j) :
    V.valuation (z i) ≠ V.valuation (z k) := by
  intro e
  have h := mem_level.mpr e.symm
  rw [B.pair,Finset.mem_insert,Finset.mem_singleton] at h
  exact h.elim ki kj

lemma Binary.endpoint (B : Binary V z k l)
    (e : V.valuation (z i) ≠ V.valuation (z j)) :
    i = k ∨ i = l ∨ j = k ∨ j = l := by
  obtain ⟨b,_,hb⟩ := B.rest
  by_contra! h
  have a : i ∈ level V z b := by rw [hb]; simp [h.1,h.2.1]
  have c : j ∈ level V z b := by rw [hb]; simp [h.2.2.1,h.2.2.2]
  exact e ((mem_level.mp a).trans (mem_level.mp c).symm)

structure Setting (μ : ℝ) (q : Config) (z w : Point) (u : Edges) : Prop where
  hm : 0 < μ
  F : FamilyPoint μ q z w u
  rad : radii q z w
  off : ∀ i, q i ≠ 0

lemma Setting.units (s : Setting μ q z w u) (hv : underC V) :
    Units V z w := units_of_off_center hv s.rad s.off

lemma Setting.split (s : Setting μ q z w u) (hv : underC V)
    (ne : V.valuation (z i) ≠ V.valuation (z j)) :
    (∃ t, Binary V z i t) ∨ ∃ t, Binary V z j t := by
  obtain ⟨k,l,B⟩ := two_four s.hm s.F s.rad s.off hv ne
  rcases B.endpoint ne with rfl|rfl|rfl|rfl
  · exact .inl ⟨_,B⟩
  · exact .inl ⟨_,B.symm⟩
  · exact .inr ⟨_,B⟩
  · exact .inr ⟨_,B.symm⟩

lemma Setting.nonzero (s : Setting μ q z w u) (e : Edge z i j)
    (ki : k ≠ i) (kj : k ≠ j) : weightFn μ z w i k ≠ 0 := by
  obtain ⟨V,hv,B⟩ := e
  exact weight_nonzero hv s.hm (s.units hv) (B.separates ki kj)

lemma bounded_nonzero {x : K} (hx : x ≠ 0)
    (h : ∀ V : ValuationSubring K, underC V → V.valuation x ≤ 1) (hv : underC V) :
    V.valuation x = 1 := by
  have f := (fixed_iff_bounded x).mpr fun v hu => (v.valuation_le_one_iff x).mp (h v hu)
  exact f.unit hv hx

def product3 (μ : ℝ) (z w : Point) (i j k l m n : I) :=
  weightFn μ z w i j * weightFn μ z w k l * weightFn μ z w m n

lemma Setting.cubic (s : Setting μ q z w u) (hv : underC V)
    (B : Binary V z i j) (k l m n : I) :
    V.valuation (product3 μ z w i j k l m n) < 1 := by
  obtain ⟨D,hd,save,cost⟩ := B.weights s.hm s.F s.rad s.off hv
  have hp := zero_lt_one.trans hd
  rw [product3,map_mul,map_mul]
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [one_mul]
  apply lt_of_le_of_lt _ hd
  apply le_trans _ save
  rw [show D^3 = D*D*D by rw [pow_succ,sq],← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (cost k l) zero_le) (cost m n) zero_le zero_le) zero_le

lemma Setting.product_small (s : Setting μ q z w u) (hv : underC V)
    {a b c d e f : I}
    (B : Binary V z a b ∨ Binary V z c d ∨ Binary V z e f) :
    V.valuation (product3 μ z w a b c d e f) < 1 := by
  rcases B with B|B|B
  · exact s.cubic hv B _ _ _ _
  · rw [show product3 μ z w a b c d e f = product3 μ z w c d a b e f by
      unfold product3; ac_rfl]
    exact s.cubic hv B _ _ _ _
  · rw [show product3 μ z w a b c d e f = product3 μ z w e f a b c d by
      unfold product3; ac_rfl]
    exact s.cubic hv B _ _ _ _

theorem Setting.escape (s : Setting μ q z w u) (ij : Edge z i j)
    {a b c d : I} (nz : product3 μ z w i j a b c d ≠ 0) :
    ∃ V : ValuationSubring K, underC V ∧ ¬Binary V z i j ∧ ¬Binary V z a b ∧
      ¬Binary V z c d ∧ (V.valuation (z i) ≠ V.valuation (z j) ∨
      V.valuation (z a) ≠ V.valuation (z b) ∨ V.valuation (z c) ≠ V.valuation (z d)) := by
  classical
  obtain ⟨V,hv,B⟩ := ij
  have bad : ¬ ∀ v : ValuationSubring K, underC v →
      v.valuation (product3 μ z w i j a b c d) ≤ 1 :=
    fun h => (s.cubic hv B a b c d).ne (bounded_nonzero nz h hv)
  push Not at bad
  obtain ⟨v,u₀,out⟩ := bad
  have avoid : ¬(Binary v z i j ∨ Binary v z a b ∨ Binary v z c d) :=
    fun E => out.not_ge (s.product_small u₀ E).le
  rw [not_or,not_or] at avoid
  refine ⟨v,u₀,avoid.1,avoid.2.1,avoid.2.2,?_⟩
  by_contra! h
  rw [product3,map_mul,map_mul] at out
  have U := s.units u₀
  exact out.not_ge (mul_le_one₀ (mul_le_one₀ (weight_same u₀ s.hm U h.1) zero_le
    (weight_same u₀ s.hm U h.2.1)) zero_le (weight_same u₀ s.hm U h.2.2))

end
end Six.Angle
#print axioms Six.Angle.Setting.escape

import SplitScale

/-! A single polynomial chart for the two inner systems, the signed
crossed torque and the energy, with no hidden choice of leading phase. -/
namespace Six
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

structure Chart {R : Type*} [CommRing R] (M : I → R) (e : R) (S : Finset I)
    (x y : I → R) (d t : I → I → R) : Prop where
  symm : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  split : ∀ i j, ¬ (i ∈ S ↔ j ∈ S) → d i j = 0
  dist : ∀ i j, (i ∈ S ↔ j ∈ S) → i ≠ j →
    d i j ^ 2 * ((x i - x j) * (y i - y j)) = 1
  xrow : ∀ i, ∑ j, M j * d i j ^ 3 * (x i - x j) = x i
  yrow : ∀ i, ∑ j, M j * d i j ^ 3 * (y i - y j) = y i
  energy : ∑ i, ∑ j, M i * M j * d i j = 2 * e
  ties : ∀ i ∈ S, ∀ j ∈ Sᶜ, t i j ^ 2 * (x j * y i) = -1
  torque : ∑ i ∈ S, ∑ j ∈ Sᶜ, M i * M j * t i j = 0

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
    {b : V.ValueGroup} {S : Finset I} {a : K}

def coeffs (hv : underC V) (μ : ℝ) (i : I) : V := ⟨m μ i,hv _⟩

lemma row_reduce (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) (ha : V.valuation a = b)
    {d : I → I → V} (hd : ∀ i j, (d i j : K) = u i j)
    {x : I → V} (hx : ∀ i, (x i : K) = scaled S a z i) (i : I) :
    ∑ j, baseMap hv (mass μ j) * residue V (d i j) ^ 3 *
      (residue V (x i) - residue V (x j)) = residue V (x i) := by
  have E : residue V ((∑ j, coeffs hv μ j * d i j ^ 3 * (x i - x j)) - x i) = 0 := by
    rw [res_zero]
    change V.valuation ((SubringClass.subtype V) ((∑ j, coeffs hv μ j * d i j ^ 3 * (x i - x j)) - x i)) < 1
    simp only [map_sub,map_sum,map_mul,map_pow,SubringClass.subtype_apply,hx,hd]
    exact g.row_error h hm hv ha i
  simp only [map_sub,map_sum,map_mul,map_pow,sub_eq_zero] at E
  exact E

lemma inner_dist (ha : a ≠ 0) (h : Equations μ c u z w)
    {i j : I} (hs : i ∈ S ↔ j ∈ S) (hne : i ≠ j) :
    u i j ^ 2 * ((scaled S a z i - scaled S a z j) *
      (scaled Sᶜ a w i - scaled Sᶜ a w j)) = 1 := by
  have e : factor S a i * factor Sᶜ a i = 1 := by
    by_cases hi : i ∈ S
    · simp [factor,hi,ha]
    · simp [factor,hi,ha]
  have es : factor S a j = factor S a i := by simp [factor,hs]
  have et : factor Sᶜ a j = factor Sᶜ a i := by simp [factor,hs]
  unfold scaled
  rw [es,et,← mul_sub,← mul_sub,mul_mul_mul_comm,e,one_mul,h.dist i j hne]

lemma cross_tie (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    (ha : V.valuation a = b) {i j : I} (hi : i ∈ S) (hj : j ∈ Sᶜ)
    {X Y T : V} (hx : (X : K) = scaled S a z j)
    (hy : (Y : K) = scaled Sᶜ a w i) (ht : (T : K) = a * u i j) :
    (residue V T) ^ 2 * (residue V X * residue V Y) = -1 := by
  have ap : 0 < V.valuation a := ha.trans_gt g.cross.pos
  have an : a ≠ 0 := V.valuation.pos_iff.mp ap
  have zi : V.valuation (z i / a) < 1 := by
    rw [V.valuation.map_div,div_lt_one₀ ap,ha]
    exact (g.cross.core i hi).1
  have wj : V.valuation (w j / a) < 1 := by
    rw [V.valuation.map_div,div_lt_one₀ ap,ha]
    exact (g.cross.wing j hj).1
  let Z : V := ⟨_,(V.valuation_le_one_iff _).mp zi.le⟩
  let W : V := ⟨_,(V.valuation_le_one_iff _).mp wj.le⟩
  have hz : residue V Z = 0 := (res_zero Z).mpr zi
  have hw : residue V W = 0 := (res_zero W).mpr wj
  have xj : (X : K) = z j / a := by
    rw [hx,scaled,factor,if_neg (Finset.mem_compl.mp hj),div_eq_inv_mul]
  have yi : (Y : K) = w i / a := by
    rw [hy,scaled,factor,if_neg (by simp [hi]),div_eq_inv_mul]
  have eq : T ^ 2 * ((Z - X) * (Y - W)) = 1 := by
    apply Subtype.ext
    change (T : K)^2 * ((z i / a - X.val) * (Y.val - w j / a)) = 1
    rw [ht,xj,yi,← sub_div,← sub_div,mul_pow,div_mul_div_comm,← sq]
    have ij : i ≠ j := by rintro rfl; exact (Finset.mem_compl.mp hj) hi
    calc
      _ = u i j ^ 2 * ((z i - z j) * (w i - w j)) := by field_simp
      _ = 1 := h.dist i j ij
  have E := congrArg (residue V) eq
  simp only [map_mul,map_pow,map_sub,map_one,hz,hw,zero_sub,sub_zero,neg_mul,mul_neg] at E
  exact neg_eq_iff_eq_neg.mp E

theorem residue_chart (g : Cover V z w u b S Sᶜ) (h : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) (ha : V.valuation a = b) :
    ∃ x y d t, Chart (fun i => baseMap hv (mass μ i)) (baseMap hv c) S x y d t := by
  let X : I → V := fun i => ⟨_,(V.valuation_le_one_iff _).mp (g.scaled_bound h hm hv ha i)⟩
  let Y : I → V := fun i => ⟨_,(V.valuation_le_one_iff _).mp
    (g.reverse.scaled_bound h.swap hm hv ha i)⟩
  let D : I → I → V := fun i j => ⟨_,(V.valuation_le_one_iff _).mp (g.inv_bound h hm hv i j)⟩
  let T : I → I → V := fun i j =>
    if e : i ∈ S ∧ j ∈ Sᶜ then
      ⟨a * u i j, by
        rw [← V.valuation_le_one_iff,map_mul,ha,mul_comm,(g.cross.sizes h e.1 e.2).2.2]⟩
    else 0
  have hd (i j) : (D i j : K) = u i j := rfl
  have hx (i) : (X i : K) = scaled S a z i := rfl
  have hy (i) : (Y i : K) = scaled Sᶜ a w i := rfl
  have ht {i j : I} (hi : i ∈ S) (hj : j ∈ Sᶜ) : (T i j : K) = a * u i j := by
    simp [T,hi,Finset.mem_compl.mp hj]
  refine ⟨fun i => residue V (X i),fun i => residue V (Y i),
    fun i j => residue V (D i j),fun i j => residue V (T i j),?_,?_,?_,?_,
    row_reduce g h hm hv ha hd hx,row_reduce g.reverse h.swap hm hv ha hd hy,?_,?_,?_⟩
  · exact fun i j => congrArg (residue V) (Subtype.ext (h.symm i j) : D i j = D j i)
  · intro i
    rw [show D i i = 0 from Subtype.ext (h.diag i),map_zero]
  · exact fun i j ne => (res_zero _).mpr (g.cross_small h ne)
  · intro i j hs ne
    have eq : D i j ^ 2 * ((X i - X j) * (Y i - Y j)) = 1 :=
      Subtype.ext (inner_dist (V.valuation.pos_iff.mp (ha.trans_gt g.cross.pos)) h hs ne)
    simpa only [map_mul,map_sub,map_pow,map_one] using congrArg (residue V) eq
  · let e : V := ⟨constC c,hv _⟩
    have ee : (∑ i, ∑ j, coeffs hv μ i * coeffs hv μ j * D i j) = 2 * e := by
      apply Subtype.ext
      change (SubringClass.subtype V) (∑ i, ∑ j, coeffs hv μ i * coeffs hv μ j * D i j) =
        (SubringClass.subtype V) (2 * e)
      simp only [map_sum,map_mul,map_ofNat,SubringClass.subtype_apply,hd]
      exact h.energy
    have E := congrArg (residue V) ee
    simp only [map_sum,map_mul,map_ofNat] at E
    exact E
  · exact fun i hi j hj => cross_tie g h ha hi hj (hx j) (hy i) (ht hi hj)
  · have e : residue V (∑ i ∈ S, ∑ j ∈ Sᶜ, coeffs hv μ i * coeffs hv μ j * T i j) = 0 := by
      rw [res_zero]
      change V.valuation ((SubringClass.subtype V) _) < 1
      simp only [map_sum,map_mul,SubringClass.subtype_apply]
      have ee : (∑ i ∈ S, ∑ j ∈ Sᶜ, m μ i * m μ j * (T i j : K)) =
          ∑ i ∈ S, ∑ j ∈ Sᶜ, m μ i * m μ j * (a * u i j) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [ht hi hj]
      have t := cross_cancellation g.cross h hm hv ha
      rw [← ee] at t
      exact t
    simp only [map_sum,map_mul] at e
    exact e

end
end Six
#print axioms Six.residue_chart

import NoInternalPole
/-! Specialize a regular, noncentral level. We keep the individual
squared radii as polynomial equations with coefficients in ℂ. -/
namespace Six.Angle
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

structure Block {R : Type*} [CommRing R] (M P : I → R) (S : Finset I)
    (x y : I → R) (d : I → I → R) : Prop where
  sym : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  rad : ∀ i ∈ S, x i * y i = P i
  tie : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i j ^ 2 * ((x i - x j) * (y i - y j)) = 1
  zrow : ∀ i ∈ S, ∑ j ∈ S, M j * d i j ^ 3 * (x i - x j) = x i
  wrow : ∀ i ∈ S, ∑ j ∈ S, M j * d i j ^ 3 * (y i - y j) = y i

variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S : Finset I} {b : V.ValueGroup} {a : K}

lemma Units.local_row (U : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (es : S = level V z b)
    (ha : V.valuation a * b = 1) {X : I → V} {D : I → I → V}
    (hx : ∀ j ∈ S, (X j : K) = a * z j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, (D i j : K) = u i j) {i} (hi : i ∈ S) :
    ∑ j ∈ S, baseMap hv (mass μ j) * residue V (D i j) ^ 3 *
       (residue V (X i) - residue V (X j)) = residue V (X i) := by
  have e : V.valuation (a * outsideForce μ u z S i) < 1 := by
    rw [map_mul]
    have ap : 0 < V.valuation a := pos_of_ne_zero (by intro eq; simp [eq] at ha)
    rw [es] at hi ⊢
    exact (mul_lt_mul_of_pos_left (U.external E hv hm hi) ap).trans_eq ha
  have exactRow : ((∑ j ∈ S, coeffs hv μ j * D i j ^ 3 * (X i - X j) : V) : K) =
      a * (∑ j ∈ S, m μ j * force u z i j) := by
    change (SubringClass.subtype V) _ = _
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [map_mul,map_pow,map_sub,SubringClass.subtype_apply,hx i hi,hx j hj,hd i hi j hj]
    change m μ j * u i j ^ 3 * (a * z i - a * z j) = _
    unfold force
    ring
  have E₀ : residue V (X i - ∑ j ∈ S, coeffs hv μ j * D i j ^ 3 * (X i - X j)) = 0 := by
    rw [res_zero]
    change V.valuation ((X i : K) -
      ((∑ j ∈ S, coeffs hv μ j * D i j ^ 3 * (X i - X j) : V) : K)) < 1
    rw [exactRow,hx i hi,← mul_sub,show z i - (∑ j ∈ S, m μ j * force u z i j) =
        outsideForce μ u z S i from sub_eq_of_eq_add' (cut_identity E S i).symm]
    exact e
  simp only [map_sub,map_sum,map_mul,map_pow,sub_eq_zero] at E₀
  exact E₀.symm

lemma Units.residue_block (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (r : radii q z w) (es : S = level V z b)
    (card : S.card ≤ 3) (nonempty : S.Nonempty) :
    ∃ x y d, Block (fun i => baseMap hv (mass μ i)) (fun i => baseMap hv (‖q i‖ ^ 2 : ℝ))
      S x y d := by
  obtain ⟨l,hl⟩ := nonempty
  have val (i : I) (hi : i ∈ S) := mem_level.mp (show i ∈ level V z b by rwa [← es])
  let a := z l
  have ha : V.valuation a = b := val l hl
  have bp := (H.left l).trans_eq ha
  have hn := V.valuation.pos_iff.mp ((H.left l) : 0 < V.valuation a)
  have mx (i : I) (hi : i ∈ S) : a⁻¹ * z i ∈ V := by
    rw [← V.valuation_le_one_iff,map_mul,map_inv₀,ha,val i hi,inv_mul_cancel₀ bp.ne']
  have my (i : I) (hi : i ∈ S) : a * w i ∈ V := by
    rw [← V.valuation_le_one_iff,map_mul,ha,H.rev,val i hi,mul_inv_cancel₀ bp.ne']
  have md (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) : u i j ∈ V := by
    rw [← V.valuation_le_one_iff]
    subst S
    exact H.regular E hv hm card hi hj
  let X : I → V := fun i => if hi : i ∈ S then ⟨_,mx i hi⟩ else 0
  let Y : I → V := fun i => if hi : i ∈ S then ⟨_,my i hi⟩ else 0
  let D : I → I → V := fun i j =>
    if h : i ∈ S ∧ j ∈ S then ⟨_,md i h.1 j h.2⟩ else 0
  have hx (i) (hi : i ∈ S) : (X i : K) = a⁻¹ * z i := by simp [X,hi]
  have hy (i) (hi : i ∈ S) : (Y i : K) = a * w i := by simp [Y,hi]
  have hd (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (D i j : K) = u i j := by simp [D,hi,hj]
  refine ⟨fun i => residue V (X i), fun i => residue V (Y i),
    fun i j => residue V (D i j),?_,?_,?_,?_,?_,?_⟩
  · intro i j
    apply congrArg (residue V)
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact Subtype.ext ((hd i hi j hj).trans ((E.symm i j).trans (hd j hj i hi).symm))
      · simp [D,hj]
    · simp [D,hi]
  · intro i
    rw [show D i i = 0 from ?_,map_zero]
    by_cases hi : i ∈ S
    · exact Subtype.ext ((hd i hi i hi).trans (E.diag i))
    · simp [D,hi]
  · intro i hi
    rw [← map_mul]
    apply congrArg (residue V)
    apply Subtype.ext
    change (X i : K) * (Y i : K) = constC ((‖q i‖^2 : ℝ) : ℂ)
    rw [hx i hi,hy i hi,mul_mul_mul_comm,inv_mul_cancel₀ hn,one_mul,r i]
  · intro i hi j hj ne
    have e : D i j ^ 2 * ((X i-X j)*(Y i-Y j)) = 1 := by
      apply Subtype.ext
      change (D i j : K)^2 * (((X i:K)-X j)*((Y i:K)-Y j)) = 1
      rw [hd i hi j hj,hx i hi,hx j hj,hy i hi,hy j hj,← mul_sub,← mul_sub,
          mul_mul_mul_comm,inv_mul_cancel₀ hn,one_mul,E.dist i j ne]
    simpa only [map_mul,map_pow,map_sub,map_one] using congrArg (residue V) e
  · exact fun i hi => H.local_row E hv hm es (a := a⁻¹) (by
      rw [map_inv₀,ha,inv_mul_cancel₀ bp.ne']) hx hd hi
  · have ew : S = level V w b⁻¹ := es.trans (H.inverse_level b).symm
    exact fun i hi => H.swap.local_row E.swap hv hm ew (a := a) (by
      rw [ha,mul_inv_cancel₀ bp.ne']) hy hd hi

end
end Six.Angle
#print axioms Six.Angle.Units.residue_block

import Clique
/-! The covers include the 4+2 split of #88 and the 4+3 split, sharing one
vertex, of #94. We keep the vertex sets arbitrary, including overlap. -/
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}

/-- An x-clique on T and a y-clique on S. Each exclusive vertex is
circled in its own colour. No restriction on circles in the overlap. -/
structure Cover (V : ValuationSubring K) (z w : Point) (u : Edges)
    (b : V.ValueGroup) (S T : Finset I) : Prop where
  core : Clique V.valuation w u b S
  wing : Clique V.valuation z u b T
  left : ∀ i, i ∉ T → V.valuation (w i) = b
  right : ∀ i, i ∉ S → V.valuation (z i) = b

lemma inside (hm : 0 < μ) (H : Equations μ c u z w) (hV : underC V)
    {b} {S : Finset I} (g : Clique V.valuation w u b S)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    V.valuation ((z i - z j) * (w i - w j)) = 1 := by
  obtain ⟨e,_,he⟩ := separated hm H hV g hi hj ne
  rw [map_mul,e,mul_comm,he]

lemma cover_bound (hm : 0 < μ) (H : Equations μ c u z w) (hV : underC V)
    {b} {S T : Finset I} (g : Cover V z w u b S T)
    (e : PairIdx) : 1 ≤ V.valuation (sep z w e) := by
  have cross (i j : I) (hi : i ∉ T) (hj : j ∉ S) :
      1 ≤ V.valuation ((z i - z j) * (w i - w j)) := by
    rw [map_mul,V.valuation.map_sub_eq_of_lt_right ((g.wing.outside i hi).trans_eq
      (g.right j hj).symm),V.valuation.map_sub_eq_of_lt_left ((g.core.outside j hj).trans_eq
      (g.left i hi).symm),g.left i hi,g.right j hj]
    exact one_le_mul_of_one_le_of_one_le g.core.large.le g.core.large.le
  rcases e with ⟨⟨i,j⟩,lt⟩
  change 1 ≤ V.valuation ((z i - z j) * (w i - w j))
  have ne : i ≠ j := lt.ne
  have fill (i : I) (hi : i ∉ S) : i ∈ T := by
    by_contra h
    exact (g.wing.outside i h).ne (g.right i hi)
  have inT (hi : i ∈ T) (hj : j ∈ T) :
      1 ≤ V.valuation ((z i - z j) * (w i - w j)) := by
    rw [mul_comm,inside hm H.swap hV g.wing hi hj ne]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · exact (inside hm H hV g.core hi hj ne).ge
    by_cases ht : i ∈ T
    · exact inT ht (fill j hj)
    exact cross i j ht hj
  by_cases ht : j ∈ T
  · exact inT (fill i hi) ht
  rw [map_mul,V.valuation.map_sub_swap (z i),V.valuation.map_sub_swap (w i),← map_mul]
  exact cross j i ht hi

def Covered (V : ValuationSubring K) (z w : Point) (u : Edges) : Prop :=
  ∃ b S T, Cover V z w u b S T

lemma covered_delta_pole (hm : 0 < μ) (H : Equations μ c u z w) (hV : underC V)
    (hb : Bad V (sep z w)) (g : Covered V z w u) : delta (sep z w) ∉ V := by
  obtain ⟨b,S,T,h⟩ := g
  obtain ⟨e,he⟩ := hb.2
  intro hd
  apply he
  rw [← V.valuation_le_one_iff, seven, map_prod]
  rw [← V.valuation_le_one_iff, delta, map_prod] at hd
  exact (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun _ _ => zero_le) (fun f _ _ => cover_bound hm H hV h f)).trans hd

/-- A normalized obstruction on a finite Δ-image cannot exhibit this cover.
The extra premise is about the scalar Δ alone. -/
theorem fixed_product_branch (hm : 0 < μ) (hd : (delta '' shapes μ).Finite)
    (hinf : (distanceSet μ).Infinite) :
    ∃ (c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K) (t : ℝ),
      0 < c ∧ (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 ∧ Equations μ c u z w ∧
      underC V ∧ Bad V (sep z w) ∧ 0 < t ∧ delta (sep z w) = constC t ∧
      ¬ HasForty V u z w ∧ ¬ HasForty V u w z ∧ ¬ Covered V z w u := by
  obtain ⟨d,V,hD,hV,hbad⟩ := (pole_iff hm).mp hinf
  have hmem := hD
  choose q hq he using hD
  let f := fun n => potential μ (squaredDistanceVector (q n))
  obtain ⟨z,hz⟩ := finite_constantR (energy_finite hm) (f := f)
    (fun n => ⟨_, ⟨q n,hq n,rfl⟩, rfl⟩)
  obtain ⟨n,hn⟩ := (seqC_const_iff (f := fun n => (f n : ℂ)) |>.mp hz).exists
  have H : seqR f = constC (inertia μ (q n)) := by
    rw [hz, ← hn]
    simp only [f, virial (hq n).2.2, one_mul]
  have eqs := produce_equations hq _ H
  have E : sep (lifts q Complex.I) (lifts q (-Complex.I)) = lifted d := by
    funext e
    rw [sep, lift_sep, lifted]
    congr 1
    funext n
    rw [he n]
    rfl
  obtain ⟨s,hs⟩ := finite_constantR hd (f := fun j => delta (d j))
    (fun j => ⟨d j,hmem j,rfl⟩)
  obtain ⟨k,hk⟩ := (seqC_const_iff (f := fun j => ((delta (d j) : ℝ) : ℂ)) |>.mp hs).exists
  rw [← E] at hbad
  have et : delta (sep (lifts q Complex.I) (lifts q (-Complex.I))) = constC (delta (d k) : ℝ) := by
    rw [E, hk]
    exact (prod_lift d Finset.univ).trans hs
  refine ⟨_,_,_,_,V,delta (d k),inertia_pos hm (hq n).1,energy_cube hm (hq n),
    eqs,hV,hbad,Finset.prod_pos (fun i _ => shape_pos (hmem k) i),et,
    not_forty hm eqs hV,not_forty hm eqs.swap hV,?_⟩
  intro g
  apply covered_delta_pole hm eqs hV hbad g
  rw [et]
  exact hV _

end
end Six
#print axioms Six.covered_delta_pole
#print axioms Six.fixed_product_branch

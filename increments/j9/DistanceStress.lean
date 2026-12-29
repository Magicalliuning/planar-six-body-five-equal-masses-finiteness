import RankOne

/-! The squared-distance form of the complex core equilibrium.
D is the signed, unscaled inverse distance. Its diagonal is zero. -/
namespace Six
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {D T : I → I → ℂ} {e : ℂ}

def squareArray (D : I → I → ℂ) (i j : I) : ℂ := (D i j ^ 2)⁻¹

lemma Chart.square_eq (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    squareArray D i j = (x i - x j)*(y i - y j) := by
  by_cases ij : i = j
  · subst j; simp [squareArray,h.diag]
  exact inv_eq_of_mul_eq_one_right (h.dist i j (iff_of_true hi hj) ij)

lemma Chart.distance_row (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    {u : I → ℂ} (st : stress_form S m x y D u) :
    ∃ r : ℂ, ∀ i ∈ S, ∑ j ∈ S, (m j : ℂ) * u j * squareArray D i j = r := by
  obtain ⟨_,_,h₀,hx,hy⟩ := st
  refine ⟨∑ j ∈ S, (m j : ℂ) * u j * (x j*y j),?_⟩
  intro i hi
  calc
    _ = ∑ j ∈ S, ((m j : ℂ) * u j * (x i*y i) -
        (m j : ℂ) * u j * y j * x i - (m j : ℂ) * u j * x j * y i +
        (m j : ℂ) * u j * (x j*y j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h.square_eq hi hj]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,h₀,hx,hy]
      ring

lemma d_cube_mul (D : I → I → ℂ) (i j : I) :
    D i j ^ 3 * squareArray D i j = D i j := by
  by_cases he : D i j = 0
  · simp [he]
  unfold squareArray
  field_simp

lemma Chart.dual_energy (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    {u : I → ℂ} (st : stress_form S m x y D u) :
    pairSum S m (squareArray D) = (total S m : ℂ) * pairSum S m D := by
  obtain ⟨r,hr⟩ := h.distance_row st
  have row (i : I) (hi : i ∈ S) :
      (∑ j ∈ S, (((m i * m j : ℝ) : ℂ) * squareArray D i j -
       (total S m : ℂ) * (((m i * m j : ℝ) : ℂ) * D i j))) =
      (m i : ℂ) * u i * r := by
    rw [← hr i hi,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Complex.ofReal_mul]
    by_cases ij : i = j
    · subst j; simp [squareArray,h.diag]
    have eq := st.2.1 i hi j hj ij
    calc
      _ = (m i : ℂ) * m j * (1 - (total S m : ℂ) * D i j ^ 3) * squareArray D i j := by
        linear_combination (m i : ℂ) * m j * (total S m : ℂ) * d_cube_mul D i j
      _ = _ := by rw [eq]; ring
  apply sub_eq_zero.mp
  unfold pairSum
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl row,← Finset.sum_mul,st.2.2.1,zero_mul]

/-- Data on which a complex energy bound for diagram 88 now suffices. -/
structure CoreStress (S : Finset I) (m : I → ℝ) (x y : I → ℂ)
    (D : I → I → ℂ) (u : I → ℂ) : Prop where
  stress_eq : stress_form S m x y D u
  const_row : ∃ r : ℂ, ∀ i ∈ S, ∑ j ∈ S, (m j : ℂ) * u j * squareArray D i j = r
  energy : pairSum S m (squareArray D) = (total S m : ℂ) * pairSum S m D
  nonunit : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (total S m : ℂ) * D i j ^ 3 ≠ 1

theorem Chart.core_stress (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) (nl : ¬ OneSlope S m x y D) :
    ∃ u, CoreStress S m x y D u := by
  obtain ⟨u,st⟩ := h.rank_one card hm nl
  refine ⟨u,st,h.distance_row st,h.dual_energy st,?_⟩
  intro i hi j hj ij eq
  have z := st.2.1 i hi j hj ij
  rw [eq,sub_self] at z
  exact (mul_ne_zero (st.1 i hi) (st.1 j hj)) z.symm

theorem rank_one_88 {μ c : ℝ} {u : Edges} {z w : Point} {V : ValuationSubring K}
    {b : V.ValueGroup} (hm : 0 < μ) (B : Balanced μ c u z w V b)
    (g : Cover V z w u b S Sᶜ) (card : S.card = 4) :
    ∃ X Y d t p, Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S X Y d t ∧
      ¬ OneSlope S (mass μ) X Y d ∧ CoreStress S (mass μ) X Y d p := by
  obtain ⟨X,Y,d,t,h,nl⟩ := surviving_88 hm B g card
  obtain ⟨p,hp⟩ := h.core_stress card (mass_pos hm) nl
  exact ⟨X,Y,d,t,p,h,nl,hp⟩

end
end Six
#print axioms Six.Chart.core_stress
#print axioms Six.rank_one_88

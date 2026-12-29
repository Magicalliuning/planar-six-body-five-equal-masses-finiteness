import Branches
/-! Unscaled edge relations for the two-clique chart. The combination
used here is the squared-distance term minus M times inverse distance.
This keeps the signs of D through every cancellation. -/
namespace Six
open Cut Gap
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y p : I → ℂ} {D T : I → I → ℂ} {e : ℂ}

def edgeK (m : I → ℝ) (p : I → ℂ) (D : I → I → ℂ) (i j : I) : ℂ :=
  ((m i : ℂ) * p i) * ((m j : ℂ) * p j) * squareArray D i j

lemma edgeK_sym (sym : ∀ i j, D i j = D j i) (m : I → ℝ) (p : I → ℂ) (i j : I) :
    edgeK m p D i j = edgeK m p D j i := by
  unfold edgeK squareArray
  rw [sym i j, mul_comm ((m i : ℂ) * p i)]

lemma edgeK_diag (diag : ∀ i, D i i = 0) (m : I → ℝ) (p : I → ℂ) (i : I) :
    edgeK m p D i i = 0 := by simp [edgeK,squareArray,diag]

lemma CoreStress.edge_formula (st : CoreStress S m x y D p)
    {i j} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    edgeK m p D i j = ((m i : ℂ) * m j) *
      (squareArray D i j - total S m * D i j) := by
  calc
    _ = (m i : ℂ) * m j * ((p i * p j) * squareArray D i j) := by unfold edgeK; ring
    _ = _ := by
      rw [← st.stress_eq.2.1 i hi j hj ne,sub_mul,one_mul,mul_assoc (total S m : ℂ),d_cube_mul]

lemma CoreStress.rowK (st : CoreStress S m x y D p) :
    ∃ C : ℂ, ∀ i ∈ S, ∑ j ∈ S, edgeK m p D i j = C * (m i * p i) := by
  obtain ⟨C,hC⟩ := st.const_row
  refine ⟨C,fun i hi => ?_⟩
  rw [mul_comm C,← hC i hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma sum_four {R : Type*} [AddCommMonoid R] {i j k l : I}
    (card : S.card = 4) (s : S = {i,j,k,l}) (f : I → R) :
    ∑ t ∈ S, f t = f i + f j + f k + f l := by
  subst S
  have a : i ∉ ({j,k,l} : Finset I) := by
    intro he
    rw [Finset.insert_eq_of_mem he] at card
    have le := Finset.card_insert_le j ({k,l} : Finset I)
    have lt := Finset.card_insert_le k ({l} : Finset I)
    rw [Finset.card_singleton] at lt
    omega
  rw [Finset.card_insert_of_notMem a] at card
  have b : j ∉ ({k,l} : Finset I) := by
    intro he
    rw [Finset.insert_eq_of_mem he] at card
    have le := Finset.card_insert_le k ({l} : Finset I)
    rw [Finset.card_singleton] at le
    omega
  rw [Finset.card_insert_of_notMem b] at card
  have c : k ≠ l := by intro he; subst k; simp at card
  rw [Finset.sum_insert a,Finset.sum_insert b,Finset.sum_pair c]
  ac_rfl

/-- The row and complementary-edge constraints use the same constant C. -/
theorem Chart.edge_constraints (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (st : CoreStress S m x y D p) :
    ∃ C : ℂ, (∀ i ∈ S, ∑ j ∈ S, edgeK m p D i j = C * (m i * p i)) ∧
      ∀ i j k l, S = {i,j,k,l} → edgeK m p D i j - edgeK m p D k l =
        C * ((m i : ℂ)*p i + (m j : ℂ)*p j) := by
  obtain ⟨C,r⟩ := st.rowK
  refine ⟨C,r,?_⟩
  intro i j k l s
  have hi := r i (by simp [s])
  have hj := r j (by simp [s])
  have hk := r k (by simp [s])
  have hl := r l (by simp [s])
  have sum := st.stress_eq.2.2.1
  simp only [sum_four card s,edgeK_diag h.diag] at hi hj hk hl sum
  rw [edgeK_sym h.symm m p j i] at hj
  rw [edgeK_sym h.symm m p k i,edgeK_sym h.symm m p k j] at hk
  rw [edgeK_sym h.symm m p l i,edgeK_sym h.symm m p l j,edgeK_sym h.symm m p l k] at hl
  linear_combination (hi+hj-hk-hl-C*sum)/2

end
end Six
#print axioms Six.Chart.edge_constraints

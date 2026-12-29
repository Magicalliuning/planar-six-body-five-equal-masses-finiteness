import NewtonExtension
/-! Endpoint tests. Three collinear equal masses give two different
completions with the same multiplier. A squared eliminant for the
residual norm also has an explicit extraneous positive root. -/
namespace Six.Extension
noncomputable section

def leftTriple (i : Fin 3) : ℝ := if i = 0 then -1 else if i = 1 then 0 else 1
def rightTriple (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

lemma triple_left : Newton (fun _ => 1) (5/12) leftTriple := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [leftTriple]
  · norm_num [Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide,leftTriple]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide,leftTriple,Real.norm_eq_abs]

lemma triple_right : Newton (fun _ => 1) (5/12) rightTriple := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [rightTriple]
  · norm_num [Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide,rightTriple]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide,rightTriple,Real.norm_eq_abs]

theorem three_not_unique :
    ∃ q r : Fin 3 → ℝ, Newton (fun _ => 1) (5/12) q ∧ Newton (fun _ => 1) (5/12) r ∧
      Inside 0 q r ∧ ‖q 0-q 1‖ ≠ ‖r 0-r 1‖ := by
  refine ⟨leftTriple,rightTriple,triple_left,triple_right,?_,?_⟩
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> norm_num [leftTriple,rightTriple,Real.norm_eq_abs] at *
  · norm_num [leftTriple,rightTriple,Real.norm_eq_abs]

def squaredEliminant (m t u x : ℝ) :=
  (m^2+(t*m)^2*x^3-u*x^2)^2 - (2*t*m^2)^2*x^3

lemma collision_excluded {m : ℝ} (m0 : m ≠ 0) (t u : ℝ) : squaredEliminant m t u 0 ≠ 0 := by
  simp [squaredEliminant,m0]

lemma zero_mass_degeneracy (t x : ℝ) : squaredEliminant 0 t 0 x = 0 := by
  simp [squaredEliminant]

theorem extraneous : squaredEliminant 1 2 9 (1^2) = 0 ∧ (1 * signed 2 1)^2 ≠ 9 := by
  norm_num [squaredEliminant,signed,pull]

theorem eliminate_iff {m t d u : ℝ} (ht : 0 ≤ t) (hd : 0 < d) :
    (m*signed t d)^2 = u ↔ squaredEliminant m t u (d^2) = 0 ∧
      0 ≤ m^2+(t*m)^2*(d^2)^3-u*(d^2)^2 := by
  let B := m^2+(t*m)^2*(d^2)^3-u*(d^2)^2
  have id : B - 2*t*m^2*d^3 = ((m*signed t d)^2-u)*d^4 := by
    unfold B
    rw [formula t hd]
    field_simp
    ring
  have id' : squaredEliminant m t u (d^2) = B^2 - (2*t*m^2*d^3)^2 := by
    unfold squaredEliminant B
    ring
  change _ ↔ _ ∧ 0 ≤ B
  rw [id',sub_eq_zero]
  have pos : 0 ≤ 2*t*m^2*d^3 := by positivity
  constructor
  · intro h
    rw [h,sub_self,zero_mul] at id
    rw [sub_eq_zero.mp id]
    exact ⟨rfl,pos⟩
  · rintro ⟨e,bp⟩
    rw [(sq_eq_sq₀ bp pos).mp e,sub_self] at id
    exact sub_eq_zero.mp ((mul_eq_zero.mp id.symm).resolve_right (pow_pos hd 4).ne')

end
end Six.Extension
#print axioms Six.Extension.three_not_unique
#print axioms Six.Extension.eliminate_iff
#print axioms Six.Extension.extraneous

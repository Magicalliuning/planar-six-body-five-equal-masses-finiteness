import CenterClosed
/-! Virial and parallel-axis identities over the algebraic field.
In particular the sum of the six mass-weighted squared radii is constant. -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

lemma Equations.virial (E : Equations μ c u z w) :
    (∑ i, m μ i * (z i*w i)) = constC c := by
  let f := fun i j => m μ i * w i * (m μ j * u i j ^ 3 * (z i - z j))
  have row : (∑ i, ∑ j, f i j) = ∑ i, m μ i * (z i*w i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [← Finset.mul_sum,E.left.2 i]
    ring
  have row' : (∑ i, ∑ j, f j i) = ∑ i, m μ i * (z i*w i) := by
    rw [Finset.sum_comm]; exact row
  apply mul_left_cancel₀ twice_ne
  rw [← E.energy,two_mul]
  conv => lhs; lhs; rw [← row]
  conv => lhs; rhs; rw [← row']
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases ne : i = j
  · subst j; simp [f,E.diag]
  unfold f
  rw [E.symm j i]
  linear_combination m μ i * m μ j * u i j * E.dist i j ne

lemma Equations.axis (E : Equations μ c u z w) (o : I) :
    ∑ i, m μ i * ((z i-z o)*(w i-w o)) = constC c + constC ((5+μ:ℝ):ℂ)*(z o*w o) := by
  have total : ∑ i, m μ i = constC ((5+μ:ℝ):ℂ) := by
    simp only [m,← map_sum,← Complex.ofReal_sum,sum_mass]
  have ex (i) : m μ i * ((z i-z o)*(w i-w o)) =
      m μ i * (z i * w i) - (m μ i*z i)*w o - (m μ i*w i)*z o + m μ i*(z o*w o) := by ring
  simp_rw [ex,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [E.virial,E.left.1,E.right.1,total,zero_mul,zero_mul,sub_zero,sub_zero]

lemma Equations.fixed_axis (E : Equations μ c u z w) (hm : 0 < μ)
    (all : ∀ i, Fixed ((z i-z o)*(w i-w o))) : Fixed (z o*w o) := by
  let M := constC ((5+μ:ℝ):ℂ)
  have hn : M ≠ 0 := (map_ne_zero constC).mpr
    (Complex.ofReal_ne_zero.mpr (show (5+μ:ℝ) ≠ 0 by positivity))
  have f := fix_sum (S := Finset.univ) fun i _ => fix_mul (show Fixed (m μ i) from ⟨_,rfl⟩)
    (all i)
  rw [E.axis] at f
  have t := fix_mul (fix_inv (show Fixed M from ⟨_,rfl⟩))
    (fix_sub f (show Fixed (constC c) from ⟨_,rfl⟩))
  rwa [add_sub_cancel_left,inv_mul_cancel_left₀ hn] at t

lemma Equations.last_fixed (E : Equations μ c u z w) (hm : 0 < μ)
    (ord : ∀ i, i ≠ 5 → Fixed (z i*w i)) : Fixed (z 5*w 5) := by
  have e := E.virial
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (5:I))] at e
  have fixed := fix_sum (S := Finset.univ.erase (5:I)) fun i hi =>
    fix_mul (show Fixed (m μ i) from ⟨_,rfl⟩) (ord i (Finset.mem_erase.mp hi).1)
  have t := fix_mul (fix_inv (show Fixed (m μ 5) from ⟨_,rfl⟩))
    (fix_sub (show Fixed (constC c) from ⟨_,rfl⟩) fixed)
  rwa [← e,add_sub_cancel_left,inv_mul_cancel_left₀ (mass_nz hm 5)] at t

end
end Six
#print axioms Six.Equations.virial
#print axioms Six.Equations.fixed_axis
#print axioms Six.Equations.last_fixed

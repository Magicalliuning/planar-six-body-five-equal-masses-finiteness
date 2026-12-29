import TriplePhases
/-! The total energy has a cubic limit even though the individual
square roots have not been fixed. The midpoint is included. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
namespace Tri
variable {m : ℝ} {d e U p q : K}

lemma Data.work_one (h : Data V m d e U p q) (hu : V.valuation U ≤ 1)
    (hp : V.valuation p = 1) : Lead V (2*U^2*total m U p q) 1 := by
  have hq : V.valuation q = 1 := (h.swap.le hu).eq_of_not_lt
    (fun lt => (h.swap.other_small hu lt).ne hp)
  have small {A r f : K} (l : Lead V f 1) (d : Lead V A 2) (hr : V.valuation r = 1) :
      V.valuation ((2*f-A)/r^2) < 1 := by
    have t := (Lead.exact_value V 2).mul l h.constants
    unfold Lead at t d
    rw [map_ofNat,mul_one] at t
    have eq := V.valuation.map_sub_lt t d
    rw [sub_sub_sub_cancel_right] at eq
    rw [V.valuation.map_div,map_pow,hr,one_pow,div_one]
    exact eq
  have sum := V.valuation.map_add_lt (small h.row h.dl hp) (small h.row' h.el hq)
  have keep := (mul_le_of_le_one_left (show 0 ≤ V.valuation
      ((2*F m d U p-d)/p^2 + (2*F m e U q-e)/q^2) from zero_le)
      (show V.valuation U^2 ≤ 1 from pow_le_one₀ zero_le hu)).trans_lt sum
  rw [← map_pow,← map_mul] at keep
  unfold Lead
  rw [map_one,h.work]
  convert keep using 2
  rw [show (1 : K) = U^2 * (d/p^2+e/q^2) from h.metric.symm]
  ring

lemma Data.energy_cube (h : Data V m d e U p q) (hu : V.valuation U ≤ 1)
    (hp : V.valuation p = 1) :
    ∃ z r : ℂ, z^3 = 1 ∧ r^2 = 2+2*z^2 ∧
      Lead V ((total m U p q)^3) ((2+(m:ℂ)*r^3)^2/8) := by
  obtain ⟨z,r,hz,hr,pr⟩ := h.phases hu hp
  let A := d + realK m*(p/U)^3
  let a : ℂ := 2+(m:ℂ)*r^3
  have coeff : Lead V A a :=
    h.dl.add ((Lead.exact_value V (m:ℂ)).mul (pr.pow h.constants 3) h.constants)
  have id : A*U^3 = F m d U p := by
    have un := h.un
    unfold A F
    field_simp
  have row : Lead V (A*U^3) 1 := by rw [id]; exact h.row
  have nz : a ≠ 0 := by
    intro zero
    have small := (mul_le_of_le_one_right (show 0 ≤ V.valuation A from zero_le)
      (show V.valuation U^3 ≤ 1 from pow_le_one₀ zero_le hu)).trans_lt ((coeff.small_iff h.constants).mpr zero)
    rw [← map_pow,← map_mul,row.unit h.constants one_ne_zero] at small
    exact lt_irrefl _ small
  have n : A ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (coeff.unit h.constants nz).symm)
  have cube := row.div coeff h.constants nz
  rw [mul_div_cancel_left₀ _ n,one_div] at cube
  have num := (h.work_one hu hp).pow h.constants 3
  have den := (Lead.exact_value V 8).mul (cube.pow h.constants 2) h.constants
  have values := num.div den h.constants (mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero nz)))
  rw [map_ofNat,one_pow] at values
  refine ⟨z,r,hz,hr,?_⟩
  have un := h.un
  have n8 : (8:K) ≠ 0 := by
    rw [← map_ofNat constC 8,map_ne_zero]; norm_num
  change Lead V _ (a^2/8)
  convert values using 1
  · field_simp; ring
  · field_simp

end Tri
end
end Six.Radial
#print axioms Six.Radial.Tri.Data.energy_cube

import Fine
/-! One of the two crossing links from a doubled corner has
inverse distance smaller by the square root of the internal factor.
The singleton equation then forces the other to be a unit. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

open Center

def Faint (V : ValuationSubring K) (u : Edges) (i j x : I) :=
  V.valuation (u i x)^2 * V.valuation (u i j) ≤ 1

lemma DoubleRow.faint_alternative (g : DoubleRow V z w a b i j x)
    (H : Window μ c u z w V a b) (Q : Quiet V z w u a b) :
    Faint V u i j x ∨ Faint V u j i x := by
  have one {i j} (h : DoubleRow V z w a b i j x)
      (le : V.valuation (w i-w j) ≤ V.valuation (w i-w x)) : Faint V u i j x := by
    have e := metric H.E V (gap_ne H.ap h.far)
    rw [h.far,mul_assoc] at e
    unfold Faint
    rw [← h.gap_w H Q]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le zero_le) zero_le).trans_eq e
  have h := V.valuation.map_sub (w i-w x) (w j-w x)
  rw [sub_sub_sub_cancel_right,le_max_iff] at h
  exact h.imp (one g) (fun e => one g.flip (by rwa [V.valuation.map_sub_swap]))

lemma Faint.small (h : Faint V u i j x) (big : 1 < V.valuation (u i j)) :
    V.valuation (u i x) < 1 := by
  by_contra! ge
  exact big.not_ge ((le_mul_of_one_le_left zero_le (one_le_pow₀ ge)).trans h)

lemma Faint.fine (h : Faint V u i j x) (big : 1 < V.valuation (u i j)) :
    V.valuation (u i x)^3 * V.valuation (u i j) < 1 := by
  rw [pow_succ',mul_assoc]
  exact (mul_le_of_le_one_right zero_le h).trans_lt (h.small big)

lemma DoubleRow.at_single (g : DoubleRow V z w a b i j x) (H : Window μ c u z w V a b)
    (P : Quiet V z w u a b) (f : Faint V u i j x) :
    Solo V u z a x j := by
  intro l lx lj
  by_cases e : l = i
  · subst l
    rw [force_flip H.E V i x,force,map_mul,map_pow,g.far]
    exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (f.small (g.pole H P)) (by decide))
  have mem : x ∈ fibre V w b i := by rw [g.row]; simp
  apply P _ (corner_iff.mp g.third).2
  rw [V.valuation.map_sub_swap]
  exact le_of_not_gt fun h => (show l ∉ fibre V w b x by
    rw [fibre_eq mem,g.row]; simp [e,lj,lx]) (fibre_iff.mpr h)

lemma DoubleRow.live (g : DoubleRow V z w a b i j x) (H : Window μ c u z w V a b)
    (P : Quiet V z w u a b) (f : Faint V u i j x) :
    V.valuation (u j x) = 1 := by
  have s := (g.at_single H P f).error H.E H.hm H.hv H.ap (gap_ne H.ap g.flip.far).symm
  have h := V.valuation.map_sub_eq_of_lt_left
    (s.trans_eq (corner_iff.mp g.third).1.symm)
  rw [sub_sub_cancel,map_mul,mval H.hv H.hm,one_mul,force_flip H.E V j x,
    force,map_mul,map_pow,g.flip.far,(corner_iff.mp g.third).1] at h
  exact (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp
    (by rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (h.trans (one_mul a).symm))

end
end Six.Radial
#print axioms Six.Radial.DoubleRow.live

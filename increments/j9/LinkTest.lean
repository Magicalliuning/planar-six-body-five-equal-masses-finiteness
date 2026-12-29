import LimitEnergy
/-! Two rows with one nonsmall force in a column. Taking differences
gives the signed binary equation even when the common position is large. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

def Solo (V : ValuationSubring K) (u : Edges) (z : Point) (a : V.ValueGroup) (i j : I) :=
  ∀ k, k ≠ i → k ≠ j → V.valuation (force u z i k) < a

lemma Solo.error (h : Solo V u z a i j) (E : Equations μ c u z w)
    (hm : 0 < μ) (hv : underC V) (ap : 0 < a) (ne : i ≠ j) :
    V.valuation (z i - m μ j*force u z i j) < a := by
  have eq := cut_identity E {i,j} i
  rw [Finset.sum_pair ne,show force u z i i = 0 by simp [force],mul_zero,zero_add] at eq
  rw [← eq,add_sub_cancel_left]
  apply smallSum ap
  intro k hk
  rw [map_mul,mval hv hm,one_mul]
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact h _ hk.1 hk.2

lemma solo_cube (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (ap : 0 < a) (gap : V.valuation (z i-z j) = a)
    (h : Solo V u z a i j) (g : Solo V u z a j i) :
    V.valuation (1 - realK (mass μ i + mass μ j) * u i j ^ 3) < 1 := by
  have ne := gap_ne ap gap
  have eq : (1 - realK (mass μ i + mass μ j) * u i j ^ 3) * (z i-z j) =
      (z i-m μ j*force u z i j) - (z j-m μ i*force u z j i) := by
    rw [force,force,E.symm j i,map_add,real_mass,real_mass]
    ring
  have e := V.valuation.map_sub_lt (h.error E hm hv ap ne) (g.error E hm hv ap ne.symm)
  rw [← eq,map_mul,gap] at e
  exact lt_of_mul_lt_mul_right (e.trans_eq (one_mul a).symm) ap.le

lemma small_inv (H : Window μ c u z w V a b)
    (h : a ≤ V.valuation (z i-z j)) (g : b ≤ V.valuation (w i-w j)) :
    V.valuation (u i j) < 1 := by
  have ne : i ≠ j := by
    rintro rfl; rw [sub_self,map_zero] at h; exact H.ap.not_ge h
  have e := congrArg V.valuation (H.E.dist i j ne)
  rw [map_mul,map_mul,map_pow,map_one] at e
  by_contra! le
  exact H.large.not_ge ((mul_le_mul h g zero_le zero_le).trans
    ((le_mul_of_one_le_left zero_le (one_le_pow₀ le)).trans_eq e))

lemma Window.far_force (H : Window μ c u z w V a b)
    (h : a ≤ V.valuation (z i-z j)) (g : b ≤ V.valuation (w i-w j)) :
    V.valuation (force u z i j) < b⁻¹ := by
  have ne : i ≠ j := by
    rintro rfl; rw [sub_self,map_zero] at h; exact H.ap.not_ge h
  have L : Laws (m μ) z w u := cut_laws H.E (Equiv.refl _)
  apply lt_of_mul_lt_mul_right _ H.bp.le
  rw [inv_mul_cancel₀ H.bp.ne']
  exact (mul_le_mul_of_nonneg_left g zero_le).trans_lt
    (by rw [← map_mul,L.work i j ne]; exact small_inv H h g)

end
end Six.Radial
#print axioms Six.Radial.solo_cube

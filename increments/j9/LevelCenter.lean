import Levels
/-! Cancellation in a single valuation level. Internal forces need not
be bounded for the centering argument. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S : Finset I} {b : V.ValueGroup}

lemma twice_ne : (2:K) ≠ 0 := by
  rw [← map_ofNat constC 2,map_ne_zero]
  norm_num

def outsideForce (μ : ℝ) (u : Edges) (z : Point) (S : Finset I) (i : I) :=
  ∑ j ∈ Sᶜ, m μ j * force u z i j

lemma internal_force_sum_zero (E : Equations μ c u z w) (S : Finset I) :
    ∑ i ∈ S, m μ i * (∑ j ∈ S, m μ j * force u z i j) = 0 := by
  let L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  let f (i j) := m μ i * (m μ j * force u z i j)
  have flip (i j) : f i j = -f j i := by unfold f; rw [L.flip i j]; ring
  simp_rw [Finset.mul_sum]
  change (∑ i ∈ S, ∑ j ∈ S, f i j) = 0
  have e : (∑ i ∈ S, ∑ j ∈ S, f i j) = -(∑ i ∈ S, ∑ j ∈ S, f i j) := by
    conv => lhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => flip j i
  apply mul_left_cancel₀ twice_ne
  rw [two_mul,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp e

lemma cut_identity (E : Equations μ c u z w) (S : Finset I) (i : I) :
    (∑ j ∈ S, m μ j * force u z i j) + outsideForce μ u z S i = z i := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  rw [outsideForce,Finset.sum_add_sum_compl,L.row i]

lemma center_cut (E : Equations μ c u z w) (S : Finset I) :
    ∑ i ∈ S, m μ i * z i = ∑ i ∈ S, m μ i * outsideForce μ u z S i := by
  calc
    _ = ∑ i ∈ S, m μ i *
        ((∑ j ∈ S, m μ j * force u z i j) + outsideForce μ u z S i) :=
      Finset.sum_congr rfl fun i _ => by rw [cut_identity E]
    _ = _ := by simp_rw [mul_add,Finset.sum_add_distrib,internal_force_sum_zero E,zero_add]

lemma mval (hv : underC V) (hm : 0 < μ) (i : I) : V.valuation (m μ i) = 1 :=
  const_unit hv _ (Complex.ofReal_ne_zero.mpr (mass_pos hm i).ne')

lemma Units.external (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) {i : I} (hi : i ∈ level V z b) :
    V.valuation (outsideForce μ u z (level V z b) i) < b := by
  have zi := mem_level.mp hi
  apply smallSum ((H.left i).trans_eq zi)
  intro j hj
  rw [map_mul,mval hv hm,one_mul]
  refine (H.cross_force E ?_).trans_eq zi
  intro he
  exact (Finset.mem_compl.mp hj) (mem_level.mpr (he.symm.trans zi))

lemma Units.group_sum (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hb : 0 < b) :
    V.valuation (∑ i ∈ level V z b, m μ i * z i) < b := by
  rw [center_cut E]
  apply smallSum hb
  intro i hi
  rw [map_mul,mval hv hm,one_mul]
  exact H.external E hv hm hi

lemma Units.far (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) {i : I} (hi : i ∈ level V z b) :
    ∃ j ∈ level V z b, V.valuation (z i - z j) = b := by
  let S := level V z b
  have bp := (H.left i).trans_eq (mem_level.mp hi)
  have nz : 0 < ∑ j ∈ S, mass μ j := Finset.sum_pos (fun j _ => mass_pos hm j) ⟨i,hi⟩
  have e : V.valuation (∑ j ∈ S, m μ j) = 1 := by
    simpa only [m,Complex.ofReal_sum,map_sum] using
      const_unit hv _ (Complex.ofReal_ne_zero.mpr nz.ne')
  by_contra! hn
  have sm : V.valuation (∑ j ∈ S, m μ j * (z i - z j)) < b := by
    apply smallSum bp
    intro j hj
    rw [map_mul,mval hv hm,one_mul]
    exact (V.valuation.map_sub_le (mem_level.mp hi).le (mem_level.mp hj).le).lt_of_ne (hn j hj)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at sm
  have t := H.group_sum E hv hm bp
  have hh : V.valuation ((∑ j ∈ S, m μ j) * z i) < b := by
    change V.valuation (∑ j ∈ S, m μ j * z j) < b at t
    simpa only [sub_add_cancel] using V.valuation.map_add_lt sm t
  rw [map_mul,e,one_mul,mem_level.mp hi] at hh
  exact (lt_irrefl _ hh)

lemma Units.at_least_two (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (nonempty : (level V z b).Nonempty) :
    2 ≤ (level V z b).card := by
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨j,hj,h⟩ := H.far E hv hm hi
  have bp := (H.left i).trans_eq (mem_level.mp hi)
  have ne : i ≠ j := by rintro rfl; rw [sub_self,map_zero] at h; exact bp.ne h
  have sub : ({i,j} : Finset I) ⊆ level V z b := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hi
    · exact hj
  simpa [ne] using Finset.card_le_card sub

end
end Six.Angle
#print axioms Six.Angle.Units.at_least_two

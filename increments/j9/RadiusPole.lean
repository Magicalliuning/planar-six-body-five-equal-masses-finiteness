import Branches

/-! V. Jandhyala, *Finiteness of planar central configurations of six
bodies with comparable masses*, §§1,3 (Zenodo 25688389, 27 Dec 2026)
suggests selecting a pole of a squared distance from the mass centre.
These lemmas apply to the general value groups used in this project.
In particular, a pair of complete subgraphs can overlap. -/
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {b : V.ValueGroup} {S T : Finset I}

def Fixed (a : K) := ∃ r : ℂ, a = constC r

lemma fixed_iff_bounded (a : K) :
    Fixed a ↔ ∀ V : ValuationSubring K, underC V → a ∈ V := by
  constructor
  · rintro ⟨x,rfl⟩ _ hV
    exact hV x
  intro h
  by_contra hf
  obtain ⟨V,hV,out⟩ := exists_place (x := a) (fun r he => hf ⟨r,he⟩)
  exact out (h V hV)

lemma Fixed.unit {x : K} (hx : Fixed x) (hV : underC V) (hn : x ≠ 0) :
    V.valuation x = 1 := by
  obtain ⟨t,rfl⟩ := hx
  exact const_unit hV _ ((map_ne_zero _).mp hn)

lemma Cover.all_units_or_small (g : Cover V z w u b S T)
    (h : Equations μ c u z w) (hm : 0 < μ) (hv : underC V) (i j : I) :
    V.valuation (u i j) ≤ 1 := by
  have pair (k l : I) (lt : k < l) : V.valuation (u k l) ≤ 1 := by
    let e : PairIdx := ⟨(k,l),lt⟩
    have hd := cover_bound hm h hv g e
    have he : V.valuation (u k l)^2 * V.valuation (sep z w e) = 1 := by
      rw [← map_pow,← map_mul,sep,h.dist k l lt.ne,map_one]
    apply (pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    exact (le_mul_of_one_le_right zero_le hd).trans_eq he
  rcases lt_trichotomy i j with l|l|l
  · exact pair i j l
  · rw [l,h.diag,map_zero]; exact zero_le
  · rw [h.symm]; exact pair j i l

/-- A circling vertex controls its whole complete subgraph in the
opposite coordinate. It suffices that the inverse distances are bounded. -/
lemma small_opposite (h : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (cl : Clique V.valuation w u b S)
    (hu : ∀ i j, V.valuation (u i j) ≤ 1) {j} (hj : j ∈ S) :
    V.valuation (z j) ≤ b⁻¹ := by
  have bp := zero_lt_one.trans cl.large
  obtain ⟨i,hi,wi⟩ := cl.present
  have laws : Laws (m μ) z w u := cut_laws h (Equiv.refl _)
  have step {l} (hl : l ∈ S) (ne : i ≠ l) : V.valuation (z i - z l) ≤ b⁻¹ := by
    have hz := (separated hm h hv cl hi hl ne).2.2
    exact le_of_mul_le_mul_left (hz.trans_le (mul_inv_cancel₀ bp.ne').symm.le) bp
  have single (l : I) : V.valuation (force u z i l) ≤ b⁻¹ := by
    by_cases eq : i = l
    · subst l; simp [force]
    by_cases hl : l ∈ S
    · rw [force,map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hu i l))).trans (step hl eq)
    have diff := (V.valuation.map_sub_eq_of_lt_left ((cl.outside l hl).trans_eq wi.symm)).trans wi
    have e := congrArg V.valuation (laws.work i l eq)
    rw [map_mul,diff] at e
    apply le_of_mul_le_mul_right _ bp
    rw [e,inv_mul_cancel₀ bp.ne']
    exact hu i l
  have small : V.valuation (z i) ≤ b⁻¹ := by
    rw [← laws.row i]
    apply V.valuation.map_sum_le
    intro l _
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr
      (hv (mass μ l)))).trans (single l)
  by_cases ne : i = j
  · exact ne ▸ small
  rw [← sub_sub_cancel (z i) (z j)]
  exact V.valuation.map_sub_le small (step hj ne)

theorem Cover.radii_bounded (g : Cover V z w u b S T)
    (h : Equations μ c u z w) (hm : 0 < μ) (hv : underC V) (i : I) :
    z i * w i ∈ V := by
  have hu := g.all_units_or_small h hm hv
  have bp := zero_lt_one.trans g.core.large
  rw [← V.valuation_le_one_iff,map_mul]
  by_cases hi : i ∈ S
  · exact (mul_le_mul (small_opposite h hm hv g.core hu hi)
      (g.core.bound i) zero_le zero_le).trans_eq (inv_mul_cancel₀ bp.ne')
  have ht : i ∈ T := by
    by_contra hn
    exact (g.wing.outside i hn).ne (g.right i hi)
  exact (mul_le_mul (g.wing.bound i)
    (small_opposite h.swap hm hv g.wing hu ht) zero_le zero_le).trans_eq
      (mul_inv_cancel₀ bp.ne')

theorem radius_no_cover (h : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    {i : I} (hp : z i * w i ∉ V) : ¬ Covered V z w u ∧ ¬ Covered V w z u := by
  constructor
  · rintro ⟨_,_,_,g⟩
    exact hp (g.radii_bounded h hm hv i)
  · rintro ⟨_,_,_,g⟩
    rw [mul_comm] at hp
    exact hp (g.radii_bounded h.swap hm hv i)

end
end Six
#print axioms Six.radius_no_cover

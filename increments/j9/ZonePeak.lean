import Zone
/-! At a crossing of maximal inverse valuation, both endpoints
must receive another leading force. A label separated in the transverse
coordinate cannot supply this force. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint
variable {d : V.ValueGroup} {x y r s : I}

lemma Major.flip (h : Major V u z w a b d S i j) (E : Equations μ c u z w) :
    Major V u z w a b d S j i :=
  ⟨h.jS,h.iS,(V.valuation.map_sub_swap ..).trans h.gap,
    (congrArg V.valuation (E.symm j i)).trans h.hit,h.large,h.best⟩

lemma Major.ne (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b) :
    i ≠ j := gap_ne H.bp h.gap

lemma Major.near (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b) :
    V.valuation (z i-z j) < a := by
  by_contra! le
  exact (H.large.trans_le h.large).not_ge (h.hit.symm.trans_le (small_inv H le h.gap.ge).le)

lemma Major.high (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b) :
    b < d^3*b := lt_mul_of_one_lt_left H.bp (one_lt_pow₀ (H.large.trans_le h.large) (by decide))

lemma Major.peak (h : Major V u z w a b d S i j) :
    V.valuation (force u w i j) = d^3*b := by
  rw [force,map_mul,map_pow,h.gap,h.hit]

lemma Major.away (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b)
    (_G : Zone V u z w a b S) (hx : x ∈ S) (hy : y ∈ S)
    (e : V.valuation (z x-z y)=a) :
    V.valuation (force u w x y) < d^3*b := by
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  have big := H.large.trans_le h.large
  have one := h.best x hx y hy (.inl e)
  apply lt_of_mul_lt_mul_right _ H.ap.le
  rw [← e,← map_mul,L.work x y (gap_ne H.ap e),e,mul_assoc,mul_comm b]
  exact one.trans_lt ((show d < d^3 by
    simpa only [pow_one] using pow_lt_pow_right₀ big (by decide : 1 < 3)).trans_le
      (le_mul_of_one_le_right zero_le H.large.le))

lemma Major.partner (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) :
    ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ V.valuation (z i-z k) < a := by
  have lt := ((G.swap.bound h.iS).trans_lt (h.high H)).trans_eq h.peak.symm
  obtain ⟨k,ki,kj,le⟩ := second_force H lt
  rw [h.peak] at le
  have hm : k ∈ S := by
    by_contra out
    exact ((G.ext i h.iS k out).2.trans (h.high H)).not_ge le
  refine ⟨k,hm,ki,kj,(V.valuation.map_sub_le (G.bound h.iS) (G.bound hm)).lt_of_ne ?_⟩
  exact fun e => (h.away H G h.iS hm e).not_ge le

structure Quad (S : Finset I) (i j k r : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  ri : r ≠ i
  rj : r ≠ j
  rk : r ≠ k
  shape : S = {i,j,k,r}

lemma Quad.mem (q : Quad S i j k r) : i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ r ∈ S := by
  rw [q.shape]; simp

lemma Quad.inside (q : Quad S i j k r) : ({i,j,k}:Finset I) ⊆ S := by
  rw [q.shape]; simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; simp

lemma Quad.cut (q : Quad S i j k r) : S = insert r ({i,j,k}:Finset I) := by
  rw [q.shape]; ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

lemma Major.four (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (sz : S.card = 4) :
    ∃ k r, Quad S i j k r ∧ V.valuation (z i-z k) < a ∧
      V.valuation (z i-z r) = a := by
  obtain ⟨k,hk,ki,kj,dik⟩ := h.partner H G
  obtain ⟨r,hr,dir⟩ := G.far H h.iS
  have ri := (gap_ne H.ap dir).symm
  have rj : r ≠ j := fun e => (h.near H).ne (e ▸ dir)
  have rk : r ≠ k := fun e => dik.ne (e ▸ dir)
  have sub : ({i,j,k,r}: Finset I) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨h.iS,h.jS,hk,hr⟩
  have eq : S = {i,j,k,r} := (Finset.eq_of_subset_of_card_le sub
    (by rw [sz]; simp [h.ne H,ki.symm,kj.symm,ri.symm,rj.symm,rk.symm])).symm
  exact ⟨k,r,⟨h.ne H,ki.symm,kj.symm,ri,rj,rk,eq⟩,dik,dir⟩

end
end Six.Radial
#print axioms Six.Radial.Major.partner
#print axioms Six.Radial.Major.four

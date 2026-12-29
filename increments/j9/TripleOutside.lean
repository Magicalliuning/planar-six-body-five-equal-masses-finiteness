import TripleMaximum
/-! Away from the triple, a nontrivial pair sharing a row cannot
have a third participant in that row. Its inverse distance is bounded. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

lemma Three.card (t : Three μ S i j k) : S.card = 3 := by
  simp [t.shape,t.ij,t.jk,t.ik]

lemma Side.elsewhere (g : Side V z w a b S x) (h : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (Q : Quiet V z w u a b)
    (all : AllSix V z w a b) (t : Three μ S i j k) {r s : I}
    (hr : r ∉ S) (hs : s ∉ S) (rs : r ≠ s)
    (near : V.valuation (w r-w s) < b) : V.valuation (u r s) ≤ 1 := by
  have rx : r ≠ x := by
    intro eq
    rw [eq,V.valuation.map_sub_swap] at near
    have n := fibre_iff.mpr near
    rw [g.fiber t.first,Finset.mem_insert] at n
    exact rs (eq.trans (n.resolve_right hs).symm)
  have bound : fibre V w b r ⊆ (insert x S : Finset I)ᶜ := by
    intro p hp
    apply Finset.mem_compl.mpr
    intro he
    rw [← g.fiber t.first] at he
    have eq := (fibre_eq hp).symm.trans (fibre_eq he)
    have mem : r ∈ fibre V w b x := by rw [← eq]; exact self_fibre h.bp _
    simp [g.fiber t.first,rx,hr] at mem
  have m : s ∈ fibre V w b r := by rwa [fibre_iff,V.valuation.map_sub_swap]
  have sub : ({r,s} : Finset I) ⊆ fibre V w b r := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨self_fibre h.bp _,m⟩
  have pair : fibre V w b r = {r,s} := by
    apply (Finset.eq_of_subset_of_card_le sub ?_).symm
    apply (Finset.card_le_card bound).trans
    rw [Finset.card_compl,Finset.card_insert_of_notMem g.outside,t.card,
      show ({r,s}:Finset I).card = 2 by simp [rs]]
    decide
  have pair' : fibre V w b s = {s,r} := by rw [fibre_eq m,pair,Finset.pair_comm]
  obtain ⟨l,_,far,close⟩ := C.mate h (corner_iff.mpr (all r))
  rw [V.valuation.map_sub_swap] at close
  have ml := fibre_iff.mpr close
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at ml
  rw [ml.resolve_left (gap_ne h.ap far).symm] at far
  have rule := solo_cube h.E h.hm h.hv h.ap far
    (fun l lr ls => Q _ (all r).2 _ (outside_gap pair lr ls))
    (fun l ls lr => Q _ (all s).2 _ (outside_gap pair' ls lr))
  by_contra! gt
  have force : 1 < V.valuation (Center.realK (mass μ r+mass μ s)*u r s^3) := by
    rw [map_mul,map_pow,Center.const_val h.hv (add_pos (mass_pos h.hm _) (mass_pos h.hm _)).ne',one_mul]
    exact one_lt_pow₀ gt (by decide)
  rw [V.valuation.map_sub_eq_of_lt_right ((map_one V.valuation).trans_lt force)] at rule
  exact force.not_ge rule.le

lemma external_small (g : Side V z w a b S x) (f : Side V w z b a S y)
    (h : Window μ c u z w V a b) (C : Cells μ V u z w a b) (all : AllSix V z w a b)
    (t : Three μ S i j k) {r s : I} (hr : r ∉ S) :
    V.valuation (u r s) < peak V (u i j) (u j k) (u k i) := by
  have big := g.large h C.left t
  by_cases ne : r = s
  · rw [ne,h.E.diag,map_zero]; exact zero_lt_one.trans big
  rcases lt_or_ge (V.valuation (w r-w s)) b with small|wfar
  · by_cases hs : s ∈ S
    · rw [V.valuation.map_sub_swap] at small
      rw [h.E.symm]
      exact g.hit h C.left t hs hr small
    exact (g.elsewhere h C.rows C.left all t hr hs ne small).trans_lt big
  rcases lt_or_ge (V.valuation (z r-z s)) a with small|zfar
  · by_cases hs : s ∈ S
    · rw [V.valuation.map_sub_swap] at small
      rw [h.E.symm]
      exact f.hit h.swap C.right t hs hr small
    exact (f.elsewhere h.swap C.cols C.right (fun p => (all p).symm) t hr hs ne small).trans_lt big
  exact (small_inv h zfar wfar).trans big

end
end Six.Radial
#print axioms Six.Radial.external_small

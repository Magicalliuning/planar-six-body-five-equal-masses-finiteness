import AxisRows
import MidpointOrder
/-! Reconstruct the midpoint test from three real mass labels.
The only allowable leading masses would be 1,1,1/4, and the stricter
error estimate excludes that case as well. -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c M N L : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k l : I} {a b d : V.ValueGroup} {x y p q : K}

lemma from_ends (g : Ends V z w a b i j k) (H : Window μ c u z w V a b) :
    Test V (V.valuation (u i j)) (mass μ i) (mass μ j) (mass μ k)
      (ratioU u i j k) (ratioU u j i k) (frac z i j k) (frac w i j k) := by
  obtain ⟨d,ik,jk⟩ := g.large H
  have zi := (corner_iff.mp g.first).1
  have low : V.valuation (z i-z k) = a :=
    (V.valuation.map_sub_eq_of_lt_left (g.low.trans_eq zi.symm)).trans zi
  have dp := Cancellation.inverse_pos H.E V g.ij
  have px : V.valuation (ratioU u i j k) = 1 := by
    rw [ratioU,V.valuation.map_div,ik,div_self dp.ne']
  have py : V.valuation (ratioU u j i k) = 1 := by
    rw [ratioU,V.valuation.map_div,H.E.symm j i,jk,div_self dp.ne']
  have pu : V.valuation (frac z i j k) = 1 := by
    rw [frac,V.valuation.map_div,low,g.far,div_self H.ap.ne']
  have m := frac_metric H.E g.ij g.ik
  have qv := congrArg V.valuation m
  rw [map_mul,map_pow,map_mul,px,pu,one_pow,one_mul,one_mul,map_one] at qv
  have zn := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E V g.ij)
  have wn := V.valuation.pos_iff.mp (Cancellation.gap_pos H.E.swap V g.ij)
  have alt : box V z w a b = {j,i,k} := by rw [g.shape,Finset.insert_comm]
  have s := end_low H g.ij.symm g.ik g.second
    ((V.valuation.map_sub_swap ..).trans g.far)
    (fun t ti tk => (g.tail H g.second alt t ti tk).1)
  rw [frac_compl zn] at s
  have r := frac_metric H.E g.ij.symm g.jk
  rw [frac_compl zn,frac_compl wn] at r
  refine ⟨H.hv,H.large.trans_le d,mass_pos H.hm i,mass_pos H.hm j,mass_pos H.hm k,
    px,py,pu,qv,end_center g H,end_low H g.ij g.jk zi g.far
      (fun t tj tk => (g.tail H zi g.shape t tj tk).1),?_,m,r,end_high g H⟩
  have val : V.valuation (u j i) = V.valuation (u i j) := by rw [H.E.symm]
  rw [val] at s
  exact s

theorem no_ends (g : Ends V z w a b i j k) (H : Window μ c u z w V a b) : False := by
  have h := from_ends g H
  obtain ⟨mi,mj,mk⟩ := h.forces_mass g.ij g.ik g.jk
  rw [mi,mj,mk] at h
  exact no_midpoint h

theorem no_three (H : Window μ c u z w V a b) : (box V z w a b).card ≠ 3 := by
  intro n
  rcases H.global with gz|gw
  · obtain ⟨_,_,_,t⟩ := H.ends gz n
    exact no_ends t H
  · obtain ⟨_,_,_,t⟩ := H.swap.ends gw (by rwa [box_swap])
    exact no_ends t H.swap

theorem scale_alternatives (H : Window μ c u z w V a b) :
    (Global V z a ∧ Global V w b) ∨
    ((box V z w a b).card = 4 ∧
      ((Global V z a ∧ (Above V w b).card = 2) ∨
       (Global V w b ∧ (Above V z a).card = 2))) := by
  rcases H.balanced_or_small with h|h|h
  · exact .inl h
  · exact (no_three H h).elim
  have sum := H.cover_box
  refine .inr ⟨h,?_⟩
  rcases H.global with p|p
  · left
    have e : Above V z a = ∅ := Finset.eq_empty_of_forall_notMem (fun i t => (p i).not_gt (above_iff.mp t))
    rw [e,Finset.card_empty] at sum
    exact ⟨p,by omega⟩
  · right
    have e : Above V w b = ∅ := Finset.eq_empty_of_forall_notMem (fun i t => (p i).not_gt (above_iff.mp t))
    rw [e,Finset.card_empty] at sum
    exact ⟨p,by omega⟩

end
end Six.Midpoint
#print axioms Six.Midpoint.from_ends
#print axioms Six.Midpoint.no_three
#print axioms Six.Midpoint.scale_alternatives

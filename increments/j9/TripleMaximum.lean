import SideNets
/-! A maximal inverse distance inside a triple corner dominates
strictly all links from this triple to its single neighbour. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

lemma Three.edge_le (h : Three μ S i j k) (E : Equations μ c u z w) (V : ValuationSubring K)
    {r s : I} (hr : r ∈ S) (hs : s ∈ S) :
    V.valuation (u r s) ≤ peak V (u i j) (u j k) (u k i) := by
  let U := peak V (u i j) (u j k) (u k i)
  have a : V.valuation (u i j) ≤ U := le_max_left ..
  have b : V.valuation (u j k) ≤ U := (le_max_left ..).trans (le_max_right ..)
  have d : V.valuation (u k i) ≤ U := (le_max_right ..).trans (le_max_right ..)
  simp only [h.shape,Finset.mem_insert,Finset.mem_singleton] at hr hs
  change _ ≤ U
  rcases hr with h₁|h₁|h₁ <;> rcases hs with h₂|h₂|h₂ <;> rw [h₁,h₂] <;>
    first | assumption | rw [E.diag,map_zero]; exact zero_le | rw [E.symm]; assumption

lemma Side.large (g : Side V z w a b S x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (t : Three μ S i j k) :
    1 < peak V (u i j) (u j k) (u k i) := by
  by_contra! le
  have low {r s} (hr : r ∈ S) (hs : s ∈ S) : V.valuation (force u z r s) < a := by
    rw [force,map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le
      (pow_le_one₀ zero_le ((t.edge_le H.E V hr hs).trans le))).trans_lt (g.close _ hr _ hs)
  have e : sidePeak V u z i j k < a := max_lt (low t.first t.second)
    (max_lt (low t.second t.third) (low t.third t.first))
  exact e.not_ge (g.nets H Q t).1

theorem Side.external_lt (g : Side V z w a b S x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (t : Three μ S i j k) {r} (hr : r ∈ S) :
    V.valuation (u r x) < peak V (u i j) (u j k) (u k i) := by
  by_contra! high
  have big := (g.large H Q t).trans_le high
  have wx := (corner_iff.mp g.vertex).2
  have xgap : V.valuation (z x-z r) = a := (V.valuation.map_sub_swap ..).trans (g.far _ hr)
  have strong : a < V.valuation (force u z x r) := by
    rw [force,map_mul,map_pow,H.E.symm x r,xgap]
    exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ big (by decide))
  obtain ⟨s,sx,sr,follow⟩ := second_force H.swap
    (((corner_iff.mp g.vertex).1).trans_lt strong)
  have mem : s ∈ fibre V w b x := by
    rw [fibre_iff,V.valuation.map_sub_swap]
    exact lt_of_not_ge fun ge => ((strong.trans_le follow).not_ge (Q _ wx s ge).le)
  rw [g.fiber hr,Finset.mem_insert] at mem
  have hs := mem.resolve_left sx
  have lt : V.valuation (u s x) < V.valuation (u r x) := by
    have e := (t.edge_le H.E V hr hs).trans high
    rcases g.compete H.E hr hs sr.symm with h|h
    · exact (h.1.not_ge e).elim
    · exact h.1.trans_le e
  have sgap : V.valuation (z x-z s) = a := (V.valuation.map_sub_swap ..).trans (g.far _ hs)
  rw [force,force,map_mul,map_mul,map_pow,map_pow,H.E.symm x r,H.E.symm x s,xgap,sgap] at follow
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (by decide : 3 ≠ 0)) H.ap).not_ge follow

lemma Side.hit (g : Side V z w a b S x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (t : Three μ S i j k) {r s}
    (hr : r ∈ S) (hs : s ∉ S) (close : V.valuation (w r-w s) < b) :
    V.valuation (u r s) < peak V (u i j) (u j k) (u k i) := by
  rw [V.valuation.map_sub_swap] at close
  have m := fibre_iff.mpr close
  rw [g.row _ hr,Finset.mem_insert] at m
  rw [m.resolve_right hs]
  exact g.external_lt H Q t hr

end
end Six.Radial
#print axioms Six.Radial.Side.external_lt

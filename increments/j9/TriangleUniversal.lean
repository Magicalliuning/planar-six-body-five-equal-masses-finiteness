import TriangleScales
/-! A scale-free obstruction for a unit-mass triple: if the potential
loses its leading term, then in at least one of the two coordinates
all three net forces have different leading values. -/
namespace Six.Cancellation
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

lemma two_leading {x y t : K} (small : V.valuation (x+y+t) < peak V x y t)
    (lt : V.valuation t < peak V x y t) :
    V.valuation x = peak V x y t ∧ V.valuation y = peak V x y t := by
  have p := V.valuation.map_sub_lt small lt
  rw [add_sub_cancel_right] at p
  have not_both (h : V.valuation x < peak V x y t) (g : V.valuation y < peak V x y t) : False :=
    (lt_irrefl _ (show peak V x y t < peak V x y t from max_lt h (max_lt g lt)))
  have px : V.valuation x ≤ peak V x y t := le_max_left ..
  have py : V.valuation y ≤ peak V x y t := (le_max_left ..).trans (le_max_right ..)
  constructor
  · apply px.eq_of_not_lt
    intro h
    have g := V.valuation.map_sub_lt p h
    rw [add_sub_cancel_left] at g
    exact not_both h g
  · apply py.eq_of_not_lt
    intro g
    have h := V.valuation.map_sub_lt p g
    rw [add_sub_cancel_right] at h
    exact not_both h g

lemma ForceNet.last (h : ForceNet V u z i j k) (E : Equations μ c u z w)
    (hv : underC V) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (small : V.valuation (u i j+u j k+u k i) < peak V (u i j) (u j k) (u k i)) :
    V.valuation (u k i) = peak V (u i j) (u j k) (u k i) := by
  have le : V.valuation (u k i) ≤ peak V (u i j) (u j k) (u k i) :=
    (le_max_right ..).trans (le_max_right ..)
  apply le.eq_of_not_lt
  intro lt
  obtain ⟨p,q⟩ := two_leading small lt
  exact h.no_short E hv ij jk ik (q.trans p.symm) (lt.trans_eq p.symm)

lemma ForceNet.same (h : ForceNet V u z i j k) (E : Equations μ c u z w)
    (hv : underC V) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (small : V.valuation (u i j+u j k+u k i) < peak V (u i j) (u j k) (u k i)) :
    Uniform V u z w i j k := by
  have e₃ := h.last E hv ij jk ik small
  have e₁ := h.rotate.last E hv jk ik.symm ij.symm (by
    rw [peak_cycle,add_comm _ (u i j),← add_assoc]; exact small)
  have e₂ := h.rotate.rotate.last E hv ik.symm ij jk.symm (by
    rw [peak_cycle,peak_cycle,add_assoc,add_comm (u k i)]; exact small)
  rw [peak_cycle] at e₁
  rw [peak_cycle,peak_cycle] at e₂
  have p := e₂.trans e₁.symm
  have q := e₃.trans e₁.symm
  obtain ⟨x,y⟩ := uniform_gaps E ij jk ik p q
  obtain ⟨r,s⟩ := uniform_gaps E.swap ij jk ik p q
  exact ⟨ij,jk,ik,p,q,x,y,r,s⟩

lemma net_at_peak (h : ForceNet V u z i j k)
    (p : V.valuation (u j k) = V.valuation (u i j))
    (q : V.valuation (u k i) = V.valuation (u i j))
    (e : V.valuation (z j-z k) = V.valuation (z i-z j))
    (f : V.valuation (z k-z i) = V.valuation (z i-z j)) :
    Net V (force u z i j) (force u z j k) (force u z k i) (V.valuation (force u z i j)) := by
  have eq : peak V (force u z i j) (force u z j k) (force u z k i) =
      V.valuation (force u z i j) := by
    simp only [peak,force,map_mul,map_pow,p,q,e,f,max_self]
  rw [← eq]
  exact h

theorem triangle_obstruction (E : Equations μ c u z w)
    (hv : underC V) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (small : V.valuation (u i j+u j k+u k i) < peak V (u i j) (u j k) (u k i))
    (h : ForceNet V u z i j k) (g : ForceNet V u w i j k) : False := by
  have H := h.same E hv ij jk ik small
  have t : peak V (u i j) (u j k) (u k i) = V.valuation (u i j) := by
    rw [peak,H.du,H.eu,max_self,max_self]
  exact H.inconsistent E hv (small.trans_eq t)
    (net_at_peak h H.du H.eu H.dz H.ez) (net_at_peak g H.du H.eu H.dw H.ew)

end
end Six.Cancellation
#print axioms Six.Cancellation.triangle_obstruction

import FifthPole
import AnotherPole
/-! Five corner labels force precisely one possible pole, which the
energy equation forbids. No assumption on the mass of the doubled
corner is used. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y t : I}

lemma DoubleRow.same_three (g : DoubleRow V z w a b i j k)
    (h : DoubleRow V z w a b x y t)
    (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (n : (corners V z w a b).card = 5) :
    fibre V w b i = fibre V w b x := by
  obtain ⟨f,_⟩ := five_group H C D n g.first
  obtain ⟨s,_⟩ := five_group H C D n h.first
  have g3 : (group V z w a b i).card = 3 := by
    rw [← f,g.row]; simp [g.ne,gap_ne H.ap g.far,gap_ne H.ap g.flip.far]
  have h3 : (group V z w a b x).card = 3 := by
    rw [← s,h.row]; simp [h.ne,gap_ne H.ap h.far,gap_ne H.ap h.flip.far]
  have P := C.partition H
  by_cases mem : x ∈ group V z w a b i
  · rw [f,s,P.eq _ _ mem]
  have le := Finset.card_le_card (Finset.union_subset (P.sub i) (P.sub x))
  rw [Finset.card_union_of_disjoint (P.dis h.first mem),g3,h3,n] at le
  omega

lemma DoubleRow.repeated (g : DoubleRow V z w a b i j k)
    (hx : x ∈ fibre V w b i) (hy : y ∈ fibre V w b i)
    (ne : x ≠ y) (sm : V.valuation (z x-z y) < a) :
    x = i ∨ x = j := by
  simp only [g.row,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with e|e|e
  · exact .inl e
  · exact .inr e
  subst x
  rw [V.valuation.map_sub_swap] at sm
  rcases hy with e|e|e
  · exact (sm.ne (e.symm ▸ g.far)).elim
  · exact (sm.ne (e.symm ▸ g.flip.far)).elim
  · exact (ne e.symm).elim

theorem no_five (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a) :
    (corners V z w a b).card ≠ 5 := by
  intro n
  obtain ⟨i,hi,j,hj,e⟩ := fifth_repeat H C D n
  obtain ⟨k,g⟩ := make_double H C D n hi hj e
  have p := g.pole H P
  obtain ⟨x,y,po,xy,yx⟩ := another_pole H p
  have hx := corner_at_pole H C D n po
  have hy := corner_at_pole H C D n (i := y) (j := x) (by rwa [H.E.symm])
  have ne : x ≠ y := by
    rintro rfl; rw [H.E.diag,map_zero] at po; exact one_pos.not_gt po
  have sx := fifth_gap H C D P n po
  have sy := fifth_gap H.swap D C Q (by rwa [corners_swap V z w]) po
  obtain ⟨t,h⟩ := make_double H C D n hx hy ⟨ne,sx,sy⟩
  have eq := g.same_three h H C D n
  have x' : x ∈ fibre V w b i := by rw [eq,h.row]; simp
  have y' : y ∈ fibre V w b i := by rw [eq,h.row]; simp
  have xij := g.repeated x' y' ne sx
  rw [V.valuation.map_sub_swap] at sx
  have yij := g.repeated y' x' ne.symm sx
  rcases xij with xi|xj <;> rcases yij with yi|yj
  · exact ne (xi.trans yi.symm)
  · exact xy.elim (fun h => h xi) (fun h => h yj)
  · exact yx.elim (fun h => h xj) (fun h => h yi)
  · exact ne (xj.trans yj.symm)

end
end Six.Radial
#print axioms Six.Radial.no_five

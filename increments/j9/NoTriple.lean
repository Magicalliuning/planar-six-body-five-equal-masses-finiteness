import TripleCell
/-! Special mass 1/3 or 3 would require a repeated triple of
ordinary masses. The quiet alternative reduces to 1 and 4. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

def cell (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) (i j : I) :=
  group V z w a b i ∩ group V w z b a j

lemma Cells.four_layout (G : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) (ne : μ ≠ 1) :
    μ = 4 ∧ ∃ j k, j ∈ group V z w a b 5 ∧ j ∉ group V w z b a 5 ∧
      k ∈ group V w z b a 5 ∧ k ∉ group V z w a b 5 ∧
      (cell V z w a b 5 5).card = 1 ∧ (cell V z w a b 5 j).card = 2 ∧
      (cell V z w a b k 5).card = 2 ∧ (cell V z w a b k j).card = 1 := by
  have full := G.all H hc strict
  have all : AllSix V z w a b := fun i => corner_iff.mp (by rw [full]; simp)
  have no {i j : I} (miss : (5:I) ∉ cell V z w a b i j)
      (n : (cell V z w a b i j).card = 3) : False :=
    no_triple_cell H G all n (i := i) (j := j) Finset.inter_subset_left Finset.inter_subset_right
      (fun s hs => ordinary μ (by rintro rfl; contradiction))
  obtain ⟨f,g⟩ := H.rectangle_sides G.rows G.cols ne
  obtain ⟨j,k,_,_,rj,nj,sk,nk,p⟩ :=
    H.realized G.rows G.cols f g (G.selected H hc strict)
  obtain ⟨one,alt⟩ := p.pattern H.hm ne (by rw [full]; decide)
  rcases alt with ⟨_,_,_,d⟩ | ⟨_,(⟨b₁,_⟩|⟨_,c₁⟩),_⟩ | ⟨m,b₁,c₁,d⟩
  · exact (no (i := k) (j := j) p.d d).elim
  · exact (no (i := 5) (j := j) p.b b₁).elim
  · exact (no (i := k) (j := 5) p.c c₁).elim
  · exact ⟨m,j,k,rj,nj,sk,nk,one,b₁,c₁,d⟩

theorem Cells.one_or_four (G : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : μ = 1 ∨ μ = 4 := by
  by_cases ne : μ = 1
  · exact .inl ne
  exact .inr (G.four_layout H hc strict ne).1

theorem crossing_or_two (hm : 0 < μ) (hi : (distanceSet μ).Infinite) :
    ∃ q z w u, ∃ (V : ValuationSubring K) (a b : V.ValueGroup),
      FamilyPoint μ q z w u ∧ PhysicalSigns u ∧ Window μ (inertia μ q) u z w V a b ∧
      (z 5*w 5 ∉ V ∨ z 5*w 5 = constC ((‖q 5‖^2 : ℝ) : ℂ)) ∧
      ¬Covered V z w u ∧ ¬Covered V w z u ∧
      (Disrupted V u z w a b ∨ Disrupted V u w z b a ∨
        (Cells μ V u z w a b ∧ (μ = 1 ∨ μ = 4) ∧ AllSix V z w a b)) := by
  obtain ⟨q,z,w,u,V,a,b,F,hs,H,h₅,g,g',alt⟩ := any_counterexample hm hi
  exact ⟨q,z,w,u,V,a,b,F,hs,H,h₅,g,g',alt.imp_right fun h =>
    h.imp_right fun p => ⟨p.1,p.1.one_or_four H F.positive F.lower,p.2.2⟩⟩

end
end Six.Radial
#print axioms Six.Radial.Cells.four_layout
#print axioms Six.Radial.Cells.one_or_four
#print axioms Six.Radial.crossing_or_two

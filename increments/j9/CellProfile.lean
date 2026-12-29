import CellMass
/-! The four nonempty corner cells have weights of rank one.
The first cell can be chosen to contain any prescribed corner label. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

structure Profile (μ : ℝ) (S : Finset I) (i : I) (A B C D : Finset I) : Prop where
  a : i ∈ A
  b : i ∉ B
  c : i ∉ C
  d : i ∉ D
  bp : 0 < B.card
  cp : 0 < C.card
  dp : 0 < D.card
  union : S = (A ∪ B) ∪ (C ∪ D)
  sum : S.card = A.card + B.card + C.card + D.card
  rank : loadMass μ A * loadMass μ D = loadMass μ B * loadMass μ C

theorem Window.realized (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (f : Few (corners V z w a b) (group V z w a b))
    (g : Few (corners V w z b a) (group V w z b a))
    (hi : i ∈ corners V z w a b) :
    ∃ j k, j ∈ corners V z w a b ∧ k ∈ corners V z w a b ∧
      j ∈ group V z w a b i ∧ j ∉ group V w z b a i ∧
      k ∈ group V w z b a i ∧ k ∉ group V z w a b i ∧
      Profile μ (corners V z w a b) i
        (group V z w a b i ∩ group V w z b a i)
        (group V z w a b i ∩ group V w z b a j)
        (group V z w a b k ∩ group V w z b a i)
        (group V z w a b k ∩ group V w z b a j) := by
  let S := corners V z w a b
  let R := group V z w a b
  let T := group V w z b a
  have P : Partition S R := C.partition H
  have Q : Partition S T := by
    unfold S
    rw [← corners_swap]
    exact D.partition H.swap
  rw [corners_swap V z w] at g
  have r : Transverse S R T := C.transverse H
  have s : Transverse S T R := by
    unfold S
    rw [← corners_swap]
    exact D.transverse H.swap
  obtain ⟨j,hj,rj,tj⟩ := r _ hi
  obtain ⟨k,hk,tk,rk⟩ := s _ hi
  obtain ⟨l,hl,rl,tl⟩ := r _ hk
  rw [Q.eq _ _ tk] at tl
  have lj := (Q.cover g hi hj tj hl).resolve_left tl
  obtain ⟨dA,eA⟩ := Q.split g hi hj tj (P.sub i)
  obtain ⟨dB,eB⟩ := Q.split g hi hj tj (P.sub k)
  have dis := P.dis hk rk
  have sum : R i ∪ R k = S := by
    exact Finset.Subset.antisymm (Finset.union_subset (P.sub _) (P.sub _))
      (fun _ ht => Finset.mem_union.mpr (P.cover f hi hk rk ht))
  have ri := P.own _ hi
  have ti := Q.own _ hi
  have ai : i ∈ R i ∩ T i := Finset.mem_inter.mpr ⟨ri,ti⟩
  have bi : i ∉ R i ∩ T j :=
    fun h => Finset.disjoint_left.mp (Q.dis hj tj) ti (Finset.mem_inter.mp h).2
  have ci (U : Finset I) : i ∉ R k ∩ U :=
    fun h => Finset.disjoint_left.mp dis ri (Finset.mem_inter.mp h).1
  refine ⟨j,k,hj,hk,rj,tj,tk,rk,
    ai,bi,ci _,ci _,Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨rj,Q.own _ hj⟩⟩,
    Finset.card_pos.mpr ⟨k,Finset.mem_inter.mpr ⟨P.own _ hk,tk⟩⟩,
    Finset.card_pos.mpr ⟨l,Finset.mem_inter.mpr ⟨rl,lj⟩⟩,?_,?_,?_⟩
  · rw [eA,eB,sum]
  · have e := Finset.card_union_of_disjoint dis
    rw [sum] at e
    have x := Finset.card_union_of_disjoint dA
    have y := Finset.card_union_of_disjoint dB
    rw [eA] at x
    rw [eB] at y
    exact e.trans ((congrArg₂ (· + ·) x y).trans (Nat.add_assoc ..).symm)
  · exact rank_test H.hv (corner_iff.mp hi).1
      (row_approx H C D g hi hj tj hi) (row_approx H C D g hi hj tj hk)

theorem Window.profile_of_few (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (f : Few (corners V z w a b) (group V z w a b))
    (g : Few (corners V w z b a) (group V w z b a))
    (hi : i ∈ corners V z w a b) :
    ∃ A B C D, Profile μ (corners V z w a b) i A B C D := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := H.realized C D f g hi
  exact ⟨_,_,_,_,h⟩

theorem Window.profile (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a) (ne : μ ≠ 1)
    (hi : i ∈ corners V z w a b) :
    ∃ A B C D, Profile μ (corners V z w a b) i A B C D := by
  obtain ⟨f,g⟩ := H.rectangle_sides C D ne
  exact H.profile_of_few C D f g hi

end
end Six.Radial
#print axioms Six.Radial.Window.profile

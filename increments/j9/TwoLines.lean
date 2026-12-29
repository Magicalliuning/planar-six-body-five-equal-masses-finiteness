import NoHexagon
/-! Every two distinct blocks of a short side cover all the labels
at these two scales. A genuine two-by-three grid forces μ = 1. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {R : I → Finset I}

lemma Partition.cover (P : Partition S R) (f : Few S R) (hi : i ∈ S)
    (hj : j ∈ S) (ji : j ∉ R i) (hk : k ∈ S) : k ∈ R i ∨ k ∈ R j := by
  obtain ⟨r,_,s,_,all⟩ := f
  have inj {x y t : I} (hx : x ∈ R t) (hy : y ∈ R t) : y ∈ R x := by
    rw [P.eq _ _ hx]; exact hy
  rcases all _ hi with a|a <;> rcases all _ hj with b|b
  · exact (ji (inj a b)).elim
  · exact (all _ hk).imp (inj a) (inj b)
  · exact (all _ hk).symm.imp (inj a) (inj b)
  · exact (ji (inj a b)).elim

lemma Partition.another (P : Partition S R) (hi : i ∈ S) :
    ∃ k ∈ S, k ∈ R i ∧ k ≠ i := by
  obtain ⟨k,hk,l,hl,ne⟩ := Finset.one_lt_card.mp (P.two i hi)
  by_cases e : k = i
  · subst k; exact ⟨_,P.sub _ hl,hl,ne.symm⟩
  exact ⟨_,P.sub _ hk,hk,e⟩

theorem Window.wide_equal (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (wide : ¬ Few (corners V z w a b) (group V z w a b)) : μ = 1 := by
  have P := C.partition H
  have Q := D.partition H.swap
  have f := (H.short_side C D).resolve_left wide
  rw [corners_swap V z w] at Q f
  let R := group V z w a b
  let T := group V w z b a
  obtain ⟨i,hi⟩ := H.corner
  have all := (P.binary wide hi).2
  have h5 : (5:I) ∈ corners V z w a b := by rw [all]; simp
  obtain ⟨j,hj,rj,tj⟩ := C.transverse H 5 h5
  have nj := (Q.distinct h5 tj).symm
  have pair := P.only wide h5 rj nj.symm
  obtain ⟨k,hk,tk,nk⟩ := Q.another h5
  have kj : k ≠ j := by rintro rfl; contradiction
  have kr : k ∉ R 5 := by simp [R,pair,nk,kj]
  obtain ⟨l,hl,rl,tl⟩ := C.transverse H k hk
  have nl : l ≠ 5 := by
    rintro rfl
    apply kr
    unfold R
    rw [P.eq _ _ rl]
    exact P.own k hk
  have lj : l ∈ T j := by
    refine (Q.cover f h5 hj tj hl).resolve_left ?_
    rw [Q.eq _ _ tk] at tl
    exact tl
  have first := C.two_sum h5 nj.symm pair
  have second := C.two_sum hk (Q.distinct hk tl) (P.only wide hk rl (Q.distinct hk tl))
  have one := transport H.hv second (fibre_iff.mp (group_iff.mp tk).1)
    (fibre_iff.mp (group_iff.mp lj).1)
  rw [Disk.last_mass,ordinary μ nj] at first
  rw [ordinary μ nk,ordinary μ nl] at one
  by_contra ne
  have h : V.valuation (realK (μ-1)*z 5) < a := by
    convert V.valuation.map_sub_lt first one using 2
    rw [map_sub]
    ring
  rw [map_mul,const_val H.hv (sub_ne_zero.mpr ne),one_mul,(corner_iff.mp h5).1] at h
  exact lt_irrefl _ h

theorem Window.rectangle_sides (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a) (ne : μ ≠ 1) :
    Few (corners V z w a b) (group V z w a b) ∧
    Few (corners V w z b a) (group V w z b a) :=
  ⟨by_contra fun h => ne (H.wide_equal C D h),by_contra fun h => ne (H.swap.wide_equal D C h)⟩

end
end Six.Radial
#print axioms Six.Radial.Window.rectangle_sides

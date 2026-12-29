import OppositeEnergy
/-! Recover the four individual pairs of rows and columns from
the incidence matrix with diagonal sizes 1,2,2,1. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

lemma from_square (_H : Window μ c u z w V a b) (all : AllSix V z w a b)
    (ne : i ≠ j) {r s} (p : group V z w a b r = {i,j,x})
    (q : group V w z b a s = {i,j,y}) (out : x ∉ group V w z b a s)
    (out' : y ∉ group V z w a b r) (mi : i ≠ 5) (mj : j ≠ 5) :
    DoubleCell V z w a b i j x y := by
  have full : corners V z w a b = Finset.univ :=
    Finset.eq_univ_of_forall fun i => corner_iff.mpr (all i)
  rw [group,full,Finset.inter_univ] at p out'
  rw [group,corners_swap V z w,full,Finset.inter_univ] at q out
  have h₁ := fibre_eq (show i ∈ fibre V w b r by rw [p]; simp)
  have h₂ := fibre_eq (show i ∈ fibre V z a s by rw [q]; simp)
  have zw (k) : k ∈ corners V z w a b := corner_iff.mpr (all k)
  have wz (k) : k ∈ corners V w z b a := corner_iff.mpr (all k).symm
  have fz : V.valuation (z i-z x) = a := by
    refine (V.valuation.map_sub_le (all i).1.le (all x).1.le).antisymm ?_
    rw [V.valuation.map_sub_swap]
    exact le_of_not_gt fun h => out (by rw [← h₂]; exact fibre_iff.mpr h)
  have fw : V.valuation (w i-w y) = b := by
    refine (V.valuation.map_sub_le (all i).2.le (all y).2.le).antisymm ?_
    rw [V.valuation.map_sub_swap]
    exact le_of_not_gt fun h => out' (by rw [← h₁]; exact fibre_iff.mpr h)
  have nearZ : V.valuation (z i-z j) < a := by
    rw [V.valuation.map_sub_swap,← fibre_iff,h₂,q]; simp
  have nearW : V.valuation (w i-w j) < b := by
    rw [V.valuation.map_sub_swap,← fibre_iff,h₁,p]; simp
  exact ⟨⟨zw i,zw j,zw x,ne,nearZ,fz,h₁.trans p⟩,
    ⟨wz i,wz j,wz y,ne,nearW,fw,h₂.trans q⟩,mi,mj⟩

private lemma one_two (i j k : I) :
    ({i}:Finset I) ∪ {j,k} = {j,k,i} := by
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

private lemma two_one (i j k : I) :
    ({i,j}:Finset I) ∪ {k} = {i,j,k} := by
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

set_option maxHeartbeats 900000 in
theorem realize_opposite (H : Window 4 c u z w V a b)
    (C : Cells 4 V u z w a b) (hc : 0 < c) (strict : (5*(2+(4:ℝ)))^3 < (5+4)*c^3) :
    ∃ i j k l t, Opposite V z w a b i j k l t := by
  obtain ⟨_,r,s,rr,nr,ss,ns,A,B,D,F⟩ := C.four_layout H hc strict (by norm_num)
  let R := group V z w a b
  let T := group V w z b a
  have P := C.rows.partition H
  have Q := C.cols.partition H.swap
  obtain ⟨f,g⟩ := H.rectangle_sides C.rows C.cols (by norm_num)
  rw [corners_swap V z w] at Q g
  have five := C.selected H hc strict
  have rh := P.sub _ rr
  have sh := Q.sub _ ss
  have eA : R 5 ∩ T 5 = {5} := by
    apply Eq.symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨P.own _ five,Q.own _ five⟩))
      (by rw [Finset.card_singleton]; exact A.le)
  obtain ⟨i,j,ij,eB⟩ := Finset.card_eq_two.mp B
  obtain ⟨k,l,kl,eD⟩ := Finset.card_eq_two.mp D
  obtain ⟨t,eF⟩ := Finset.card_eq_one.mp F
  change R 5 ∩ T r = _ at eB
  change R s ∩ T 5 = _ at eD
  change R s ∩ T r = _ at eF
  have sub (j) : R j ⊆ corners V z w a b := P.sub _
  have sub' (j) : T j ⊆ corners V z w a b := Q.sub _
  have row₁ : R 5 = {i,j,5} := by
    have e : (R 5 ∩ T 5) ∪ (R 5 ∩ T r) = R 5 := (Q.split g five rh nr (sub _)).2
    exact e.symm.trans (by rw [eA,eB]; exact one_two ..)
  have row₂ : R s = {k,l,t} := by
    have e : (R s ∩ T 5) ∪ (R s ∩ T r) = R s := (Q.split g five rh nr (sub _)).2
    exact e.symm.trans (by rw [eD,eF]; exact two_one ..)
  have col₁ : T 5 = {k,l,5} := by
    have e : (T 5 ∩ R 5) ∪ (T 5 ∩ R s) = T 5 := (P.split f five sh ns (sub' _)).2
    exact e.symm.trans (by rw [Finset.inter_comm (T 5),Finset.inter_comm (T 5),eA,eD]; exact one_two ..)
  have col₂ : T r = {i,j,t} := by
    have e : (T r ∩ R 5) ∪ (T r ∩ R s) = T r := (P.split f five sh ns (sub' _)).2
    exact e.symm.trans (by rw [Finset.inter_comm (T r),Finset.inter_comm (T r),eB,eF]; exact two_one ..)
  have rd : Disjoint (R 5) (R s) := P.dis sh ns
  have cd : Disjoint (T 5) (T r) := Q.dis rh nr
  have r5 := P.own _ five
  have t5 := Q.own _ five
  have nr5 : (5:I) ∉ R s := Finset.disjoint_left.mp rd r5
  have nt5 : (5:I) ∉ T r := Finset.disjoint_left.mp cd t5
  have nrT : t ∉ R 5 := Finset.disjoint_right.mp rd (by rw [row₂]; simp)
  have ntT : t ∉ T 5 := Finset.disjoint_right.mp cd (by rw [col₂]; simp)
  have ni : i ≠ 5 := fun e => nt5 (by rw [col₂,← e]; simp)
  have nj : j ≠ 5 := fun e => nt5 (by rw [col₂,← e]; simp)
  have nk : k ≠ 5 := fun e => nr5 (by rw [row₂,← e]; simp)
  have nl : l ≠ 5 := fun e => nr5 (by rw [row₂,← e]; simp)
  have all : AllSix V z w a b := fun i => corner_iff.mp (by rw [C.all H hc strict]; simp)
  exact ⟨i,j,k,l,t,from_square H all ij row₁ col₂ nt5 nrT ni nj,
    from_square H all kl row₂ col₁ ntT nr5 nk nl,fun e => nrT (e.symm ▸ r5)⟩

theorem Cells.equal_only (C : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : μ = 1 := by
  rcases C.one_or_four H hc strict with h|h
  · exact h
  subst μ
  obtain ⟨_,_,_,_,_,g⟩ := realize_opposite H C hc strict
  exact (g.impossible H C strict).elim

end
end Six.Radial
#print axioms Six.Radial.realize_opposite
#print axioms Six.Radial.Cells.equal_only

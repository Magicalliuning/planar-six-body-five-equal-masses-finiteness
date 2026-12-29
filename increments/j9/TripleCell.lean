import TripleOutside
/-! The exterior terms are smaller than the largest internal
inverse distance, so the internal potential has to lose its leading
coefficient. The three-edge obstruction excludes the cell. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

lemma Three.energy (t : Three μ S i j k) (E : Equations μ c u z w) :
    sectionEnergy μ u S S = 2*(u i j + u j k + u k i) := by
  unfold sectionEnergy
  simp only [t.shape,Finset.sum_insert (show i ∉ ({j,k}:Finset I) by simp [t.ij,t.ik]),
    Finset.sum_pair t.jk,Cut.pair,m,t.unit _ t.first,t.unit _ t.second,t.unit _ t.third,
    E.diag,E.symm j i,E.symm k j,E.symm i k,Complex.ofReal_one,map_one]
  ring

lemma Three.cancels (t : Three μ S i j k) (H : Window μ c u z w V a b)
    (big : 1 < peak V (u i j) (u j k) (u k i))
    (low : ∀ r ∉ S, ∀ s, V.valuation (u r s) < peak V (u i j) (u j k) (u k i)) :
    V.valuation (u i j+u j k+u k i) < peak V (u i j) (u j k) (u k i) := by
  let U := peak V (u i j) (u j k) (u k i)
  have pos := zero_lt_one.trans big
  have lt (r s) : V.valuation (Cut.pair (m μ) u r s) = V.valuation (u r s) := by
    rw [Cut.pair,map_mul,map_mul,mval H.hv H.hm,mval H.hv H.hm,one_mul,one_mul]
  have out : V.valuation (sectionEnergy μ u Sᶜ Sᶜ) < U := by
    apply smallSum pos
    intro r hr
    apply smallSum pos
    intro s _
    rw [lt]
    exact low _ (Finset.mem_compl.mp hr) _
  have across : V.valuation (sectionEnergy μ u S Sᶜ) < U := by
    apply smallSum pos
    intro r _
    apply smallSum pos
    intro s hs
    rw [lt,H.E.symm]
    exact low _ (Finset.mem_compl.mp hs) _
  have small : V.valuation (Center.realK (2*c)) < U :=
    lt_of_le_of_lt ((V.valuation_le_one_iff _).mpr (H.hv _)) big
  have e := energy_partition H.E (S := S) rfl
  have net := V.valuation.map_sub_lt
    (V.valuation.map_sub_lt small (V.valuation.map_add_lt across across)) out
  rw [← e,add_sub_cancel_right,add_sub_cancel_right,t.energy H.E,map_mul,
    ← map_ofNat constC 2,const_unit H.hv 2 (by norm_num),one_mul] at net
  exact net

theorem no_triple_side (g : Side V z w a b S x) (f : Side V w z b a S y)
    (H : Window μ c u z w V a b) (C : Cells μ V u z w a b)
    (all : AllSix V z w a b) (t : Three μ S i j k) : False := by
  have small := t.cancels H (g.large H C.left t) (fun _ hr _ => external_small g f H C all t hr)
  exact triangle_obstruction H.E H.hv t.ij t.jk t.ik small
    (g.nets H C.left t).2 (f.nets H.swap C.right t).2

lemma construct_side (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (all : AllSix V z w a b)
    (n : S.card = 3) (sub : S ⊆ group V z w a b i) (sub' : S ⊆ group V w z b a j) :
    ∃ x, Side V z w a b S x := by
  have P := C.partition H
  have Q := D.partition H.swap
  have hz (p) (hp : p ∈ S) : p ∈ corners V z w a b := corner_iff.mpr (all p)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < S.card by rw [n]; decide)
  obtain ⟨x,hx,far,near⟩ := C.mate H (hz _ hk)
  have together (r) (hr : r ∈ S) (s) (hs : s ∈ S) : V.valuation (z r-z s) < a := by
    have e : r ∈ group V w z b a s := by rw [Q.eq _ _ (sub' hs)]; exact sub' hr
    exact fibre_iff.mp (group_iff.mp e).1
  have outside : x ∉ S := fun h => (together _ hk _ h).ne far
  have same (p) (hp : p ∈ S) : fibre V w b p = group V z w a b k := by
    have e : fibre V w b p = group V z w a b p :=
      (Finset.inter_eq_left.mpr fun q _ => corner_iff.mpr (all q)).symm
    rw [e,P.eq _ _ (sub hp),P.eq _ _ (sub hk)]
  obtain ⟨l,hl,_,notl⟩ := D.transverse H.swap k (by rw [corners_swap]; exact hz _ hk)
  rw [corners_swap V z w] at hl
  have four : (group V z w a b k).card ≤ 4 := by
    have le := Finset.card_le_univ (group V z w a b k ∪ group V z w a b l)
    rw [Finset.card_union_of_disjoint (P.dis hl notl),show Fintype.card I=6 by decide] at le
    have two := P.two l hl
    omega
  rw [V.valuation.map_sub_swap] at near
  have inc : insert x S ⊆ group V z w a b k := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨group_iff.mpr ⟨fibre_iff.mpr near,hx⟩,by rw [P.eq _ _ (sub hk)]; exact sub⟩
  have eq := Finset.eq_of_subset_of_card_le inc (by rw [Finset.card_insert_of_notMem outside,n]; exact four)
  exact ⟨x,outside,hx,fun _ h => hz _ h,together,
    fun p hp => (shift ((together _ hp _ hk).trans_eq far.symm)).trans far,
    fun p hp => (same p hp).trans eq.symm⟩

theorem no_triple_cell (H : Window μ c u z w V a b) (C : Cells μ V u z w a b)
    (all : AllSix V z w a b) (n : S.card = 3) (sub : S ⊆ group V z w a b i)
    (sub' : S ⊆ group V w z b a j) (unit : ∀ k ∈ S, mass μ k = 1) : False := by
  obtain ⟨x,g⟩ := construct_side H C.rows C.cols all n sub sub'
  obtain ⟨y,f⟩ := construct_side H.swap C.cols C.rows (fun k => (all k).symm) n sub' sub
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := Finset.card_eq_three.mp n
  exact no_triple_side g f H C all (show Three μ S p q r from ⟨pq,qr,pr,eq,unit⟩)

end
end Six.Radial
#print axioms Six.Radial.no_triple_side
#print axioms Six.Radial.no_triple_cell

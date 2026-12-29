import LinkTest
/-! A row of a four-label rectangle has two endpoints. If no
other label shares their leading coordinate, its energy is bounded by
the ordinary binary contribution. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

def Free (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) (i : I) :=
  ∀ k ∉ corners V z w a b, b ≤ V.valuation (w i-w k)

lemma group_two (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (H : Window μ c u z w V a b) (n : (corners V z w a b).card = 4)
    (hi : i ∈ corners V z w a b) : (group V z w a b i).card = 2 := by
  have P := C.partition H
  obtain ⟨k,hk,_,out⟩ := D.transverse H.swap i
    (by rwa [corners_swap V z w])
  rw [corners_swap V z w] at hk
  have le := Finset.card_le_card (Finset.union_subset (P.sub i) (P.sub k))
  rw [Finset.card_union_of_disjoint (P.dis hk out),n] at le
  have li := P.two _ hi
  have lk := P.two _ hk
  omega

lemma free_fibre (g : Free V z w a b i) (e : group V z w a b i = {i,j}) :
    fibre V w b i = {i,j} := by
  rw [← e,group]
  exact (Finset.inter_eq_left.mpr (by
    intro t ht
    by_contra out
    have le := g _ out
    rw [V.valuation.map_sub_swap] at le
    exact (fibre_iff.mp ht).not_ge le)).symm

lemma outside_gap (e : fibre V w b i = {i,j}) (ki : k ≠ i) (kj : k ≠ j) :
    b ≤ V.valuation (w i-w k) := by
  rw [V.valuation.map_sub_swap]
  exact le_of_not_gt fun h => (show k ∉ fibre V w b i by simp [e,ki,kj]) (fibre_iff.mpr h)

lemma free_link (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (T : Quiet V z w u a b) (n : (corners V z w a b).card = 4)
    (ns : (5:I) ∉ corners V z w a b) (hi : i ∈ corners V z w a b)
    (g : Free V z w a b i) :
    ∃ j ∈ corners V z w a b, i ≠ j ∧ fibre V w b i = {i,j} ∧
      Estimate V (Cut.pair (m μ) u i j) 1 := by
  obtain ⟨j,hj,zij,wij⟩ := C.mate H hi
  have ne := gap_ne H.ap zij
  rw [V.valuation.map_sub_swap] at wij
  have mem := group_iff.mpr ⟨fibre_iff.mpr wij,hj⟩
  have sub : ({i,j} : Finset I) ⊆ group V z w a b i := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨(C.partition H).own _ hi,mem⟩
  have f := free_fibre g (j := j) (Finset.eq_of_subset_of_card_le sub
    (by rw [group_two C D H n hi]; simp [ne])).symm
  have f' : fibre V w b j = {j,i} := by rw [fibre_eq (fibre_iff.mpr wij),f,Finset.pair_comm]
  have p := solo_cube H.E H.hm H.hv H.ap zij
    (fun k ki kj => T i (corner_iff.mp hi).2 k (outside_gap f ki kj))
    (fun k kj ki => T j (corner_iff.mp hj).2 k (outside_gap f' kj ki))
  have mi := ordinary μ (show i ≠ 5 by rintro rfl; contradiction)
  have mj := ordinary μ (show j ≠ 5 by rintro rfl; contradiction)
  rw [mi,mj] at p
  obtain ⟨r,rp,r3⟩ := positive_cube_root (by norm_num : (0:ℝ) < 1+1)
  refine ⟨j,hj,ne,f,?_⟩
  rw [Cut.pair,← real_mass,← real_mass,mi,mj,map_one,one_mul,one_mul]
  apply (cube_bound H.hv rp r3 p).mono
  have le : 1 ≤ r :=
    (pow_le_pow_iff_left₀ zero_le_one rp.le (by decide : 3 ≠ 0)).mp (by rw [r3]; norm_num)
  exact inv_le_one_of_one_le₀ le

end
end Six.Radial
#print axioms Six.Radial.free_link

import TwoLines
/-! When the short direction has two levels, each row gives the same
ratio of the positive cell masses. The determinant vanishes in ℝ. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {R T : I → Finset I} {X Y : K}

lemma Partition.split (P : Partition S T) (f : Few S T) (hi : i ∈ S)
    (hj : j ∈ S) (ji : j ∉ T i) (sub : A ⊆ S) :
    Disjoint (A ∩ T i) (A ∩ T j) ∧ (A ∩ T i) ∪ (A ∩ T j) = A := by
  have dis := P.dis hj ji
  refine ⟨Finset.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp dis
    (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2),?_⟩
  ext k
  simp only [Finset.mem_union,Finset.mem_inter]
  refine ⟨fun h => h.elim And.left And.left,fun hk => ?_⟩
  exact (P.cover f hi hj ji (sub hk)).imp (And.intro hk) (And.intro hk)

def loadMass (μ : ℝ) (S : Finset I) := ∑ k ∈ S, mass μ k

lemma column_error (H : Window μ c u z w V a b)
    (sub : A ⊆ group V w z b a i) :
    V.valuation ((∑ k ∈ A, m μ k*z k) - realK (loadMass μ A)*z i) < a := by
  have e : realK (loadMass μ A) = ∑ k ∈ A, m μ k := by
    rw [loadMass,map_sum]; rfl
  rw [e,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply smallSum H.ap
  intro k hk
  rw [← mul_sub,map_mul,mval H.hv H.hm,one_mul]
  exact fibre_iff.mp (group_iff.mp (sub hk)).1

lemma row_approx (H : Window μ c u z w V a b) (C : Centred μ V z w a b)
    (D : Centred μ V w z b a) (f : Few (corners V z w a b) (group V w z b a))
    (hi : i ∈ corners V z w a b) (hj : j ∈ corners V z w a b)
    (ji : j ∉ group V w z b a i) (hk : k ∈ corners V z w a b) :
    V.valuation (realK (loadMass μ (group V z w a b k ∩ group V w z b a i))*z i +
      realK (loadMass μ (group V z w a b k ∩ group V w z b a j))*z j) < a := by
  have P := C.partition H
  have Q := D.partition H.swap
  rw [corners_swap V z w] at Q
  obtain ⟨dis,eq⟩ := Q.split f hi hj ji (P.sub k)
  have ee := C k hk
  rw [← eq,Finset.sum_union dis] at ee
  have left := column_error H (show group V z w a b k ∩ group V w z b a i ⊆
    group V w z b a i from Finset.inter_subset_right)
  have right := column_error H (show group V z w a b k ∩ group V w z b a j ⊆
    group V w z b a j from Finset.inter_subset_right)
  convert V.valuation.map_sub_lt ee (V.valuation.map_add_lt left right) using 2
  ring

lemma rank_test (hv : underC V) {A B C D : ℝ} (top : V.valuation X = a)
    (r : V.valuation (realK A*X + realK B*Y) < a)
    (s : V.valuation (realK C*X + realK D*Y) < a) : A*D = B*C := by
  have h : V.valuation (realK (A*D-B*C)*X) < a := by
    convert V.valuation.map_sub_lt (scale_small hv D r) (scale_small hv B s) using 2
    simp only [map_mul,map_sub]
    ring
  by_contra ne
  rw [map_mul,const_val hv (sub_ne_zero.mpr ne),one_mul,top] at h
  exact lt_irrefl _ h

lemma ordinary_load (μ : ℝ) (e : (5:I) ∉ S) : loadMass μ S = S.card := by
  unfold loadMass
  have f (i) (hi : i ∈ S) := ordinary μ (show i ≠ 5 by rintro rfl; contradiction)
  rw [Finset.sum_congr rfl f,Finset.sum_const,nsmul_eq_mul,mul_one]

lemma special_load (μ : ℝ) (e : (5:I) ∈ S) :
    loadMass μ S = μ + ((S.erase 5).card : ℝ) := by
  unfold loadMass
  rw [← Finset.add_sum_erase _ _ e,Disk.last_mass]
  exact congrArg (μ + ·) (ordinary_load μ (Finset.notMem_erase _ _))

end
end Six.Radial
#print axioms Six.Radial.row_approx
#print axioms Six.Radial.rank_test

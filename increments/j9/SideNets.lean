import TripleSide
/-! On either side at least two vertices are unaffected by the
single exterior link at the largest internal force scale. The forces
at those vertices therefore have the same leading net value. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

structure Three (μ : ℝ) (S : Finset I) (i j k : I) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k
  shape : S = {i,j,k}
  unit : ∀ l ∈ S, mass μ l = 1

lemma Three.rotate (t : Three μ S i j k) : Three μ S j k i :=
  ⟨t.jk,t.ik.symm,t.ij.symm,by rw [t.shape]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto,t.unit⟩

lemma Three.first (t : Three μ S i j k) : i ∈ S := by rw [t.shape]; simp
lemma Three.second (t : Three μ S i j k) : j ∈ S := t.rotate.first
lemma Three.third (t : Three μ S i j k) : k ∈ S := t.rotate.second

lemma Three.internal (t : Three μ S i j k) (E : Equations μ c u z w) :
    (∑ l ∈ S, m μ l * force u z i l) = force u z i j - force u z k i := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  rw [t.shape,Finset.sum_insert (by simp [t.ij,t.ik]),Finset.sum_pair t.jk]
  rw [show force u z i i = 0 by simp [force],L.flip i k]
  simp only [m,t.unit _ t.second,t.unit _ t.third,Complex.ofReal_one,map_one,
    mul_zero,zero_add,one_mul,sub_eq_add_neg]

lemma Side.unlinked (g : Side V z w a b S x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (t : Three μ S i j k)
    {p : V.ValueGroup} (ij : V.valuation (force u z i j) ≤ p)
    (ki : V.valuation (force u z k i) ≤ p) (small : V.valuation (force u z i x) < p) :
    a ≤ p ∧ V.valuation (force u z i j - force u z k i-z i) < p := by
  have e := g.row_sum H Q t.first
  rw [t.internal H.E] at e
  have lo : V.valuation (m μ x * force u z i x) < p := by
    rw [map_mul,mval H.hv H.hm,one_mul]; exact small
  have le : a ≤ p := by
    by_contra! h
    have net := V.valuation.map_add_lt ((V.valuation.map_sub_le ij ki).trans_lt h) (lo.trans h)
    have r := V.valuation.map_sub_lt net e
    rw [sub_sub_cancel,(corner_iff.mp (g.members t.first)).1] at r
    exact lt_irrefl _ r
  refine ⟨le,?_⟩
  convert V.valuation.map_sub_lt (e.trans_le le) lo using 2
  ring

lemma weak_pair {G : Type*} [LinearOrder G] {r s t p : G}
    (a : r < p ∨ s < p) (b : s < p ∨ t < p) (c : t < p ∨ r < p) :
    (r < p ∧ s < p) ∨ (s < p ∧ t < p) ∨ (t < p ∧ r < p) := by tauto

lemma near_net {p q r y Y : K} {b : V.ValueGroup}
    (hz : V.valuation (y-Y) < b)
    (i : V.valuation (p-r-y) < b) (j : V.valuation (q-p-Y) < b) :
    V.valuation (2*p-q-r) < b := by
  convert V.valuation.map_add_lt (V.valuation.map_sub_lt i j) hz using 2
  ring

def sidePeak (V : ValuationSubring K) (u : Edges) (z : Point) (i j k : I) :=
  peak V (force u z i j) (force u z j k) (force u z k i)

theorem Side.nets (g : Side V z w a b S x) (H : Window μ c u z w V a b)
    (Q : Quiet V z w u a b) (t : Three μ S i j k) :
    a ≤ sidePeak V u z i j k ∧ ForceNet V u z i j k := by
  let p := sidePeak V u z i j k
  have hi : V.valuation (force u z i j) ≤ p := le_max_left ..
  have hj : V.valuation (force u z j k) ≤ p := (le_max_left ..).trans (le_max_right ..)
  have hk : V.valuation (force u z k i) ≤ p := (le_max_right ..).trans (le_max_right ..)
  have weak {i j} (ni : i ∈ S) (nj : j ∈ S) (ne : i ≠ j)
      (h : V.valuation (force u z i j) ≤ p) :
      V.valuation (force u z i x) < p ∨ V.valuation (force u z j x) < p :=
    (g.compete H.E ni nj ne).imp (fun e => e.2.trans_le h) (fun e => e.2.trans_le h)
  rcases weak_pair (weak t.first t.second t.ij hi) (weak t.second t.third t.jk hj)
    (weak t.third t.first t.ik.symm hk) with ⟨u₁,u₂⟩|⟨u₂,u₃⟩|⟨u₃,u₁⟩
  · obtain ⟨d,e⟩ := g.unlinked H Q t hi hk u₁
    have f := (g.unlinked H Q t.rotate hj hi u₂).2
    have n := near_net ((g.close _ t.first _ t.second).trans_le d) e f
    refine ⟨d,Or.inl ?_⟩
    change V.valuation _ < p
    rw [show force u z j k + force u z k i - 2*force u z i j =
      -(2*force u z i j-force u z j k-force u z k i) by ring,V.valuation.map_neg]
    exact n
  · obtain ⟨d,e⟩ := g.unlinked H Q t.rotate hj hi u₂
    have f := (g.unlinked H Q t.rotate.rotate hk hj u₃).2
    have n := near_net ((g.close _ t.second _ t.third).trans_le d) e f
    refine ⟨d,Or.inr (Or.inl ?_)⟩
    change V.valuation _ < p
    convert n using 2
    ring
  · obtain ⟨d,e⟩ := g.unlinked H Q t.rotate.rotate hk hj u₃
    have f := (g.unlinked H Q t hi hk u₁).2
    exact ⟨d,Or.inr (Or.inr (near_net ((g.close _ t.third _ t.first).trans_le d) e f))⟩

end
end Six.Radial
#print axioms Six.Radial.Side.nets

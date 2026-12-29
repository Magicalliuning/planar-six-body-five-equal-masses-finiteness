import Blocks
/-! Two crossing perfect matchings on six vertices would give an
alternating six-cycle. The statement only records incidences needed
for the positive-mass contradiction. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {R T : I → Finset I}

def Transverse (S : Finset I) (R T : I → Finset I) :=
  ∀ i ∈ S, ∃ j ∈ S, j ∈ R i ∧ j ∉ T i

lemma Centred.transverse (C : Centred μ V z w a b) (H : Window μ c u z w V a b) :
    Transverse (corners V z w a b) (group V z w a b) (group V w z b a) := by
  intro i hi
  obtain ⟨j,hj,e,d⟩ := C.mate H hi
  rw [V.valuation.map_sub_swap] at d e
  exact ⟨j,hj,group_iff.mpr ⟨fibre_iff.mpr d,hj⟩,
    fun h => (fibre_iff.mp (group_iff.mp h).1).ne e⟩

lemma Partition.distinct (P : Partition S R) (hi : i ∈ S) (e : j ∉ R i) : i ≠ j := by
  rintro rfl; exact e (P.own _ hi)

lemma Partition.exclusive (P : Partition S R) (wide : ¬ Few S R) (hi : i ∈ S)
    (ki : k ∈ R i) (li : l ∈ R i) (ik : i ≠ k) (il : i ≠ l) : k = l := by
  rw [P.only wide hi ki ik,Finset.mem_insert,Finset.mem_singleton] at li
  exact (li.resolve_left il.symm).symm

theorem alternating (P : Partition S R) (Q : Partition S T) (rs : ¬ Few S R)
    (ts : ¬ Few S T) (r : Transverse S R T) (s : Transverse S T R) (non : S.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ k ∈ S, ∃ l ∈ S,
      j ∈ R i ∧ k ∈ R x ∧ l ∈ R y ∧ y ∈ T x ∧ k ∈ T i ∧ l ∈ T j ∧
      i ≠ j ∧ x ≠ k ∧ y ≠ l := by
  obtain ⟨i,hi⟩ := non
  obtain ⟨j,hj,rj,tj⟩ := r _ hi
  have ij := Q.distinct hi tj
  have Rij := P.only rs hi rj ij
  obtain ⟨x,hx,xi,xj⟩ := outside_two ts hi hj
  obtain ⟨y,hy,yx,yn⟩ := s _ hx
  obtain ⟨k,hk,kx,kn⟩ := r _ hx
  obtain ⟨l,hl,ly,ln⟩ := r _ hy
  have xk := Q.distinct hx kn
  have yl := Q.distinct hy ln
  have kl : k ≠ l := fun e => Finset.disjoint_left.mp (P.dis hy yn) kx (e.symm ▸ ly)
  have above := (Q.three hi hj hx tj xi xj).2.2.2.1
  have avoid (a) (ha : a ∈ S) (ax : a ∈ T x) {u} (ua : u ∈ R a) : u ≠ i ∧ u ≠ j := by
    have ai : a ∉ T i := fun h => Finset.disjoint_left.mp (Q.dis hx xi) h ax
    have aj : a ∉ T j := fun h => Finset.disjoint_left.mp (Q.dis hx xj) h ax
    have ar : a ∉ R i := by
      rw [Rij,Finset.mem_insert,Finset.mem_singleton]
      exact fun e => e.elim (Q.distinct hi ai).symm (Q.distinct hj aj).symm
    have e : u ∉ R i := fun h => Finset.disjoint_left.mp (P.dis ha ar) h ua
    rw [Rij,Finset.mem_insert,Finset.mem_singleton,not_or] at e
    exact e
  obtain ⟨ki,kj⟩ := avoid x hx (Q.own x hx) kx
  obtain ⟨li,lj⟩ := avoid y hy yx ly
  have kcase : k ∈ T i ∨ k ∈ T j := by
    rw [above,Finset.mem_union,Finset.mem_union] at hk
    exact hk.resolve_right kn
  have lcase : l ∈ T i ∨ l ∈ T j := by
    rw [Q.eq _ _ yx] at ln
    rw [above,Finset.mem_union,Finset.mem_union] at hl
    exact hl.resolve_right ln
  rcases kcase with a|a <;> rcases lcase with d|d
  · exact (kl (Q.exclusive ts hi a d ki.symm li.symm)).elim
  · exact ⟨i,hi,j,hj,x,hx,y,hy,k,hk,l,hl,rj,kx,ly,yx,a,d,ij,xk,yl⟩
  · have xy : x ∈ T y := by rw [Q.eq _ _ yx]; exact Q.own _ hx
    exact ⟨i,hi,j,hj,y,hy,x,hx,l,hl,k,hk,rj,ly,kx,xy,d,a,ij,yl,xk⟩
  · exact (kl (Q.exclusive ts hj a d kj.symm lj.symm)).elim

end
end Six.Radial
#print axioms Six.Radial.alternating

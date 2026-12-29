import RadialWindow
/-! If every force crossing the indicated level is strictly
small, then each nonzero leading row is centred. Only members that
attain both specified scales contribute to that leading sum. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def Quiet (V : ValuationSubring K) (z w : Point) (u : Edges) (a b : V.ValueGroup) :=
  ∀ i, V.valuation (w i) = b → ∀ j, b ≤ V.valuation (w i-w j) →
    V.valuation (force u z i j) < a

def group (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) (i : I) :=
  fibre V w b i ∩ corners V z w a b

@[simp] lemma group_iff : j ∈ group V z w a b i ↔
    j ∈ fibre V w b i ∧ j ∈ corners V z w a b := Finset.mem_inter

def Centred (μ : ℝ) (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :=
  ∀ i ∈ corners V z w a b,
    V.valuation (∑ j ∈ group V z w a b i, m μ j*z j) < a

lemma Window.centred (H : Window μ c u z w V a b) (T : Quiet V z w u a b) :
    Centred μ V z w a b := by
  intro i hi
  have wi := (corner_iff.mp hi).2
  let S := fibre V w b i
  let A := group V z w a b i
  have inS : A ⊆ S := Finset.inter_subset_left
  have total : V.valuation (∑ j ∈ S, m μ j*z j) < a := by
    rw [center_cut H.E]
    apply smallSum H.ap
    intro j hj
    rw [map_mul,mval H.hv H.hm,one_mul]
    apply smallSum H.ap
    intro k hk
    rw [map_mul,mval H.hv H.hm,one_mul]
    apply T _ (fibre_value wi hj)
    rw [V.valuation.map_sub_swap]
    exact le_of_not_gt (fun lt => Finset.mem_compl.mp hk
      (by unfold S; rw [← fibre_eq hj]; exact fibre_iff.mpr lt))
  have tail : V.valuation (∑ j ∈ S \ A, m μ j*z j) < a := by
    apply smallSum H.ap
    intro j hj
    rw [map_mul,mval H.hv H.hm,one_mul]
    obtain ⟨mem,notA⟩ := Finset.mem_sdiff.mp hj
    have e := fibre_value wi mem
    exact (H.cap e).lt_of_ne (fun eq => notA (group_iff.mpr ⟨mem,corner_iff.mpr ⟨eq,e⟩⟩))
  rw [Finset.sum_sdiff_eq_sub inS] at tail
  simpa only [sub_sub_cancel] using V.valuation.map_sub_lt total tail

lemma mass_unit (hm : 0 < μ) (hv : underC V) (ne : S.Nonempty) :
    V.valuation (∑ j ∈ S, m μ j) = 1 := by
  have pos := Finset.sum_pos (s := S) (fun i _ => mass_pos hm i) ne
  simpa only [m,Complex.ofReal_sum,map_sum] using
    const_unit hv _ (Complex.ofReal_ne_zero.mpr pos.ne')

lemma Centred.mate (C : Centred μ V z w a b) (H : Window μ c u z w V a b)
    (hi : i ∈ corners V z w a b) :
    ∃ j ∈ corners V z w a b, V.valuation (z i-z j) = a ∧ V.valuation (w i-w j) < b := by
  let S := group V z w a b i
  have nz : S.Nonempty := ⟨i,group_iff.mpr ⟨self_fibre H.bp _,hi⟩⟩
  have zi := (corner_iff.mp hi).1
  by_contra! no
  have small : V.valuation (∑ j ∈ S, m μ j * (z i-z j)) < a := by
    apply smallSum H.ap
    intro j hj
    rw [map_mul,mval H.hv H.hm,one_mul]
    obtain ⟨f,c⟩ := group_iff.mp hj
    apply (V.valuation.map_sub_le zi.le (corner_iff.mp c).1.le).lt_of_ne
    intro e
    have w := fibre_iff.mp f
    rw [V.valuation.map_sub_swap] at w
    exact w.not_ge (no _ c e)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at small
  have tot : V.valuation (∑ j ∈ S, m μ j*z j) < a := C i hi
  have e := V.valuation.map_add_lt small tot
  rw [sub_add_cancel,map_mul,mass_unit H.hm H.hv nz,one_mul,zi] at e
  exact lt_irrefl _ e

end
end Six.Radial
#print axioms Six.Radial.Window.centred
#print axioms Six.Radial.Centred.mate

import NewtonExtension
import RadiusOne
/-! Finiteness of one ordinary chord alone is sufficient. This
strengthens the two-orbit reduction of @TheBeems (#387806), using
@jobiweiss's finite-speed result (#397903). -/
namespace Six
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

open Extension

def oneChord (μ : ℝ) := {x | ∃ q, IsCentralConfig μ q ∧ ‖q 0-q 1‖^2 = x}
def original (μ : ℝ) := {q | IsCentralConfig μ q}

lemma move_ordinary_pair (oi : i ≠ 5) (oj : j ≠ 5)
    (ne : i ≠ j) : ∃ π : Equiv.Perm I, π 5 = 5 ∧ π 0 = i ∧ π 1 = j := by
  let σ := Equiv.swap (0:I) i
  have s5 : σ 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) oi.symm
  have s0 : σ 0 = i := Equiv.swap_apply_left _ _
  let b := σ.symm j
  have b0 : b ≠ 0 := fun e => ne ((s0.symm.trans (congrArg σ e.symm)).trans (σ.apply_symm_apply j))
  have b5 : b ≠ 5 := fun e => oj (((σ.apply_symm_apply j).symm.trans (congrArg σ e)).trans s5)
  let π := (Equiv.swap (1:I) b).trans σ
  have p : π 5 = 5 := by
    rw [show π 5 = σ (Equiv.swap 1 b 5) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by decide : (5:I) ≠ 1) b5.symm,s5]
  have p0 : π 0 = i := by
    rw [show π 0 = σ (Equiv.swap 1 b 0) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0:I) ≠ 1) b0.symm,s0]
  have p1 : π 1 = j := by
    rw [show π 1 = σ (Equiv.swap 1 b 1) from rfl,Equiv.swap_apply_left]
    exact σ.apply_symm_apply j
  exact ⟨π,p,p0,p1⟩

lemma ordinary_chord (h : IsCentralConfig μ q) (oi : i ≠ 5) (oj : j ≠ 5)
    (ne : i ≠ j) : ‖q i-q j‖^2 ∈ oneChord μ := by
  obtain ⟨π,p,p0,p1⟩ := move_ordinary_pair oi oj ne
  exact ⟨_,relabel_ordinary h π p,by simp only [Function.comp_apply,p0,p1]⟩

theorem six_rates (hm : 0 < μ) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ q ∈ original μ,
      ∃ t ∈ T, 0 ≤ t ∧ Newton (mass μ) t q := by
  refine ⟨_,(Jobiweiss.finiteSquared μ).image (fun a => a/(5+μ)),?_⟩
  intro q hq
  obtain ⟨a,ap,h⟩ := hq.2.2.2
  have e : Bal μ (a^2) q := erase_iff.mpr h
  refine ⟨a^2/(5+μ),⟨_,⟨q,hq,e⟩,rfl⟩,by positivity,hq.1,hq.2.1,?_⟩
  rw [sum_mass,div_mul_cancel₀ _ (by positivity : (5:ℝ)+μ ≠ 0)]
  exact e

theorem six_deleted (hm : 0 < μ) (o : I) :
    (distanceSet μ).Finite ↔ (delete o '' (matrix '' original μ)).Finite := by
  obtain ⟨T,f,r⟩ := six_rates hm
  rw [← finite_iff_deleted (by decide : 4 ≤ Fintype.card I) (mass_pos hm o).ne' f r]
  constructor
  · intro h
    apply (h.image len).subset
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨_,⟨q,hq,rfl⟩,?_⟩
    funext i j
    rw [len_dist,matrix,norm_sub_rev]
  · intro h
    apply (h.image (fun d (e : PairIdx) => d e.val.1 e.val.2 ^ 2)).subset
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,rfl⟩

theorem one_chord_iff (hm : 0 < μ) : (distanceSet μ).Finite ↔ (oneChord μ).Finite := by
  constructor
  · intro h
    let e : PairIdx := ⟨(0,1),by decide⟩
    apply (h.image (fun d => d e)).subset
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,rfl⟩
  · intro h
    rw [six_deleted hm 5]
    let U := insert (0:ℝ) (Real.sqrt '' oneChord μ)
    have hu : U.Finite := (h.image Real.sqrt).insert 0
    have row : {f : I → ℝ | ∀ i, f i ∈ U}.Finite := Set.Finite.pi' (fun _ => hu)
    apply (Set.Finite.pi' (fun _ : I => row)).subset
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩ i j
    unfold delete matrix
    by_cases hp : i = 5 ∨ j = 5
    · rw [if_pos hp]; exact Set.mem_insert _ _
    rw [if_neg hp]
    by_cases eq : i = j
    · rw [eq,sub_self,norm_zero]; exact Set.mem_insert _ _
    obtain ⟨oi,oj⟩ := not_or.mp hp
    exact Set.mem_insert_of_mem _ ⟨_,ordinary_chord hq oi oj eq,Real.sqrt_sq (norm_nonneg _)⟩

end
end Six
#print axioms Six.six_deleted
#print axioms Six.one_chord_iff

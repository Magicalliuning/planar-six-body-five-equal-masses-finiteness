import StressEdges
/-! A four-variable certificate problem for the equal core in diagram 88.
The order of the six links throughout is ab, ac, ad, bc, bd, cd. -/
namespace Six.EqualCore
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

inductive Link where
  | ab | ac | ad | bc | bd | cd
  deriving DecidableEq, Repr
open Link

def six {α : Type*} (x y z u v w : α) : Link → α
  | ab => x
  | ac => y
  | ad => z
  | bc => u
  | bd => v
  | cd => w

def quad {α : Type*} (f : I → I → α) (i j k l : I) :=
  six (f i j) (f i k) (f i l) (f j k) (f j l) (f k l)

def add6 {α : Type*} [Add α] (f : Link → α) :=
  f ab + f ac + f ad + f bc + f bd + f cd

def prod6 (a b c d : ℂ) := six (a*b) (a*c) (a*d) (b*c) (b*d) (c*d)
def dual (d : Link → ℂ) (i : Link) := (d i ^ 2)⁻¹
def change (d : Link → ℂ) (i : Link) := dual d i - d i

lemma pair_quad {S : Finset I} {m : I → ℝ} {F : I → I → ℂ}
    (card : S.card = 4) (ones : ∀ i ∈ S, m i = 1)
    (sym : ∀ i j, F i j = F j i) (diag : ∀ i, F i i = 0)
    {i j k l : I} (s : S = {i,j,k,l}) :
    pairSum S m F = 2 * add6 (quad F i j k l) := by
  have mi := ones i (by simp [s])
  have mj := ones j (by simp [s])
  have mk := ones k (by simp [s])
  have ml := ones l (by simp [s])
  unfold pairSum
  simp only [sum_four card s,mi,mj,mk,ml,one_mul,Complex.ofReal_one,diag,
    sym j i,sym k i,sym l i,sym k j,sym l j,sym l k,add6,quad,six]
  ring

lemma sort4 (S : Finset I) (card : S.card = 4) (p : I → ℂ) :
    ∃ i j k l, S = {i,j,k,l} ∧ ‖p l‖ ≤ ‖p k‖ ∧ ‖p k‖ ≤ ‖p j‖ ∧ ‖p j‖ ≤ ‖p i‖ := by
  let f : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq (show Fintype.card S = 4 by simpa)).symm
  let g := (Tuple.sort fun i => ‖p (f i)‖).trans f
  have mono : Monotone (fun i => ‖p (g i)‖) := Tuple.monotone_sort (fun i => ‖p (f i)‖)
  refine ⟨g 3,g 2,g 1,g 0,?_,mono (by decide : (0 : Fin 4) ≤ 1),
    mono (by decide : (1 : Fin 4) ≤ 2),mono (by decide : (2 : Fin 4) ≤ 3)⟩
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha⟩ := g.surjective ⟨v,hv⟩
    have hh : (g a).val = v := congrArg Subtype.val ha
    rw [← hh]
    fin_cases a <;> simp
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl) <;> exact (g _).property

lemma four_distinct {S : Finset I} (card : S.card = 4)
    {i j k l : I} (s : S = {i,j,k,l}) :
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  subst S
  have a : i ∉ ({j,k,l} : Finset I) := by
    intro he
    rw [Finset.insert_eq_of_mem he] at card
    have r := Finset.card_insert_le j ({k,l} : Finset I)
    have t := Finset.card_insert_le k ({l} : Finset I)
    rw [Finset.card_singleton] at t
    omega
  rw [Finset.card_insert_of_notMem a] at card
  have b : j ∉ ({k,l} : Finset I) := by
    intro he
    rw [Finset.insert_eq_of_mem he] at card
    have r := Finset.card_insert_le k ({l} : Finset I)
    rw [Finset.card_singleton] at r
    omega
  rw [Finset.card_insert_of_notMem b] at card
  have c : k ≠ l := by intro e; subst k; simp at card
  simp at a b
  exact ⟨a.1,a.2.1,a.2.2,b.1,b.2,c⟩

/-- A fixed-size, complex system with the normalization absorbed into d.
Its four upper-case arguments are the ordered stress factors. -/
structure Data (A B C D : ℂ) (d : Link → ℂ) (R : ℂ) : Prop where
  ord₁ : ‖B‖ ≤ ‖A‖
  ord₂ : ‖C‖ ≤ ‖B‖
  ord₃ : ‖D‖ ≤ ‖C‖
  pos : 0 < ‖D‖
  sum : A+B+C+D = 0
  tie : ∀ i, d i ^ 3 = 1 - prod6 A B C D i
  nz : ∀ i, d i ≠ 0
  high : (46/5 : ℝ) < (add6 d).re
  eq : add6 (dual d) = add6 d
  row₀ : change d ab + change d ac + change d ad = R*A
  row₁ : change d ab + change d bc + change d bd = R*B
  row₂ : change d ac + change d bc + change d cd = R*C
  row₃ : change d ad + change d bd + change d cd = R*D

end
end Six.EqualCore
#print axioms Six.EqualCore.sort4

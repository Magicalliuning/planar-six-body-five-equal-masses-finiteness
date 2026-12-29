import QuietPermutation
/-! Only six-label quiet maxima survive. For unequal masses the
possible cell sizes and the special mass follow by exact arithmetic. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {A B C D : Finset I}

def Pattern (μ : ℝ) (A B C D : ℕ) : Prop :=
  A = 1 ∧ ((μ = 1/3 ∧ B = 1 ∧ C = 1 ∧ D = 3) ∨
    (μ = 3 ∧ ((B = 3 ∧ C = 1) ∨ (B = 1 ∧ C = 3)) ∧ D = 1) ∨
    (μ = 4 ∧ B = 2 ∧ C = 2 ∧ D = 1))

lemma Profile.not_four (p : Profile μ S 5 A B C D) (ne : μ ≠ 1) (n : S.card = 4) : False := by
  have ap := Finset.card_pos.mpr (show A.Nonempty from ⟨_,p.a⟩)
  have bp := p.bp
  have cp := p.cp
  have dp := p.dp
  rw [p.sum] at n
  have e := p.rank
  rw [special_load μ p.a,ordinary_load μ p.b,ordinary_load μ p.c,ordinary_load μ p.d,
    Finset.card_erase_of_mem p.a,show A.card = 1 by omega,show B.card = 1 by omega,
    show C.card = 1 by omega,show D.card = 1 by omega] at e
  exact ne (by norm_num at e; exact e)

set_option synthInstance.maxSize 4096 in
private lemma table6 : ∀ x y z w : Fin 4, 0 < x.val → 0 < y.val → 0 < z.val → 0 < w.val →
    x.val+y.val+z.val+w.val = 6 →
    (x.val=1 ∧ y.val=1 ∧ z.val=1 ∧ w.val=3) ∨
    (x.val=1 ∧ y.val=3 ∧ z.val=1 ∧ w.val=1) ∨
    (x.val=1 ∧ y.val=1 ∧ z.val=3 ∧ w.val=1) ∨
    (x.val=1 ∧ y.val=2 ∧ z.val=2 ∧ w.val=1) ∨
    (x.val=1 ∧ y.val=1 ∧ z.val=2 ∧ w.val=2) ∨
    (x.val=1 ∧ y.val=2 ∧ z.val=1 ∧ w.val=2) ∨
    (x.val=2 ∧ y.val=1 ∧ z.val=1 ∧ w.val=2) ∨
    (x.val=2 ∧ y.val=1 ∧ z.val=2 ∧ w.val=1) ∨
    (x.val=2 ∧ y.val=2 ∧ z.val=1 ∧ w.val=1) ∨
    (x.val=3 ∧ y.val=1 ∧ z.val=1 ∧ w.val=1) := by
  decide +kernel

private lemma six_le {r : ℕ} (ge : 4 ≤ r) (n4 : r ≠ 4) (n5 : r ≠ 5) : 6 ≤ r := by omega

lemma full_table {A B C D : ℕ} (hm : 0 < μ) (ne : μ ≠ 1)
    (a : 0 < A) (b : 0 < B) (c : 0 < C) (d : 0 < D)
    (count : A+B+C+D = 6) (rank : (μ + (↑(A-1) : ℝ))*D = (B:ℝ)*C) :
    Pattern μ A B C D := by
  have cases := table6 ⟨A,by omega⟩ ⟨B,by omega⟩ ⟨C,by omega⟩ ⟨D,by omega⟩ a b c d count
  dsimp only at cases
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    norm_num [Pattern] at rank ⊢ <;> first | linarith only [rank,hm] | exact (ne (by linarith only [rank])).elim

lemma Profile.pattern (p : Profile μ S 5 A B C D) (hm : 0 < μ)
    (ne : μ ≠ 1) (n : S.card = 6) : Pattern μ A.card B.card C.card D.card := by
  have e := p.rank
  rw [special_load μ p.a,ordinary_load μ p.b,ordinary_load μ p.c,ordinary_load μ p.d,
    Finset.card_erase_of_mem p.a] at e
  exact full_table hm ne (Finset.card_pos.mpr ⟨_,p.a⟩) p.bp p.cp p.dp (p.sum.symm.trans n) e

theorem Cells.all (G : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) :
    corners V z w a b = Finset.univ := by
  by_cases ne : μ = 1
  · subst μ; exact G.equal_all H hc strict
  obtain ⟨_,_,_,_,p⟩ := G.grid ne 5 (G.selected H hc strict)
  have nf := no_five H G.rows G.cols G.left G.right
  have four := G.four
  have not4 : (corners V z w a b).card ≠ 4 := p.not_four ne
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [show (Finset.univ : Finset I).card = 6 by decide]
  exact six_le four not4 nf

theorem Cells.full_pattern (G : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) (ne : μ ≠ 1) :
    ∃ A B C D, Profile μ Finset.univ 5 A B C D ∧ Pattern μ A.card B.card C.card D.card := by
  obtain ⟨A,B,C,D,p⟩ := G.grid ne 5 (G.selected H hc strict)
  rw [G.all H hc strict] at p
  exact ⟨A,B,C,D,p,p.pattern H.hm ne (by decide)⟩

def Remaining (μ : ℝ) := μ = 1/3 ∨ μ = 1 ∨ μ = 3 ∨ μ = 4

theorem Cells.remaining (G : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : Remaining μ := by
  by_cases e : μ = 1
  · exact .inr (.inl e)
  obtain ⟨_,_,_,_,_,_,p⟩ := G.full_pattern H hc strict e
  exact p.elim (fun h => .inl h.1)
    (fun h => .inr (.inr (h.imp And.left And.left)))

end
end Six.Radial
#print axioms Six.Radial.Cells.all
#print axioms Six.Radial.Cells.full_pattern
#print axioms Six.Radial.Cells.remaining

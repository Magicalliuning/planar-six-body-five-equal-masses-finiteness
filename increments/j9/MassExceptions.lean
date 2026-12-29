import CellProfile
/-! Integer consequences of the rank-one cell weights. This is a
necessary list for a quiet maximum attained at the special label.
Membership in the list does not give a solution. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def Exceptional (μ : ℝ) :=
  μ = 1/3 ∨ μ = 1/2 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 ∨ μ = 4

lemma small_cell_table {A B C D : ℕ} (hm : 0 < μ)
    (b : 0 < B) (c : 0 < C) (d : 0 < D) (small : A+B+C+D ≤ 5)
    (rank : (μ + A) * D = (B:ℝ) * C) : Exceptional μ := by
  have p : A*D < B*C := by
    have h : (A:ℝ)*D < (B:ℝ)*C := by
      rw [← rank]
      exact mul_lt_mul_of_pos_right (lt_add_of_pos_left _ hm) (by positivity)
    exact_mod_cast h
  let K := B*C - A*D
  have formula : μ*D = (K:ℝ) := by
    unfold K
    rw [Nat.cast_sub p.le,Nat.cast_mul,Nat.cast_mul]
    linarith only [rank]
  have kp : 0 < K := Nat.sub_pos_of_lt p
  have kt : K ≤ B*C := Nat.sub_le ..
  have sq : 4*(B*C) ≤ (B+C)^2 := by
    have t : 4*((B:ℝ)*C) ≤ ((B:ℝ)+C)^2 := by nlinarith only [sq_nonneg ((B:ℝ)-C)]
    exact_mod_cast t
  have small1 : B*C ≤ 4 := by
    have t := Nat.pow_le_pow_left (show B+C ≤ 4 by omega) 2
    omega
  have small2 : D = 2 → B*C ≤ 2 := by
    intro e
    have t := Nat.pow_le_pow_left (show B+C ≤ 3 by omega) 2
    omega
  have small3 : D = 3 → B*C ≤ 1 := by
    intro e
    have t := Nat.pow_le_pow_left (show B+C ≤ 2 by omega) 2
    omega
  have options : (D = 1 ∧ (K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4)) ∨
      (D = 2 ∧ (K = 1 ∨ K = 2)) ∨ (D = 3 ∧ K = 1) := by omega
  unfold Exceptional
  rcases options with ⟨hd,hk|hk|hk|hk⟩|⟨hd,hk|hk⟩|⟨hd,hk⟩ <;>
    rw [hd,hk] at formula <;> norm_num at formula <;> solve
    | left; linarith
    | right; left; linarith
    | right; right; left; linarith
    | right; right; right; left; linarith
    | right; right; right; right; left; linarith
    | right; right; right; right; right; linarith

lemma small_ordinary_table {A B C D : ℕ}
    (a : 0 < A) (b : 0 < B) (c : 0 < C) (d : 0 < D)
    (small : A+B+C+D ≤ 5) (rank : (A:ℝ)*D = (B:ℝ)*C) :
    A+B+C+D = 4 := by
  by_contra ne
  have options : (A=2 ∧ B=1 ∧ C=1 ∧ D=1) ∨ (A=1 ∧ B=2 ∧ C=1 ∧ D=1) ∨
      (A=1 ∧ B=1 ∧ C=2 ∧ D=1) ∨ (A=1 ∧ B=1 ∧ C=1 ∧ D=2) := by omega
  rcases options with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    norm_num at rank

variable {A B C D : Finset I}

lemma Profile.special (P : Profile μ S 5 A B C D) (hm : 0 < μ) : Exceptional μ := by
  have h := P.rank
  rw [special_load μ P.a,ordinary_load μ P.b,ordinary_load μ P.c,ordinary_load μ P.d] at h
  have sz : S.card ≤ 6 := (Finset.card_le_univ _).trans (by decide)
  rw [P.sum] at sz
  have ap := Finset.card_pos.mpr (show A.Nonempty from ⟨5,P.a⟩)
  exact small_cell_table hm P.bp P.cp P.dp (by rw [Finset.card_erase_of_mem P.a]; omega) h

lemma Profile.ordinary_four (P : Profile μ S i A B C D) (ns : (5:I) ∉ S) : S.card = 4 := by
  have sub : S ⊆ Finset.univ.erase (5:I) := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,Finset.mem_univ _⟩
  have sz : S.card ≤ 5 := (Finset.card_le_card sub).trans (by decide)
  rw [P.sum] at sz ⊢
  rw [P.union,Finset.mem_union,Finset.mem_union,Finset.mem_union,not_or,not_or,not_or] at ns
  have rank := P.rank
  rw [ordinary_load μ ns.1.1,ordinary_load μ ns.1.2,ordinary_load μ ns.2.1,
      ordinary_load μ ns.2.2] at rank
  exact small_ordinary_table (Finset.card_pos.mpr ⟨_,P.a⟩) P.bp P.cp P.dp sz rank

end
end Six.Radial
#print axioms Six.Radial.Profile.special
#print axioms Six.Radial.Profile.ordinary_four

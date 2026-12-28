import Algebraic

/-! Local algebra for diagram 40. Labels 0,...,5 here stand for 1,...,6.
The residue argument uses a multiplicative valuation of arbitrary rank.
In particular, no Puiseux parameter or choice of a real leading sign occurs. -/
namespace Six.Cut
noncomputable section
abbrev I := Fin 6
abbrev Coords (F : Type*) := I → F
abbrev Matrix6 (F : Type*) := I → I → F

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    {m z w : Coords F} {u : Matrix6 F}

def force (u : Matrix6 F) (x : Coords F) (i j : I) : F :=
  u i j ^ 3 * (x i - x j)

def pair (m : Coords F) (u : Matrix6 F) (i j : I) : F :=
  m i * m j * u i j

def ext (m : Coords F) (u : Matrix6 F) (z : Coords F) (i : I) :=
  m 0 * force u z i 0 + m 1 * force u z i 1 + m 2 * force u z i 2

def pot (m : Coords F) (u : Matrix6 F) :=
  pair m u 0 1 + pair m u 0 2 + pair m u 0 3 + pair m u 0 4 + pair m u 0 5 +
  pair m u 1 2 + pair m u 1 3 + pair m u 1 4 + pair m u 1 5 +
  pair m u 2 3 + pair m u 2 4 + pair m u 2 5 +
  pair m u 3 4 + pair m u 3 5 + pair m u 4 5

structure Laws (m z w : Coords F) (u : Matrix6 F) : Prop where
  sym : ∀ i j, u i j = u j i
  diag : ∀ i, u i i = 0
  metric : ∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1
  row : ∀ i, ∑ j, m j * force u z i j = z i

lemma Laws.flip (h : Laws m z w u) (i j : I) :
    force u z i j = -force u z j i := by
  unfold force
  rw [h.sym i j]
  ring

lemma Laws.work (h : Laws m z w u) (i j : I) (ne : i ≠ j) :
    force u z i j * (w i - w j) = u i j := by
  unfold force
  linear_combination u i j * (h.metric i j ne)

lemma Laws.twice (h : Laws m z w u) :
    (∑ i, ∑ j, pair m u i j) = 2 * pot m u := by
  have sym (i j : I) : pair m u j i = pair m u i j := by
    unfold pair
    rw [h.sym j i,mul_comm (m j)]
  have diag (i : I) : pair m u i i = 0 := by simp [pair,h.diag]
  simp only [Fin.sum_univ_six, diag, pot,
    sym 0 1,sym 0 2,sym 0 3,sym 0 4,sym 0 5,sym 1 2,sym 1 3,sym 1 4,sym 1 5,
    sym 2 3,sym 2 4,sym 2 5,sym 3 4,sym 3 5,sym 4 5]
  ring

/-- Internal potential of a triangle tested against w relative to its last vertex. -/
lemma Laws.triangle (h : Laws m z w u) :
    pair m u 3 4 + pair m u 3 5 + pair m u 4 5 =
    m 3 * (w 3 - w 5) * (z 3 - ext m u z 3) +
    m 4 * (w 4 - w 5) * (z 4 - ext m u z 4) := by
  have a := h.row 3
  have b := h.row 4
  have d (i : I) : force u z i i = 0 := by simp [force]
  rw [Fin.sum_univ_six, d] at a
  rw [Fin.sum_univ_six, d, h.flip 4 3] at b
  unfold pair ext
  linear_combination
    m 3 * (w 3 - w 5) * a + m 4 * (w 4 - w 5) * b -
    m 3 * m 4 * h.work 3 4 (by decide) -
    m 3 * m 5 * h.work 3 5 (by decide) -
    m 4 * m 5 * h.work 4 5 (by decide)

variable {v : Valuation F Γ} {a b : Γ}

structure Frame (v : Valuation F Γ) (m : Coords F) (u : Matrix6 F) : Prop where
  unit : ∀ i, v (m i) = 1
  bounded : v (pot m u) ≤ 1

lemma Frame.coeff (hv : Frame v m u) (i : I) (x : F) : v (m i * x) = v x := by
  rw [map_mul, hv.unit, one_mul]

lemma Frame.pair (hv : Frame v m u) (i j : I) :
    v (Cut.pair m u i j) = v (u i j) := by
  rw [Cut.pair, map_mul, map_mul, hv.unit, hv.unit, one_mul, one_mul]

lemma Laws.far (h : Laws m z w u) (i j : I) (hne : i ≠ j)
    (ha : 1 < a * b) (hw : v (w i - w j) = b) (hF : v (force u w i j) ≤ b) :
    v (u i j) ≤ 1 ∧ v (force u z i j) < a := by
  have bp : 0 < b := pos_of_ne_zero (by intro e; simp [e] at ha)
  have U : v (u i j) ≤ 1 := by
    rw [force, map_mul, map_pow, hw] at hF
    apply (pow_le_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
    exact le_of_mul_le_mul_right (hF.trans_eq (one_mul b).symm) bp
  refine ⟨U,lt_of_mul_lt_mul_right ?_ bp.le⟩
  rw [← hw, ← map_mul, h.work i j hne, hw]
  exact U.trans_lt ha

lemma Laws.weaker (h : Laws m z w u) (i j k : I) (ij : i ≠ j) (ik : i ≠ k)
    (hz : v (z i - z j) < v (z i - z k))
    (hw : v (w i - w j) = v (w i - w k)) :
    v (u i k) < v (u i j) ∧ v (force u z i k) < v (force u z i j) := by
  have di := congrArg v (h.metric i j ij)
  have dk := congrArg v (h.metric i k ik)
  simp only [map_mul, map_one, map_pow, hw] at di dk
  have wp : 0 < v (w i - w k) := pos_of_ne_zero (by intro e; simp [e] at dk)
  have up : 0 < v (u i j) := pos_of_ne_zero (by intro e; simp [e] at di)
  have e : v (u i k) < v (u i j) := by
    by_contra! hh
    have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hh 2)
      (show 0 ≤ v (z i - z k) * v (w i - w k) from zero_le)
    have lt := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hz wp) (pow_pos up 2)
    rw [di] at lt
    rw [dk] at hle
    exact lt.not_ge hle
  refine ⟨e,lt_of_mul_lt_mul_right ?_ wp.le⟩
  rw [← map_mul, h.work i k ik, ← hw, ← map_mul, h.work i j ij]
  exact e

lemma plus {x y : F} (hx : v x < a) (hy : v y < a) : v (x + y) < a :=
  (v.map_add x y).trans_lt (max_lt hx hy)

lemma smallSum {s : Finset I} {f : I → F} (ha : 0 < a) (h : ∀ j ∈ s, v (f j) < a) :
    v (∑ j ∈ s, f j) < a := by
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma removeTerm (h : Laws m z w u) (hv : Frame v m u) (i k : I)
    (ha : 0 < a) (hi : v (z i) < a)
    (hf : ∀ j, j ≠ k → v (force u z i j) < a) :
    v (force u z i k) < a := by
  let f := fun j => m j * force u z i j
  have H : v (∑ j ∈ Finset.univ.erase k, f j) < a := by
    apply smallSum ha
    intro j hj
    rw [show f j = _ from rfl, hv.coeff]
    exact hf j (Finset.mem_erase.mp hj).1
  have e : f k = z i - ∑ j ∈ Finset.univ.erase k, f j := by
    rw [← h.row i]
    exact (eq_sub_of_add_eq (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)))
  rw [← hv.coeff k]
  change v (f k) < a
  rw [e]
  exact (v.map_sub ..).trans_lt (max_lt hi H)

end
end Six.Cut
#print axioms Six.Cut.Laws.triangle

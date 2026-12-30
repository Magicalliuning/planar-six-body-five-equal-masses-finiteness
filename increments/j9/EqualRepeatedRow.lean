import LargeOrSix
import OuterPair
import LimitEnergy
/-! Ruling out the `[[2, 2], [1, 1]]` repeated-row configuration of equal-mass planar 6-body
central configurations (`μ = 1`, Jandhyala Zenodo 25688389 Part I §9).
Purely algebraic over an arbitrary valuation subring `V` with `underC V` and separate scales `a, b`
(`1 < a * b`); zero derivatives, zero residue-field transcendence lifts! -/
namespace Six.Radial
open Cut Angle Center IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {a b : V.ValueGroup}

/-! ### Part 1: Elementary constants, valuation-algebra helpers, and `RepeatedRowData` -/

private lemma mass_one_eq (i : I) : mass 1 i = 1 := by
  unfold mass; split_ifs <;> rfl

private lemma m_one_eq (i : I) : m 1 i = 1 := by
  rw [← real_mass, mass_one_eq, map_one]

private lemma equal_c_gt {c : ℝ} (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3) :
    (33 : ℝ) / 4 < c := by
  apply (pow_lt_pow_iff_left₀ (by norm_num) hc.le (by decide : 3 ≠ 0)).mp
  nlinarith

private lemma val_three (hv : underC V) : V.valuation (3 : K) = 1 := by
  rw [← map_ofNat constC 3]; exact const_unit hv 3 (by norm_num)

private lemma val_four (hv : underC V) : V.valuation (4 : K) = 1 := by
  rw [← map_ofNat constC 4]; exact const_unit hv 4 (by norm_num)

private lemma force_w_mul_z (V : ValuationSubring K) {x y : I} (E : Equations 1 c u z w) (xy : x ≠ y) :
    V.valuation (force u w x y) * V.valuation (z x - z y) = V.valuation (u x y) := by
  have L : Laws (m 1) w z u := cut_laws E.swap (Equiv.refl _)
  rw [← map_mul, L.work x y xy]

private lemma force_z_mul_w (V : ValuationSubring K) {x y : I} (E : Equations 1 c u z w) (xy : x ≠ y) :
    V.valuation (force u z x y) * V.valuation (w x - w y) = V.valuation (u x y) := by
  have L : Laws (m 1) z w u := cut_laws E (Equiv.refl _)
  rw [← map_mul, L.work x y xy]

/-- Exact algebraic identity (9) in `w`: `(force u w x y)^2 * (z x - z y)^3 * (w x - w y) = 1`. -/
private lemma force_w_sq_mul_z_cube_w {x y : I} (E : Equations 1 c u z w) (xy : x ≠ y) :
    force u w x y ^ 2 * (z x - z y) ^ 3 * (w x - w y) = 1 := by
  have hm := E.dist x y xy
  unfold force
  calc (u x y ^ 3 * (w x - w y)) ^ 2 * (z x - z y) ^ 3 * (w x - w y)
      = (u x y ^ 2 * ((z x - z y) * (w x - w y))) ^ 3 := by ring
    _ = 1 ^ 3 := by rw [hm]
    _ = 1 := one_pow 3

/-- Exact algebraic identity (9) in `z`: `(force u z x y)^2 * (w x - w y)^3 * (z x - z y) = 1`. -/
private lemma force_z_sq_mul_w_cube_z {x y : I} (E : Equations 1 c u z w) (xy : x ≠ y) :
    force u z x y ^ 2 * (w x - w y) ^ 3 * (z x - z y) = 1 := by
  have hm := E.dist x y xy
  unfold force
  calc (u x y ^ 3 * (z x - z y)) ^ 2 * (w x - w y) ^ 3 * (z x - z y)
      = (u x y ^ 2 * ((z x - z y) * (w x - w y))) ^ 3 := by ring
    _ = 1 ^ 3 := by rw [hm]
    _ = 1 := one_pow 3

/-- If `x → -1` (i.e. `V(x + 1) < 1`), then `V(x^4 - 1) = V(x + 1)`. -/
private lemma val_pow4_sub_one_eq (hv : underC V) {x : K} (hx : V.valuation (x + 1) < 1) :
    V.valuation (x ^ 4 - 1) = V.valuation (x + 1) := by
  have hfac : x ^ 4 - 1 = (x + 1) * (x - 1) * (x ^ 2 + 1) := by ring
  have h1 : V.valuation (x - 1) = 1 := by
    rw [show x - 1 = (x + 1) - 2 by ring,
      V.valuation.map_sub_eq_of_lt_right (hx.trans_eq (val_two hv).symm), val_two hv]
  have h2 : V.valuation (x ^ 2 + 1) = 1 := by
    rw [show x ^ 2 + 1 = ((x + 1) ^ 2 - 2 * (x + 1)) + 2 by ring]
    have hlt : V.valuation ((x + 1) ^ 2 - 2 * (x + 1)) < V.valuation (2 : K) := by
      rw [val_two hv]
      apply V.valuation.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hx (by decide : 2 ≠ 0))
      rw [map_mul, val_two hv, one_mul]; exact hx
    rw [V.valuation.map_add_eq_of_lt_right hlt, val_two hv]
  rw [hfac, map_mul, map_mul, h1, h2, mul_one, mul_one]

/-- If `x → -1` (i.e. `V(x + 1) < 1`), then `V(x^3 + 1) = V(x + 1)`. -/
private lemma val_pow3_add_one_eq (hv : underC V) {x : K} (hx : V.valuation (x + 1) < 1) :
    V.valuation (x ^ 3 + 1) = V.valuation (x + 1) := by
  have hfac : x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) := by ring
  have h2 : V.valuation (x ^ 2 - x + 1) = 1 := by
    rw [show x ^ 2 - x + 1 = ((x + 1) ^ 2 - 3 * (x + 1)) + 3 by ring]
    have hlt : V.valuation ((x + 1) ^ 2 - 3 * (x + 1)) < V.valuation (3 : K) := by
      rw [val_three hv]
      apply V.valuation.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hx (by decide : 2 ≠ 0))
      rw [map_mul, val_three hv, one_mul]; exact hx
    rw [V.valuation.map_add_eq_of_lt_right hlt, val_three hv]
  rw [hfac, map_mul, h2, mul_one]

/-- If `x → -1` and `V(x + 1) < 1`, then `V(x) = 1` and `V(x⁻¹ + 1) = V(x + 1)`. -/
private lemma val_inv_add_one_eq {x : K} (hx : V.valuation (x + 1) < 1) :
    V.valuation x = 1 ∧ V.valuation (x⁻¹ + 1) = V.valuation (x + 1) := by
  have hxv : V.valuation x = 1 := by
    rw [show x = (x + 1) - 1 by ring,
      V.valuation.map_sub_eq_of_lt_right (by simpa [map_one] using hx), map_one]
  have hxne : x ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hxv.symm)
  refine ⟨hxv, ?_⟩
  rw [show x⁻¹ + 1 = (x + 1) / x by field_simp [hxne]; ring, V.valuation.map_div, hxv, div_one]

/-- If `B / A → -1` (`V(B / A + 1) < 1`) and `V(A) = H > 0`, then `V(A^3 + B^3) = V(A + B) * H^2`. -/
private lemma val_cube_add_eq (hv : underC V) {A B : K} {H : V.ValueGroup}
    (hHp : 0 < H) (hA : V.valuation A = H) (hBA : V.valuation (B / A + 1) < 1) :
    V.valuation (A ^ 3 + B ^ 3) = V.valuation (A + B) * H ^ 2 := by
  have hAne : A ≠ 0 := V.valuation.pos_iff.mp (hHp.trans_eq hA.symm)
  have hfac : A ^ 3 + B ^ 3 = (A + B) * (A ^ 2 * ((B / A) ^ 2 - (B / A) + 1)) := by
    field_simp [hAne]; ring
  have hquad : V.valuation ((B / A) ^ 2 - (B / A) + 1) = 1 := by
    rw [show (B / A) ^ 2 - (B / A) + 1 = ((B / A + 1) ^ 2 - 3 * (B / A + 1)) + 3 by ring]
    have hlt : V.valuation ((B / A + 1) ^ 2 - 3 * (B / A + 1)) < V.valuation (3 : K) := by
      rw [val_three hv]
      apply V.valuation.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hBA (by decide : 2 ≠ 0))
      rw [map_mul, val_three hv, one_mul]; exact hBA
    rw [V.valuation.map_add_eq_of_lt_right hlt, val_three hv]
  rw [hfac, map_mul, map_mul, map_pow, hA, hquad, mul_one]

/-- If `x` has cube `r` with `‖r‖ ≤ 1`, then `‖x‖ ≤ 1`. -/
private lemma norm_le_one_of_cube {x r : ℂ} (hx : x ^ 3 = r) (hr : ‖r‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! hgt
  have h1 : (1 : ℝ) < ‖x‖ ^ 3 := one_lt_pow₀ hgt (by decide : 3 ≠ 0)
  rw [← norm_pow, hx] at h1
  linarith

/-- Structure packaging the 6-body `[[2, 2], [1, 1]]` repeated-row geometry:
* Row S (singletons): `{s₁, s₂}` with `V(w s₁ - w s₂) < b`
* Row R (duplicates): `{f₁, l₁, f₂, l₂}` with pairwise `w`-gaps `< b`
* Column 1: `{s₁, f₁, l₁}` with pairwise `z`-gaps `< a`
* Column 2: `{s₂, f₂, l₂}` with pairwise `z`-gaps `< a`
* Rows separated at `b`, columns separated at `a`. -/
structure RepeatedRowData (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (s₁ s₂ f₁ l₁ f₂ l₂ : I) : Prop where
  nodup : ([s₁, s₂, f₁, l₁, f₂, l₂] : List I).Nodup
  hzC1 : ∀ x ∈ ({s₁, f₁, l₁} : Finset I), ∀ y ∈ ({s₁, f₁, l₁} : Finset I), V.valuation (z x - z y) < a
  hzC2 : ∀ x ∈ ({s₂, f₂, l₂} : Finset I), ∀ y ∈ ({s₂, f₂, l₂} : Finset I), V.valuation (z x - z y) < a
  hz12 : ∀ x ∈ ({s₁, f₁, l₁} : Finset I), ∀ y ∈ ({s₂, f₂, l₂} : Finset I), V.valuation (z x - z y) = a
  hwS : V.valuation (w s₁ - w s₂) < b
  hwR : ∀ x ∈ ({f₁, l₁, f₂, l₂} : Finset I), ∀ y ∈ ({f₁, l₁, f₂, l₂} : Finset I), V.valuation (w x - w y) < b
  hwSR : ∀ x ∈ ({s₁, s₂} : Finset I), ∀ y ∈ ({f₁, l₁, f₂, l₂} : Finset I), V.valuation (w x - w y) = b

namespace RepeatedRowData

variable {s₁ s₂ f₁ l₁ f₂ l₂ : I}

lemma s12 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₁ ≠ s₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.1.1
lemma s1f1 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₁ ≠ f₁ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.1.2.1
lemma s1l1 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₁ ≠ l₁ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.1.2.2.1
lemma s1f2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₁ ≠ f₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.1.2.2.2.1
lemma s1l2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₁ ≠ l₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.1.2.2.2.2
lemma s2f1 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₂ ≠ f₁ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.1.1
lemma s2l1 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₂ ≠ l₁ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.1.2.1
lemma s2f2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₂ ≠ f₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.1.2.2.1
lemma s2l2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : s₂ ≠ l₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.1.2.2.2
lemma f1l1 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : f₁ ≠ l₁ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.2.1.1
lemma f1f2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : f₁ ≠ f₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.2.1.2.1
lemma f1l2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : f₁ ≠ l₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.2.1.2.2
lemma l1f2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : l₁ ≠ f₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.2.2.1.1
lemma l1l2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : l₁ ≠ l₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.2.2.1.2
lemma f2l2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) : f₂ ≠ l₂ := by
  have h := G.nodup; simp [List.nodup_cons] at h; exact h.2.2.2.2

lemma univ_eq (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) :
    ({s₁, s₂, f₁, l₁, f₂, l₂} : Finset I) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hc : ({s₁, s₂, f₁, l₁, f₂, l₂} : Finset I).card = 6 := by
    have hnd := G.nodup
    have heq : ({s₁, s₂, f₁, l₁, f₂, l₂} : Finset I) = [s₁, s₂, f₁, l₁, f₂, l₂].toFinset := by
      ext x; simp
    rw [heq, List.toFinset_card_of_nodup hnd]; rfl
  rw [hc]; decide

lemma sum_univ (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) {M : Type*} [AddCommMonoid M]
    (g : I → M) :
    ∑ x : I, g x = g s₁ + g s₂ + g f₁ + g l₁ + g f₂ + g l₂ := by
  rw [← G.univ_eq]
  rw [Finset.sum_insert (by simp [G.s12, G.s1f1, G.s1l1, G.s1f2, G.s1l2]),
    Finset.sum_insert (by simp [G.s2f1, G.s2l1, G.s2f2, G.s2l2]),
    Finset.sum_insert (by simp [G.f1l1, G.f1f2, G.f1l2]),
    Finset.sum_insert (by simp [G.l1f2, G.l1l2]),
    Finset.sum_pair G.f2l2]
  simp only [add_assoc]

lemma swapCol1 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) :
    RepeatedRowData V z w a b s₁ s₂ l₁ f₁ f₂ l₂ where
  nodup := by
    have h := G.nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.2.1, h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩,
      ⟨h.2.1.2.1, h.2.1.1, h.2.1.2.2.1, h.2.1.2.2.2⟩,
      ⟨Ne.symm h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.1.2⟩,
      ⟨h.2.2.1.2.1, h.2.2.1.2.2⟩, h.2.2.2.2⟩
  hzC1 := fun x hx y hy => G.hzC1 x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)
  hzC2 := G.hzC2
  hz12 := fun x hx y hy => G.hz12 x (by simp at hx ⊢; tauto) y hy
  hwS := G.hwS
  hwR := fun x hx y hy => G.hwR x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)
  hwSR := fun x hx y hy => G.hwSR x hx y (by simp at hy ⊢; tauto)

lemma swapCol2 (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) :
    RepeatedRowData V z w a b s₁ s₂ f₁ l₁ l₂ f₂ where
  nodup := by
    have h := G.nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2, h.1.2.2.2.1⟩,
      ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.2, h.2.1.2.2.1⟩,
      ⟨h.2.2.1.1, h.2.2.1.2.2, h.2.2.1.2.1⟩,
      ⟨h.2.2.2.1.2, h.2.2.2.1.1⟩, Ne.symm h.2.2.2.2⟩
  hzC1 := G.hzC1
  hzC2 := fun x hx y hy => G.hzC2 x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)
  hz12 := fun x hx y hy => G.hz12 x hx y (by simp at hy ⊢; tauto)
  hwS := G.hwS
  hwR := fun x hx y hy => G.hwR x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)
  hwSR := fun x hx y hy => G.hwSR x hx y (by simp at hy ⊢; tauto)

lemma flipCols (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂) :
    RepeatedRowData V z w a b s₂ s₁ f₂ l₂ f₁ l₁ where
  nodup := by
    have h := G.nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true] at h ⊢
    exact ⟨⟨Ne.symm h.1.1, h.2.1.2.2.1, h.2.1.2.2.2, h.2.1.1, h.2.1.2.1⟩,
      ⟨h.1.2.2.2.1, h.1.2.2.2.2, h.1.2.1, h.1.2.2.1⟩,
      ⟨h.2.2.2.2, Ne.symm h.2.2.1.2.1, Ne.symm h.2.2.2.1.1⟩,
      ⟨Ne.symm h.2.2.1.2.2, Ne.symm h.2.2.2.1.2⟩, h.2.2.1.1⟩
  hzC1 := G.hzC2
  hzC2 := G.hzC1
  hz12 := fun x hx y hy => by rw [V.valuation.map_sub_swap]; exact G.hz12 y hy x hx
  hwS := by rw [V.valuation.map_sub_swap]; exact G.hwS
  hwR := fun x hx y hy => G.hwR x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)
  hwSR := fun x hx y hy => G.hwSR x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)

/-! ### Part 2: Centering, singleton horizontal link, and unique vertical link per column -/

/-- Row and column centering for `RepeatedRowData` under `Cells 1` and `AllSix`. -/
lemma centering (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (H : Window 1 c u z w V a b) (C : Cells 1 V u z w a b) (hall : AllSix V z w a b) :
    V.valuation (z s₁ + z s₂) < a ∧
    V.valuation (w s₁ + w f₁ + w l₁) < b ∧
    V.valuation (w s₂ + w f₂ + w l₂) < b := by
  have hcorn : ∀ x : I, x ∈ corners V z w a b := fun x => corner_iff.mpr (hall x)
  have hcorn_sw : ∀ x : I, x ∈ corners V w z b a := fun x => corner_iff.mpr ⟨(hall x).2, (hall x).1⟩
  have hS : group V z w a b s₁ = {s₁, s₂} := by
    ext x
    simp only [group_iff, fibre_iff, hcorn, and_true, Finset.mem_insert, Finset.mem_singleton]
    have hx : x ∈ ({s₁, s₂, f₁, l₁, f₂, l₂} : Finset I) := by rw [G.univ_eq]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx]; simp [H.bp]
    · rw [hx]; simp [V.valuation.map_sub_swap, G.hwS]
    · rw [hx]; simp [G.s1f1.symm, G.s2f1.symm, V.valuation.map_sub_swap, G.hwSR s₁ (by simp) f₁ (by simp)]
    · rw [hx]; simp [G.s1l1.symm, G.s2l1.symm, V.valuation.map_sub_swap, G.hwSR s₁ (by simp) l₁ (by simp)]
    · rw [hx]; simp [G.s1f2.symm, G.s2f2.symm, V.valuation.map_sub_swap, G.hwSR s₁ (by simp) f₂ (by simp)]
    · rw [hx]; simp [G.s1l2.symm, G.s2l2.symm, V.valuation.map_sub_swap, G.hwSR s₁ (by simp) l₂ (by simp)]
  have hC1 : group V w z b a s₁ = {s₁, f₁, l₁} := by
    ext x
    simp only [group_iff, fibre_iff, hcorn_sw, and_true, Finset.mem_insert, Finset.mem_singleton]
    have hx : x ∈ ({s₁, s₂, f₁, l₁, f₂, l₂} : Finset I) := by rw [G.univ_eq]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx]; simp [H.ap]
    · rw [hx]; simp [G.s12.symm, G.s2f1, G.s2l1, V.valuation.map_sub_swap, G.hz12 s₁ (by simp) s₂ (by simp)]
    · rw [hx]; simp [G.hzC1 f₁ (by simp) s₁ (by simp)]
    · rw [hx]; simp [G.hzC1 l₁ (by simp) s₁ (by simp)]
    · rw [hx]; simp [G.s1f2.symm, G.f1f2.symm, G.l1f2.symm, V.valuation.map_sub_swap, G.hz12 s₁ (by simp) f₂ (by simp)]
    · rw [hx]; simp [G.s1l2.symm, G.f1l2.symm, G.l1l2.symm, V.valuation.map_sub_swap, G.hz12 s₁ (by simp) l₂ (by simp)]
  have hC2 : group V w z b a s₂ = {s₂, f₂, l₂} := by
    ext x
    simp only [group_iff, fibre_iff, hcorn_sw, and_true, Finset.mem_insert, Finset.mem_singleton]
    have hx : x ∈ ({s₁, s₂, f₁, l₁, f₂, l₂} : Finset I) := by rw [G.univ_eq]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx]; simp [G.s12, G.s1f2, G.s1l2, G.hz12 s₁ (by simp) s₂ (by simp)]
    · rw [hx]; simp [H.ap]
    · rw [hx]; simp [G.s2f1.symm, G.f1f2, G.f1l2, G.hz12 f₁ (by simp) s₂ (by simp)]
    · rw [hx]; simp [G.s2l1.symm, G.l1f2, G.l1l2, G.hz12 l₁ (by simp) s₂ (by simp)]
    · rw [hx]; simp [G.hzC2 f₂ (by simp) s₂ (by simp)]
    · rw [hx]; simp [G.hzC2 l₂ (by simp) s₂ (by simp)]
  have h1 := C.rows s₁ (hcorn s₁)
  rw [hS, Finset.sum_pair G.s12] at h1; simp only [m_one_eq, one_mul] at h1
  have h2 := C.cols s₁ (hcorn_sw s₁)
  rw [hC1, Finset.sum_insert (by simp [G.s1f1, G.s1l1]), Finset.sum_pair G.f1l1] at h2
  simp only [m_one_eq, one_mul, ← add_assoc] at h2
  have h3 := C.cols s₂ (hcorn_sw s₂)
  rw [hC2, Finset.sum_insert (by simp [G.s2f2, G.s2l2]), Finset.sum_pair G.f2l2] at h3
  simp only [m_one_eq, one_mul, ← add_assoc] at h3
  exact ⟨h1, h2, h3⟩

/-- Singleton horizontal link: `Lead V (u s₁ s₂ ^ 3) (1 / 2)` and `V(u s₁ s₂) = 1`. -/
lemma singleton_link (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (H : Window 1 c u z w V a b) (C : Cells 1 V u z w a b) (hall : AllSix V z w a b) :
    Lead V (u s₁ s₂ ^ 3) (1 / 2 : ℂ) ∧ V.valuation (u s₁ s₂) = 1 := by
  have ⟨hzS, _, _⟩ := G.centering H C hall
  have htot := H.E.left.2 s₁
  rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
  have h2z_val : V.valuation (2 * z s₁) = a := by
    rw [map_mul, val_two H.hv, one_mul, (hall s₁).1]
  have hc2 : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
    rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
  have hfz_lt : ∀ y ∈ ({f₁, l₁, f₂, l₂} : Finset I), V.valuation (force u z s₁ y) < a := fun y hy =>
    C.left s₁ (hall s₁).2 y (G.hwSR s₁ (by simp) y hy).ge
  have hnum : (u s₁ s₂ ^ 3 - constC (1 / 2 : ℂ)) * (2 * z s₁) =
      u s₁ s₂ ^ 3 * (z s₁ + z s₂) -
      (force u z s₁ f₁ + force u z s₁ l₁ + force u z s₁ f₂ + force u z s₁ l₂) := by
    have h1 : constC (1 / 2 : ℂ) * (2 * z s₁) = z s₁ := by
      calc constC (1 / 2 : ℂ) * (2 * z s₁) = ((2 : K) * constC (1 / 2 : ℂ)) * z s₁ := by ring
        _ = z s₁ := by rw [hc2, one_mul]
    unfold force; linear_combination htot - h1
  -- First show V(u s₁ s₂) ≤ 1 (else u s₁ s₂^3 * (z s₁ - z s₂) > a dominates s₁'s z-row!)
  have hu_le1 : V.valuation (u s₁ s₂) ≤ 1 := by
    by_contra! hgt
    have hbig : a < V.valuation (force u z s₁ s₂) := by
      rw [force, map_mul, map_pow, G.hz12 s₁ (by simp) s₂ (by simp)]
      exact (lt_mul_iff_one_lt_left H.ap).mpr (one_lt_pow₀ hgt (by decide : 3 ≠ 0))
    have hrew : force u z s₁ s₂ = z s₁ -
        (force u z s₁ f₁ + force u z s₁ l₁ + force u z s₁ f₂ + force u z s₁ l₂) := by
      unfold force; linear_combination htot
    have hle : V.valuation (force u z s₁ s₂) ≤ a := by
      rw [hrew]
      exact V.valuation.map_sub_le (hall s₁).1.le
        (V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
          (hfz_lt f₁ (by simp)).le (hfz_lt l₁ (by simp)).le) (hfz_lt f₂ (by simp)).le)
          (hfz_lt l₂ (by simp)).le)
    exact hbig.not_ge hle
  have hlt_a : V.valuation ((u s₁ s₂ ^ 3 - constC (1 / 2 : ℂ)) * (2 * z s₁)) < a := by
    rw [hnum]
    apply V.valuation.map_sub_lt
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu_le1)).trans_lt hzS
    · exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
        (hfz_lt f₁ (by simp)) (hfz_lt l₁ (by simp))) (hfz_lt f₂ (by simp))) (hfz_lt l₂ (by simp))
  have hLead : Lead V (u s₁ s₂ ^ 3) (1 / 2 : ℂ) := by
    change V.valuation (u s₁ s₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
    rw [map_mul, h2z_val] at hlt_a
    exact lt_of_mul_lt_mul_right (hlt_a.trans_eq (one_mul a).symm) H.ap.le
  have hu3_eq : V.valuation (u s₁ s₂ ^ 3) = 1 := hLead.unit H.hv (by norm_num)
  rw [map_pow] at hu3_eq
  exact ⟨hLead, (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rw [one_pow]; exact hu3_eq)⟩

/-- Unique vertical link in Column 1: exactly one of `f₁, l₁` has `V(u s₁ _) = 1`
(with `Lead V (_ ^ 3) (2 / 3)`), and the other has `V(u s₁ _) < 1`. -/
lemma col1_unique_vertical_link (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (H : Window 1 c u z w V a b) (C : Cells 1 V u z w a b) (hall : AllSix V z w a b) :
    (V.valuation (u s₁ l₁) = 1 ∧ V.valuation (u s₁ f₁) < 1 ∧ Lead V (u s₁ l₁ ^ 3) (2 / 3 : ℂ)) ∨
    (V.valuation (u s₁ f₁) = 1 ∧ V.valuation (u s₁ l₁) < 1 ∧ Lead V (u s₁ f₁ ^ 3) (2 / 3 : ℂ)) := by
  have ⟨_, hwC1, _⟩ := G.centering H C hall
  -- Col-2 w-forces on any x ∈ Col 1 have valuation < b by C.right (Quiet V w z u b a)!
  have hfw_c2 : ∀ x ∈ ({s₁, f₁, l₁} : Finset I), ∀ y ∈ ({s₂, f₂, l₂} : Finset I),
      V.valuation (force u w x y) < b := fun x hx y hy =>
    C.right x (hall x).1 y (G.hz12 x hx y hy).ge
  -- Impossible for BOTH u s₁ f₁ and u s₁ l₁ to be ≥ 1 (or for max > 1)!
  have hno_both_ge1 : ∀ M : V.ValueGroup, 1 ≤ M →
      V.valuation (u s₁ f₁) = M → V.valuation (u s₁ l₁) = M → False := by
    intro M hM1 hf1 hl1
    have hMp : 0 < M := zero_lt_one.trans_le hM1
    -- Both z-gaps from s₁ are (M^2 * b)⁻¹, so V(z f₁ - z l₁) ≤ (M^2 * b)⁻¹!
    have hz_s1f1 : V.valuation (z s₁ - z f₁) = (M ^ 2 * b)⁻¹ := by
      have hm := Cancellation.metric H.E V G.s1f1
      rw [hf1, G.hwSR s₁ (by simp) f₁ (by simp)] at hm
      apply mul_left_cancel₀ (mul_pos (pow_pos hMp 2) H.bp).ne'
      rw [mul_inv_cancel₀ (mul_pos (pow_pos hMp 2) H.bp).ne']
      calc M ^ 2 * b * V.valuation (z s₁ - z f₁) = M ^ 2 * V.valuation (z s₁ - z f₁) * b := by
            rw [mul_assoc, mul_comm b, ← mul_assoc]
        _ = 1 := hm
    have hz_s1l1 : V.valuation (z s₁ - z l₁) = (M ^ 2 * b)⁻¹ := by
      have hm := Cancellation.metric H.E V G.s1l1
      rw [hl1, G.hwSR s₁ (by simp) l₁ (by simp)] at hm
      apply mul_left_cancel₀ (mul_pos (pow_pos hMp 2) H.bp).ne'
      rw [mul_inv_cancel₀ (mul_pos (pow_pos hMp 2) H.bp).ne']
      calc M ^ 2 * b * V.valuation (z s₁ - z l₁) = M ^ 2 * V.valuation (z s₁ - z l₁) * b := by
            rw [mul_assoc, mul_comm b, ← mul_assoc]
        _ = 1 := hm
    have hz_fl : V.valuation (z f₁ - z l₁) ≤ (M ^ 2 * b)⁻¹ := by
      rw [show z f₁ - z l₁ = (z s₁ - z l₁) - (z s₁ - z f₁) by ring]
      exact V.valuation.map_sub_le hz_s1l1.le hz_s1f1.le
    -- From f₁'s w-equation, V(force u w f₁ l₁) ≤ M^3 * b!
    have hfw_fl : V.valuation (force u w f₁ l₁) ≤ M ^ 3 * b := by
      have htot := H.E.right.2 f₁
      rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
      have hrew : force u w f₁ l₁ = w f₁ - force u w f₁ s₁ -
          (force u w f₁ s₂ + force u w f₁ f₂ + force u w f₁ l₂) := by
        unfold force; linear_combination htot
      rw [hrew]
      have hb_le : b ≤ M ^ 3 * b := (le_mul_iff_one_le_left H.bp).mpr (one_le_pow₀ hM1)
      have hfs1 : V.valuation (force u w f₁ s₁) = M ^ 3 * b := by
        rw [force, map_mul, map_pow, H.E.symm f₁ s₁, hf1, V.valuation.map_sub_swap,
          G.hwSR s₁ (by simp) f₁ (by simp)]
      apply V.valuation.map_sub_le (V.valuation.map_sub_le ((hall f₁).2.le.trans hb_le) hfs1.le)
      exact (V.valuation.map_add_lt (V.valuation.map_add_lt
        (hfw_c2 f₁ (by simp) s₂ (by simp)) (hfw_c2 f₁ (by simp) f₂ (by simp)))
        (hfw_c2 f₁ (by simp) l₂ (by simp))).le.trans hb_le
    -- Identity (9): 1 = V(force u w f₁ l₁)^2 * V(z f₁ - z l₁)^3 * V(w f₁ - w l₁) < 1!
    have hid := congrArg V.valuation (force_w_sq_mul_z_cube_w H.E G.f1l1)
    rw [map_mul, map_mul, map_pow, map_pow, map_one] at hid
    have hlt1 : V.valuation (force u w f₁ l₁) ^ 2 * V.valuation (z f₁ - z l₁) ^ 3 *
        V.valuation (w f₁ - w l₁) < 1 := by
      have hpos1 : 0 < V.valuation (force u w f₁ l₁) ^ 2 * V.valuation (z f₁ - z l₁) ^ 3 := by
        have hpos_all : 0 < V.valuation (force u w f₁ l₁) ^ 2 * V.valuation (z f₁ - z l₁) ^ 3 *
            V.valuation (w f₁ - w l₁) := hid.symm ▸ zero_lt_one
        exact pos_of_mul_pos_left hpos_all zero_le
      calc V.valuation (force u w f₁ l₁) ^ 2 * V.valuation (z f₁ - z l₁) ^ 3 * V.valuation (w f₁ - w l₁)
          < V.valuation (force u w f₁ l₁) ^ 2 * V.valuation (z f₁ - z l₁) ^ 3 * b :=
            mul_lt_mul_of_pos_left (G.hwR f₁ (by simp) l₁ (by simp)) hpos1
        _ ≤ (M ^ 3 * b) ^ 2 * ((M ^ 2 * b)⁻¹) ^ 3 * b :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul' (pow_le_pow_left₀ zero_le hfw_fl 2) (pow_le_pow_left₀ zero_le hz_fl 3)) zero_le
        _ = 1 := by
            rw [mul_pow, ← pow_mul, inv_pow, mul_pow, ← pow_mul,
              show (3 * 2 : ℕ) = 6 from rfl, mul_inv]
            have hM6 : (M ^ 6) ≠ 0 := (pow_pos hMp 6).ne'
            have hb3 : (b ^ 3) ≠ 0 := (pow_pos H.bp 3).ne'
            calc M ^ 6 * b ^ 2 * ((M ^ 6)⁻¹ * (b ^ 3)⁻¹) * b
                = (M ^ 6 * (M ^ 6)⁻¹) * ((b ^ 2 * b) * (b ^ 3)⁻¹) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = 1 := by
                  rw [mul_inv_cancel₀ hM6, one_mul, show b ^ 2 * b = b ^ 3 from (pow_succ b 2).symm,
                    mul_inv_cancel₀ hb3]
    exact lt_irrefl 1 (hid ▸ hlt1)
  -- Check s₁'s w-equation: max (V(u s₁ f₁)) (V(u s₁ l₁)) = 1!
  have hs1_eq := H.E.right.2 s₁
  rw [G.sum_univ] at hs1_eq; simp only [m_one_eq, one_mul, H.E.diag] at hs1_eq
  have hmax_le1 : max (V.valuation (u s₁ f₁)) (V.valuation (u s₁ l₁)) ≤ 1 := by
    by_contra! hgt
    set M := max (V.valuation (u s₁ f₁)) (V.valuation (u s₁ l₁))
    have hM3b_gt : b < M ^ 3 * b := (lt_mul_iff_one_lt_left H.bp).mpr (one_lt_pow₀ hgt (by decide : 3 ≠ 0))
    have hsum_lt : V.valuation (force u w s₁ f₁ + force u w s₁ l₁) < M ^ 3 * b := by
      have hrew : force u w s₁ f₁ + force u w s₁ l₁ = w s₁ -
          (force u w s₁ s₂ + force u w s₁ f₂ + force u w s₁ l₂) := by
        unfold force; linear_combination hs1_eq
      rw [hrew]
      exact V.valuation.map_sub_lt ((hall s₁).2.trans_lt hM3b_gt)
        ((V.valuation.map_add_lt (V.valuation.map_add_lt
          (hfw_c2 s₁ (by simp) s₂ (by simp)) (hfw_c2 s₁ (by simp) f₂ (by simp)))
          (hfw_c2 s₁ (by simp) l₂ (by simp))).trans hM3b_gt)
    have hff : V.valuation (force u w s₁ f₁) = V.valuation (u s₁ f₁) ^ 3 * b := by
      rw [force, map_mul, map_pow, G.hwSR s₁ (by simp) f₁ (by simp)]
    have hfl : V.valuation (force u w s₁ l₁) = V.valuation (u s₁ l₁) ^ 3 * b := by
      rw [force, map_mul, map_pow, G.hwSR s₁ (by simp) l₁ (by simp)]
    rcases max_choice (V.valuation (u s₁ f₁)) (V.valuation (u s₁ l₁)) with hm | hm
    · have hf_eq : V.valuation (u s₁ f₁) = M := hm.symm
      have hl_eq : V.valuation (u s₁ l₁) = M := by
        by_contra hne
        have hlt : V.valuation (u s₁ l₁) < M := (le_max_right _ _).lt_of_ne hne
        have hflt : V.valuation (force u w s₁ l₁) < V.valuation (force u w s₁ f₁) := by
          rw [hff, hfl, hf_eq]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.bp
        have heq := (V.valuation.map_add_eq_of_lt_left hflt).trans (by rw [hff, hf_eq])
        exact hsum_lt.ne heq
      exact hno_both_ge1 M hgt.le hf_eq hl_eq
    · have hl_eq : V.valuation (u s₁ l₁) = M := hm.symm
      have hf_eq : V.valuation (u s₁ f₁) = M := by
        by_contra hne
        have hlt : V.valuation (u s₁ f₁) < M := (le_max_left _ _).lt_of_ne hne
        have hflt : V.valuation (force u w s₁ f₁) < V.valuation (force u w s₁ l₁) := by
          rw [hff, hfl, hl_eq]
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by decide : 3 ≠ 0)) H.bp
        have heq := (V.valuation.map_add_eq_of_lt_right hflt).trans (by rw [hfl, hl_eq])
        exact hsum_lt.ne heq
      exact hno_both_ge1 M hgt.le hf_eq hl_eq
  have hmax_ge1 : 1 ≤ max (V.valuation (u s₁ f₁)) (V.valuation (u s₁ l₁)) := by
    by_contra! hlt
    have hf_lt : V.valuation (force u w s₁ f₁) < b := by
      rw [force, map_mul, map_pow, G.hwSR s₁ (by simp) f₁ (by simp)]
      exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le ((le_max_left _ _).trans_lt hlt) (by decide : 3 ≠ 0))
    have hl_lt : V.valuation (force u w s₁ l₁) < b := by
      rw [force, map_mul, map_pow, G.hwSR s₁ (by simp) l₁ (by simp)]
      exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le ((le_max_right _ _).trans_lt hlt) (by decide : 3 ≠ 0))
    have hw_lt : V.valuation (w s₁) < b := by
      rw [← hs1_eq]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
        (V.valuation.map_add_lt (by simpa [force] using hfw_c2 s₁ (by simp) s₂ (by simp))
          (by simpa [force] using hf_lt)) (by simpa [force] using hl_lt))
        (by simpa [force] using hfw_c2 s₁ (by simp) f₂ (by simp)))
        (by simpa [force] using hfw_c2 s₁ (by simp) l₂ (by simp))
    exact hw_lt.ne (hall s₁).2
  -- Helper: if x is linked (V = 1) and y is unlinked (V < 1), then Lead V (u s₁ x ^ 3) (2 / 3)!
  have hlead_of : ∀ (x y : I), ({x, y} : Finset I) = {f₁, l₁} → x ≠ y →
      V.valuation (u s₁ x) = 1 → V.valuation (u s₁ y) < 1 → Lead V (u s₁ x ^ 3) (2 / 3 : ℂ) := by
    intro x y hset hxy hux huy
    have hx_mem : x ∈ ({f₁, l₁} : Finset I) := by rw [← hset]; simp
    have hy_mem : y ∈ ({f₁, l₁} : Finset I) := by rw [← hset]; simp
    have hsum_fl : force u w s₁ f₁ + force u w s₁ l₁ = force u w s₁ x + force u w s₁ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
      rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
      · exact (hxy rfl).elim
      · rfl
      · ring
      · exact (hxy rfl).elim
    have hw_sum_xy : V.valuation (w s₁ + w x + w y) < b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
      rcases hx_mem with hx | hx <;> rcases hy_mem with hy | hy
      · exact (hxy (hx.trans hy.symm)).elim
      · rw [hx, hy]; exact hwC1
      · rw [hx, hy]; simpa only [add_assoc, add_comm (w l₁) (w f₁)] using hwC1
      · exact (hxy (hx.trans hy.symm)).elim
    have hwx_eq : V.valuation (w s₁ - w x) = b :=
      G.hwSR s₁ (by simp) x (by simp at hx_mem ⊢; tauto)
    have hwy_eq : V.valuation (w s₁ - w y) = b :=
      G.hwSR s₁ (by simp) y (by simp at hy_mem ⊢; tauto)
    have hxy_w : V.valuation (w x - w y) < b :=
      G.hwR x (by simp at hx_mem ⊢; tauto) y (by simp at hy_mem ⊢; tauto)
    have h3w_eq : V.valuation (3 * (w s₁ - w x)) = b := by
      rw [map_mul, val_three H.hv, one_mul, hwx_eq]
    have h3c : (3 : K) * constC (2 / 3 : ℂ) = 2 := by
      rw [show (3 : K) = constC (3 : ℂ) from rfl, ← map_mul, show (3 : ℂ) * (2 / 3) = 2 by norm_num, map_ofNat]
    have hnum : (u s₁ x ^ 3 - constC (2 / 3 : ℂ)) * (3 * (w s₁ - w x)) =
        (w s₁ + w x + w y) + (w x - w y) -
        3 * (force u w s₁ y + force u w s₁ s₂ + force u w s₁ f₂ + force u w s₁ l₂) := by
      have h1 : constC (2 / 3 : ℂ) * (3 * (w s₁ - w x)) = 2 * (w s₁ - w x) := by
        calc constC (2 / 3 : ℂ) * (3 * (w s₁ - w x)) = ((3 : K) * constC (2 / 3 : ℂ)) * (w s₁ - w x) := by ring
          _ = 2 * (w s₁ - w x) := by rw [h3c]
      unfold force at hsum_fl ⊢
      linear_combination 3 * hs1_eq - 3 * hsum_fl - h1
    have hlt_b : V.valuation ((u s₁ x ^ 3 - constC (2 / 3 : ℂ)) * (3 * (w s₁ - w x))) < b := by
      rw [hnum]
      apply V.valuation.map_sub_lt (V.valuation.map_add_lt hw_sum_xy hxy_w)
      rw [map_mul, val_three H.hv, one_mul]
      refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_
        (hfw_c2 s₁ (by simp) s₂ (by simp))) (hfw_c2 s₁ (by simp) f₂ (by simp))) (hfw_c2 s₁ (by simp) l₂ (by simp))
      rw [force, map_mul, map_pow, hwy_eq]
      exact mul_lt_of_lt_one_left H.bp (pow_lt_one₀ zero_le huy (by decide : 3 ≠ 0))
    change V.valuation (u s₁ x ^ 3 - constC (2 / 3 : ℂ)) < 1
    rw [map_mul, h3w_eq] at hlt_b
    exact lt_of_mul_lt_mul_right (hlt_b.trans_eq (one_mul b).symm) H.bp.le
  have hmax_eq1 : max (V.valuation (u s₁ f₁)) (V.valuation (u s₁ l₁)) = 1 :=
    le_antisymm hmax_le1 hmax_ge1
  rcases max_choice (V.valuation (u s₁ f₁)) (V.valuation (u s₁ l₁)) with hm | hm
  · have hf1 : V.valuation (u s₁ f₁) = 1 := hm.symm.trans hmax_eq1
    have hl1 : V.valuation (u s₁ l₁) < 1 :=
      ((le_max_right _ _).trans_eq hmax_eq1).lt_of_ne fun e => hno_both_ge1 1 le_rfl hf1 e
    exact .inr ⟨hf1, hl1, hlead_of f₁ l₁ rfl G.f1l1 hf1 hl1⟩
  · have hl1 : V.valuation (u s₁ l₁) = 1 := hm.symm.trans hmax_eq1
    have hf1 : V.valuation (u s₁ f₁) < 1 :=
      ((le_max_left _ _).trans_eq hmax_eq1).lt_of_ne fun e => hno_both_ge1 1 le_rfl e hl1
    exact .inl ⟨hl1, hf1, hlead_of l₁ f₁ (Finset.pair_comm _ _) G.f1l1.symm hl1 hf1⟩

/-! ### Part 3: Linked repeated-row context (scales, exact `(16)`, `(17)`, `(19)`, `(21)`) -/

private structure LinkedCtx (V : ValuationSubring K) (c : ℝ) (u : Edges) (z w : Point)
    (a b : V.ValueGroup) (s₁ s₂ f₁ l₁ f₂ l₂ : I) where
  G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂
  H : Window 1 c u z w V a b
  hc : 0 < c
  strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3
  C : Cells 1 V u z w a b
  hall : AllSix V z w a b
  hl1 : V.valuation (u s₁ l₁) = 1
  hf1 : V.valuation (u s₁ f₁) < 1
  hl2 : V.valuation (u s₂ l₂) = 1
  hf2 : V.valuation (u s₂ f₂) < 1
  hL_s12 : Lead V (u s₁ s₂ ^ 3) (1 / 2 : ℂ)
  hL_s1l1 : Lead V (u s₁ l₁ ^ 3) (2 / 3 : ℂ)
  hL_s2l2 : Lead V (u s₂ l₂ ^ 3) (2 / 3 : ℂ)
  H_val : V.ValueGroup
  hH_def : H_val = max 1 (max (V.valuation (u f₁ f₂))
    (max (V.valuation (u l₁ l₂)) (max (V.valuation (u f₁ l₂)) (V.valuation (u l₁ f₂)))))
  hH_ge1 : 1 ≤ H_val
  hH_lt_ab : H_val < a * b
  U_dup : V.ValueGroup
  hU_eq1 : V.valuation (u f₁ l₁) = U_dup
  hU_eq2 : V.valuation (u f₂ l₂) = U_dup
  hU_gt_H : H_val < U_dup
  s_val : V.ValueGroup
  hs_eq1 : V.valuation (w f₁ - w l₁) = s_val
  hs_eq2 : V.valuation (w f₂ - w l₂) = s_val
  j_val : V.ValueGroup
  hj_eq1 : V.valuation (z f₁ - z l₁) = j_val
  hj_eq2 : V.valuation (z f₂ - z l₂) = j_val
  K_val : V.ValueGroup
  hK_eqP : V.valuation (u f₁ f₂) = K_val
  hK_eqQ : V.valuation (u l₁ l₂) = K_val
  hK_lt_H : K_val < H_val
  hP2_Q2 : Lead V (u f₁ f₂ ^ 2 / u l₁ l₂ ^ 2) (-1 : ℂ)
  hU_eq_bj : U_dup = b * j_val
  hU3s : U_dup ^ 3 * s_val = b
  hK2as : K_val ^ 2 * (a * s_val) = 1
  hU4_abg : U_dup ^ 4 = a * b * V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2))
  hK2U_g : K_val ^ 2 * U_dup = V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2))
  hg_le_H3 : V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2)) ≤ H_val ^ 3
  hj_gt_binv : b⁻¹ < j_val
  hj_lt_a : j_val < a
  hja_eq : j_val / a = K_val ^ 2 / U_dup ^ 2
  hDup_lead : V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < 1
  hv_lead : V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) < 1
  hg_eq2 : V.valuation (force u z f₂ l₂ / ((z s₁ - z s₂) / 2)) =
    V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2))
  hb1_err : V.valuation (force u w f₁ l₁ / w f₁ - 1) ≤ max (V.valuation (u f₁ s₁) ^ 3) (H_val / (a * b))
  hb2_err : V.valuation (force u w f₂ l₂ / w f₁ - 1) ≤
    max (s_val / b) (max (V.valuation (u f₂ s₂) ^ 3) (H_val / (a * b)))
  huf1s1_sq : V.valuation (u f₁ s₁) ^ 2 * U_dup = 1
  huf2s2_sq : V.valuation (u f₂ s₂) ^ 2 * U_dup = 1
  heq19_2 : V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2) - force u z f₂ l₂ / ((z s₁ - z s₂) / 2) +
    2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) ≤ max 1 (K_val ^ 3) * (j_val / a)
  hf1_zrow : V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2) +
    2 * u f₁ l₂ ^ 3 + 2 * u f₁ f₂ ^ 3 - 1) ≤ H_val ^ 3 * (j_val / a)
  hl1_zrow : V.valuation (-force u z f₁ l₁ / ((z s₁ - z s₂) / 2) +
    2 * u l₁ f₂ ^ 3 + 2 * u l₁ l₂ ^ 3 - 1) ≤ H_val ^ 3 * (j_val / a)
  heq19_3 : V.valuation ((u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) + (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) - 1) ≤
    H_val ^ 3 * (j_val / a)
  heq21 : ∀ M : V.ValueGroup, 0 < M → V.valuation (u f₁ l₂) = M → V.valuation (u l₁ f₂) = M →
    V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2)) ≤
      M⁻¹ ^ 2 * (j_val / a)
  henergy : V.valuation (constC (c : ℂ) -
    ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) + (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂))) < 1
  hAB_div : 1 < H_val → V.valuation (u f₁ l₂) = H_val ∧ V.valuation (u l₁ f₂) = H_val ∧
    V.valuation (force u z f₁ l₁ / ((z s₁ - z s₂) / 2)) = H_val ^ 3

set_option maxHeartbeats 8000000 in
/-- Helper: build `LinkedCtx` from `RepeatedRowData` with `l₁` linked to `s₁` and `l₂` linked to `s₂`. -/
private theorem build_linked_ctx_nonempty (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (C : Cells 1 V u z w a b) (hall : AllSix V z w a b)
    (hl1 : V.valuation (u s₁ l₁) = 1) (hf1 : V.valuation (u s₁ f₁) < 1)
    (hl2 : V.valuation (u s₂ l₂) = 1) (hf2 : V.valuation (u s₂ f₂) < 1)
    (hL_s1l1 : Lead V (u s₁ l₁ ^ 3) (2 / 3 : ℂ))
    (hL_s2l2 : Lead V (u s₂ l₂ ^ 3) (2 / 3 : ℂ)) :
    Nonempty (LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂) := by
  have ⟨hL_s12, hu_s12⟩ := G.singleton_link H C hall
  have hmem_c1 {x : I} (hx : x ∈ ({f₁, l₁} : Finset I)) : x ∈ ({s₁, f₁, l₁} : Finset I) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact .inr hx
  have hmem_c2 {y : I} (hy : y ∈ ({f₂, l₂} : Finset I)) : y ∈ ({s₂, f₂, l₂} : Finset I) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; exact .inr hy
  have hmem_R1 {x : I} (hx : x ∈ ({f₁, l₁} : Finset I)) : x ∈ ({f₁, l₁, f₂, l₂} : Finset I) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp
  have hmem_R2 {y : I} (hy : y ∈ ({f₂, l₂} : Finset I)) : y ∈ ({f₁, l₁, f₂, l₂} : Finset I) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; rcases hy with rfl | rfl <;> simp
  have ⟨hzS, hwC1, hwC2⟩ := G.centering H C hall
  have hv2 := val_two H.hv
  have hv3 := val_three H.hv
  have h2ne : (2 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hv2.symm)
  have h3ne : (3 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hv3.symm)
  set D : K := w f₁
  set D' : K := (z s₁ - z s₂) / 2
  have hD_val : V.valuation D = b := (hall f₁).2
  have hD_ne : D ≠ 0 := V.valuation.pos_iff.mp (H.bp.trans_eq hD_val.symm)
  have hD'_val : V.valuation D' = a := by
    dsimp only [D']
    rw [V.valuation.map_div, G.hz12 s₁ (by simp) s₂ (by simp), hv2, div_one]
  have hD'_ne : D' ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq hD'_val.symm)
  have h2D'_eq : 2 * D' = z s₁ - z s₂ := mul_div_cancel₀ _ h2ne
  -- Diagonal edges between rows and opposite columns have V(u)^2 = (a * b)⁻¹ < 1!
  have hdiag_sq : ∀ x ∈ ({s₁, s₂} : Finset I), ∀ y ∈ ({f₁, l₁, f₂, l₂} : Finset I),
      V.valuation (z x - z y) = a → V.valuation (u x y) ^ 2 * (a * b) = 1 := by
    intro x hx y hy hza
    have hxy : x ≠ y := by
      intro e; subst e; rw [sub_self, map_zero] at hza; exact H.ap.ne hza
    have hm := Cancellation.metric H.E V hxy
    rw [hza, G.hwSR x hx y hy, mul_assoc] at hm; exact hm
  have hdiag_lt1 : ∀ x ∈ ({s₁, s₂} : Finset I), ∀ y ∈ ({f₁, l₁, f₂, l₂} : Finset I),
      V.valuation (z x - z y) = a → V.valuation (u x y) < 1 := by
    intro x hx y hy hza
    have hsq := hdiag_sq x hx y hy hza
    by_contra! hge
    have h1 : (1 : V.ValueGroup) < V.valuation (u x y) ^ 2 * (a * b) := by
      calc (1 : V.ValueGroup) < a * b := H.large
        _ = 1 * (a * b) := (one_mul _).symm
        _ ≤ V.valuation (u x y) ^ 2 * (a * b) :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hge) zero_le
    exact h1.ne hsq.symm
  have hu_s1f2 : V.valuation (u s₁ f₂) < 1 := hdiag_lt1 s₁ (by simp) f₂ (by simp) (G.hz12 s₁ (by simp) f₂ (by simp))
  have hu_s1l2 : V.valuation (u s₁ l₂) < 1 := hdiag_lt1 s₁ (by simp) l₂ (by simp) (G.hz12 s₁ (by simp) l₂ (by simp))
  have hu_s2f1 : V.valuation (u s₂ f₁) < 1 :=
    hdiag_lt1 s₂ (by simp) f₁ (by simp) (by rw [V.valuation.map_sub_swap]; exact G.hz12 f₁ (by simp) s₂ (by simp))
  have hu_s2l1 : V.valuation (u s₂ l₁) < 1 :=
    hdiag_lt1 s₂ (by simp) l₁ (by simp) (by rw [V.valuation.map_sub_swap]; exact G.hz12 l₁ (by simp) s₂ (by simp))
  -- Horizontal scale H_val in Row R satisfies 1 ≤ H_val < a * b (by C.right Quiet V w z u b a)!
  set H_val := max 1 (max (V.valuation (u f₁ f₂))
    (max (V.valuation (u l₁ l₂)) (max (V.valuation (u f₁ l₂)) (V.valuation (u l₁ f₂)))))
  have hH_ge1 : 1 ≤ H_val := le_max_left _ _
  have hHp : 0 < H_val := zero_lt_one.trans_le hH_ge1
  have hhoriz_lt_ab : ∀ x ∈ ({f₁, l₁} : Finset I), ∀ y ∈ ({f₂, l₂} : Finset I),
      V.valuation (u x y) < a * b := by
    intro x hx y hy
    have hxy : x ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.f1f2
      · exact G.f1l2
      · exact G.l1f2
      · exact G.l1l2
    have hq := C.right x (hall x).1 y (G.hz12 x (hmem_c1 hx) y (hmem_c2 hy)).ge
    have hm := force_w_mul_z V H.E hxy
    rw [G.hz12 x (hmem_c1 hx) y (hmem_c2 hy)] at hm
    rw [← hm, mul_comm a b]
    exact mul_lt_mul_of_pos_right hq H.ap
  have hH_lt_ab : H_val < a * b := by
    dsimp only [H_val]
    exact max_lt H.large (max_lt (hhoriz_lt_ab f₁ (by simp) f₂ (by simp))
      (max_lt (hhoriz_lt_ab l₁ (by simp) l₂ (by simp))
        (max_lt (hhoriz_lt_ab f₁ (by simp) l₂ (by simp)) (hhoriz_lt_ab l₁ (by simp) f₂ (by simp)))))
  have hP_leH : V.valuation (u f₁ f₂) ≤ H_val := (le_max_left _ _).trans (le_max_right _ _)
  have hQ_leH : V.valuation (u l₁ l₂) ≤ H_val := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hA_leH : V.valuation (u f₁ l₂) ≤ H_val :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB_leH : V.valuation (u l₁ f₂) ≤ H_val :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- Vertical z-gaps: V(z l_i - z s_i) = b⁻¹ < V(z f_i - z s_i) = V(z f_i - z l_i)!
  have hz_s1l1 : V.valuation (z s₁ - z l₁) = b⁻¹ := by
    have hm := Cancellation.metric H.E V G.s1l1
    rw [hl1, one_pow, one_mul, G.hwSR s₁ (by simp) l₁ (by simp)] at hm
    exact eq_inv_of_mul_eq_one_left hm
  have hz_s2l2 : V.valuation (z s₂ - z l₂) = b⁻¹ := by
    have hm := Cancellation.metric H.E V G.s2l2
    rw [hl2, one_pow, one_mul, G.hwSR s₂ (by simp) l₂ (by simp)] at hm
    exact eq_inv_of_mul_eq_one_left hm
  have hz_s1f1_gt : b⁻¹ < V.valuation (z s₁ - z f₁) := by
    have hm := Cancellation.metric H.E V G.s1f1
    rw [G.hwSR s₁ (by simp) f₁ (by simp)] at hm
    have hpos : 0 < V.valuation (u s₁ f₁) := Cancellation.inverse_pos H.E V G.s1f1
    have hlt1 : V.valuation (u s₁ f₁) ^ 2 < 1 := pow_lt_one₀ zero_le hf1 (by decide : 2 ≠ 0)
    have h1 : V.valuation (u s₁ f₁) ^ 2 * b⁻¹ * b < 1 := by
      rw [mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]; exact hlt1
    have h2 : V.valuation (u s₁ f₁) ^ 2 * b⁻¹ * b < V.valuation (u s₁ f₁) ^ 2 * V.valuation (z s₁ - z f₁) * b :=
      h1.trans_eq hm.symm
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h2 H.bp.le) (pow_pos hpos 2).le
  have hz_s2f2_gt : b⁻¹ < V.valuation (z s₂ - z f₂) := by
    have hm := Cancellation.metric H.E V G.s2f2
    rw [G.hwSR s₂ (by simp) f₂ (by simp)] at hm
    have hpos : 0 < V.valuation (u s₂ f₂) := Cancellation.inverse_pos H.E V G.s2f2
    have hlt1 : V.valuation (u s₂ f₂) ^ 2 < 1 := pow_lt_one₀ zero_le hf2 (by decide : 2 ≠ 0)
    have h1 : V.valuation (u s₂ f₂) ^ 2 * b⁻¹ * b < 1 := by
      rw [mul_assoc, inv_mul_cancel₀ H.bp.ne', mul_one]; exact hlt1
    have h2 : V.valuation (u s₂ f₂) ^ 2 * b⁻¹ * b < V.valuation (u s₂ f₂) ^ 2 * V.valuation (z s₂ - z f₂) * b :=
      h1.trans_eq hm.symm
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h2 H.bp.le) (pow_pos hpos 2).le
  have hz_fl1_eq : V.valuation (z f₁ - z l₁) = V.valuation (z s₁ - z f₁) := by
    rw [show z f₁ - z l₁ = (z s₁ - z l₁) - (z s₁ - z f₁) by ring]
    exact V.valuation.map_sub_eq_of_lt_right (hz_s1l1.trans_lt hz_s1f1_gt)
  have hz_fl2_eq : V.valuation (z f₂ - z l₂) = V.valuation (z s₂ - z f₂) := by
    rw [show z f₂ - z l₂ = (z s₂ - z l₂) - (z s₂ - z f₂) by ring]
    exact V.valuation.map_sub_eq_of_lt_right (hz_s2l2.trans_lt hz_s2f2_gt)
  -- Define b₁, b₂, g₁, g₂ and bound b₁ - 1, b₂ - 1!
  set b₁ : K := force u w f₁ l₁ / D
  set b₂ : K := force u w f₂ l₂ / D
  set g₁ : K := force u z f₁ l₁ / D'
  set g₂ : K := force u z f₂ l₂ / D'
  have hfw_cross_div : ∀ x ∈ ({f₁, l₁} : Finset I), ∀ y ∈ ({s₂, f₂, l₂} : Finset I),
      V.valuation (force u w x y / D) ≤ H_val / (a * b) := by
    intro x hx y hy
    have hxy : x ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact G.s2f1.symm
      · exact G.f1f2
      · exact G.f1l2
      · exact G.s2l1.symm
      · exact G.l1f2
      · exact G.l1l2
    have hm := force_w_mul_z V H.E hxy
    rw [G.hz12 x (hmem_c1 hx) y hy] at hm
    have hu_le : V.valuation (u x y) ≤ H_val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rw [H.E.symm]; exact hu_s2f1.le.trans hH_ge1
      · exact hP_leH
      · exact hA_leH
      · rw [H.E.symm]; exact hu_s2l1.le.trans hH_ge1
      · exact hB_leH
      · exact hQ_leH
    rw [V.valuation.map_div, hD_val, div_le_div_iff₀ H.bp (mul_pos H.ap H.bp)]
    calc V.valuation (force u w x y) * (a * b) = (V.valuation (force u w x y) * a) * b := by rw [mul_assoc]
      _ = V.valuation (u x y) * b := by rw [hm]
      _ ≤ H_val * b := mul_le_mul_of_nonneg_right hu_le zero_le
  have hfw_cross_div2 : ∀ x ∈ ({f₂, l₂} : Finset I), ∀ y ∈ ({s₁, f₁, l₁} : Finset I),
      V.valuation (force u w x y / D) ≤ H_val / (a * b) := by
    intro x hx y hy
    have hxy : x ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact G.s1f2.symm
      · exact G.f1f2.symm
      · exact G.l1f2.symm
      · exact G.s1l2.symm
      · exact G.f1l2.symm
      · exact G.l1l2.symm
    have hm := force_w_mul_z V H.E hxy
    rw [V.valuation.map_sub_swap, G.hz12 y hy x (hmem_c2 hx)] at hm
    have hu_le : V.valuation (u x y) ≤ H_val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rw [H.E.symm]; exact hu_s1f2.le.trans hH_ge1
      · rw [H.E.symm]; exact hP_leH
      · rw [H.E.symm]; exact hB_leH
      · rw [H.E.symm]; exact hu_s1l2.le.trans hH_ge1
      · rw [H.E.symm]; exact hA_leH
      · rw [H.E.symm]; exact hQ_leH
    rw [V.valuation.map_div, hD_val, div_le_div_iff₀ H.bp (mul_pos H.ap H.bp)]
    calc V.valuation (force u w x y) * (a * b) = (V.valuation (force u w x y) * a) * b := by rw [mul_assoc]
      _ = V.valuation (u x y) * b := by rw [hm]
      _ ≤ H_val * b := mul_le_mul_of_nonneg_right hu_le zero_le
  have hb1_err : V.valuation (b₁ - 1) ≤ max (V.valuation (u f₁ s₁) ^ 3) (H_val / (a * b)) := by
    have htot := H.E.right.2 f₁; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
    have hrew : b₁ - 1 = -(force u w f₁ s₁ / D + force u w f₁ s₂ / D + force u w f₁ f₂ / D + force u w f₁ l₂ / D) := by
      dsimp only [b₁]; unfold force; field_simp [hD_ne]; dsimp only [D]; linear_combination htot
    rw [hrew, V.valuation.map_neg]
    have hfs1 : V.valuation (force u w f₁ s₁ / D) = V.valuation (u f₁ s₁) ^ 3 := by
      rw [V.valuation.map_div, force, map_mul, map_pow, V.valuation.map_sub_swap,
        G.hwSR s₁ (by simp) f₁ (by simp), hD_val, mul_div_cancel_right₀ _ H.bp.ne']
    exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
      (hfs1.le.trans (le_max_left _ _))
      ((hfw_cross_div f₁ (by simp) s₂ (by simp)).trans (le_max_right _ _)))
      ((hfw_cross_div f₁ (by simp) f₂ (by simp)).trans (le_max_right _ _)))
      ((hfw_cross_div f₁ (by simp) l₂ (by simp)).trans (le_max_right _ _))
  have hb2_err_raw : V.valuation (b₂ - 1) ≤
      max (V.valuation (w f₂ - w f₁) / b) (max (V.valuation (u f₂ s₂) ^ 3) (H_val / (a * b))) := by
    have htot := H.E.right.2 f₂; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
    have hrew : b₂ - 1 = (w f₂ - w f₁) / D -
        (force u w f₂ s₂ / D + force u w f₂ s₁ / D + force u w f₂ f₁ / D + force u w f₂ l₁ / D) := by
      dsimp only [b₂]; unfold force; field_simp [hD_ne]; dsimp only [D]; linear_combination htot
    rw [hrew]
    have hfs2 : V.valuation (force u w f₂ s₂ / D) = V.valuation (u f₂ s₂) ^ 3 := by
      rw [V.valuation.map_div, force, map_mul, map_pow, V.valuation.map_sub_swap,
        G.hwSR s₂ (by simp) f₂ (by simp), hD_val, mul_div_cancel_right₀ _ H.bp.ne']
    apply V.valuation.map_sub_le
    · rw [V.valuation.map_div, hD_val]; exact le_max_left _ _
    · exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
        (hfs2.le.trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((hfw_cross_div2 f₂ (by simp) s₁ (by simp)).trans ((le_max_right _ _).trans (le_max_right _ _))))
        ((hfw_cross_div2 f₂ (by simp) f₁ (by simp)).trans ((le_max_right _ _).trans (le_max_right _ _))))
        ((hfw_cross_div2 f₂ (by simp) l₁ (by simp)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hHab_lt1 : H_val / (a * b) < 1 := (div_lt_one₀ (mul_pos H.ap H.bp)).mpr hH_lt_ab
  have hb1_lt1 : V.valuation (b₁ - 1) < 1 :=
    hb1_err.trans_lt (max_lt (by rw [H.E.symm]; exact pow_lt_one₀ zero_le hf1 (by decide : 3 ≠ 0)) hHab_lt1)
  have hb2_lt1 : V.valuation (b₂ - 1) < 1 :=
    hb2_err_raw.trans_lt (max_lt ((div_lt_one₀ H.bp).mpr (G.hwR f₂ (by simp) f₁ (by simp)))
      (max_lt (by rw [H.E.symm]; exact pow_lt_one₀ zero_le hf2 (by decide : 3 ≠ 0)) hHab_lt1))
  have hb1_val : V.valuation b₁ = 1 := by
    rw [show b₁ = (b₁ - 1) + 1 by ring, V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hb1_lt1), map_one]
  have hb2_val : V.valuation b₂ = 1 := by
    rw [show b₂ = (b₂ - 1) + 1 by ring, V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hb2_lt1), map_one]
  -- Exact (16) identities for i = 1, 2!
  have hid16_1a : D' * D * g₁ * b₁ = u f₁ l₁ ^ 4 := by
    dsimp only [g₁, b₁]; unfold force; field_simp [hD'_ne, hD_ne]
    calc u f₁ l₁ ^ 6 * (z f₁ - z l₁) * (w f₁ - w l₁)
        = u f₁ l₁ ^ 4 * (u f₁ l₁ ^ 2 * ((z f₁ - z l₁) * (w f₁ - w l₁))) := by ring
      _ = u f₁ l₁ ^ 4 := by rw [H.E.dist f₁ l₁ G.f1l1, mul_one]
  have hid16_2a : D' * D * g₂ * b₂ = u f₂ l₂ ^ 4 := by
    dsimp only [g₂, b₂]; unfold force; field_simp [hD'_ne, hD_ne]
    calc u f₂ l₂ ^ 6 * (z f₂ - z l₂) * (w f₂ - w l₂)
        = u f₂ l₂ ^ 4 * (u f₂ l₂ ^ 2 * ((z f₂ - z l₂) * (w f₂ - w l₂))) := by ring
      _ = u f₂ l₂ ^ 4 := by rw [H.E.dist f₂ l₂ G.f2l2, mul_one]
  have hid16_1b : D' * g₁ * (w f₁ - w l₁) = u f₁ l₁ := by
    dsimp only [g₁]; unfold force; field_simp [hD'_ne]
    calc u f₁ l₁ ^ 3 * (z f₁ - z l₁) * (w f₁ - w l₁)
        = u f₁ l₁ * (u f₁ l₁ ^ 2 * ((z f₁ - z l₁) * (w f₁ - w l₁))) := by ring
      _ = u f₁ l₁ := by rw [H.E.dist f₁ l₁ G.f1l1, mul_one]
  have hid16_2b : D' * g₂ * (w f₂ - w l₂) = u f₂ l₂ := by
    dsimp only [g₂]; unfold force; field_simp [hD'_ne]
    calc u f₂ l₂ ^ 3 * (z f₂ - z l₂) * (w f₂ - w l₂)
        = u f₂ l₂ * (u f₂ l₂ ^ 2 * ((z f₂ - z l₂) * (w f₂ - w l₂))) := by ring
      _ = u f₂ l₂ := by rw [H.E.dist f₂ l₂ G.f2l2, mul_one]
  have hid16_1c : D * b₁ * (z f₁ - z l₁) = u f₁ l₁ := by
    dsimp only [b₁]; unfold force; field_simp [hD_ne]
    calc u f₁ l₁ ^ 3 * (w f₁ - w l₁) * (z f₁ - z l₁)
        = u f₁ l₁ * (u f₁ l₁ ^ 2 * ((z f₁ - z l₁) * (w f₁ - w l₁))) := by ring
      _ = u f₁ l₁ := by rw [H.E.dist f₁ l₁ G.f1l1, mul_one]
  have hid16_2c : D * b₂ * (z f₂ - z l₂) = u f₂ l₂ := by
    dsimp only [b₂]; unfold force; field_simp [hD_ne]
    calc u f₂ l₂ ^ 3 * (w f₂ - w l₂) * (z f₂ - z l₂)
        = u f₂ l₂ * (u f₂ l₂ ^ 2 * ((z f₂ - z l₂) * (w f₂ - w l₂))) := by ring
      _ = u f₂ l₂ := by rw [H.E.dist f₂ l₂ G.f2l2, mul_one]
  -- Valuation consequences: V(u f_i l_i) = b * V(z f_i - z l_i) > 1, V(u f_i l_i)^3 * V(v_i) = b!
  have hU1_eq_bj : V.valuation (u f₁ l₁) = b * V.valuation (z f₁ - z l₁) := by
    have h := congrArg V.valuation hid16_1c
    rw [map_mul, map_mul, hD_val, hb1_val, mul_one] at h; exact h.symm
  have hU2_eq_bj : V.valuation (u f₂ l₂) = b * V.valuation (z f₂ - z l₂) := by
    have h := congrArg V.valuation hid16_2c
    rw [map_mul, map_mul, hD_val, hb2_val, mul_one] at h; exact h.symm
  have hU1_gt1 : 1 < V.valuation (u f₁ l₁) := by
    rw [hU1_eq_bj, hz_fl1_eq]
    calc (1 : V.ValueGroup) = b * b⁻¹ := (mul_inv_cancel₀ H.bp.ne').symm
      _ < b * V.valuation (z s₁ - z f₁) := mul_lt_mul_of_pos_left hz_s1f1_gt H.bp
  have hU2_gt1 : 1 < V.valuation (u f₂ l₂) := by
    rw [hU2_eq_bj, hz_fl2_eq]
    calc (1 : V.ValueGroup) = b * b⁻¹ := (mul_inv_cancel₀ H.bp.ne').symm
      _ < b * V.valuation (z s₂ - z f₂) := mul_lt_mul_of_pos_left hz_s2f2_gt H.bp
  have hU1_3s : V.valuation (u f₁ l₁) ^ 3 * V.valuation (w f₁ - w l₁) = b := by
    have h := hb1_val; dsimp only [b₁] at h
    rw [V.valuation.map_div, force, map_mul, map_pow, hD_val, div_eq_one_iff_eq H.bp.ne'] at h
    exact h
  have hU2_3s : V.valuation (u f₂ l₂) ^ 3 * V.valuation (w f₂ - w l₂) = b := by
    have h := hb2_val; dsimp only [b₂] at h
    rw [V.valuation.map_div, force, map_mul, map_pow, hD_val, div_eq_one_iff_eq H.bp.ne'] at h
    exact h
  have hU1_4 : V.valuation (u f₁ l₁) ^ 4 = a * b * V.valuation g₁ := by
    have h := congrArg V.valuation hid16_1a
    rw [map_mul, map_mul, map_mul, map_pow, hD'_val, hD_val, hb1_val, mul_one] at h; exact h.symm
  have hU2_4 : V.valuation (u f₂ l₂) ^ 4 = a * b * V.valuation g₂ := by
    have h := congrArg V.valuation hid16_2a
    rw [map_mul, map_mul, map_mul, map_pow, hD'_val, hD_val, hb2_val, mul_one] at h; exact h.symm
  -- Bound V(g_1), V(g_2) ≤ H_val^3 from f₁, f₂'s z-equations!
  have hg1_le : V.valuation g₁ ≤ H_val ^ 3 := by
    have htot := H.E.left.2 f₁; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
    have hrew : g₁ = z f₁ / D' - (force u z f₁ s₁ / D' + force u z f₁ s₂ / D' +
        force u z f₁ f₂ / D' + force u z f₁ l₂ / D') := by
      dsimp only [g₁]; unfold force; field_simp [hD'_ne]; linear_combination htot
    rw [hrew]
    have h1H3 : 1 ≤ H_val ^ 3 := one_le_pow₀ hH_ge1
    have hfs1 : V.valuation (force u z f₁ s₁ / D') < 1 := by
      rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
      exact C.left f₁ (hall f₁).2 s₁ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₁ (by simp) f₁ (by simp)).ge)
    have hfs2 : V.valuation (force u z f₁ s₂ / D') < 1 := by
      rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
      exact C.left f₁ (hall f₁).2 s₂ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₂ (by simp) f₁ (by simp)).ge)
    have hff2 : V.valuation (force u z f₁ f₂ / D') ≤ H_val ^ 3 := by
      rw [V.valuation.map_div, force, map_mul, map_pow, G.hz12 f₁ (by simp) f₂ (by simp), hD'_val,
        mul_div_cancel_right₀ _ H.ap.ne']
      exact pow_le_pow_left₀ zero_le hP_leH 3
    have hfl2 : V.valuation (force u z f₁ l₂ / D') ≤ H_val ^ 3 := by
      rw [V.valuation.map_div, force, map_mul, map_pow, G.hz12 f₁ (by simp) l₂ (by simp), hD'_val,
        mul_div_cancel_right₀ _ H.ap.ne']
      exact pow_le_pow_left₀ zero_le hA_leH 3
    apply V.valuation.map_sub_le (by rw [V.valuation.map_div, (hall f₁).1, hD'_val, div_self H.ap.ne']; exact h1H3)
    exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
      (hfs1.le.trans h1H3) (hfs2.le.trans h1H3)) hff2) hfl2
  have hg2_le : V.valuation g₂ ≤ H_val ^ 3 := by
    have htot := H.E.left.2 f₂; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul, H.E.diag] at htot
    have hrew : g₂ = z f₂ / D' - (force u z f₂ s₂ / D' + force u z f₂ s₁ / D' +
        force u z f₂ f₁ / D' + force u z f₂ l₁ / D') := by
      dsimp only [g₂]; unfold force; field_simp [hD'_ne]; linear_combination htot
    rw [hrew]
    have h1H3 : 1 ≤ H_val ^ 3 := one_le_pow₀ hH_ge1
    have hfs2 : V.valuation (force u z f₂ s₂ / D') < 1 := by
      rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
      exact C.left f₂ (hall f₂).2 s₂ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₂ (by simp) f₂ (by simp)).ge)
    have hfs1 : V.valuation (force u z f₂ s₁ / D') < 1 := by
      rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
      exact C.left f₂ (hall f₂).2 s₁ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₁ (by simp) f₂ (by simp)).ge)
    have hff1 : V.valuation (force u z f₂ f₁ / D') ≤ H_val ^ 3 := by
      rw [V.valuation.map_div, force, map_mul, map_pow, H.E.symm f₂ f₁, V.valuation.map_sub_swap,
        G.hz12 f₁ (by simp) f₂ (by simp), hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
      exact pow_le_pow_left₀ zero_le hP_leH 3
    have hfl1 : V.valuation (force u z f₂ l₁ / D') ≤ H_val ^ 3 := by
      rw [V.valuation.map_div, force, map_mul, map_pow, H.E.symm f₂ l₁, V.valuation.map_sub_swap,
        G.hz12 l₁ (by simp) f₂ (by simp), hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
      exact pow_le_pow_left₀ zero_le hB_leH 3
    apply V.valuation.map_sub_le (by rw [V.valuation.map_div, (hall f₂).1, hD'_val, div_self H.ap.ne']; exact h1H3)
    exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
      (hfs2.le.trans h1H3) (hfs1.le.trans h1H3)) hff1) hfl1
  -- Crucial lower bound from (9) in z: (a * H_val^2)⁻¹ < V(w f_i - w l_i) for BOTH i = 1, 2!
  have hv_lb : ∀ (x y : I) (hxy : x ≠ y) (hzlt : V.valuation (z x - z y) < a)
      (hgle : V.valuation (force u z x y / D') ≤ H_val ^ 3),
      (a * H_val ^ 2)⁻¹ < V.valuation (w x - w y) := by
    intro x y hxy hzlt hgle
    by_contra! hle
    have hfz_le : V.valuation (force u z x y) ≤ a * H_val ^ 3 := by
      have h1 : V.valuation (force u z x y) / a ≤ H_val ^ 3 := by
        rwa [← hD'_val, ← V.valuation.map_div]
      rw [div_le_iff₀ H.ap] at h1; rwa [mul_comm]
    have hid := congrArg V.valuation (force_z_sq_mul_w_cube_z H.E hxy)
    rw [map_mul, map_mul, map_pow, map_pow, map_one] at hid
    have hpos1 : 0 < V.valuation (force u z x y) ^ 2 * V.valuation (w x - w y) ^ 3 :=
      pos_of_mul_pos_left (hid.symm ▸ zero_lt_one) zero_le
    have hlt1 : V.valuation (force u z x y) ^ 2 * V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y) < 1 := by
      calc V.valuation (force u z x y) ^ 2 * V.valuation (w x - w y) ^ 3 * V.valuation (z x - z y)
          < V.valuation (force u z x y) ^ 2 * V.valuation (w x - w y) ^ 3 * a :=
            mul_lt_mul_of_pos_left hzlt hpos1
        _ ≤ (a * H_val ^ 3) ^ 2 * ((a * H_val ^ 2)⁻¹) ^ 3 * a :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul' (pow_le_pow_left₀ zero_le hfz_le 2) (pow_le_pow_left₀ zero_le hle 3)) zero_le
        _ = 1 := by
            rw [mul_pow, ← pow_mul, inv_pow, mul_pow, ← pow_mul,
              show (3 * 2 : ℕ) = 6 from rfl, mul_inv]
            have hH6 : H_val ^ 6 ≠ 0 := (pow_pos hHp 6).ne'
            have ha3 : a ^ 3 ≠ 0 := (pow_pos H.ap 3).ne'
            calc a ^ 2 * H_val ^ 6 * ((a ^ 3)⁻¹ * (H_val ^ 6)⁻¹) * a
                = (H_val ^ 6 * (H_val ^ 6)⁻¹) * ((a ^ 2 * a) * (a ^ 3)⁻¹) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = 1 := by
                  rw [mul_inv_cancel₀ hH6, one_mul, show a ^ 2 * a = a ^ 3 from (pow_succ a 2).symm,
                    mul_inv_cancel₀ ha3]
    exact lt_irrefl 1 (hid ▸ hlt1)
  have hv1_lb : (a * H_val ^ 2)⁻¹ < V.valuation (w f₁ - w l₁) :=
    hv_lb f₁ l₁ G.f1l1 (G.hzC1 f₁ (by simp) l₁ (by simp)) hg1_le
  have hv2_lb : (a * H_val ^ 2)⁻¹ < V.valuation (w f₂ - w l₂) :=
    hv_lb f₂ l₂ G.f2l2 (G.hzC2 f₂ (by simp) l₂ (by simp)) hg2_le
  -- No vertex in Row R can have two horizontal edges of valuation = H_val!
  have hno_two_H_C1 (x : I) (hx : x ∈ ({f₁, l₁} : Finset I))
      (h1 : V.valuation (u x f₂) = H_val) (h2 : V.valuation (u x l₂) = H_val) : False := by
    have hxf2 : x ≠ f₂ := by simp at hx; rcases hx with rfl | rfl; exact G.f1f2; exact G.l1f2
    have hxl2 : x ≠ l₂ := by simp at hx; rcases hx with rfl | rfl; exact G.f1l2; exact G.l1l2
    have hw1 : V.valuation (w x - w f₂) = (a * H_val ^ 2)⁻¹ := by
      have hm := Cancellation.metric H.E V hxf2
      rw [h1, G.hz12 x (hmem_c1 hx) f₂ (by simp)] at hm
      exact eq_inv_of_mul_eq_one_right (by rw [mul_comm a (H_val ^ 2)]; exact hm)
    have hw2 : V.valuation (w x - w l₂) = (a * H_val ^ 2)⁻¹ := by
      have hm := Cancellation.metric H.E V hxl2
      rw [h2, G.hz12 x (hmem_c1 hx) l₂ (by simp)] at hm
      exact eq_inv_of_mul_eq_one_right (by rw [mul_comm a (H_val ^ 2)]; exact hm)
    have hle : V.valuation (w f₂ - w l₂) ≤ (a * H_val ^ 2)⁻¹ := by
      rw [show w f₂ - w l₂ = (w x - w l₂) - (w x - w f₂) by ring]
      exact V.valuation.map_sub_le hw2.le hw1.le
    exact hv2_lb.not_ge hle
  have hno_two_H_C2 (y : I) (hy : y ∈ ({f₂, l₂} : Finset I))
      (h1 : V.valuation (u f₁ y) = H_val) (h2 : V.valuation (u l₁ y) = H_val) : False := by
    have hf1y : f₁ ≠ y := by simp at hy; rcases hy with rfl | rfl; exact G.f1f2; exact G.f1l2
    have hl1y : l₁ ≠ y := by simp at hy; rcases hy with rfl | rfl; exact G.l1f2; exact G.l1l2
    have hw1 : V.valuation (w f₁ - w y) = (a * H_val ^ 2)⁻¹ := by
      have hm := Cancellation.metric H.E V hf1y
      rw [h1, G.hz12 f₁ (by simp) y (hmem_c2 hy)] at hm
      exact eq_inv_of_mul_eq_one_right (by rw [mul_comm a (H_val ^ 2)]; exact hm)
    have hw2 : V.valuation (w l₁ - w y) = (a * H_val ^ 2)⁻¹ := by
      have hm := Cancellation.metric H.E V hl1y
      rw [h2, G.hz12 l₁ (by simp) y (hmem_c2 hy)] at hm
      exact eq_inv_of_mul_eq_one_right (by rw [mul_comm a (H_val ^ 2)]; exact hm)
    have hle : V.valuation (w f₁ - w l₁) ≤ (a * H_val ^ 2)⁻¹ := by
      rw [show w f₁ - w l₁ = (w f₁ - w y) - (w l₁ - w y) by ring]
      exact V.valuation.map_sub_le hw1.le hw2.le
    exact hv1_lb.not_ge hle
  -- If 1 < H_val, the H_val-edges form a perfect matching and V(g₁) = V(g₂) = H_val^3!
  have hdiv_matching : 1 < H_val →
      ((V.valuation (u f₁ l₂) = H_val ∧ V.valuation (u l₁ f₂) = H_val ∧
        V.valuation (u f₁ f₂) < H_val ∧ V.valuation (u l₁ l₂) < H_val) ∨
       (V.valuation (u f₁ f₂) = H_val ∧ V.valuation (u l₁ l₂) = H_val ∧
        V.valuation (u f₁ l₂) < H_val ∧ V.valuation (u l₁ f₂) < H_val)) ∧
      V.valuation g₁ = H_val ^ 3 ∧ V.valuation g₂ = H_val ^ 3 := by
    intro hH_gt1
    have hH3_gt1 : 1 < H_val ^ 3 := one_lt_pow₀ hH_gt1 (by decide : 3 ≠ 0)
    have hH3a_gt : a < H_val ^ 3 * a := (lt_mul_iff_one_lt_left H.ap).mpr hH3_gt1
    -- Helper: at any x in {f₁, l₁} with partner x', if u x y = H_val and u x y' < H_val, then V(g₁) = H_val^3 and u x' y' = H_val!
    have hstep : ∀ (x x' y y' : I),
        ({x, x'} : Finset I) = {f₁, l₁} → x ≠ x' →
        ({y, y'} : Finset I) = {f₂, l₂} → y ≠ y' →
        V.valuation (u x y) = H_val →
        V.valuation (u x' y') = H_val ∧ V.valuation (u x y') < H_val ∧ V.valuation (u x' y) < H_val ∧
        V.valuation g₁ = H_val ^ 3 ∧ V.valuation g₂ = H_val ^ 3 := by
      intro x x' y y' hxx' hne_x hyy' hne_y huxy
      have hx : x ∈ ({f₁, l₁} : Finset I) := by rw [← hxx']; simp
      have hx' : x' ∈ ({f₁, l₁} : Finset I) := by rw [← hxx']; simp
      have hy : y ∈ ({f₂, l₂} : Finset I) := by rw [← hyy']; simp
      have hy' : y' ∈ ({f₂, l₂} : Finset I) := by rw [← hyy']; simp
      have huxy'_lt : V.valuation (u x y') < H_val := by
        have hle : V.valuation (u x y') ≤ H_val := by
          simp at hx hy'; rcases hx with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact hP_leH
          · exact hA_leH
          · exact hB_leH
          · exact hQ_leH
        exact hle.lt_of_ne fun e => hno_two_H_C1 x hx (by
          simp at hy hy'; rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact (hne_y rfl).elim
          · exact huxy
          · exact e
          · exact (hne_y rfl).elim) (by
          simp at hy hy'; rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact (hne_y rfl).elim
          · exact e
          · exact huxy
          · exact (hne_y rfl).elim)
      have hux'y_lt : V.valuation (u x' y) < H_val := by
        have hle : V.valuation (u x' y) ≤ H_val := by
          simp at hx' hy; rcases hx' with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hP_leH
          · exact hA_leH
          · exact hB_leH
          · exact hQ_leH
        exact hle.lt_of_ne fun e => hno_two_H_C2 y hy (by
          simp at hx hx'; rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
          · exact (hne_x rfl).elim
          · exact huxy
          · exact e
          · exact (hne_x rfl).elim) (by
          simp at hx hx'; rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
          · exact (hne_x rfl).elim
          · exact e
          · exact huxy
          · exact (hne_x rfl).elim)
      -- Helper for a vertex v ∈ Col 1 or Col 2: internal z-force matches dominant horizontal force!
      have hfz_dom : ∀ (p q r s : I), p ∈ ({f₁, l₁} : Finset I) → q ∈ ({f₁, l₁} : Finset I) → p ≠ q →
          r ∈ ({f₂, l₂} : Finset I) → s ∈ ({f₂, l₂} : Finset I) → r ≠ s →
          V.valuation (force u z p q + force u z p r + force u z p s) < H_val ^ 3 * a := by
        intro p q r s hp hq hpq hr hs hrs
        have htot := H.E.left.2 p; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
        have hsum_pq : force u z p f₁ + force u z p l₁ = force u z p q := by
          simp at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact (hpq rfl).elim
          · simp [force]
          · simp [force]
          · exact (hpq rfl).elim
        have hsum_rs : force u z p f₂ + force u z p l₂ = force u z p r + force u z p s := by
          simp at hr hs; rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
          · exact (hrs rfl).elim
          · rfl
          · ring
          · exact (hrs rfl).elim
        have hrew : force u z p q + force u z p r + force u z p s =
            z p - (force u z p s₁ + force u z p s₂) := by
          unfold force at hsum_pq hsum_rs ⊢; linear_combination htot - hsum_pq - hsum_rs
        rw [hrew]
        have hs1_lt : V.valuation (force u z p s₁) < a :=
          C.left p (hall p).2 s₁ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₁ (by simp) p (hmem_R1 hp)).ge)
        have hs2_lt : V.valuation (force u z p s₂) < a :=
          C.left p (hall p).2 s₂ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₂ (by simp) p (hmem_R1 hp)).ge)
        exact V.valuation.map_sub_lt ((hall p).1.trans_lt hH3a_gt)
          ((V.valuation.map_add_lt hs1_lt hs2_lt).trans hH3a_gt)
      have hfz_dom2 : ∀ (p q r s : I), p ∈ ({f₂, l₂} : Finset I) → q ∈ ({f₂, l₂} : Finset I) → p ≠ q →
          r ∈ ({f₁, l₁} : Finset I) → s ∈ ({f₁, l₁} : Finset I) → r ≠ s →
          V.valuation (force u z p q + force u z p r + force u z p s) < H_val ^ 3 * a := by
        intro p q r s hp hq hpq hr hs hrs
        have htot := H.E.left.2 p; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
        have hsum_pq : force u z p f₂ + force u z p l₂ = force u z p q := by
          simp at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact (hpq rfl).elim
          · simp [force]
          · simp [force]
          · exact (hpq rfl).elim
        have hsum_rs : force u z p f₁ + force u z p l₁ = force u z p r + force u z p s := by
          simp at hr hs; rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
          · exact (hrs rfl).elim
          · rfl
          · ring
          · exact (hrs rfl).elim
        have hrew : force u z p q + force u z p r + force u z p s =
            z p - (force u z p s₁ + force u z p s₂) := by
          unfold force at hsum_pq hsum_rs ⊢; linear_combination htot - hsum_pq - hsum_rs
        rw [hrew]
        have hs1_lt : V.valuation (force u z p s₁) < a :=
          C.left p (hall p).2 s₁ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₁ (by simp) p (hmem_R2 hp)).ge)
        have hs2_lt : V.valuation (force u z p s₂) < a :=
          C.left p (hall p).2 s₂ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₂ (by simp) p (hmem_R2 hp)).ge)
        exact V.valuation.map_sub_lt ((hall p).1.trans_lt hH3a_gt)
          ((V.valuation.map_add_lt hs1_lt hs2_lt).trans hH3a_gt)
      -- At x: V(force u z x y) = H^3 * a, V(force u z x y') < H^3 * a => V(force u z x x') = H^3 * a!
      have hfxy : V.valuation (force u z x y) = H_val ^ 3 * a := by
        rw [force, map_mul, map_pow, huxy, G.hz12 x (hmem_c1 hx) y (hmem_c2 hy)]
      have hfxy' : V.valuation (force u z x y') < H_val ^ 3 * a := by
        rw [force, map_mul, map_pow, G.hz12 x (hmem_c1 hx) y' (hmem_c2 hy')]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ huxy'_lt zero_le (by decide : 3 ≠ 0)) H.ap
      have hfxx' : V.valuation (force u z x x') = H_val ^ 3 * a := by
        have hd := hfz_dom x x' y y' hx hx' hne_x hy hy' hne_y
        have h1 : V.valuation (force u z x y + force u z x y') = H_val ^ 3 * a :=
          (V.valuation.map_add_eq_of_lt_left (hfxy'.trans_eq hfxy.symm)).trans hfxy
        rw [show force u z x x' = (force u z x x' + force u z x y + force u z x y') -
          (force u z x y + force u z x y') by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hd.trans_eq h1.symm)).trans h1
      have hvg1 : V.valuation g₁ = H_val ^ 3 := by
        have hfl_eq : V.valuation (force u z f₁ l₁) = V.valuation (force u z x x') := by
          simp at hx hx'; rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
          · exact (hne_x rfl).elim
          · rfl
          · rw [force_flip H.E V x x']
          · exact (hne_x rfl).elim
        dsimp only [g₁]; rw [V.valuation.map_div, hfl_eq, hfxx', hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
      -- At x': V(force u z x' x) = H^3 * a, V(force u z x' y) < H^3 * a => V(force u z x' y') = H^3 * a => V(u x' y') = H!
      have hfx'x : V.valuation (force u z x' x) = H_val ^ 3 * a := by
        rw [force_flip H.E V x x']; exact hfxx'
      have hfx'y : V.valuation (force u z x' y) < H_val ^ 3 * a := by
        rw [force, map_mul, map_pow, G.hz12 x' (hmem_c1 hx') y (hmem_c2 hy)]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hux'y_lt zero_le (by decide : 3 ≠ 0)) H.ap
      have hfx'y' : V.valuation (force u z x' y') = H_val ^ 3 * a := by
        have hd := hfz_dom x' x y y' hx' hx hne_x.symm hy hy' hne_y
        have h1 : V.valuation (force u z x' x + force u z x' y) = H_val ^ 3 * a :=
          (V.valuation.map_add_eq_of_lt_left (hfx'y.trans_eq hfx'x.symm)).trans hfx'x
        rw [show force u z x' y' = (force u z x' x + force u z x' y + force u z x' y') -
          (force u z x' x + force u z x' y) by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hd.trans_eq h1.symm)).trans h1
      have hux'y' : V.valuation (u x' y') = H_val := by
        rw [force, map_mul, map_pow, G.hz12 x' (hmem_c1 hx') y' (hmem_c2 hy')] at hfx'y'
        exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' hfx'y')
      -- At y: V(force u z y x) = H^3 * a, V(force u z y x') < H^3 * a => V(force u z y y') = H^3 * a => V(g₂) = H^3!
      have hfyx : V.valuation (force u z y x) = H_val ^ 3 * a := by rw [force_flip H.E V x y]; exact hfxy
      have hfyx' : V.valuation (force u z y x') < H_val ^ 3 * a := by rw [force_flip H.E V x' y]; exact hfx'y
      have hfyy' : V.valuation (force u z y y') = H_val ^ 3 * a := by
        have hd := hfz_dom2 y y' x x' hy hy' hne_y hx hx' hne_x
        have h1 : V.valuation (force u z y x + force u z y x') = H_val ^ 3 * a :=
          (V.valuation.map_add_eq_of_lt_left (hfyx'.trans_eq hfyx.symm)).trans hfyx
        rw [show force u z y y' = (force u z y y' + force u z y x + force u z y x') -
          (force u z y x + force u z y x') by ring]
        exact (V.valuation.map_sub_eq_of_lt_right (hd.trans_eq h1.symm)).trans h1
      have hvg2 : V.valuation g₂ = H_val ^ 3 := by
        have hfl_eq : V.valuation (force u z f₂ l₂) = V.valuation (force u z y y') := by
          simp at hy hy'; rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact (hne_y rfl).elim
          · rfl
          · rw [force_flip H.E V y y']
          · exact (hne_y rfl).elim
        dsimp only [g₂]; rw [V.valuation.map_div, hfl_eq, hfyy', hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
      exact ⟨hux'y', huxy'_lt, hux'y_lt, hvg1, hvg2⟩
    -- Find which of the 4 horizontal edges attains H_val > 1!
    have hex : V.valuation (u f₁ f₂) = H_val ∨ V.valuation (u l₁ l₂) = H_val ∨
        V.valuation (u f₁ l₂) = H_val ∨ V.valuation (u l₁ f₂) = H_val := by
      rcases max_choice (1 : V.ValueGroup) (max (V.valuation (u f₁ f₂))
        (max (V.valuation (u l₁ l₂)) (max (V.valuation (u f₁ l₂)) (V.valuation (u l₁ f₂))))) with h1 | h1
      · exact (hH_gt1.ne h1.symm).elim
      · rcases max_choice (V.valuation (u f₁ f₂)) _ with h2 | h2
        · exact .inl (h1.trans h2).symm
        · rcases max_choice (V.valuation (u l₁ l₂)) _ with h3 | h3
          · exact .inr (.inl (h1.trans (h2.trans h3)).symm)
          · rcases max_choice (V.valuation (u f₁ l₂)) (V.valuation (u l₁ f₂)) with h4 | h4
            · exact .inr (.inr (.inl (h1.trans (h2.trans (h3.trans h4))).symm))
            · exact .inr (.inr (.inr (h1.trans (h2.trans (h3.trans h4))).symm))
    rcases hex with hP | hQ | hA | hB
    · have ⟨hQ, hA_lt, hB_lt, hg1, hg2⟩ := hstep f₁ l₁ f₂ l₂ rfl G.f1l1 rfl G.f2l2 hP
      exact ⟨.inr ⟨hP, hQ, hA_lt, hB_lt⟩, hg1, hg2⟩
    · have ⟨hP, hB_lt, hA_lt, hg1, hg2⟩ := hstep l₁ f₁ l₂ f₂ (Finset.pair_comm _ _) G.f1l1.symm
        (Finset.pair_comm _ _) G.f2l2.symm hQ
      exact ⟨.inr ⟨hP, hQ, hA_lt, hB_lt⟩, hg1, hg2⟩
    · have ⟨hB, hP_lt, hQ_lt, hg1, hg2⟩ := hstep f₁ l₁ l₂ f₂ rfl G.f1l1 (Finset.pair_comm _ _) G.f2l2.symm hA
      exact ⟨.inl ⟨hA, hB, hP_lt, hQ_lt⟩, hg1, hg2⟩
    · have ⟨hA, hQ_lt, hP_lt, hg1, hg2⟩ := hstep l₁ f₁ f₂ l₂ (Finset.pair_comm _ _) G.f1l1.symm rfl G.f2l2 hB
      exact ⟨.inl ⟨hA, hB, hP_lt, hQ_lt⟩, hg1, hg2⟩
  -- Energy decomposition: 2 c = 2 * (15 edges), so V(c - (3 singletons + 2 dup + 2 mixed + 2 parallel)) < 1!
  have henergy : V.valuation (constC (c : ℂ) -
      ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) + (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂))) < 1 := by
    have hE2 := H.E.energy
    have h2eq : (2 : K) * (constC (c : ℂ) -
        ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) + (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂))) =
        2 * (u s₁ f₁ + u s₂ f₂ + u s₁ f₂ + u s₁ l₂ + u s₂ f₁ + u s₂ l₁) := by
      rw [mul_sub, ← hE2, G.sum_univ]
      have hinner : ∀ x : I, ∑ y : I, m 1 x * m 1 y * u x y =
          u x s₁ + u x s₂ + u x f₁ + u x l₁ + u x f₂ + u x l₂ := fun x => by
        rw [G.sum_univ]; simp only [m_one_eq, one_mul]
      simp_rw [hinner]
      simp only [H.E.diag]
      rw [H.E.symm s₂ s₁, H.E.symm f₁ s₁, H.E.symm l₁ s₁, H.E.symm f₂ s₁, H.E.symm l₂ s₁,
        H.E.symm f₁ s₂, H.E.symm l₁ s₂, H.E.symm f₂ s₂, H.E.symm l₂ s₂,
        H.E.symm l₁ f₁, H.E.symm f₂ f₁, H.E.symm l₂ f₁,
        H.E.symm f₂ l₁, H.E.symm l₂ l₁, H.E.symm l₂ f₂]
      ring
    have hlt2 : V.valuation ((2 : K) * (constC (c : ℂ) -
        ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) + (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂)))) < 1 := by
      rw [h2eq, map_mul, hv2, one_mul]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
        (V.valuation.map_add_lt (V.valuation.map_add_lt hf1 hf2) hu_s1f2) hu_s1l2) hu_s2f1) hu_s2l1
    rwa [map_mul, hv2, one_mul] at hlt2
  -- Duplicate dominance & cancellation: H_val < V(u f₁ l₁) = V(u f₂ l₂) and u f₂ l₂ / u f₁ l₁ → -1!
  have hU1_gt_H : H_val < V.valuation (u f₁ l₁) := by
    by_cases hH_gt1 : 1 < H_val
    · have ⟨_, hg1, _⟩ := hdiv_matching hH_gt1
      apply (pow_lt_pow_iff_left₀ hHp.le zero_le (by decide : 4 ≠ 0)).mp
      rw [hU1_4, hg1]
      calc H_val ^ 4 = H_val * H_val ^ 3 := by rw [pow_succ', mul_comm]
        _ < (a * b) * H_val ^ 3 := mul_lt_mul_of_pos_right hH_lt_ab (pow_pos hHp 3)
    · have hH1 : H_val = 1 := le_antisymm (le_of_not_gt hH_gt1) hH_ge1
      rwa [hH1]
  have hDup_sum_le : V.valuation (u f₁ l₁ + u f₂ l₂) ≤ H_val := by
    have hrew : u f₁ l₁ + u f₂ l₂ = constC (c : ℂ) -
        (constC (c : ℂ) - ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) +
          (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂))) -
        (u s₁ s₂ + u s₁ l₁ + u s₂ l₂) - (u f₁ l₂ + u l₁ f₂) - (u f₁ f₂ + u l₁ l₂) := by ring
    rw [hrew]
    have hc_le : V.valuation (constC (c : ℂ)) ≤ H_val :=
      (const_unit H.hv (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')).le.trans hH_ge1
    exact V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le
      (V.valuation.map_sub_le hc_le (henergy.le.trans hH_ge1))
      (V.valuation.map_add_le (V.valuation.map_add_le (hu_s12.le.trans hH_ge1) (hl1.le.trans hH_ge1))
        (hl2.le.trans hH_ge1)))
      (V.valuation.map_add_le hA_leH hB_leH))
      (V.valuation.map_add_le hP_leH hQ_leH)
  set U_dup := V.valuation (u f₁ l₁)
  have hUp : 0 < U_dup := hHp.trans hU1_gt_H
  have hU2_eq : V.valuation (u f₂ l₂) = U_dup := by
    rw [show u f₂ l₂ = (u f₁ l₁ + u f₂ l₂) - u f₁ l₁ by ring]
    exact V.valuation.map_sub_eq_of_lt_right (hDup_sum_le.trans_lt hU1_gt_H)
  have huf1l1_ne : u f₁ l₁ ≠ 0 := V.valuation.pos_iff.mp hUp
  have hDup_lead : V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < 1 := by
    rw [show u f₂ l₂ / u f₁ l₁ + 1 = (u f₁ l₁ + u f₂ l₂) / u f₁ l₁ by field_simp [huf1l1_ne]; ring,
      V.valuation.map_div, div_lt_one₀ hUp]
    exact hDup_sum_le.trans_lt hU1_gt_H
  -- Deduce (17): v₂ / v₁ → -1, g₂ / g₁ → 1, s₁ = s₂, j₁ = j₂!
  set s_val := V.valuation (w f₁ - w l₁)
  set j_val := V.valuation (z f₁ - z l₁)
  have hsp : 0 < s_val := (inv_pos.mpr (mul_pos H.ap (pow_pos hHp 2))).trans hv1_lb
  have hv1_ne : w f₁ - w l₁ ≠ 0 := V.valuation.pos_iff.mp hsp
  have hb1_ne : b₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hb1_val.symm)
  have huf2l2_ne : u f₂ l₂ ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq hU2_eq.symm)
  have hv_ratio : (w f₂ - w l₂) / (w f₁ - w l₁) = (b₂ / b₁) * (u f₁ l₁ / u f₂ l₂) ^ 3 := by
    have h1 : D * b₁ = u f₁ l₁ ^ 3 * (w f₁ - w l₁) := by
      dsimp only [b₁]; unfold force; exact mul_div_cancel₀ _ hD_ne
    have h2 : D * b₂ = u f₂ l₂ ^ 3 * (w f₂ - w l₂) := by
      dsimp only [b₂]; unfold force; exact mul_div_cancel₀ _ hD_ne
    field_simp [hv1_ne, hb1_ne, huf2l2_ne]
    apply mul_left_cancel₀ hD_ne
    linear_combination (u f₂ l₂ ^ 3 * (w f₂ - w l₂)) * h1 - (u f₁ l₁ ^ 3 * (w f₁ - w l₁)) * h2
  have hv_lead : V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) < 1 := by
    have hq_inv : V.valuation (u f₁ l₁ / u f₂ l₂ + 1) < 1 := by
      have h := (val_inv_add_one_eq hDup_lead).2
      rw [inv_div] at h; rwa [h]
    have hq3 : V.valuation ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) < 1 := by
      rwa [val_pow3_add_one_eq H.hv hq_inv]
    have hb_rat : V.valuation (b₂ / b₁ - 1) < 1 := by
      rw [show b₂ / b₁ - 1 = ((b₂ - 1) - (b₁ - 1)) / b₁ by field_simp [hb1_ne]; ring,
        V.valuation.map_div, hb1_val, div_one]
      exact V.valuation.map_sub_lt hb2_lt1 hb1_lt1
    rw [hv_ratio, show (b₂ / b₁) * (u f₁ l₁ / u f₂ l₂) ^ 3 + 1 =
      (b₂ / b₁ - 1) * ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) - (b₂ / b₁ - 1) + ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) by ring]
    exact V.valuation.map_add_lt (V.valuation.map_sub_lt
      (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hb_rat.le).trans_lt hq3) hb_rat) hq3
  have hs_eq2 : V.valuation (w f₂ - w l₂) = s_val := by
    have h1 := (val_inv_add_one_eq hv_lead).1
    rw [V.valuation.map_div, div_eq_one_iff_eq hsp.ne'] at h1; exact h1
  have hj_eq2 : V.valuation (z f₂ - z l₂) = j_val := by
    apply mul_left_cancel₀ H.bp.ne'
    rw [← hU1_eq_bj, ← hU2_eq_bj, hU2_eq]
  have hg_eq2 : V.valuation g₂ = V.valuation g₁ := by
    apply mul_left_cancel₀ (mul_pos H.ap H.bp).ne'
    rw [← hU1_4, ← hU2_4, hU2_eq]
  -- Mixed vs Parallel horizontal edges: prove V(w f₁ - w l₂) < s_val ∧ V(w l₁ - w f₂) < s_val!
  have hv_sum_lt : V.valuation ((w f₁ - w l₁) + (w f₂ - w l₂)) < s_val := by
    have h1 := hv_lead
    rw [show (w f₂ - w l₂) / (w f₁ - w l₁) + 1 = ((w f₁ - w l₁) + (w f₂ - w l₂)) / (w f₁ - w l₁) by
      field_simp [hv1_ne]; ring, V.valuation.map_div, div_lt_one₀ hsp] at h1
    exact h1
  have hv_diff_eq : V.valuation ((w f₁ - w l₁) - (w f₂ - w l₂)) = s_val := by
    rw [show (w f₁ - w l₁) - (w f₂ - w l₂) = 2 * (w f₁ - w l₁) - ((w f₁ - w l₁) + (w f₂ - w l₂)) by ring]
    have h2v : V.valuation (2 * (w f₁ - w l₁)) = s_val := by rw [map_mul, hv2, one_mul]
    exact (V.valuation.map_sub_eq_of_lt_left (hv_sum_lt.trans_eq h2v.symm)).trans h2v
  -- Parallel edges P, Q cannot have w-gap < s_val!
  have hno_par_small : ∀ (p q p' q' : I),
      ({p, p'} : Finset I) = {f₁, l₁} → p ≠ p' →
      ({q, q'} : Finset I) = {f₂, l₂} → q ≠ q' →
      ((p = f₁ ∧ q = f₂) ∨ (p = l₁ ∧ q = l₂)) →
      V.valuation (w p - w q) < s_val → False := by
    intro p q p' q' hpp' hne_p hqq' hne_q hpar hsmall
    have hp : p ∈ ({f₁, l₁} : Finset I) := by rw [← hpp']; simp
    have hp' : p' ∈ ({f₁, l₁} : Finset I) := by rw [← hpp']; simp
    have hq : q ∈ ({f₂, l₂} : Finset I) := by rw [← hqq']; simp
    have hq' : q' ∈ ({f₂, l₂} : Finset I) := by rw [← hqq']; simp
    have hwp_p' : V.valuation (w p - w p') = s_val := by
      simp at hp hp'; rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
      · exact (hne_p rfl).elim
      · rfl
      · rw [V.valuation.map_sub_swap]
      · exact (hne_p rfl).elim
    have hwq_q' : V.valuation (w q - w q') = s_val := by
      simp at hq hq'; rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact (hne_q rfl).elim
      · exact hs_eq2
      · rw [V.valuation.map_sub_swap]; exact hs_eq2
      · exact (hne_q rfl).elim
    have hwp'q' : V.valuation (w p' - w q') = s_val := by
      have hdiff_eq : V.valuation ((w p - w p') - (w q - w q')) = s_val := by
        rcases hpar with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
        · have hp'l1 : p' = l₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; exact hp'.resolve_left (hp_eq ▸ hne_p.symm)
          have hq'l2 : q' = l₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq'; exact hq'.resolve_left (hq_eq ▸ hne_q.symm)
          rw [hp_eq, hq_eq, hp'l1, hq'l2]; exact hv_diff_eq
        · have hp'f1 : p' = f₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; exact hp'.resolve_right (hp_eq ▸ hne_p.symm)
          have hq'f2 : q' = f₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq'; exact hq'.resolve_right (hq_eq ▸ hne_q.symm)
          rw [hp_eq, hq_eq, hp'f1, hq'f2,
            show (w l₁ - w f₁) - (w l₂ - w f₂) = -((w f₁ - w l₁) - (w f₂ - w l₂)) by ring,
            V.valuation.map_neg]
          exact hv_diff_eq
      rw [show w p' - w q' = (w p - w q) - ((w p - w p') - (w q - w q')) by ring]
      exact (V.valuation.map_sub_eq_of_lt_right (hsmall.trans_eq hdiff_eq.symm)).trans hdiff_eq
    have hwp'q : V.valuation (w p' - w q) = s_val := by
      rw [show w p' - w q = (w p - w q) - (w p - w p') by ring]
      exact (V.valuation.map_sub_eq_of_lt_right (hsmall.trans_eq hwp_p'.symm)).trans hwp_p'
    have hwpq' : V.valuation (w p - w q') = s_val := by
      rw [show w p - w q' = (w p - w q) + (w q - w q') by ring]
      exact (V.valuation.map_add_eq_of_lt_right (hsmall.trans_eq hwq_q'.symm)).trans hwq_q'
    have hu_of_ws (x y : I) (hx : x ∈ ({f₁, l₁} : Finset I)) (hy : y ∈ ({f₂, l₂} : Finset I))
        (hws : V.valuation (w x - w y) = s_val) : V.valuation (u x y) < H_val := by
      have hxy : x ≠ y := by
        simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact G.f1f2
        · exact G.f1l2
        · exact G.l1f2
        · exact G.l1l2
      have hm := Cancellation.metric H.E V hxy
      rw [G.hz12 x (hmem_c1 hx) y (hmem_c2 hy), hws] at hm
      apply (pow_lt_pow_iff_left₀ zero_le hHp.le (by decide : 2 ≠ 0)).mp
      apply lt_of_mul_lt_mul_right _ (mul_pos H.ap hsp).le
      rw [← mul_assoc, hm]
      calc (1 : V.ValueGroup) = H_val ^ 2 * (a * (a * H_val ^ 2)⁻¹) := by
            rw [mul_inv, show H_val ^ 2 * (a * (a⁻¹ * (H_val ^ 2)⁻¹)) =
              (H_val ^ 2 * (H_val ^ 2)⁻¹) * (a * a⁻¹) by simp only [mul_assoc, mul_left_comm, mul_comm],
              mul_inv_cancel₀ (pow_pos hHp 2).ne', mul_inv_cancel₀ H.ap.ne', mul_one]
        _ < H_val ^ 2 * (a * s_val) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv1_lb H.ap) (pow_pos hHp 2)
        _ = H_val ^ 2 * (a * s_val) := rfl
    have hup'q'_lt : V.valuation (u p' q') < H_val := hu_of_ws p' q' hp' hq' hwp'q'
    have hup'q_lt : V.valuation (u p' q) < H_val := hu_of_ws p' q hp' hq hwp'q
    have hupq'_lt : V.valuation (u p q') < H_val := hu_of_ws p q' hp hq' hwpq'
    by_cases hH_gt1 : 1 < H_val
    · have ⟨hmatch, _, _⟩ := hdiv_matching hH_gt1
      rcases hpar with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
      · have hp'l1 : p' = l₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; exact hp'.resolve_left (hp_eq ▸ hne_p.symm)
        have hq'l2 : q' = l₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq'; exact hq'.resolve_left (hq_eq ▸ hne_q.symm)
        rw [hp'l1, hq'l2] at hup'q'_lt; rw [hp_eq, hq'l2] at hupq'_lt
        rcases hmatch with ⟨hA, _, _, _⟩ | ⟨_, hQ, _, _⟩
        · exact hupq'_lt.ne hA
        · exact hup'q'_lt.ne hQ
      · have hp'f1 : p' = f₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; exact hp'.resolve_right (hp_eq ▸ hne_p.symm)
        have hq'f2 : q' = f₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq'; exact hq'.resolve_right (hq_eq ▸ hne_q.symm)
        rw [hp'f1, hq'f2] at hup'q'_lt; rw [hp_eq, hq'f2] at hupq'_lt
        rcases hmatch with ⟨_, hB, _, _⟩ | ⟨hP, _, _, _⟩
        · exact hupq'_lt.ne hB
        · exact hup'q'_lt.ne hP
    · have hH1 : H_val = 1 := le_antisymm (le_of_not_gt hH_gt1) hH_ge1
      rw [hH1] at hup'q'_lt hup'q_lt hupq'_lt
      -- Both p' and q' have ALL horizontal edges < 1, so z-equations give opposite signs for g₁ and g₂!
      have hg_sign : ∀ (r r' t1 t2 : I) (hr : r ∈ ({f₁, l₁} : Finset I)) (hr' : r' ∈ ({f₁, l₁} : Finset I))
          (hrr' : r ≠ r') (ht1 : t1 ∈ ({f₂, l₂} : Finset I)) (ht2 : t2 ∈ ({f₂, l₂} : Finset I)) (ht12 : t1 ≠ t2),
          V.valuation (u r t1) < 1 → V.valuation (u r t2) < 1 →
          V.valuation (force u z r r' / D' - 1) < 1 := by
        intro r r' t1 t2 hr hr' hrr' ht1 ht2 ht12 hu1 hu2
        have htot := H.E.left.2 r; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
        have h1 : force u z r f₁ + force u z r l₁ = force u z r r' := by
          simp at hr hr'; rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
          · exact (hrr' rfl).elim
          · simp [force]
          · simp [force]
          · exact (hrr' rfl).elim
        have h2 : force u z r f₂ + force u z r l₂ = force u z r t1 + force u z r t2 := by
          simp at ht1 ht2; rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
          · exact (ht12 rfl).elim
          · rfl
          · ring
          · exact (ht12 rfl).elim
        have hrew : force u z r r' / D' - 1 = (z r - D') / D' -
            (force u z r s₁ / D' + force u z r s₂ / D' + force u z r t1 / D' + force u z r t2 / D') := by
          unfold force at h1 h2 ⊢; field_simp [hD'_ne]; linear_combination htot - h1 - h2
        rw [hrew]
        have hzr : V.valuation (z r - D') < a := by
          rw [show z r - D' = (z r - z s₁) + (z s₁ + z s₂) / 2 by dsimp only [D']; field_simp [h2ne]; ring]
          exact V.valuation.map_add_lt (G.hzC1 r (hmem_c1 hr) s₁ (by simp))
            (by rw [V.valuation.map_div, hv2, div_one]; exact hzS)
        apply V.valuation.map_sub_lt (by rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]; exact hzr)
        refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_) ?_
        · rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
          exact C.left r (hall r).2 s₁ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₁ (by simp) r (hmem_R1 hr)).ge)
        · rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
          exact C.left r (hall r).2 s₂ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₂ (by simp) r (hmem_R1 hr)).ge)
        · rw [V.valuation.map_div, force, map_mul, map_pow, G.hz12 r (hmem_c1 hr) t1 (hmem_c2 ht1),
            hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
          exact pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0)
        · rw [V.valuation.map_div, force, map_mul, map_pow, G.hz12 r (hmem_c1 hr) t2 (hmem_c2 ht2),
            hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
          exact pow_lt_one₀ zero_le hu2 (by decide : 3 ≠ 0)
      have hg_sign2 : ∀ (r r' t1 t2 : I) (hr : r ∈ ({f₂, l₂} : Finset I)) (hr' : r' ∈ ({f₂, l₂} : Finset I))
          (hrr' : r ≠ r') (ht1 : t1 ∈ ({f₁, l₁} : Finset I)) (ht2 : t2 ∈ ({f₁, l₁} : Finset I)) (ht12 : t1 ≠ t2),
          V.valuation (u t1 r) < 1 → V.valuation (u t2 r) < 1 →
          V.valuation (force u z r r' / D' + 1) < 1 := by
        intro r r' t1 t2 hr hr' hrr' ht1 ht2 ht12 hu1 hu2
        have htot := H.E.left.2 r; rw [G.sum_univ] at htot; simp only [m_one_eq, one_mul] at htot
        have h1 : force u z r f₂ + force u z r l₂ = force u z r r' := by
          simp at hr hr'; rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
          · exact (hrr' rfl).elim
          · simp [force]
          · simp [force]
          · exact (hrr' rfl).elim
        have h2 : force u z r f₁ + force u z r l₁ = force u z r t1 + force u z r t2 := by
          simp at ht1 ht2; rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
          · exact (ht12 rfl).elim
          · rfl
          · ring
          · exact (ht12 rfl).elim
        have hrew : force u z r r' / D' + 1 = (z r + D') / D' -
            (force u z r s₁ / D' + force u z r s₂ / D' + force u z r t1 / D' + force u z r t2 / D') := by
          unfold force at h1 h2 ⊢; field_simp [hD'_ne]; linear_combination htot - h1 - h2
        rw [hrew]
        have hzr : V.valuation (z r + D') < a := by
          rw [show z r + D' = (z r - z s₂) + (z s₁ + z s₂) / 2 by dsimp only [D']; field_simp [h2ne]; ring]
          exact V.valuation.map_add_lt (G.hzC2 r (hmem_c2 hr) s₂ (by simp))
            (by rw [V.valuation.map_div, hv2, div_one]; exact hzS)
        apply V.valuation.map_sub_lt (by rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]; exact hzr)
        refine V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_) ?_
        · rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
          exact C.left r (hall r).2 s₁ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₁ (by simp) r (hmem_R2 hr)).ge)
        · rw [V.valuation.map_div, hD'_val, div_lt_one₀ H.ap]
          exact C.left r (hall r).2 s₂ (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s₂ (by simp) r (hmem_R2 hr)).ge)
        · rw [V.valuation.map_div, force, map_mul, map_pow, H.E.symm r t1, V.valuation.map_sub_swap,
            G.hz12 t1 (hmem_c1 ht1) r (hmem_c2 hr), hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
          exact pow_lt_one₀ zero_le hu1 (by decide : 3 ≠ 0)
        · rw [V.valuation.map_div, force, map_mul, map_pow, H.E.symm r t2, V.valuation.map_sub_swap,
            G.hz12 t2 (hmem_c1 ht2) r (hmem_c2 hr), hD'_val, mul_div_cancel_right₀ _ H.ap.ne']
          exact pow_lt_one₀ zero_le hu2 (by decide : 3 ≠ 0)
      have h1 := hg_sign p' p q q' hp' hp hne_p.symm hq hq' hne_q hup'q_lt hup'q'_lt
      have h2 := hg_sign2 q' q p p' hq' hq hne_q.symm hp hp' hne_p hupq'_lt hup'q'_lt
      -- But g₂ / g₁ → 1! Compute g₁ + g₂ < 1 from h1 and h2, contradicting g₂ / g₁ → 1!
      have hg_rat : g₂ / g₁ = (u f₂ l₂ / u f₁ l₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) := by
        have hg1_ne : g₁ ≠ 0 := fun e => by rw [e, mul_zero, zero_mul] at hid16_1a; exact pow_ne_zero 4 huf1l1_ne hid16_1a.symm
        have hv2_ne : w f₂ - w l₂ ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq hs_eq2.symm)
        field_simp [hg1_ne, huf1l1_ne, hv2_ne]
        apply mul_left_cancel₀ hD'_ne
        linear_combination u f₁ l₁ * hid16_2b - u f₂ l₂ * hid16_1b
      have hg_lead : V.valuation (g₂ / g₁ - 1) < 1 := by
        have hv_inv : V.valuation ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) < 1 := by
          have := (val_inv_add_one_eq hv_lead).2; rw [inv_div] at this; rwa [this]
        rw [hg_rat, show (u f₂ l₂ / u f₁ l₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) - 1 =
          (u f₂ l₂ / u f₁ l₁ + 1) * ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) -
          (u f₂ l₂ / u f₁ l₁ + 1) - ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) by ring]
        exact V.valuation.map_sub_lt (V.valuation.map_sub_lt
          (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hDup_lead.le).trans_lt hv_inv) hDup_lead) hv_inv
      have hsum_g_lt : V.valuation (g₁ + g₂) < 1 ∧ V.valuation g₁ = 1 := by
        rcases hpar with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
        · have hp'l1 : p' = l₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; exact hp'.resolve_left (hp_eq ▸ hne_p.symm)
          have hq'l2 : q' = l₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq'; exact hq'.resolve_left (hq_eq ▸ hne_q.symm)
          rw [hp_eq, hp'l1] at h1; rw [hq_eq, hq'l2] at h2
          have h1' : V.valuation (-g₁ - 1) < 1 := by
            have : force u z l₁ f₁ / D' = -g₁ := by dsimp only [g₁]; unfold force; rw [H.E.symm l₁ f₁]; ring
            rwa [this] at h1
          have h2' : V.valuation (-g₂ + 1) < 1 := by
            have : force u z l₂ f₂ / D' = -g₂ := by dsimp only [g₂]; unfold force; rw [H.E.symm l₂ f₂]; ring
            rwa [this] at h2
          refine ⟨?_, ?_⟩
          · rw [show g₁ + g₂ = -((-g₁ - 1) + (-g₂ + 1)) by ring, V.valuation.map_neg]
            exact V.valuation.map_add_lt h1' h2'
          · rw [show g₁ = -((-g₁ - 1) + 1) by ring, V.valuation.map_neg,
              V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using h1'), map_one]
        · have hp'f1 : p' = f₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; exact hp'.resolve_right (hp_eq ▸ hne_p.symm)
          have hq'f2 : q' = f₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq'; exact hq'.resolve_right (hq_eq ▸ hne_q.symm)
          rw [hp_eq, hp'f1] at h1; rw [hq_eq, hq'f2] at h2
          refine ⟨?_, ?_⟩
          · rw [show g₁ + g₂ = (g₁ - 1) + (g₂ + 1) by ring]
            exact V.valuation.map_add_lt h1 h2
          · rw [show g₁ = (g₁ - 1) + 1 by ring,
              V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using h1), map_one]
      have hbad : V.valuation ((2 : K)) < 1 := by
        have hrew : (2 : K) = (g₁ + g₂) / g₁ - (g₂ / g₁ - 1) := by
          have hg1_ne : g₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hsum_g_lt.2.symm)
          field_simp [hg1_ne]; ring
        rw [hrew]
        exact V.valuation.map_sub_lt (by rw [V.valuation.map_div, hsum_g_lt.2, div_one]; exact hsum_g_lt.1) hg_lead
      exact (lt_irrefl (1 : V.ValueGroup)) (hv2 ▸ hbad)
  have hwP_ge : s_val ≤ V.valuation (w f₁ - w f₂) :=
    le_of_not_gt fun h => hno_par_small f₁ f₂ l₁ l₂ rfl G.f1l1 rfl G.f2l2 (.inl ⟨rfl, rfl⟩) h
  have hwQ_ge : s_val ≤ V.valuation (w l₁ - w l₂) :=
    le_of_not_gt fun h => hno_par_small l₁ l₂ f₁ f₂ (Finset.pair_comm _ _) G.f1l1.symm
      (Finset.pair_comm _ _) G.f2l2.symm (.inr ⟨rfl, rfl⟩) h
  -- Both mixed edges have w-gap < s_val!
  have hmixed_small : V.valuation (w f₁ - w l₂) < s_val ∧ V.valuation (w l₁ - w f₂) < s_val := by
    have hdiff : (w f₁ - w l₂) - (w l₁ - w f₂) = (w f₁ - w l₁) + (w f₂ - w l₂) := by ring
    suffices h1 : V.valuation (w f₁ - w l₂) < s_val ∨ V.valuation (w l₁ - w f₂) < s_val by
      rcases h1 with hA | hB
      · exact ⟨hA, by rw [show w l₁ - w f₂ = (w f₁ - w l₂) - ((w f₁ - w l₁) + (w f₂ - w l₂)) by ring]
                      exact V.valuation.map_sub_lt hA hv_sum_lt⟩
      · exact ⟨by rw [show w f₁ - w l₂ = (w l₁ - w f₂) + ((w f₁ - w l₁) + (w f₂ - w l₂)) by ring]
                  exact V.valuation.map_add_lt hB hv_sum_lt, hB⟩
    by_contra! hge
    -- All 4 horizontal edges have w-gap ≥ s_val > (a * H_val^2)⁻¹, hence ALL 4 have V(u) < H_val!
    have hu_ltH (x y : I) (hx : x ∈ ({f₁, l₁} : Finset I)) (hy : y ∈ ({f₂, l₂} : Finset I))
        (hws : s_val ≤ V.valuation (w x - w y)) : V.valuation (u x y) < H_val := by
      have hxy : x ≠ y := by
        simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact G.f1f2
        · exact G.f1l2
        · exact G.l1f2
        · exact G.l1l2
      have hm := Cancellation.metric H.E V hxy
      rw [G.hz12 x (hmem_c1 hx) y (hmem_c2 hy)] at hm
      apply (pow_lt_pow_iff_left₀ zero_le hHp.le (by decide : 2 ≠ 0)).mp
      apply lt_of_mul_lt_mul_right _ (mul_pos H.ap (hsp.trans_le hws)).le
      rw [← mul_assoc, hm]
      calc (1 : V.ValueGroup) = H_val ^ 2 * (a * (a * H_val ^ 2)⁻¹) := by
            rw [mul_inv, show H_val ^ 2 * (a * (a⁻¹ * (H_val ^ 2)⁻¹)) =
              (H_val ^ 2 * (H_val ^ 2)⁻¹) * (a * a⁻¹) by ac_rfl,
              mul_inv_cancel₀ (pow_pos hHp 2).ne', mul_inv_cancel₀ H.ap.ne', mul_one]
        _ < H_val ^ 2 * (a * s_val) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv1_lb H.ap) (pow_pos hHp 2)
        _ ≤ H_val ^ 2 * (a * V.valuation (w x - w y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hws zero_le) zero_le
    have hP_lt := hu_ltH f₁ f₂ (by simp) (by simp) hwP_ge
    have hQ_lt := hu_ltH l₁ l₂ (by simp) (by simp) hwQ_ge
    have hA_lt := hu_ltH f₁ l₂ (by simp) (by simp) hge.1
    have hB_lt := hu_ltH l₁ f₂ (by simp) (by simp) hge.2
    by_cases hH_gt1 : 1 < H_val
    · have ⟨hmatch, _, _⟩ := hdiv_matching hH_gt1
      rcases hmatch with ⟨hA, _, _, _⟩ | ⟨hP, _, _, _⟩
      · exact hA_lt.ne hA
      · exact hP_lt.ne hP
    · have hH1 : H_val = 1 := le_antisymm (le_of_not_gt hH_gt1) hH_ge1
      rw [hH1] at hP_lt hQ_lt hA_lt hB_lt
      -- Sum of f₁ and l₁'s z-equations gives V(z f₁ + z l₁) < a, contradicting z f₁ + z l₁ ≈ 2 z s₁!
      have htot1 := H.E.left.2 f₁; rw [G.sum_univ] at htot1; simp only [m_one_eq, one_mul, H.E.diag] at htot1
      have htot2 := H.E.left.2 l₁; rw [G.sum_univ] at htot2; simp only [m_one_eq, one_mul, H.E.diag] at htot2
      have hsum : z f₁ + z l₁ = (force u z f₁ s₁ + force u z f₁ s₂ + force u z l₁ s₁ + force u z l₁ s₂) +
          (force u z f₁ f₂ + force u z f₁ l₂ + force u z l₁ f₂ + force u z l₁ l₂) := by
        unfold force; rw [H.E.symm l₁ f₁] at htot2; linear_combination -(htot1 + htot2)
      have hlt_a : V.valuation (z f₁ + z l₁) < a := by
        rw [hsum]
        have hfs (x : I) (hx : x ∈ ({f₁, l₁} : Finset I)) (s : I) (hs : s ∈ ({s₁, s₂} : Finset I)) :
            V.valuation (force u z x s) < a :=
          C.left x (hall x).2 s (by rw [V.valuation.map_sub_swap]; exact (G.hwSR s hs x (hmem_R1 hx)).ge)
        have hfh (x y : I) (hx : x ∈ ({f₁, l₁} : Finset I)) (hy : y ∈ ({f₂, l₂} : Finset I))
            (hu : V.valuation (u x y) < 1) : V.valuation (force u z x y) < a := by
          rw [force, map_mul, map_pow, G.hz12 x (hmem_c1 hx) y (hmem_c2 hy)]
          exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le hu (by decide : 3 ≠ 0))
        exact V.valuation.map_add_lt
          (V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
            (hfs f₁ (by simp) s₁ (by simp)) (hfs f₁ (by simp) s₂ (by simp)))
            (hfs l₁ (by simp) s₁ (by simp))) (hfs l₁ (by simp) s₂ (by simp)))
          (V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
            (hfh f₁ f₂ (by simp) (by simp) hP_lt) (hfh f₁ l₂ (by simp) (by simp) hA_lt))
            (hfh l₁ f₂ (by simp) (by simp) hB_lt)) (hfh l₁ l₂ (by simp) (by simp) hQ_lt))
      have h2z : V.valuation (2 * z f₁) = a := by rw [map_mul, hv2, one_mul, (hall f₁).1]
      have hbad : V.valuation (2 * z f₁) < a := by
        rw [show 2 * z f₁ = (z f₁ + z l₁) + (z f₁ - z l₁) by ring]
        exact V.valuation.map_add_lt hlt_a (G.hzC1 f₁ (by simp) l₁ (by simp))
      exact hbad.ne h2z
  -- Consequences of hmixed_small: w f₁ - w f₂ = v₁ + o(s), w l₁ - w l₂ = -v₁ + o(s), P^2 / Q^2 → -1!
  have hwP_lead : V.valuation ((w f₁ - w f₂) / (w f₁ - w l₁) - 1) < 1 := by
    rw [show (w f₁ - w f₂) / (w f₁ - w l₁) - 1 = ((w f₁ - w l₂) - ((w f₁ - w l₁) + (w f₂ - w l₂))) / (w f₁ - w l₁) by
      field_simp [hv1_ne]; ring, V.valuation.map_div, div_lt_one₀ hsp]
    exact V.valuation.map_sub_lt hmixed_small.1 hv_sum_lt
  have hwQ_lead : V.valuation ((w l₁ - w l₂) / (w f₁ - w l₁) + 1) < 1 := by
    rw [show (w l₁ - w l₂) / (w f₁ - w l₁) + 1 = ((w l₁ - w f₂) + ((w f₁ - w l₁) + (w f₂ - w l₂))) / (w f₁ - w l₁) by
      field_simp [hv1_ne]; ring, V.valuation.map_div, div_lt_one₀ hsp]
    exact V.valuation.map_add_lt hmixed_small.2 hv_sum_lt
  have hwP_eq : V.valuation (w f₁ - w f₂) = s_val := by
    have h1 : V.valuation ((w f₁ - w f₂) / (w f₁ - w l₁)) = 1 := by
      rw [show (w f₁ - w f₂) / (w f₁ - w l₁) = ((w f₁ - w f₂) / (w f₁ - w l₁) - 1) + 1 by ring,
        V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hwP_lead), map_one]
    rw [V.valuation.map_div, div_eq_one_iff_eq hsp.ne'] at h1; exact h1
  have hwQ_eq : V.valuation (w l₁ - w l₂) = s_val := by
    have h1 := (val_inv_add_one_eq hwQ_lead).1
    rw [V.valuation.map_div, div_eq_one_iff_eq hsp.ne'] at h1; exact h1
  set K_val := V.valuation (u f₁ f₂)
  have hK2as : K_val ^ 2 * (a * s_val) = 1 := by
    have hm := Cancellation.metric H.E V G.f1f2
    rw [G.hz12 f₁ (by simp) f₂ (by simp), hwP_eq, mul_assoc] at hm; exact hm
  have hK_eqQ : V.valuation (u l₁ l₂) = K_val := by
    have hm := Cancellation.metric H.E V G.l1l2
    rw [G.hz12 l₁ (by simp) l₂ (by simp), hwQ_eq, mul_assoc] at hm
    have hsq : V.valuation (u l₁ l₂) ^ 2 = K_val ^ 2 :=
      mul_right_cancel₀ (mul_pos H.ap hsp).ne' (hm.trans hK2as.symm)
    exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp hsq
  have hK_lt_H : K_val < H_val := by
    apply (pow_lt_pow_iff_left₀ zero_le hHp.le (by decide : 2 ≠ 0)).mp
    apply lt_of_mul_lt_mul_right _ (mul_pos H.ap hsp).le
    rw [hK2as]
    calc (1 : V.ValueGroup) = H_val ^ 2 * (a * (a * H_val ^ 2)⁻¹) := by
          rw [mul_inv, show H_val ^ 2 * (a * (a⁻¹ * (H_val ^ 2)⁻¹)) =
            (H_val ^ 2 * (H_val ^ 2)⁻¹) * (a * a⁻¹) by ac_rfl,
            mul_inv_cancel₀ (pow_pos hHp 2).ne', mul_inv_cancel₀ H.ap.ne', mul_one]
      _ < H_val ^ 2 * (a * s_val) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv1_lb H.ap) (pow_pos hHp 2)
  have hK2U_g : K_val ^ 2 * U_dup = V.valuation g₁ := by
    apply mul_right_cancel₀ (mul_pos H.ap H.bp).ne'
    calc K_val ^ 2 * U_dup * (a * b) = K_val ^ 2 * (a * (U_dup ^ 3 * s_val)) * U_dup := by
          rw [hU1_3s]; ac_rfl
      _ = (K_val ^ 2 * (a * s_val)) * U_dup ^ 4 := by
          rw [show K_val ^ 2 * (a * (U_dup ^ 3 * s_val)) * U_dup =
            (K_val ^ 2 * (a * s_val)) * (U_dup ^ 3 * U_dup) by ac_rfl, ← pow_succ]
      _ = U_dup ^ 4 := by rw [hK2as, one_mul]
      _ = V.valuation g₁ * (a * b) := by rw [hU1_4, mul_comm]
  have hja_eq : j_val / a = K_val ^ 2 / U_dup ^ 2 := by
    rw [div_eq_div_iff H.ap.ne' (pow_pos hUp 2).ne']
    apply mul_right_cancel₀ H.bp.ne'
    calc j_val * U_dup ^ 2 * b = (b * j_val) * U_dup ^ 2 := by ac_rfl
      _ = U_dup ^ 3 := by rw [← hU1_eq_bj, ← pow_succ']
      _ = (K_val ^ 2 * (a * s_val)) * U_dup ^ 3 := by rw [hK2as, one_mul]
      _ = K_val ^ 2 * a * (U_dup ^ 3 * s_val) := by ac_rfl
      _ = K_val ^ 2 * a * b := by rw [hU1_3s]
  have hP2_Q2 : Lead V (u f₁ f₂ ^ 2 / u l₁ l₂ ^ 2) (-1 : ℂ) := by
    have hzP_ne : z f₁ - z f₂ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (G.hz12 f₁ (by simp) f₂ (by simp)).symm)
    have hwP_ne : w f₁ - w f₂ ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq hwP_eq.symm)
    have huQ_ne : u l₁ l₂ ≠ 0 := V.valuation.pos_iff.mp (Cancellation.inverse_pos H.E V G.l1l2)
    have hrat : u f₁ f₂ ^ 2 / u l₁ l₂ ^ 2 =
        ((z l₁ - z l₂) / (z f₁ - z f₂)) * ((w l₁ - w l₂) / (w f₁ - w f₂)) := by
      have h1 := H.E.dist f₁ f₂ G.f1f2
      have h2 := H.E.dist l₁ l₂ G.l1l2
      field_simp [hzP_ne, hwP_ne, huQ_ne]
      linear_combination h1 - h2
    have hz_rat : V.valuation ((z l₁ - z l₂) / (z f₁ - z f₂) - 1) < 1 := by
      rw [show (z l₁ - z l₂) / (z f₁ - z f₂) - 1 = ((z l₁ - z f₁) - (z l₂ - z f₂)) / (z f₁ - z f₂) by
        field_simp [hzP_ne]; ring, V.valuation.map_div, G.hz12 f₁ (by simp) f₂ (by simp), div_lt_one₀ H.ap]
      exact V.valuation.map_sub_lt (G.hzC1 l₁ (by simp) f₁ (by simp)) (G.hzC2 l₂ (by simp) f₂ (by simp))
    have hw_rat : V.valuation ((w l₁ - w l₂) / (w f₁ - w f₂) + 1) < 1 := by
      rw [show (w l₁ - w l₂) / (w f₁ - w f₂) + 1 =
        ((w l₁ - w l₂) / (w f₁ - w l₁) + (w f₁ - w f₂) / (w f₁ - w l₁)) / ((w f₁ - w f₂) / (w f₁ - w l₁)) by
          field_simp [hwP_ne, hv1_ne],
        V.valuation.map_div, V.valuation.map_div, hwP_eq, div_self hsp.ne', div_one]
      rw [show (w l₁ - w l₂) / (w f₁ - w l₁) + (w f₁ - w f₂) / (w f₁ - w l₁) =
        ((w l₁ - w l₂) / (w f₁ - w l₁) + 1) + ((w f₁ - w f₂) / (w f₁ - w l₁) - 1) by ring]
      exact V.valuation.map_add_lt hwQ_lead hwP_lead
    change V.valuation (u f₁ f₂ ^ 2 / u l₁ l₂ ^ 2 - constC (-1 : ℂ)) < 1
    rw [map_neg, map_one, sub_neg_eq_add, hrat,
      show ((z l₁ - z l₂) / (z f₁ - z f₂)) * ((w l₁ - w l₂) / (w f₁ - w f₂)) + 1 =
        ((z l₁ - z l₂) / (z f₁ - z f₂) - 1) * ((w l₁ - w l₂) / (w f₁ - w f₂) + 1) -
        ((z l₁ - z l₂) / (z f₁ - z f₂) - 1) + ((w l₁ - w l₂) / (w f₁ - w f₂) + 1) by ring]
    exact V.valuation.map_add_lt (V.valuation.map_sub_lt
      (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hz_rat.le).trans_lt hw_rat) hz_rat) hw_rat
  have hAB_div : 1 < H_val → V.valuation (u f₁ l₂) = H_val ∧ V.valuation (u l₁ f₂) = H_val ∧
      V.valuation g₁ = H_val ^ 3 := by
    intro hH_gt1
    have ⟨hmatch, hg1, _⟩ := hdiv_matching hH_gt1
    rcases hmatch with ⟨hA, hB, _, _⟩ | ⟨hP, _, _, _⟩
    · exact ⟨hA, hB, hg1⟩
    · exact (hK_lt_H.ne hP).elim
  have hb2_err : V.valuation (b₂ - 1) ≤ max (s_val / b) (max (V.valuation (u f₂ s₂) ^ 3) (H_val / (a * b))) := by
    have hwf2f1 : V.valuation (w f₂ - w f₁) = s_val := by rw [V.valuation.map_sub_swap]; exact hwP_eq
    rwa [hwf2f1] at hb2_err_raw
  have huf1s1_sq : V.valuation (u f₁ s₁) ^ 2 * U_dup = 1 := by
    have hm := Cancellation.metric H.E V G.s1f1.symm
    rw [V.valuation.map_sub_swap (z f₁) (z s₁), V.valuation.map_sub_swap (w f₁) (w s₁),
      G.hwSR s₁ (by simp) f₁ (by simp), ← hz_fl1_eq] at hm
    calc V.valuation (u f₁ s₁) ^ 2 * U_dup = V.valuation (u f₁ s₁) ^ 2 * (b * j_val) := by rw [hU1_eq_bj]
      _ = V.valuation (u f₁ s₁) ^ 2 * j_val * b := by ac_rfl
      _ = 1 := hm
  have huf2s2_sq : V.valuation (u f₂ s₂) ^ 2 * U_dup = 1 := by
    have hm := Cancellation.metric H.E V G.s2f2.symm
    rw [V.valuation.map_sub_swap (z f₂) (z s₂), V.valuation.map_sub_swap (w f₂) (w s₂),
      G.hwSR s₂ (by simp) f₂ (by simp), ← hz_fl2_eq] at hm
    calc V.valuation (u f₂ s₂) ^ 2 * U_dup = V.valuation (u f₂ s₂) ^ 2 * (b * V.valuation (z f₂ - z l₂)) := by
          rw [← hU2_eq, hU2_eq_bj]
      _ = V.valuation (u f₂ s₂) ^ 2 * V.valuation (z f₂ - z l₂) * b := by ac_rfl
      _ = 1 := hm
  -- Bound z s₁ + z s₂ ≤ j_val using total center of mass H.E.left.1!
  have hzS_le_j : V.valuation (z s₁ + z s₂) ≤ j_val := by
    have hcm := H.E.left.1; rw [G.sum_univ] at hcm; simp only [m_one_eq, one_mul] at hcm
    have h3 : (3 : K) * (z s₁ + z s₂) = -((z f₁ - z s₁) + (z l₁ - z s₁) + (z f₂ - z s₂) + (z l₂ - z s₂)) := by
      linear_combination hcm
    have hle : V.valuation ((3 : K) * (z s₁ + z s₂)) ≤ j_val := by
      rw [h3, V.valuation.map_neg]
      have h1 : V.valuation (z f₁ - z s₁) = j_val := by rw [V.valuation.map_sub_swap]; exact hz_fl1_eq.symm
      have h2 : V.valuation (z l₁ - z s₁) ≤ j_val := by
        rw [V.valuation.map_sub_swap, hz_s1l1]; exact (hz_fl1_eq.symm ▸ hz_s1f1_gt).le
      have h3' : V.valuation (z f₂ - z s₂) = j_val := by rw [V.valuation.map_sub_swap, ← hz_fl2_eq]; exact hj_eq2
      have h4 : V.valuation (z l₂ - z s₂) ≤ j_val := by
        rw [V.valuation.map_sub_swap, hz_s2l2]; exact (hj_eq2 ▸ hz_fl2_eq.symm ▸ hz_s2f2_gt).le
      exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le h1.le h2) h3'.le) h4
    rwa [map_mul, hv3, one_mul] at hle
  -- Helper: singleton z-forces on any x ∈ Row R divided by D' are ≤ (a * b)⁻¹ < j_val / a!
  have hj_gt_binv : b⁻¹ < j_val := hz_fl1_eq.symm ▸ hz_s1f1_gt
  have hab_inv_le_ja : (a * b)⁻¹ ≤ j_val / a := by
    rw [mul_inv, div_eq_mul_inv, mul_comm a⁻¹ b⁻¹]
    exact mul_le_mul_of_nonneg_right hj_gt_binv.le zero_le
  have hfz_sing_div : ∀ x ∈ ({f₁, l₁, f₂, l₂} : Finset I), ∀ s ∈ ({s₁, s₂} : Finset I),
      V.valuation (force u z x s / D') ≤ j_val / a := by
    intro x hx s hs
    have hxs : x ≠ s := by
      simp at hx hs; rcases hx with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl
      · exact G.s1f1.symm
      · exact G.s2f1.symm
      · exact G.s1l1.symm
      · exact G.s2l1.symm
      · exact G.s1f2.symm
      · exact G.s2f2.symm
      · exact G.s1l2.symm
      · exact G.s2l2.symm
    have hm := force_z_mul_w V H.E hxs
    rw [V.valuation.map_sub_swap, G.hwSR s hs x hx] at hm
    have hu_le1 : V.valuation (u x s) ≤ 1 := by
      simp at hx hs; rcases hx with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl
      · rw [H.E.symm]; exact hf1.le
      · rw [H.E.symm]; exact hu_s2f1.le
      · rw [H.E.symm]; exact hl1.le
      · rw [H.E.symm]; exact hu_s2l1.le
      · rw [H.E.symm]; exact hu_s1f2.le
      · rw [H.E.symm]; exact hf2.le
      · rw [H.E.symm]; exact hu_s1l2.le
      · rw [H.E.symm]; exact hl2.le
    have hle_ab : V.valuation (force u z x s / D') ≤ (a * b)⁻¹ := by
      rw [V.valuation.map_div, hD'_val, div_le_iff₀ H.ap]
      apply le_of_mul_le_mul_right _ H.bp
      rw [hm, mul_assoc, mul_inv, show a⁻¹ * b⁻¹ * (a * b) = (a⁻¹ * a) * (b⁻¹ * b) by ac_rfl,
        inv_mul_cancel₀ H.ap.ne', inv_mul_cancel₀ H.bp.ne', one_mul]
      exact hu_le1
    exact hle_ab.trans hab_inv_le_ja
  -- z-gap errors from 2 D' are all ≤ j_val!
  have hz_err_c1 : ∀ x ∈ ({f₁, l₁} : Finset I), V.valuation (z x - z s₁) ≤ j_val := fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · rw [V.valuation.map_sub_swap]; exact hz_fl1_eq.symm.le
    · rw [V.valuation.map_sub_swap, hz_s1l1]; exact hj_gt_binv.le
  have hz_err_c2 : ∀ y ∈ ({f₂, l₂} : Finset I), V.valuation (z y - z s₂) ≤ j_val := fun y hy => by
    simp at hy; rcases hy with rfl | rfl
    · rw [V.valuation.map_sub_swap, ← hz_fl2_eq]; exact hj_eq2.le
    · rw [V.valuation.map_sub_swap, hz_s2l2]; exact hj_gt_binv.le
  have hz_gap_err (x : I) (hx : x ∈ ({f₁, l₁} : Finset I)) (y : I) (hy : y ∈ ({f₂, l₂} : Finset I)) :
      V.valuation (((z x - z y) - 2 * D') / D') ≤ j_val / a := by
    rw [show (z x - z y) - 2 * D' = (z x - z s₁) - (z y - z s₂) by rw [h2D'_eq]; ring,
      V.valuation.map_div, hD'_val]
    exact div_le_div_of_nonneg_right (V.valuation.map_sub_le (hz_err_c1 x hx) (hz_err_c2 y hy)) H.ap.le
  -- Eq. (19) line 2: g₁ - g₂ + 2*(P^3 - Q^3) ≤ max 1 (K_val^3) * (j_val / a)!
  have heq19_2 : V.valuation (g₁ - g₂ + 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) ≤ max 1 (K_val ^ 3) * (j_val / a) := by
    have ht1 := H.E.left.2 f₁; rw [G.sum_univ] at ht1; simp only [m_one_eq, one_mul, H.E.diag] at ht1
    have ht2 := H.E.left.2 l₂; rw [G.sum_univ] at ht2; simp only [m_one_eq, one_mul, H.E.diag] at ht2
    have hrew : g₁ - g₂ + 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3) =
        (z f₁ + z l₂) / D' -
        u f₁ f₂ ^ 3 * (((z f₁ - z f₂) - 2 * D') / D') +
        u l₁ l₂ ^ 3 * (((z l₁ - z l₂) - 2 * D') / D') -
        (force u z f₁ s₁ / D' + force u z f₁ s₂ / D' + force u z l₂ s₁ / D' + force u z l₂ s₂ / D') := by
      dsimp only [g₁, g₂]; unfold force
      rw [H.E.symm l₂ f₁, H.E.symm l₂ l₁, H.E.symm l₂ f₂] at ht2
      field_simp [hD'_ne]; linear_combination ht1 + ht2
    rw [hrew]
    have h1M : j_val / a ≤ max 1 (K_val ^ 3) * (j_val / a) :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
    have hK3M : K_val ^ 3 * (j_val / a) ≤ max 1 (K_val ^ 3) * (j_val / a) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
    have hzf1l2 : V.valuation ((z f₁ + z l₂) / D') ≤ j_val / a := by
      rw [show z f₁ + z l₂ = (z f₁ - z s₁) + (z l₂ - z s₂) + (z s₁ + z s₂) by ring,
        V.valuation.map_div, hD'_val]
      exact div_le_div_of_nonneg_right (V.valuation.map_add_le
        (V.valuation.map_add_le (hz_err_c1 f₁ (by simp)) (hz_err_c2 l₂ (by simp))) hzS_le_j) H.ap.le
    refine V.valuation.map_sub_le (V.valuation.map_add_le (V.valuation.map_sub_le
      (hzf1l2.trans h1M) ?_) ?_) ?_
    · rw [map_mul, map_pow]
      exact (mul_le_mul_of_nonneg_left (hz_gap_err f₁ (by simp) f₂ (by simp)) zero_le).trans hK3M
    · rw [map_mul, map_pow, hK_eqQ]
      exact (mul_le_mul_of_nonneg_left (hz_gap_err l₁ (by simp) l₂ (by simp)) zero_le).trans hK3M
    · exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
        ((hfz_sing_div f₁ (by simp) s₁ (by simp)).trans h1M)
        ((hfz_sing_div f₁ (by simp) s₂ (by simp)).trans h1M))
        ((hfz_sing_div l₂ (by simp) s₁ (by simp)).trans h1M))
        ((hfz_sing_div l₂ (by simp) s₂ (by simp)).trans h1M)
  -- f₁ and l₁ z-row equations + Eq. (19) line 3!
  have h1H3_ja : j_val / a ≤ H_val ^ 3 * (j_val / a) :=
    (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ hH_ge1) zero_le)
  have hf1_zrow : V.valuation (g₁ + 2 * u f₁ l₂ ^ 3 + 2 * u f₁ f₂ ^ 3 - 1) ≤ H_val ^ 3 * (j_val / a) := by
    have ht1 := H.E.left.2 f₁; rw [G.sum_univ] at ht1; simp only [m_one_eq, one_mul, H.E.diag] at ht1
    have hrew : g₁ + 2 * u f₁ l₂ ^ 3 + 2 * u f₁ f₂ ^ 3 - 1 =
        (z f₁ - D') / D' - u f₁ l₂ ^ 3 * (((z f₁ - z l₂) - 2 * D') / D') -
        u f₁ f₂ ^ 3 * (((z f₁ - z f₂) - 2 * D') / D') -
        (force u z f₁ s₁ / D' + force u z f₁ s₂ / D') := by
      dsimp only [g₁]; unfold force; field_simp [hD'_ne]; linear_combination ht1
    rw [hrew]
    have hzf1 : V.valuation ((z f₁ - D') / D') ≤ j_val / a := by
      rw [show z f₁ - D' = (z f₁ - z s₁) + (z s₁ + z s₂) / 2 by dsimp only [D']; field_simp [h2ne]; ring,
        V.valuation.map_div, hD'_val]
      exact div_le_div_of_nonneg_right (V.valuation.map_add_le (hz_err_c1 f₁ (by simp))
        (by rw [V.valuation.map_div, hv2, div_one]; exact hzS_le_j)) H.ap.le
    refine V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le
      (hzf1.trans h1H3_ja) ?_) ?_) ?_
    · rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hA_leH 3) (hz_gap_err f₁ (by simp) l₂ (by simp))
    · rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hP_leH 3) (hz_gap_err f₁ (by simp) f₂ (by simp))
    · exact V.valuation.map_add_le ((hfz_sing_div f₁ (by simp) s₁ (by simp)).trans h1H3_ja)
        ((hfz_sing_div f₁ (by simp) s₂ (by simp)).trans h1H3_ja)
  have hl1_zrow : V.valuation (-g₁ + 2 * u l₁ f₂ ^ 3 + 2 * u l₁ l₂ ^ 3 - 1) ≤ H_val ^ 3 * (j_val / a) := by
    have ht2 := H.E.left.2 l₁; rw [G.sum_univ] at ht2; simp only [m_one_eq, one_mul, H.E.diag] at ht2
    have hrew : -g₁ + 2 * u l₁ f₂ ^ 3 + 2 * u l₁ l₂ ^ 3 - 1 =
        (z l₁ - D') / D' - u l₁ f₂ ^ 3 * (((z l₁ - z f₂) - 2 * D') / D') -
        u l₁ l₂ ^ 3 * (((z l₁ - z l₂) - 2 * D') / D') -
        (force u z l₁ s₁ / D' + force u z l₁ s₂ / D') := by
      dsimp only [g₁]; unfold force; rw [H.E.symm l₁ f₁] at ht2
      field_simp [hD'_ne]; linear_combination ht2
    rw [hrew]
    have hzl1 : V.valuation ((z l₁ - D') / D') ≤ j_val / a := by
      rw [show z l₁ - D' = (z l₁ - z s₁) + (z s₁ + z s₂) / 2 by dsimp only [D']; field_simp [h2ne]; ring,
        V.valuation.map_div, hD'_val]
      exact div_le_div_of_nonneg_right (V.valuation.map_add_le (hz_err_c1 l₁ (by simp))
        (by rw [V.valuation.map_div, hv2, div_one]; exact hzS_le_j)) H.ap.le
    refine V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le
      (hzl1.trans h1H3_ja) ?_) ?_) ?_
    · rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hB_leH 3) (hz_gap_err l₁ (by simp) f₂ (by simp))
    · rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hQ_leH 3) (hz_gap_err l₁ (by simp) l₂ (by simp))
    · exact V.valuation.map_add_le ((hfz_sing_div l₁ (by simp) s₁ (by simp)).trans h1H3_ja)
        ((hfz_sing_div l₁ (by simp) s₂ (by simp)).trans h1H3_ja)
  have heq19_3 : V.valuation ((u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) + (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) - 1) ≤
      H_val ^ 3 * (j_val / a) := by
    have h2 : (2 : K) * ((u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) + (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) - 1) =
        (g₁ + 2 * u f₁ l₂ ^ 3 + 2 * u f₁ f₂ ^ 3 - 1) +
        (-g₁ + 2 * u l₁ f₂ ^ 3 + 2 * u l₁ l₂ ^ 3 - 1) := by ring
    have hle : V.valuation ((2 : K) * ((u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) + (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) - 1)) ≤
        H_val ^ 3 * (j_val / a) := by
      rw [h2]; exact V.valuation.map_add_le hf1_zrow hl1_zrow
    rwa [map_mul, hv2, one_mul] at hle
  -- Eq. (21): (z s₁ - z s₂) * (v₁ + v₂) = (A⁻² - B⁻²) + O(M⁻² * (j / a))!
  have heq21 : ∀ M : V.ValueGroup, 0 < M → V.valuation (u f₁ l₂) = M → V.valuation (u l₁ f₂) = M →
      V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2)) ≤
        M⁻¹ ^ 2 * (j_val / a) := by
    intro M hMp hMA hMB
    have hzA_ne : z f₁ - z l₂ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (G.hz12 f₁ (by simp) l₂ (by simp)).symm)
    have hzB_ne : z l₁ - z f₂ ≠ 0 := V.valuation.pos_iff.mp (H.ap.trans_eq (G.hz12 l₁ (by simp) f₂ (by simp)).symm)
    have hA_ne : u f₁ l₂ ≠ 0 := V.valuation.pos_iff.mp (hMp.trans_eq hMA.symm)
    have hB_ne : u l₁ f₂ ≠ 0 := V.valuation.pos_iff.mp (hMp.trans_eq hMB.symm)
    have hwA : w f₁ - w l₂ = (u f₁ l₂)⁻¹ ^ 2 / (z f₁ - z l₂) := by
      have hm := H.E.dist f₁ l₂ G.f1l2; field_simp [hzA_ne, hA_ne]; linear_combination hm
    have hwB : w l₁ - w f₂ = (u l₁ f₂)⁻¹ ^ 2 / (z l₁ - z f₂) := by
      have hm := H.E.dist l₁ f₂ G.l1f2; field_simp [hzB_ne, hB_ne]; linear_combination hm
    have hrew : (z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) =
        -(u f₁ l₂)⁻¹ ^ 2 * (((z f₁ - z l₂) - 2 * D') / (z f₁ - z l₂)) +
        (u l₁ f₂)⁻¹ ^ 2 * (((z l₁ - z f₂) - 2 * D') / (z l₁ - z f₂)) := by
      rw [show (w f₁ - w l₁) + (w f₂ - w l₂) = (w f₁ - w l₂) - (w l₁ - w f₂) by ring,
        hwA, hwB, ← h2D'_eq]
      field_simp [hzA_ne, hzB_ne]; ring
    rw [hrew]
    apply V.valuation.map_add_le
    · rw [map_mul, V.valuation.map_neg, map_pow, map_inv₀, hMA, V.valuation.map_div,
        G.hz12 f₁ (by simp) l₂ (by simp)]
      have h1 : V.valuation ((z f₁ - z l₂) - 2 * D') ≤ j_val := by
        rw [show (z f₁ - z l₂) - 2 * D' = (z f₁ - z s₁) - (z l₂ - z s₂) by rw [h2D'_eq]; ring]
        exact V.valuation.map_sub_le (hz_err_c1 f₁ (by simp)) (hz_err_c2 l₂ (by simp))
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 H.ap.le) zero_le
    · rw [map_mul, map_pow, map_inv₀, hMB, V.valuation.map_div,
        G.hz12 l₁ (by simp) f₂ (by simp)]
      have h1 : V.valuation ((z l₁ - z f₂) - 2 * D') ≤ j_val := by
        rw [show (z l₁ - z f₂) - 2 * D' = (z l₁ - z s₁) - (z f₂ - z s₂) by rw [h2D'_eq]; ring]
        exact V.valuation.map_sub_le (hz_err_c1 l₁ (by simp)) (hz_err_c2 f₂ (by simp))
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 H.ap.le) zero_le
  exact ⟨⟨G, H, hc, strict, C, hall, hl1, hf1, hl2, hf2, hL_s12, hL_s1l1, hL_s2l2,
    H_val, rfl, hH_ge1, hH_lt_ab, U_dup, rfl, hU2_eq, hU1_gt_H,
    s_val, rfl, hs_eq2, j_val, rfl, hj_eq2, K_val, rfl, hK_eqQ, hK_lt_H, hP2_Q2,
    hU1_eq_bj, hU1_3s, hK2as, hU1_4, hK2U_g, hg1_le, hj_gt_binv, G.hzC1 f₁ (by simp) l₁ (by simp),
    hja_eq, hDup_lead, hv_lead, hg_eq2, hb1_err, hb2_err, huf1s1_sq, huf2s2_sq,
    heq19_2, hf1_zrow, by rw [neg_div]; exact hl1_zrow, heq19_3, heq21, henergy, hAB_div⟩⟩

private def build_linked_ctx (G : RepeatedRowData V z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (C : Cells 1 V u z w a b) (hall : AllSix V z w a b)
    (hl1 : V.valuation (u s₁ l₁) = 1) (hf1 : V.valuation (u s₁ f₁) < 1)
    (hl2 : V.valuation (u s₂ l₂) = 1) (hf2 : V.valuation (u s₂ f₂) < 1)
    (hL_s1l1 : Lead V (u s₁ l₁ ^ 3) (2 / 3 : ℂ))
    (hL_s2l2 : Lead V (u s₂ l₂ ^ 3) (2 / 3 : ℂ)) :
    LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂ :=
  (build_linked_ctx_nonempty G H hc strict C hall hl1 hf1 hl2 hf2 hL_s1l1 hL_s2l2).some

/-! ### Part 4: Killing all three regimes (`H = 1`, `H > 1 ∧ K ≥ 1`, `H > 1 ∧ K < 1`) -/

/-- Shared energy contradiction: if duplicate energy `u f₁ l₁ + u f₂ l₂`, parallel edges `P, Q`,
and mixed energy `u f₁ l₂ + u l₁ f₂` have complex limit with norm `≤ 2`, then `c ≤ 5 < 33/4 < c`. -/
private lemma energy_contradiction (ctx : LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (hDup_lt : V.valuation (u f₁ l₁ + u f₂ l₂) < 1)
    (hK_lt : ctx.K_val < 1)
    {uM : ℂ} (hLM : Lead V (u f₁ l₂ + u l₁ f₂) uM) (huM : ‖uM‖ ≤ 2) : False := by
  obtain ⟨uS, huS_c, hLS⟩ := ctx.hL_s12.root3
  obtain ⟨uL1, huL1_c, hLL1⟩ := ctx.hL_s1l1.root3
  obtain ⟨uL2, huL2_c, hLL2⟩ := ctx.hL_s2l2.root3
  have h1 : ‖uS‖ ≤ 1 := norm_le_one_of_cube huS_c (by norm_num)
  have h2 : ‖uL1‖ ≤ 1 := norm_le_one_of_cube huL1_c (by norm_num)
  have h3 : ‖uL2‖ ≤ 1 := norm_le_one_of_cube huL2_c (by norm_num)
  have hPQ_lt : V.valuation (u f₁ f₂ + u l₁ l₂) < 1 :=
    V.valuation.map_add_lt (ctx.hK_eqP.trans_lt hK_lt) (ctx.hK_eqQ.trans_lt hK_lt)
  have hLtot : Lead V (constC (c : ℂ)) (uS + uL1 + uL2 + uM) := by
    have hL0 : Lead V ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) +
        (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂)) (uS + uL1 + uL2 + uM) := by
      simpa only [add_zero] using (((hLS.add hLL1).add hLL2).add (Lead.zero hDup_lt)).add hLM |>.add (Lead.zero hPQ_lt)
    exact hL0.transfer ctx.henergy
  have heq_c : (c : ℂ) = uS + uL1 + uL2 + uM := Lead.unique (Lead.exact_value V (c : ℂ)) hLtot ctx.H.hv
  have hc_le : c ≤ 5 := by
    have hn := congrArg norm heq_c
    rw [Complex.norm_real, Real.norm_of_nonneg ctx.hc.le] at hn
    rw [hn]
    calc ‖uS + uL1 + uL2 + uM‖ ≤ ‖uS + uL1 + uL2‖ + ‖uM‖ := norm_add_le _ _
      _ ≤ (‖uS + uL1‖ + ‖uL2‖) + ‖uM‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖uS‖ + ‖uL1‖) + ‖uL2‖) + ‖uM‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ 5 := by linarith
  have hc_gt := equal_c_gt ctx.hc ctx.strict
  linarith

/-- Case A (`H_val = 1`): bounded horizontal scale in the repeated row. -/
private lemma case_bounded_H (ctx : LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (hH1 : ctx.H_val = 1) : False := by
  have hK_lt1 : ctx.K_val < 1 := hH1 ▸ ctx.hK_lt_H
  have hU_gt1 : 1 < ctx.U_dup := hH1 ▸ ctx.hU_gt_H
  have hUp : 0 < ctx.U_dup := zero_lt_one.trans hU_gt1
  set D : K := w f₁
  set D' : K := (z s₁ - z s₂) / 2
  set b₁ : K := force u w f₁ l₁ / D
  set b₂ : K := force u w f₂ l₂ / D
  set g₁ : K := force u z f₁ l₁ / D'
  set g₂ : K := force u z f₂ l₂ / D'
  have hD_val : V.valuation D = b := (ctx.hall f₁).2
  have hD_ne : D ≠ 0 := V.valuation.pos_iff.mp (ctx.H.bp.trans_eq hD_val.symm)
  have hD'_val : V.valuation D' = a := by
    dsimp only [D']; rw [V.valuation.map_div, ctx.G.hz12 s₁ (by simp) s₂ (by simp), val_two ctx.H.hv, div_one]
  have hD'_ne : D' ≠ 0 := V.valuation.pos_iff.mp (ctx.H.ap.trans_eq hD'_val.symm)
  have hU1_ne : u f₁ l₁ ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq ctx.hU_eq1.symm)
  have hU2_ne : u f₂ l₂ ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq ctx.hU_eq2.symm)
  have hsp : 0 < ctx.s_val := pos_of_mul_pos_right (ctx.H.bp.trans_eq ctx.hU3s.symm) zero_le
  have hv1_ne : w f₁ - w l₁ ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq ctx.hs_eq1.symm)
  have hv2_ne : w f₂ - w l₂ ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq ctx.hs_eq2.symm)
  -- Error bounds: V(b_i - 1) < U_dup⁻¹, j_val / a < U_dup⁻¹!
  have hs_div_b : ctx.s_val / b < ctx.U_dup⁻¹ := by
    rw [div_lt_iff₀ ctx.H.bp]
    calc ctx.s_val < ctx.U_dup ^ 2 * ctx.s_val :=
          (lt_mul_iff_one_lt_left hsp).mpr (one_lt_pow₀ hU_gt1 (by decide : 2 ≠ 0))
      _ = ctx.U_dup⁻¹ * (ctx.U_dup ^ 3 * ctx.s_val) := by
          rw [← mul_assoc, show ctx.U_dup ^ 3 = ctx.U_dup * ctx.U_dup ^ 2 from by rw [pow_succ', mul_comm],
            ← mul_assoc, inv_mul_cancel₀ hUp.ne', one_mul]
      _ = ctx.U_dup⁻¹ * b := by rw [ctx.hU3s]
  have hufs1_lt : V.valuation (u f₁ s₁) ^ 3 < ctx.U_dup⁻¹ := by
    apply (pow_lt_pow_iff_left₀ zero_le (inv_pos.mpr hUp).le (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, inv_pow]
    have h6 : V.valuation (u f₁ s₁) ^ (3 * 2) = (ctx.U_dup ^ 3)⁻¹ := by
      apply mul_right_cancel₀ (pow_pos hUp 3).ne'
      rw [inv_mul_cancel₀ (pow_pos hUp 3).ne', show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul, ← mul_pow,
        ctx.huf1s1_sq, one_pow]
    rw [h6, inv_lt_inv₀ (pow_pos hUp 3) (pow_pos hUp 2)]
    calc ctx.U_dup ^ 2 = ctx.U_dup ^ 2 * 1 := (mul_one _).symm
      _ < ctx.U_dup ^ 2 * ctx.U_dup := mul_lt_mul_of_pos_left hU_gt1 (pow_pos hUp 2)
      _ = ctx.U_dup ^ 3 := (pow_succ ctx.U_dup 2).symm
  have hufs2_lt : V.valuation (u f₂ s₂) ^ 3 < ctx.U_dup⁻¹ := by
    apply (pow_lt_pow_iff_left₀ zero_le (inv_pos.mpr hUp).le (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, inv_pow]
    have h6 : V.valuation (u f₂ s₂) ^ (3 * 2) = (ctx.U_dup ^ 3)⁻¹ := by
      apply mul_right_cancel₀ (pow_pos hUp 3).ne'
      rw [inv_mul_cancel₀ (pow_pos hUp 3).ne', show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul, ← mul_pow,
        ctx.huf2s2_sq, one_pow]
    rw [h6, inv_lt_inv₀ (pow_pos hUp 3) (pow_pos hUp 2)]
    calc ctx.U_dup ^ 2 = ctx.U_dup ^ 2 * 1 := (mul_one _).symm
      _ < ctx.U_dup ^ 2 * ctx.U_dup := mul_lt_mul_of_pos_left hU_gt1 (pow_pos hUp 2)
      _ = ctx.U_dup ^ 3 := (pow_succ ctx.U_dup 2).symm
  have hab_lt : ctx.H_val / (a * b) < ctx.U_dup⁻¹ := by
    rw [hH1, one_div]
    have h1 : (a * b)⁻¹ = ctx.K_val ^ 2 / ctx.U_dup ^ 3 := by
      rw [eq_div_iff (pow_pos hUp 3).ne']
      apply mul_left_cancel₀ (mul_pos ctx.H.ap ctx.H.bp).ne'
      rw [← mul_assoc, mul_inv_cancel₀ (mul_pos ctx.H.ap ctx.H.bp).ne', one_mul]
      calc ctx.U_dup ^ 3 = ctx.K_val ^ 2 * (a * ctx.s_val) * ctx.U_dup ^ 3 := by rw [ctx.hK2as, one_mul]
        _ = (a * (ctx.U_dup ^ 3 * ctx.s_val)) * ctx.K_val ^ 2 := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = a * b * ctx.K_val ^ 2 := by rw [ctx.hU3s]
    rw [h1, div_lt_iff₀ (pow_pos hUp 3),
      show ctx.U_dup⁻¹ * ctx.U_dup ^ 3 = ctx.U_dup ^ 2 by
        rw [show ctx.U_dup ^ 3 = ctx.U_dup * ctx.U_dup ^ 2 from by rw [pow_succ', mul_comm],
          ← mul_assoc, inv_mul_cancel₀ hUp.ne', one_mul]]
    exact (pow_lt_one₀ zero_le hK_lt1 (by decide : 2 ≠ 0)).trans (one_lt_pow₀ hU_gt1 (by decide : 2 ≠ 0))
  have hb1_lt : V.valuation (b₁ - 1) < ctx.U_dup⁻¹ := ctx.hb1_err.trans_lt (max_lt hufs1_lt hab_lt)
  have hb2_lt : V.valuation (b₂ - 1) < ctx.U_dup⁻¹ := ctx.hb2_err.trans_lt (max_lt hs_div_b (max_lt hufs2_lt hab_lt))
  have hb1_val : V.valuation b₁ = 1 := by
    have hlt1 := hb1_lt.trans (inv_lt_one_of_one_lt₀ hU_gt1)
    rw [show b₁ = (b₁ - 1) + 1 by ring, V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hlt1), map_one]
  have hb1_ne : b₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hb1_val.symm)
  have hbrat_lt : V.valuation (b₂ / b₁ - 1) < ctx.U_dup⁻¹ := by
    rw [show b₂ / b₁ - 1 = ((b₂ - 1) - (b₁ - 1)) / b₁ by field_simp [hb1_ne]; ring,
      V.valuation.map_div, hb1_val, div_one]
    exact V.valuation.map_sub_lt hb2_lt hb1_lt
  have hja_lt : ctx.j_val / a < ctx.U_dup⁻¹ := by
    rw [ctx.hja_eq, div_lt_iff₀ (pow_pos hUp 2),
      show ctx.U_dup⁻¹ * ctx.U_dup ^ 2 = ctx.U_dup by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hUp.ne', one_mul]]
    exact (pow_lt_one₀ zero_le hK_lt1 (by decide : 2 ≠ 0)).trans hU_gt1
  have hg1_le1 : V.valuation g₁ ≤ 1 := by
    have h := ctx.hg_le_H3; rw [hH1, one_pow] at h; exact h
  have hf1_lt1 : V.valuation (g₁ + 2 * u f₁ l₂ ^ 3 - 1) < 1 := by
    rw [show g₁ + 2 * u f₁ l₂ ^ 3 - 1 = (g₁ + 2 * u f₁ l₂ ^ 3 + 2 * u f₁ f₂ ^ 3 - 1) - 2 * u f₁ f₂ ^ 3 by ring]
    apply V.valuation.map_sub_lt
    · exact ctx.hf1_zrow.trans_lt (by rw [hH1, one_pow, one_mul]; exact hja_lt.trans (inv_lt_one_of_one_lt₀ hU_gt1))
    · rw [map_mul, val_two ctx.H.hv, one_mul, map_pow, ctx.hK_eqP]
      exact pow_lt_one₀ zero_le hK_lt1 (by decide : 3 ≠ 0)
  have hl1_lt1 : V.valuation (-g₁ + 2 * u l₁ f₂ ^ 3 - 1) < 1 := by
    rw [show -g₁ + 2 * u l₁ f₂ ^ 3 - 1 = (-g₁ + 2 * u l₁ f₂ ^ 3 + 2 * u l₁ l₂ ^ 3 - 1) - 2 * u l₁ l₂ ^ 3 by ring]
    apply V.valuation.map_sub_lt
    · dsimp only [g₁, D']; rw [← neg_div]
      exact ctx.hl1_zrow.trans_lt (by rw [hH1, one_pow, one_mul]; exact hja_lt.trans (inv_lt_one_of_one_lt₀ hU_gt1))
    · rw [map_mul, val_two ctx.H.hv, one_mul, map_pow, ctx.hK_eqQ]
      exact pow_lt_one₀ zero_le hK_lt1 (by decide : 3 ≠ 0)
  have hAB3_lt1 : V.valuation (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) < 1 := by
    have h2 : (2 : K) * (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) =
        (g₁ + 2 * u f₁ l₂ ^ 3 - 1) + (-g₁ + 2 * u l₁ f₂ ^ 3 - 1) := by ring
    have hlt2 : V.valuation ((2 : K) * (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1)) < 1 := by
      rw [h2]; exact V.valuation.map_add_lt hf1_lt1 hl1_lt1
    rwa [map_mul, val_two ctx.H.hv, one_mul] at hlt2
  by_cases hg1_eq1 : V.valuation g₁ = 1
  · -- Subcase A1: V(g₁) = 1! Then K^2 * U_dup = 1 => K^3 < U_dup⁻¹ => g₁ - g₂ < U_dup⁻¹ => T < 1!
    have hK3_lt : ctx.K_val ^ 3 < ctx.U_dup⁻¹ := by
      have hK2 : ctx.K_val ^ 2 = ctx.U_dup⁻¹ := by
        apply mul_right_cancel₀ hUp.ne'; rw [inv_mul_cancel₀ hUp.ne', ctx.hK2U_g, hg1_eq1]
      calc ctx.K_val ^ 3 = ctx.K_val ^ 2 * ctx.K_val := pow_succ ctx.K_val 2
        _ < ctx.K_val ^ 2 * 1 := mul_lt_mul_of_pos_left hK_lt1 (hK2 ▸ inv_pos.mpr hUp)
        _ = ctx.U_dup⁻¹ := by rw [mul_one, hK2]
    have hg12_lt : V.valuation (g₁ - g₂) < ctx.U_dup⁻¹ := by
      rw [show g₁ - g₂ = (g₁ - g₂ + 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) - 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3) by ring]
      apply V.valuation.map_sub_lt
      · refine ctx.heq19_2.trans_lt ?_
        have hmax1 : max 1 (ctx.K_val ^ 3) = 1 :=
          max_eq_left (pow_lt_one₀ zero_le hK_lt1 (by decide : 3 ≠ 0)).le
        rwa [hmax1, one_mul]
      · rw [map_mul, val_two ctx.H.hv, one_mul]
        exact V.valuation.map_sub_lt (by rw [map_pow, ctx.hK_eqP]; exact hK3_lt)
          (by rw [map_pow, ctx.hK_eqQ]; exact hK3_lt)
    have hgrat_lt : V.valuation (g₂ / g₁ - 1) < ctx.U_dup⁻¹ := by
      have hg1_ne : g₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hg1_eq1.symm)
      rw [show g₂ / g₁ - 1 = -(g₁ - g₂) / g₁ by field_simp [hg1_ne]; ring,
        V.valuation.map_div, V.valuation.map_neg, hg1_eq1, div_one]
      exact hg12_lt
    have hq4_eq : (u f₂ l₂ / u f₁ l₁) ^ 4 = (g₂ / g₁) * (b₂ / b₁) := by
      have hg1_ne : g₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hg1_eq1.symm)
      have h1 : D' * D * g₁ * b₁ = u f₁ l₁ ^ 4 := by
        have hd := ctx.H.E.dist f₁ l₁ ctx.G.f1l1
        dsimp only [g₁, b₁]; unfold force; field_simp [hD'_ne, hD_ne]; linear_combination hd
      have h2 : D' * D * g₂ * b₂ = u f₂ l₂ ^ 4 := by
        have hd := ctx.H.E.dist f₂ l₂ ctx.G.f2l2
        dsimp only [g₂, b₂]; unfold force; field_simp [hD'_ne, hD_ne]; linear_combination hd
      rw [div_pow]; field_simp [hU1_ne, hg1_ne, hb1_ne]
      apply mul_left_cancel₀ (mul_ne_zero hD'_ne hD_ne)
      linear_combination u f₂ l₂ ^ 4 * h1 - u f₁ l₁ ^ 4 * h2
    have hDup_o : V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < ctx.U_dup⁻¹ := by
      rw [← val_pow4_sub_one_eq ctx.H.hv ctx.hDup_lead, hq4_eq,
        show (g₂ / g₁) * (b₂ / b₁) - 1 = (g₂ / g₁ - 1) * (b₂ / b₁ - 1) + (g₂ / g₁ - 1) + (b₂ / b₁ - 1) by ring]
      exact V.valuation.map_add_lt (V.valuation.map_add_lt
        (by rw [map_mul]; exact (mul_lt_of_lt_one_right (inv_pos.mpr hUp) (hbrat_lt.trans (inv_lt_one_of_one_lt₀ hU_gt1))).trans_le'
              (mul_le_mul_of_nonneg_right hgrat_lt.le zero_le)) hgrat_lt) hbrat_lt
    have hDup_lt1 : V.valuation (u f₁ l₁ + u f₂ l₂) < 1 := by
      have h1 : u f₁ l₁ + u f₂ l₂ = u f₁ l₁ * (u f₂ l₂ / u f₁ l₁ + 1) := by field_simp [hU1_ne]; ring
      rw [h1, map_mul, ctx.hU_eq1]
      calc ctx.U_dup * V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < ctx.U_dup * ctx.U_dup⁻¹ :=
            mul_lt_mul_of_pos_left hDup_o hUp
        _ = 1 := mul_inv_cancel₀ hUp.ne'
    -- Also V(v₂ / v₁ + 1) < U_dup⁻¹, hence V((z s₁ - z s₂) * (v₁ + v₂)) < 1!
    have hv_o : V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) < ctx.U_dup⁻¹ := by
      have hrat : (w f₂ - w l₂) / (w f₁ - w l₁) = (b₂ / b₁) * (u f₁ l₁ / u f₂ l₂) ^ 3 := by
        have h1 : D * b₁ = u f₁ l₁ ^ 3 * (w f₁ - w l₁) := by dsimp only [b₁]; unfold force; exact mul_div_cancel₀ _ hD_ne
        have h2 : D * b₂ = u f₂ l₂ ^ 3 * (w f₂ - w l₂) := by dsimp only [b₂]; unfold force; exact mul_div_cancel₀ _ hD_ne
        field_simp [hv1_ne, hb1_ne, hU2_ne]
        apply mul_left_cancel₀ hD_ne
        linear_combination (u f₂ l₂ ^ 3 * (w f₂ - w l₂)) * h1 - (u f₁ l₁ ^ 3 * (w f₁ - w l₁)) * h2
      have hq_inv : V.valuation (u f₁ l₁ / u f₂ l₂ + 1) < ctx.U_dup⁻¹ := by
        have := (val_inv_add_one_eq ctx.hDup_lead).2; rw [inv_div] at this; rwa [this]
      have hq3 : V.valuation ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) < ctx.U_dup⁻¹ := by
        rw [val_pow3_add_one_eq ctx.H.hv (hq_inv.trans (inv_lt_one_of_one_lt₀ hU_gt1))]; exact hq_inv
      rw [hrat, show (b₂ / b₁) * (u f₁ l₁ / u f₂ l₂) ^ 3 + 1 =
        (b₂ / b₁ - 1) * ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) - (b₂ / b₁ - 1) + ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) by ring]
      exact V.valuation.map_add_lt (V.valuation.map_sub_lt
        (by rw [map_mul]; exact (mul_lt_of_lt_one_right (inv_pos.mpr hUp) (hq3.trans (inv_lt_one_of_one_lt₀ hU_gt1))).trans_le'
              (mul_le_mul_of_nonneg_right hbrat_lt.le zero_le)) hbrat_lt) hq3
    -- Split on whether V(A) < 1, V(B) < 1, or V(A) = V(B) = 1!
    have hA_le1 : V.valuation (u f₁ l₂) ≤ 1 := by
      have : V.valuation (u f₁ l₂) ≤ ctx.H_val := by
        rw [ctx.hH_def]; exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      rwa [hH1] at this
    have hB_le1 : V.valuation (u l₁ f₂) ≤ 1 := by
      have : V.valuation (u l₁ f₂) ≤ ctx.H_val := by
        rw [ctx.hH_def]; exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      rwa [hH1] at this
    by_cases hA_lt1 : V.valuation (u f₁ l₂) < 1
    · have hB3_1 : Lead V (u l₁ f₂ ^ 3) (1 : ℂ) := by
        change V.valuation (u l₁ f₂ ^ 3 - constC 1) < 1
        rw [map_one, show u l₁ f₂ ^ 3 - 1 = (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) - u f₁ l₂ ^ 3 by ring]
        exact V.valuation.map_sub_lt hAB3_lt1 (by rw [map_pow]; exact pow_lt_one₀ zero_le hA_lt1 (by decide : 3 ≠ 0))
      obtain ⟨uB, huB_c, hLB⟩ := hB3_1.root3
      have huB_le : ‖uB‖ ≤ 1 := norm_le_one_of_cube huB_c (by norm_num)
      exact energy_contradiction ctx hDup_lt1 hK_lt1 (by simpa only [zero_add] using (Lead.zero hA_lt1).add hLB) (by linarith)
    · by_cases hB_lt1 : V.valuation (u l₁ f₂) < 1
      · have hA3_1 : Lead V (u f₁ l₂ ^ 3) (1 : ℂ) := by
          change V.valuation (u f₁ l₂ ^ 3 - constC 1) < 1
          rw [map_one, show u f₁ l₂ ^ 3 - 1 = (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) - u l₁ f₂ ^ 3 by ring]
          exact V.valuation.map_sub_lt hAB3_lt1 (by rw [map_pow]; exact pow_lt_one₀ zero_le hB_lt1 (by decide : 3 ≠ 0))
        obtain ⟨uA, huA_c, hLA⟩ := hA3_1.root3
        have huA_le : ‖uA‖ ≤ 1 := norm_le_one_of_cube huA_c (by norm_num)
        exact energy_contradiction ctx hDup_lt1 hK_lt1 (by simpa only [add_zero] using hLA.add (Lead.zero hB_lt1)) (by linarith)
      · have hA_eq1 : V.valuation (u f₁ l₂) = 1 := le_antisymm hA_le1 (le_of_not_gt hA_lt1)
        have hB_eq1 : V.valuation (u l₁ f₂) = 1 := le_antisymm hB_le1 (le_of_not_gt hB_lt1)
        have h21 := ctx.heq21 1 zero_lt_one hA_eq1 hB_eq1
        rw [inv_one, one_pow, one_mul] at h21
        have hzv_lt1 : V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) < 1 := by
          have hrew : (w f₁ - w l₁) + (w f₂ - w l₂) = (w f₁ - w l₁) * ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) := by
            field_simp [hv1_ne]; ring
          rw [hrew, map_mul, map_mul, ctx.G.hz12 s₁ (by simp) s₂ (by simp), ctx.hs_eq1]
          have has : a * ctx.s_val = ctx.U_dup := by
            apply mul_left_cancel₀ (pos_of_mul_pos_left (ctx.hK2U_g.symm ▸ (zero_lt_one.trans_eq hg1_eq1.symm)) zero_le).ne'
            rw [ctx.hK2as, ctx.hK2U_g, hg1_eq1]
          rw [← mul_assoc, has]
          calc ctx.U_dup * V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) < ctx.U_dup * ctx.U_dup⁻¹ :=
                mul_lt_mul_of_pos_left hv_o hUp
            _ = 1 := mul_inv_cancel₀ hUp.ne'
        have hABinv_lt1 : V.valuation ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) < 1 := by
          rw [show (u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2 =
            (z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) -
            ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2)) by ring]
          exact V.valuation.map_sub_lt hzv_lt1 (h21.trans_lt (hja_lt.trans (inv_lt_one_of_one_lt₀ hU_gt1)))
        have hA_ne : u f₁ l₂ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hA_eq1.symm)
        have hB_ne : u l₁ f₂ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hB_eq1.symm)
        have hsq_lt1 : V.valuation ((u l₁ f₂ / u f₁ l₂ - 1) * (u l₁ f₂ / u f₁ l₂ + 1)) < 1 := by
          have hrew : (u l₁ f₂ / u f₁ l₂ - 1) * (u l₁ f₂ / u f₁ l₂ + 1) =
              u l₁ f₂ ^ 2 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) := by field_simp [hA_ne, hB_ne]; ring
          rw [hrew, map_mul, map_pow, hB_eq1, one_pow, one_mul]; exact hABinv_lt1
        rw [map_mul] at hsq_lt1
        have hpm : V.valuation (u l₁ f₂ / u f₁ l₂ - 1) < 1 ∨ V.valuation (u l₁ f₂ / u f₁ l₂ + 1) < 1 := by
          by_contra! hge
          have : 1 ≤ V.valuation (u l₁ f₂ / u f₁ l₂ - 1) * V.valuation (u l₁ f₂ / u f₁ l₂ + 1) :=
            one_le_mul_of_one_le_of_one_le hge.1 hge.2
          exact hsq_lt1.not_ge this
        rcases hpm with hplus | hminus
        · have hA3_half : Lead V (u f₁ l₂ ^ 3) (1 / 2 : ℂ) := by
            have hcube_diff : V.valuation (u l₁ f₂ ^ 3 - u f₁ l₂ ^ 3) < 1 := by
              have hrew : u l₁ f₂ ^ 3 - u f₁ l₂ ^ 3 = u f₁ l₂ ^ 3 * ((u l₁ f₂ / u f₁ l₂ - 1) *
                  ((u l₁ f₂ / u f₁ l₂) ^ 2 + (u l₁ f₂ / u f₁ l₂) + 1)) := by field_simp [hA_ne]; ring
              have hq_le : V.valuation (u l₁ f₂ / u f₁ l₂) = 1 := by rw [V.valuation.map_div, hB_eq1, hA_eq1, div_one]
              have hfac_le : V.valuation ((u l₁ f₂ / u f₁ l₂) ^ 2 + (u l₁ f₂ / u f₁ l₂) + 1) ≤ 1 :=
                V.valuation.map_add_le (V.valuation.map_add_le (by rw [map_pow, hq_le, one_pow]) hq_le.le) (by simp)
              rw [hrew, map_mul, map_pow, hA_eq1, one_pow, one_mul, map_mul]
              exact (mul_le_of_le_one_right zero_le hfac_le).trans_lt hplus
            change V.valuation (u f₁ l₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
            have h2c : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
              rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
            have hlt2 : V.valuation ((2 : K) * (u f₁ l₂ ^ 3 - constC (1 / 2 : ℂ))) < 1 := by
              rw [mul_sub, h2c, show 2 * u f₁ l₂ ^ 3 - 1 = (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) - (u l₁ f₂ ^ 3 - u f₁ l₂ ^ 3) by ring]
              exact V.valuation.map_sub_lt hAB3_lt1 hcube_diff
            rwa [map_mul, val_two ctx.H.hv, one_mul] at hlt2
          have hB3_half : Lead V (u l₁ f₂ ^ 3) (1 / 2 : ℂ) := by
            change V.valuation (u l₁ f₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
            have h2c : constC (1 / 2 : ℂ) + constC (1 / 2 : ℂ) = 1 := by
              rw [← map_add]; norm_num
            rw [show u l₁ f₂ ^ 3 - constC (1 / 2 : ℂ) =
                (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) - (u f₁ l₂ ^ 3 - constC (1 / 2 : ℂ)) by
              linear_combination -h2c]
            exact V.valuation.map_sub_lt hAB3_lt1 hA3_half
          obtain ⟨uA, huA_c, hLA⟩ := hA3_half.root3
          obtain ⟨uB, huB_c, hLB⟩ := hB3_half.root3
          have huA_le : ‖uA‖ ≤ 1 := norm_le_one_of_cube huA_c (by norm_num)
          have huB_le : ‖uB‖ ≤ 1 := norm_le_one_of_cube huB_c (by norm_num)
          exact energy_contradiction ctx hDup_lt1 hK_lt1 (hLA.add hLB)
            ((norm_add_le _ _).trans (by linarith))
        · have hsum3_lt1 : V.valuation (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) < 1 := by
            have hrew : u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 = u f₁ l₂ ^ 3 * ((u l₁ f₂ / u f₁ l₂) ^ 3 + 1) := by
              field_simp [hA_ne]; ring
            rw [hrew, map_mul, map_pow, hA_eq1, one_pow, one_mul, val_pow3_add_one_eq ctx.H.hv hminus]
            exact hminus
          have hbad : V.valuation (1 : K) < 1 := by
            rw [show (1 : K) = (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) - (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) by ring]
            exact V.valuation.map_sub_lt hsum3_lt1 hAB3_lt1
          exact lt_irrefl (1 : V.ValueGroup) (by rw [map_one] at hbad; exact hbad)
  · -- Subcase A2: V(g₁) < 1! Then A^3 → 1/2, B^3 → 1/2, v₁ + v₂ ≤ a⁻¹, so v₂/v₁ + 1 ≤ K^2 = V(g₁)/U_dup < U_dup⁻¹!
    have hg1_lt1 : V.valuation g₁ < 1 := hg1_le1.lt_of_ne hg1_eq1
    have hA3_half : Lead V (u f₁ l₂ ^ 3) (1 / 2 : ℂ) := by
      change V.valuation (u f₁ l₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
      have h2c : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
        rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
      have hlt2 : V.valuation ((2 : K) * (u f₁ l₂ ^ 3 - constC (1 / 2 : ℂ))) < 1 := by
        rw [mul_sub, h2c, show 2 * u f₁ l₂ ^ 3 - 1 = (g₁ + 2 * u f₁ l₂ ^ 3 - 1) - g₁ by ring]
        exact V.valuation.map_sub_lt hf1_lt1 hg1_lt1
      rwa [map_mul, val_two ctx.H.hv, one_mul] at hlt2
    have hB3_half : Lead V (u l₁ f₂ ^ 3) (1 / 2 : ℂ) := by
      change V.valuation (u l₁ f₂ ^ 3 - constC (1 / 2 : ℂ)) < 1
      have h2c : (2 : K) * constC (1 / 2 : ℂ) = 1 := by
        rw [show (2 : K) = constC (2 : ℂ) from rfl, ← map_mul]; norm_num
      have hlt2 : V.valuation ((2 : K) * (u l₁ f₂ ^ 3 - constC (1 / 2 : ℂ))) < 1 := by
        rw [mul_sub, h2c, show 2 * u l₁ f₂ ^ 3 - 1 = (-g₁ + 2 * u l₁ f₂ ^ 3 - 1) + g₁ by ring]
        exact V.valuation.map_add_lt hl1_lt1 hg1_lt1
      rwa [map_mul, val_two ctx.H.hv, one_mul] at hlt2
    have hA_eq1 : V.valuation (u f₁ l₂) = 1 := by
      have h := hA3_half.unit ctx.H.hv (by norm_num); rw [map_pow] at h
      exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rw [one_pow]; exact h)
    have hB_eq1 : V.valuation (u l₁ f₂) = 1 := by
      have h := hB3_half.unit ctx.H.hv (by norm_num); rw [map_pow] at h
      exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rw [one_pow]; exact h)
    have hwA_eq : V.valuation (w f₁ - w l₂) = a⁻¹ := by
      have hm := Cancellation.metric ctx.H.E V ctx.G.f1l2
      rw [hA_eq1, one_pow, one_mul, ctx.G.hz12 f₁ (by simp) l₂ (by simp)] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hwB_eq : V.valuation (w l₁ - w f₂) = a⁻¹ := by
      have hm := Cancellation.metric ctx.H.E V ctx.G.l1f2
      rw [hB_eq1, one_pow, one_mul, ctx.G.hz12 l₁ (by simp) f₂ (by simp)] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hv_sum_le : V.valuation ((w f₁ - w l₁) + (w f₂ - w l₂)) ≤ a⁻¹ := by
      rw [show (w f₁ - w l₁) + (w f₂ - w l₂) = (w f₁ - w l₂) - (w l₁ - w f₂) by ring]
      exact V.valuation.map_sub_le hwA_eq.le hwB_eq.le
    have hv_o : V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) < ctx.U_dup⁻¹ := by
      rw [show (w f₂ - w l₂) / (w f₁ - w l₁) + 1 = ((w f₁ - w l₁) + (w f₂ - w l₂)) / (w f₁ - w l₁) by
        field_simp [hv1_ne]; ring, V.valuation.map_div, ctx.hs_eq1]
      have h1 : a⁻¹ / ctx.s_val = ctx.K_val ^ 2 := by
        rw [div_eq_iff hsp.ne']; apply mul_left_cancel₀ ctx.H.ap.ne'
        rw [mul_inv_cancel₀ ctx.H.ap.ne', show a * (ctx.K_val ^ 2 * ctx.s_val) = ctx.K_val ^ 2 * (a * ctx.s_val) by
          simp only [mul_assoc, mul_comm], ctx.hK2as]
      have h2 : ctx.K_val ^ 2 < ctx.U_dup⁻¹ := by
        apply lt_of_mul_lt_mul_right _ hUp.le
        rw [ctx.hK2U_g, inv_mul_cancel₀ hUp.ne']; exact hg1_lt1
      exact (div_le_div_of_nonneg_right hv_sum_le hsp.le).trans_lt (h1.trans_lt h2)
    have hq3_eq : (u f₂ l₂ / u f₁ l₁) ^ 3 = (b₂ / b₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) := by
      have h1 : D * b₁ = u f₁ l₁ ^ 3 * (w f₁ - w l₁) := by dsimp only [b₁]; unfold force; exact mul_div_cancel₀ _ hD_ne
      have h2 : D * b₂ = u f₂ l₂ ^ 3 * (w f₂ - w l₂) := by dsimp only [b₂]; unfold force; exact mul_div_cancel₀ _ hD_ne
      rw [div_pow]; field_simp [hU1_ne, hb1_ne, hv2_ne]
      apply mul_left_cancel₀ hD_ne
      linear_combination (u f₂ l₂ ^ 3 * (w f₂ - w l₂)) * h1 - (u f₁ l₁ ^ 3 * (w f₁ - w l₁)) * h2
    have hv_inv_o : V.valuation ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) < ctx.U_dup⁻¹ := by
      have := (val_inv_add_one_eq ctx.hv_lead).2; rw [inv_div] at this; rwa [this]
    have hDup_o : V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < ctx.U_dup⁻¹ := by
      rw [← val_pow3_add_one_eq ctx.H.hv ctx.hDup_lead, hq3_eq,
        show (b₂ / b₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) + 1 =
          (b₂ / b₁ - 1) * ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) - (b₂ / b₁ - 1) +
          ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) by ring]
      exact V.valuation.map_add_lt (V.valuation.map_sub_lt
        (by rw [map_mul]; exact (mul_lt_of_lt_one_right (inv_pos.mpr hUp) (hv_inv_o.trans (inv_lt_one_of_one_lt₀ hU_gt1))).trans_le'
              (mul_le_mul_of_nonneg_right hbrat_lt.le zero_le)) hbrat_lt) hv_inv_o
    have hDup_lt1 : V.valuation (u f₁ l₁ + u f₂ l₂) < 1 := by
      have h1 : u f₁ l₁ + u f₂ l₂ = u f₁ l₁ * (u f₂ l₂ / u f₁ l₁ + 1) := by field_simp [hU1_ne]; ring
      rw [h1, map_mul, ctx.hU_eq1]
      calc ctx.U_dup * V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < ctx.U_dup * ctx.U_dup⁻¹ :=
            mul_lt_mul_of_pos_left hDup_o hUp
        _ = 1 := mul_inv_cancel₀ hUp.ne'
    obtain ⟨uA, huA_c, hLA⟩ := hA3_half.root3
    obtain ⟨uB, huB_c, hLB⟩ := hB3_half.root3
    have huA_le : ‖uA‖ ≤ 1 := norm_le_one_of_cube huA_c (by norm_num)
    have huB_le : ‖uB‖ ≤ 1 := norm_le_one_of_cube huB_c (by norm_num)
    exact energy_contradiction ctx hDup_lt1 hK_lt1 (hLA.add hLB) ((norm_add_le _ _).trans (by linarith))

/-- Case B (`1 < H_val ∧ 1 ≤ K_val`): Eq. (22) at equal masses gives `P^3 / Q^3 → 1`,
contradicting `P^2 / Q^2 → -1`! -/
private lemma case_divergent_H_big_K (ctx : LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (hH_gt1 : 1 < ctx.H_val) (hK_ge1 : 1 ≤ ctx.K_val) : False := by
  have ⟨hA_H, hB_H, hg1_H3⟩ := ctx.hAB_div hH_gt1
  have hHp : 0 < ctx.H_val := zero_lt_one.trans hH_gt1
  have hKp : 0 < ctx.K_val := zero_lt_one.trans_le hK_ge1
  have hUp : 0 < ctx.U_dup := hHp.trans ctx.hU_gt_H
  have hK2U_H3 : ctx.K_val ^ 2 * ctx.U_dup = ctx.H_val ^ 3 := ctx.hK2U_g.trans hg1_H3
  have hH_lt_U : ctx.H_val < ctx.U_dup := ctx.hU_gt_H
  have hK_lt_H : ctx.K_val < ctx.H_val := ctx.hK_lt_H
  have hK_lt_U : ctx.K_val < ctx.U_dup := hK_lt_H.trans hH_lt_U
  have hsp : 0 < ctx.s_val := pos_of_mul_pos_right (ctx.H.bp.trans_eq ctx.hU3s.symm) zero_le
  set D : K := w f₁
  set D' : K := (z s₁ - z s₂) / 2
  set b₁ : K := force u w f₁ l₁ / D
  set b₂ : K := force u w f₂ l₂ / D
  set g₁ : K := force u z f₁ l₁ / D'
  set g₂ : K := force u z f₂ l₂ / D'
  have hD_val : V.valuation D = b := (ctx.hall f₁).2
  have hD_ne : D ≠ 0 := V.valuation.pos_iff.mp (ctx.H.bp.trans_eq hD_val.symm)
  have hD'_val : V.valuation D' = a := by
    dsimp only [D']; rw [V.valuation.map_div, ctx.G.hz12 s₁ (by simp) s₂ (by simp), val_two ctx.H.hv, div_one]
  have hD'_ne : D' ≠ 0 := V.valuation.pos_iff.mp (ctx.H.ap.trans_eq hD'_val.symm)
  have hU1_ne : u f₁ l₁ ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq ctx.hU_eq1.symm)
  have hU2_ne : u f₂ l₂ ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq ctx.hU_eq2.symm)
  have hv1_ne : w f₁ - w l₁ ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq ctx.hs_eq1.symm)
  have hv2_ne : w f₂ - w l₂ ≠ 0 := V.valuation.pos_iff.mp (hsp.trans_eq ctx.hs_eq2.symm)
  have hg1_ne : g₁ ≠ 0 := V.valuation.pos_iff.mp ((pow_pos hHp 3).trans_eq hg1_H3.symm)
  -- Key scale inequalities: H^3 * (s/b), H^3 * u(f_i, s_i)^3, H^3 * (H/(ab)), H^3 * (j/a) are ALL < K^3!
  have hK6_eq : ctx.K_val ^ 6 * ctx.U_dup ^ 3 = ctx.H_val ^ 9 := by
    calc ctx.K_val ^ 6 * ctx.U_dup ^ 3 = (ctx.K_val ^ 2 * ctx.U_dup) ^ 3 := by rw [mul_pow, ← pow_mul]
      _ = (ctx.H_val ^ 3) ^ 3 := by rw [hK2U_H3]
      _ = ctx.H_val ^ 9 := by rw [← pow_mul]
  have hE1 : ctx.H_val ^ 3 * (ctx.s_val / b) < ctx.K_val ^ 3 := by
    have hsb : ctx.s_val / b = (ctx.U_dup ^ 3)⁻¹ := by
      rw [div_eq_iff ctx.H.bp.ne']; apply mul_left_cancel₀ (pow_pos hUp 3).ne'
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hUp 3).ne', one_mul, ctx.hU3s]
    rw [hsb, mul_inv_lt_iff₀ (pow_pos hUp 3)]
    have h1 : ctx.H_val ^ 3 < ctx.U_dup ^ 3 := pow_lt_pow_left₀ hH_lt_U hHp.le (by decide : 3 ≠ 0)
    exact h1.trans_le ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ hK_ge1) zero_le))
  have hE2 (x s : I) (hsq : V.valuation (u x s) ^ 2 * ctx.U_dup = 1) :
      ctx.H_val ^ 3 * V.valuation (u x s) ^ 3 < ctx.K_val ^ 3 := by
    apply (pow_lt_pow_iff_left₀ zero_le (pow_pos hKp 3).le (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    apply lt_of_mul_lt_mul_right _ (pow_pos hUp 3).le
    have hux6 : V.valuation (u x s) ^ (3 * 2) * ctx.U_dup ^ 3 = 1 := by
      rw [show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul, ← mul_pow, hsq, one_pow]
    rw [mul_assoc, hux6, mul_one, hK6_eq]
    exact pow_lt_pow_right₀ hH_gt1 (by decide : 6 < 9)
  have hE3 : ctx.H_val ^ 3 * (ctx.H_val / (a * b)) < ctx.K_val ^ 3 := by
    have hab : a * b = ctx.U_dup ^ 4 / ctx.H_val ^ 3 := by
      rw [eq_div_iff (pow_pos hHp 3).ne', ← hg1_H3, ← ctx.hU4_abg]
    apply (pow_lt_pow_iff_left₀ zero_le (pow_pos hKp 3).le (by decide : 2 ≠ 0)).mp
    rw [show ctx.H_val ^ 3 * (ctx.H_val / (a * b)) = ctx.H_val ^ 4 / (a * b) by
      rw [mul_div_assoc', ← pow_succ], hab, div_div_eq_mul_div,
      show ctx.H_val ^ 4 * ctx.H_val ^ 3 = ctx.H_val ^ 7 from (pow_add ctx.H_val 4 3).symm,
      div_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_lt_iff₀ (pow_pos hUp 8)]
    rw [show ctx.K_val ^ 6 * ctx.U_dup ^ 8 = (ctx.K_val ^ 6 * ctx.U_dup ^ 3) * ctx.U_dup ^ 5 by
      rw [mul_assoc, ← pow_add], hK6_eq,
      show ctx.H_val ^ 14 = ctx.H_val ^ 9 * ctx.H_val ^ 5 from pow_add ctx.H_val 9 5]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hH_lt_U hHp.le (by decide : 5 ≠ 0)) (pow_pos hHp 9)
  have hH3ja_lt : ctx.H_val ^ 3 * (ctx.j_val / a) < ctx.K_val ^ 3 := by
    apply (pow_lt_pow_iff_left₀ zero_le (pow_pos hKp 3).le (by decide : 2 ≠ 0)).mp
    rw [ctx.hja_eq, mul_div_assoc', div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      div_lt_iff₀ (pow_pos hUp 4)]
    apply lt_of_mul_lt_mul_right _ (pow_pos hUp 2).le
    rw [show ctx.H_val ^ 6 * ctx.K_val ^ 4 * ctx.U_dup ^ 2 = ctx.H_val ^ 6 * (ctx.K_val ^ 2 * ctx.U_dup) ^ 2 by
        rw [mul_pow, ← pow_mul, mul_assoc],
      hK2U_H3, ← pow_mul, ← pow_add,
      show ctx.K_val ^ 6 * ctx.U_dup ^ 4 * ctx.U_dup ^ 2 = (ctx.K_val ^ 6 * ctx.U_dup ^ 3) * ctx.U_dup ^ 3 by
        rw [mul_assoc, ← pow_add, show (4 + 2 : ℕ) = 3 + 3 from rfl, pow_add, ← mul_assoc],
      hK6_eq, show ctx.H_val ^ (6 + 3 * 2) = ctx.H_val ^ 9 * ctx.H_val ^ 3 from by rw [← pow_add]]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hH_lt_U hHp.le (by decide : 3 ≠ 0)) (pow_pos hHp 9)
  have hmul_max (x y z : V.ValueGroup) : x * max y z = max (x * y) (x * z) := by
    rcases le_total y z with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
  have hb1_lt : V.valuation (b₁ - 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hHp 3), mul_comm]
    exact (mul_le_mul_of_nonneg_left ctx.hb1_err zero_le).trans_lt
      (by rw [hmul_max]; exact max_lt (hE2 f₁ s₁ ctx.huf1s1_sq) hE3)
  have hb2_lt : V.valuation (b₂ - 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hHp 3), mul_comm]
    exact (mul_le_mul_of_nonneg_left ctx.hb2_err zero_le).trans_lt
      (by rw [hmul_max, hmul_max]
          exact max_lt hE1 (max_lt (hE2 f₂ s₂ ctx.huf2s2_sq) hE3))
  have hKH3_lt1 : ctx.K_val ^ 3 / ctx.H_val ^ 3 < 1 :=
    (div_lt_one₀ (pow_pos hHp 3)).mpr (pow_lt_pow_left₀ hK_lt_H hKp.le (by decide : 3 ≠ 0))
  have hb1_val : V.valuation b₁ = 1 := by
    have hlt1 := hb1_lt.trans hKH3_lt1
    rw [show b₁ = (b₁ - 1) + 1 by ring, V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hlt1), map_one]
  have hb1_ne : b₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hb1_val.symm)
  have hbrat_lt : V.valuation (b₂ / b₁ - 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    rw [show b₂ / b₁ - 1 = ((b₂ - 1) - (b₁ - 1)) / b₁ by field_simp [hb1_ne]; ring,
      V.valuation.map_div, hb1_val, div_one]
    exact V.valuation.map_sub_lt hb2_lt hb1_lt
  have heq19_2_lt : V.valuation (g₁ - g₂ + 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) < ctx.K_val ^ 3 := by
    refine ctx.heq19_2.trans_lt ?_
    rw [max_eq_right (one_le_pow₀ hK_ge1)]
    have hja_lt1 : ctx.j_val / a < 1 := (div_lt_one₀ ctx.H.ap).mpr ctx.hj_lt_a
    exact mul_lt_of_lt_one_right (pow_pos hKp 3) hja_lt1
  have hAB3_le : V.valuation (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) ≤ ctx.K_val ^ 3 := by
    rw [show u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 =
      ((u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) + (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) - 1) - (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) + 1 by ring]
    exact V.valuation.map_add_le (V.valuation.map_sub_le (ctx.heq19_3.trans hH3ja_lt.le)
      (V.valuation.map_add_le (by rw [map_pow, ctx.hK_eqP]) (by rw [map_pow, ctx.hK_eqQ])))
      (by rw [map_one]; exact one_le_pow₀ hK_ge1)
  -- Pass 1: V(g₁ - g₂) ≤ K^3 => V(v₂ / v₁ + 1) ≤ K^3 / H^3 => V(A⁻² - B⁻²) < H⁻² => B / A → -1!
  have hg12_le : V.valuation (g₁ - g₂) ≤ ctx.K_val ^ 3 := by
    rw [show g₁ - g₂ = (g₁ - g₂ + 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) - 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3) by ring]
    exact V.valuation.map_sub_le heq19_2_lt.le (by
      rw [map_mul, val_two ctx.H.hv, one_mul]
      exact V.valuation.map_sub_le (by rw [map_pow, ctx.hK_eqP]) (by rw [map_pow, ctx.hK_eqQ]))
  have hgrat_le : V.valuation (g₂ / g₁ - 1) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    rw [show g₂ / g₁ - 1 = -(g₁ - g₂) / g₁ by field_simp [hg1_ne]; ring,
      V.valuation.map_div, V.valuation.map_neg, hg1_H3]
    exact div_le_div_of_nonneg_right hg12_le zero_le
  have hq4_eq : (u f₂ l₂ / u f₁ l₁) ^ 4 = (g₂ / g₁) * (b₂ / b₁) := by
    have h1 : D' * D * g₁ * b₁ = u f₁ l₁ ^ 4 := by
      have hd := ctx.H.E.dist f₁ l₁ ctx.G.f1l1
      dsimp only [g₁, b₁]; unfold force; field_simp [hD'_ne, hD_ne]; linear_combination hd
    have h2 : D' * D * g₂ * b₂ = u f₂ l₂ ^ 4 := by
      have hd := ctx.H.E.dist f₂ l₂ ctx.G.f2l2
      dsimp only [g₂, b₂]; unfold force; field_simp [hD'_ne, hD_ne]; linear_combination hd
    rw [div_pow]; field_simp [hU1_ne, hg1_ne, hb1_ne]
    apply mul_left_cancel₀ (mul_ne_zero hD'_ne hD_ne)
    linear_combination u f₂ l₂ ^ 4 * h1 - u f₁ l₁ ^ 4 * h2
  have hDup_le : V.valuation (u f₂ l₂ / u f₁ l₁ + 1) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    rw [← val_pow4_sub_one_eq ctx.H.hv ctx.hDup_lead, hq4_eq,
      show (g₂ / g₁) * (b₂ / b₁) - 1 = (g₂ / g₁ - 1) * (b₂ / b₁ - 1) + (g₂ / g₁ - 1) + (b₂ / b₁ - 1) by ring]
    exact V.valuation.map_add_le (V.valuation.map_add_le
      (by rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hbrat_lt.trans hKH3_lt1).le).trans hgrat_le)
      hgrat_le) hbrat_lt.le
  have hv_le : V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    have hrat : (w f₂ - w l₂) / (w f₁ - w l₁) = (b₂ / b₁) * (u f₁ l₁ / u f₂ l₂) ^ 3 := by
      have h1 : D * b₁ = u f₁ l₁ ^ 3 * (w f₁ - w l₁) := by dsimp only [b₁]; unfold force; exact mul_div_cancel₀ _ hD_ne
      have h2 : D * b₂ = u f₂ l₂ ^ 3 * (w f₂ - w l₂) := by dsimp only [b₂]; unfold force; exact mul_div_cancel₀ _ hD_ne
      field_simp [hv1_ne, hb1_ne, hU2_ne]
      apply mul_left_cancel₀ hD_ne
      linear_combination (u f₂ l₂ ^ 3 * (w f₂ - w l₂)) * h1 - (u f₁ l₁ ^ 3 * (w f₁ - w l₁)) * h2
    have hq_inv : V.valuation (u f₁ l₁ / u f₂ l₂ + 1) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
      have := (val_inv_add_one_eq ctx.hDup_lead).2; rw [inv_div] at this; rwa [this]
    have hq3 : V.valuation ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
      rw [val_pow3_add_one_eq ctx.H.hv (hq_inv.trans_lt hKH3_lt1)]; exact hq_inv
    rw [hrat, show (b₂ / b₁) * (u f₁ l₁ / u f₂ l₂) ^ 3 + 1 =
      (b₂ / b₁ - 1) * ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) - (b₂ / b₁ - 1) + ((u f₁ l₁ / u f₂ l₂) ^ 3 + 1) by ring]
    exact V.valuation.map_add_le (V.valuation.map_sub_le
      (by rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hq3.trans_lt hKH3_lt1).le).trans hbrat_lt.le)
      hbrat_lt.le) hq3
  have h21 := ctx.heq21 ctx.H_val hHp hA_H hB_H
  have hzv_lt : V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) < ctx.H_val⁻¹ ^ 2 := by
    have hrew : (w f₁ - w l₁) + (w f₂ - w l₂) = (w f₁ - w l₁) * ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) := by
      field_simp [hv1_ne]; ring
    rw [hrew, map_mul, map_mul, ctx.G.hz12 s₁ (by simp) s₂ (by simp), ctx.hs_eq1]
    have has : a * ctx.s_val = (ctx.K_val ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right ctx.hK2as
    rw [← mul_assoc, has]
    calc (ctx.K_val ^ 2)⁻¹ * V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1)
        ≤ (ctx.K_val ^ 2)⁻¹ * (ctx.K_val ^ 3 / ctx.H_val ^ 3) := mul_le_mul_of_nonneg_left hv_le zero_le
      _ = ctx.K_val / ctx.H_val ^ 3 := by
          rw [mul_div_assoc', show ctx.K_val ^ 3 = ctx.K_val ^ 2 * ctx.K_val from pow_succ ctx.K_val 2,
            ← mul_assoc, inv_mul_cancel₀ (pow_pos hKp 2).ne', one_mul]
      _ < ctx.H_val / ctx.H_val ^ 3 := div_lt_div_of_pos_right hK_lt_H (pow_pos hHp 3)
      _ = ctx.H_val⁻¹ ^ 2 := by
          rw [inv_pow, div_eq_iff (pow_pos hHp 3).ne', show ctx.H_val ^ 3 = ctx.H_val ^ 2 * ctx.H_val from pow_succ ctx.H_val 2,
            ← mul_assoc, inv_mul_cancel₀ (pow_pos hHp 2).ne', one_mul]
  have hABinv_lt : V.valuation ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) < ctx.H_val⁻¹ ^ 2 := by
    rw [show (u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2 =
      (z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) -
      ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2)) by ring]
    exact V.valuation.map_sub_lt hzv_lt
      (h21.trans_lt (mul_lt_of_lt_one_right (pow_pos (inv_pos.mpr hHp) 2) ((div_lt_one₀ ctx.H.ap).mpr ctx.hj_lt_a)))
  have hA_ne : u f₁ l₂ ≠ 0 := V.valuation.pos_iff.mp (hHp.trans_eq hA_H.symm)
  have hB_ne : u l₁ f₂ ≠ 0 := V.valuation.pos_iff.mp (hHp.trans_eq hB_H.symm)
  have hBA_lead : V.valuation (u l₁ f₂ / u f₁ l₂ + 1) < 1 := by
    have hsq : V.valuation ((u l₁ f₂ / u f₁ l₂) ^ 2 - 1) < 1 := by
      have hrew : (u l₁ f₂ / u f₁ l₂) ^ 2 - 1 = u l₁ f₂ ^ 2 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) := by
        field_simp [hA_ne, hB_ne]
      rw [hrew, map_mul, map_pow, hB_H]
      calc ctx.H_val ^ 2 * V.valuation ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) < ctx.H_val ^ 2 * ctx.H_val⁻¹ ^ 2 :=
            mul_lt_mul_of_pos_left hABinv_lt (pow_pos hHp 2)
        _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_pos hHp 2).ne']
    have hcube : V.valuation ((u l₁ f₂ / u f₁ l₂) ^ 3 + 1) < 1 := by
      have hrew : (u l₁ f₂ / u f₁ l₂) ^ 3 + 1 = (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) / u f₁ l₂ ^ 3 := by
        field_simp [hA_ne]; ring
      rw [hrew, V.valuation.map_div, map_pow, hA_H, div_lt_one₀ (pow_pos hHp 3)]
      exact hAB3_le.trans_lt (pow_lt_pow_left₀ hK_lt_H hKp.le (by decide : 3 ≠ 0))
    have hq_val : V.valuation (u l₁ f₂ / u f₁ l₂) = 1 := by
      rw [V.valuation.map_div, hB_H, hA_H, div_self hHp.ne']
    rw [show u l₁ f₂ / u f₁ l₂ + 1 = ((u l₁ f₂ / u f₁ l₂) ^ 3 + 1) -
        (u l₁ f₂ / u f₁ l₂) * ((u l₁ f₂ / u f₁ l₂) ^ 2 - 1) by ring]
    exact V.valuation.map_sub_lt hcube (by rw [map_mul, hq_val, one_mul]; exact hsq)
  -- Pass 2: improve A + B ≤ K^3 / H^2 => A⁻² - B⁻² ≤ K^3 / H^5 => v₂ / v₁ + 1 < K^3 / H^3 => g₁ - g₂ < K^3 => P^3/Q^3 → 1!
  have hAB_le : V.valuation (u f₁ l₂ + u l₁ f₂) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 2 := by
    rw [le_div_iff₀ (pow_pos hHp 2), ← val_cube_add_eq ctx.H.hv hHp hA_H hBA_lead]
    exact hAB3_le
  have hABinv_le : V.valuation ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) ≤ ctx.K_val ^ 3 / ctx.H_val ^ 5 := by
    have hrew : (u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2 = (u l₁ f₂ - u f₁ l₂) * (u f₁ l₂ + u l₁ f₂) / (u f₁ l₂ ^ 2 * u l₁ f₂ ^ 2) := by
      field_simp [hA_ne, hB_ne]; ring
    rw [hrew, V.valuation.map_div, map_mul, map_mul, map_pow, map_pow, hA_H, hB_H]
    have hdiff_le : V.valuation (u l₁ f₂ - u f₁ l₂) ≤ ctx.H_val := V.valuation.map_sub_le hB_H.le hA_H.le
    rw [div_le_div_iff₀ (mul_pos (pow_pos hHp 2) (pow_pos hHp 2)) (pow_pos hHp 5)]
    calc V.valuation (u l₁ f₂ - u f₁ l₂) * V.valuation (u f₁ l₂ + u l₁ f₂) * ctx.H_val ^ 5
        ≤ ctx.H_val * (ctx.K_val ^ 3 / ctx.H_val ^ 2) * ctx.H_val ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul' hdiff_le hAB_le) zero_le
      _ = ctx.K_val ^ 3 * (ctx.H_val ^ 2 * ctx.H_val ^ 2) := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (pow_pos hHp 2).ne']
          calc ctx.H_val * ctx.K_val ^ 3 * ctx.H_val ^ 5
              = ctx.K_val ^ 3 * (ctx.H_val * ctx.H_val ^ 5) := by simp only [mul_assoc, mul_left_comm, mul_comm]
            _ = ctx.K_val ^ 3 * ctx.H_val ^ 6 := by rw [← pow_succ']
            _ = ctx.K_val ^ 3 * (ctx.H_val ^ 2 * ctx.H_val ^ 2) * ctx.H_val ^ 2 := by
                rw [mul_assoc, ← pow_add, ← pow_add]
  have hv_o : V.valuation ((w f₂ - w l₂) / (w f₁ - w l₁) + 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    have hzv_le : V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) ≤
        max (ctx.K_val ^ 3 / ctx.H_val ^ 5) (ctx.H_val⁻¹ ^ 2 * (ctx.j_val / a)) := by
      rw [show (z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) =
        ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2)) +
        ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) by ring]
      exact V.valuation.map_add_le (h21.trans (le_max_right _ _)) (hABinv_le.trans (le_max_left _ _))
    have hrew : (w f₂ - w l₂) / (w f₁ - w l₁) + 1 =
        ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / ((z s₁ - z s₂) * (w f₁ - w l₁)) := by
      have hz12_ne : z s₁ - z s₂ ≠ 0 := V.valuation.pos_iff.mp (ctx.H.ap.trans_eq (ctx.G.hz12 s₁ (by simp) s₂ (by simp)).symm)
      field_simp [hv1_ne, hz12_ne]; ring
    rw [hrew, V.valuation.map_div, map_mul (V.valuation) (z s₁ - z s₂) (w f₁ - w l₁),
      ctx.G.hz12 s₁ (by simp) s₂ (by simp), ctx.hs_eq1]
    have hdiv_as : V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / (a * ctx.s_val) =
        ctx.K_val ^ 2 * V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) := by
      rw [div_eq_iff (mul_pos ctx.H.ap hsp).ne', mul_assoc, mul_comm (V.valuation _), ← mul_assoc,
        ctx.hK2as, one_mul]
    rw [hdiv_as]
    refine (mul_le_mul_of_nonneg_left hzv_le zero_le).trans_lt ?_
    rw [hmul_max]
    apply max_lt
    · rw [mul_div_assoc', ← pow_add, div_lt_div_iff₀ (pow_pos hHp 5) (pow_pos hHp 3),
        show ctx.K_val ^ (2 + 3) * ctx.H_val ^ 3 = ctx.K_val ^ 3 * ctx.H_val ^ 3 * ctx.K_val ^ 2 by
          rw [pow_add]; ac_rfl,
        show ctx.K_val ^ 3 * ctx.H_val ^ 5 = ctx.K_val ^ 3 * ctx.H_val ^ 3 * ctx.H_val ^ 2 by
          rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, mul_assoc]]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hK_lt_H hKp.le (by decide : 2 ≠ 0))
        (mul_pos (pow_pos hKp 3) (pow_pos hHp 3))
    · -- K^2 * H⁻² * (j/a) < K^3 / H^3! Square both sides: K^8 / (H^4 U^4) < K^6 / H^6 <=> K^2 H^2 < U^4 <=> H^5 < U^5!
      rw [ctx.hja_eq, inv_pow, show ctx.K_val ^ 2 * ((ctx.H_val ^ 2)⁻¹ * (ctx.K_val ^ 2 / ctx.U_dup ^ 2)) =
        ctx.K_val ^ 4 / (ctx.H_val ^ 2 * ctx.U_dup ^ 2) by
          rw [mul_div_assoc', inv_mul_eq_div, div_div, mul_div_assoc', ← pow_add]]
      apply (pow_lt_pow_iff_left₀ zero_le (div_pos (pow_pos hKp 3) (pow_pos hHp 3)).le (by decide : 2 ≠ 0)).mp
      rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        div_lt_div_iff₀ (mul_pos (pow_pos hHp 4) (pow_pos hUp 4)) (pow_pos hHp 6)]
      -- Goal: K^8 * H^6 < K^6 * (H^4 * U^4) <=> K^2 * H^2 < U^4!
      have h1 : ctx.K_val ^ 2 * ctx.H_val ^ 2 < ctx.U_dup ^ 4 := by
        apply lt_of_mul_lt_mul_right _ hUp.le
        rw [show ctx.K_val ^ 2 * ctx.H_val ^ 2 * ctx.U_dup = (ctx.K_val ^ 2 * ctx.U_dup) * ctx.H_val ^ 2 by ac_rfl,
          hK2U_H3, ← pow_add, ← pow_succ]
        exact pow_lt_pow_left₀ hH_lt_U hHp.le (by decide : 5 ≠ 0)
      calc ctx.K_val ^ 8 * ctx.H_val ^ 6 = (ctx.K_val ^ 6 * ctx.K_val ^ 2) * (ctx.H_val ^ 4 * ctx.H_val ^ 2) := by
            rw [← pow_add, ← pow_add]
        _ = (ctx.K_val ^ 6 * ctx.H_val ^ 4) * (ctx.K_val ^ 2 * ctx.H_val ^ 2) := by ac_rfl
        _ < (ctx.K_val ^ 6 * ctx.H_val ^ 4) * ctx.U_dup ^ 4 := mul_lt_mul_of_pos_left h1 (mul_pos (pow_pos hKp 6) (pow_pos hHp 4))
        _ = ctx.K_val ^ 6 * (ctx.H_val ^ 4 * ctx.U_dup ^ 4) := by rw [mul_assoc]
  -- Deduce u f₂ l₂ / u f₁ l₁ + 1 < K^3 / H^3 => g₂ / g₁ - 1 < K^3 / H^3 => g₁ - g₂ < K^3 => P^3 - Q^3 < K^3!
  have hDup_o : V.valuation (u f₂ l₂ / u f₁ l₁ + 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
    have hq3_eq : (u f₂ l₂ / u f₁ l₁) ^ 3 = (b₂ / b₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) := by
      have h1 : D * b₁ = u f₁ l₁ ^ 3 * (w f₁ - w l₁) := by dsimp only [b₁]; unfold force; exact mul_div_cancel₀ _ hD_ne
      have h2 : D * b₂ = u f₂ l₂ ^ 3 * (w f₂ - w l₂) := by dsimp only [b₂]; unfold force; exact mul_div_cancel₀ _ hD_ne
      rw [div_pow]; field_simp [hU1_ne, hb1_ne, hv2_ne]
      apply mul_left_cancel₀ hD_ne
      linear_combination (u f₂ l₂ ^ 3 * (w f₂ - w l₂)) * h1 - (u f₁ l₁ ^ 3 * (w f₁ - w l₁)) * h2
    have hv_inv_o : V.valuation ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
      have := (val_inv_add_one_eq ctx.hv_lead).2; rw [inv_div] at this; rwa [this]
    rw [← val_pow3_add_one_eq ctx.H.hv ctx.hDup_lead, hq3_eq,
      show (b₂ / b₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) + 1 =
        (b₂ / b₁ - 1) * ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) - (b₂ / b₁ - 1) +
        ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) by ring]
    exact V.valuation.map_add_lt (V.valuation.map_sub_lt
      (by rw [map_mul]; exact (mul_lt_of_lt_one_right (div_pos (pow_pos hKp 3) (pow_pos hHp 3))
            (hv_inv_o.trans hKH3_lt1)).trans_le' (mul_le_mul_of_nonneg_right hbrat_lt.le zero_le))
      hbrat_lt) hv_inv_o
  have hg_o : V.valuation (g₁ - g₂) < ctx.K_val ^ 3 := by
    have hgrat_eq : g₂ / g₁ = (u f₂ l₂ / u f₁ l₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) := by
      have h1 : D' * g₁ * (w f₁ - w l₁) = u f₁ l₁ := by
        have hd := ctx.H.E.dist f₁ l₁ ctx.G.f1l1
        dsimp only [g₁]; unfold force; field_simp [hD'_ne]; linear_combination hd
      have h2 : D' * g₂ * (w f₂ - w l₂) = u f₂ l₂ := by
        have hd := ctx.H.E.dist f₂ l₂ ctx.G.f2l2
        dsimp only [g₂]; unfold force; field_simp [hD'_ne]; linear_combination hd
      field_simp [hg1_ne, hU1_ne, hv2_ne]
      apply mul_left_cancel₀ hD'_ne
      linear_combination u f₁ l₁ * h2 - u f₂ l₂ * h1
    have hv_inv_o : V.valuation ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
      have := (val_inv_add_one_eq ctx.hv_lead).2; rw [inv_div] at this; rwa [this]
    have hgrat_o : V.valuation (g₂ / g₁ - 1) < ctx.K_val ^ 3 / ctx.H_val ^ 3 := by
      rw [hgrat_eq, show (u f₂ l₂ / u f₁ l₁) * ((w f₁ - w l₁) / (w f₂ - w l₂)) - 1 =
        (u f₂ l₂ / u f₁ l₁ + 1) * ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) -
        (u f₂ l₂ / u f₁ l₁ + 1) - ((w f₁ - w l₁) / (w f₂ - w l₂) + 1) by ring]
      exact V.valuation.map_sub_lt (V.valuation.map_sub_lt
        (by rw [map_mul]; exact (mul_lt_of_lt_one_right (div_pos (pow_pos hKp 3) (pow_pos hHp 3))
              (hv_inv_o.trans hKH3_lt1)).trans_le' (mul_le_mul_of_nonneg_right hDup_o.le zero_le))
        hDup_o) hv_inv_o
    rw [show g₁ - g₂ = -g₁ * (g₂ / g₁ - 1) by field_simp [hg1_ne]; ring,
      map_mul, V.valuation.map_neg, hg1_H3]
    calc ctx.H_val ^ 3 * V.valuation (g₂ / g₁ - 1) < ctx.H_val ^ 3 * (ctx.K_val ^ 3 / ctx.H_val ^ 3) :=
          mul_lt_mul_of_pos_left hgrat_o (pow_pos hHp 3)
      _ = ctx.K_val ^ 3 := mul_div_cancel₀ _ (pow_pos hHp 3).ne'
  -- Eq. (22): V(P^3 - Q^3) < K^3 => Lead V (P^3 / Q^3) 1, contradicting Lead V (P^2 / Q^2) (-1)!
  have hPQ3_lt : V.valuation (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3) < ctx.K_val ^ 3 := by
    have hlt2 : V.valuation ((2 : K) * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) < ctx.K_val ^ 3 := by
      rw [show (2 : K) * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3) =
        (g₁ - g₂ + 2 * (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3)) - (g₁ - g₂) by ring]
      exact V.valuation.map_sub_lt heq19_2_lt hg_o
    rwa [map_mul, val_two ctx.H.hv, one_mul] at hlt2
  have hQ_ne : u l₁ l₂ ≠ 0 := V.valuation.pos_iff.mp (hKp.trans_eq ctx.hK_eqQ.symm)
  have hL_P3Q3 : Lead V (u f₁ f₂ ^ 3 / u l₁ l₂ ^ 3) (1 : ℂ) := by
    change V.valuation (u f₁ f₂ ^ 3 / u l₁ l₂ ^ 3 - constC 1) < 1
    rw [map_one, show u f₁ f₂ ^ 3 / u l₁ l₂ ^ 3 - 1 = (u f₁ f₂ ^ 3 - u l₁ l₂ ^ 3) / u l₁ l₂ ^ 3 by
      field_simp [hQ_ne], V.valuation.map_div, map_pow, ctx.hK_eqQ, div_lt_one₀ (pow_pos hKp 3)]
    exact hPQ3_lt
  have hsq1 : Lead V ((u f₁ f₂ ^ 3 / u l₁ l₂ ^ 3) ^ 2) ((1 : ℂ) ^ 2) := by
    simpa only [pow_two] using hL_P3Q3.mul hL_P3Q3 ctx.H.hv
  have hcbm1 : Lead V ((u f₁ f₂ ^ 2 / u l₁ l₂ ^ 2) ^ 3) ((-1 : ℂ) ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using (ctx.hP2_Q2.mul ctx.hP2_Q2 ctx.H.hv).mul ctx.hP2_Q2 ctx.H.hv
  have hsame : (u f₁ f₂ ^ 3 / u l₁ l₂ ^ 3) ^ 2 = (u f₁ f₂ ^ 2 / u l₁ l₂ ^ 2) ^ 3 := by
    field_simp [hQ_ne]
  rw [hsame] at hsq1
  have h1m1 := Lead.unique hsq1 hcbm1 ctx.H.hv
  norm_num at h1m1

/-- Case C (`1 < H_val ∧ K_val < 1`): 2-pass `T = U/3 + o(M)` kills both `U` and `T`! -/
private lemma case_divergent_H_small_K (ctx : LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂)
    (hH_gt1 : 1 < ctx.H_val) (hK_lt1 : ctx.K_val < 1) : False := by
  have ⟨hA_H, hB_H, hg1_H3⟩ := ctx.hAB_div hH_gt1
  have hHp : 0 < ctx.H_val := zero_lt_one.trans hH_gt1
  have hUp : 0 < ctx.U_dup := hHp.trans ctx.hU_gt_H
  have hU_gt1 : 1 < ctx.U_dup := hH_gt1.trans ctx.hU_gt_H
  have hH_lt_U : ctx.H_val < ctx.U_dup := ctx.hU_gt_H
  have hK2U_H3 : ctx.K_val ^ 2 * ctx.U_dup = ctx.H_val ^ 3 := ctx.hK2U_g.trans hg1_H3
  have hsp : 0 < ctx.s_val := pos_of_mul_pos_right (ctx.H.bp.trans_eq ctx.hU3s.symm) zero_le
  set D : K := w f₁
  set D' : K := (z s₁ - z s₂) / 2
  set b₁ : K := force u w f₁ l₁ / D
  set b₂ : K := force u w f₂ l₂ / D
  set g₁ : K := force u z f₁ l₁ / D'
  set T : K := u f₁ l₁ + u f₂ l₂
  set U : K := u f₁ l₂ + u l₁ f₂
  have hD_val : V.valuation D = b := (ctx.hall f₁).2
  have hD_ne : D ≠ 0 := V.valuation.pos_iff.mp (ctx.H.bp.trans_eq hD_val.symm)
  have hD'_val : V.valuation D' = a := by
    dsimp only [D']; rw [V.valuation.map_div, ctx.G.hz12 s₁ (by simp) s₂ (by simp), val_two ctx.H.hv, div_one]
  have hD'_ne : D' ≠ 0 := V.valuation.pos_iff.mp (ctx.H.ap.trans_eq hD'_val.symm)
  have hU1_ne : u f₁ l₁ ≠ 0 := V.valuation.pos_iff.mp (hUp.trans_eq ctx.hU_eq1.symm)
  have hA_ne : u f₁ l₂ ≠ 0 := V.valuation.pos_iff.mp (hHp.trans_eq hA_H.symm)
  have hB_ne : u l₁ f₂ ≠ 0 := V.valuation.pos_iff.mp (hHp.trans_eq hB_H.symm)
  -- Error bounds: V(b_i - 1) < U_dup⁻¹, H^3 * (j/a) < 1, H * (j/a) < 1!
  have hs_div_b : ctx.s_val / b < ctx.U_dup⁻¹ := by
    rw [div_lt_iff₀ ctx.H.bp]
    calc ctx.s_val < ctx.U_dup ^ 2 * ctx.s_val :=
          (lt_mul_iff_one_lt_left hsp).mpr (one_lt_pow₀ hU_gt1 (by decide : 2 ≠ 0))
      _ = ctx.U_dup⁻¹ * (ctx.U_dup ^ 3 * ctx.s_val) := by
          rw [← mul_assoc, show ctx.U_dup ^ 3 = ctx.U_dup * ctx.U_dup ^ 2 from by rw [pow_succ', mul_comm],
            ← mul_assoc, inv_mul_cancel₀ hUp.ne', one_mul]
      _ = ctx.U_dup⁻¹ * b := by rw [ctx.hU3s]
  have hufs_lt (x s : I) (hsq : V.valuation (u x s) ^ 2 * ctx.U_dup = 1) :
      V.valuation (u x s) ^ 3 < ctx.U_dup⁻¹ := by
    apply (pow_lt_pow_iff_left₀ zero_le (inv_pos.mpr hUp).le (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, inv_pow]
    have h6 : V.valuation (u x s) ^ (3 * 2) = (ctx.U_dup ^ 3)⁻¹ := by
      apply mul_right_cancel₀ (pow_pos hUp 3).ne'
      rw [inv_mul_cancel₀ (pow_pos hUp 3).ne', show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul, ← mul_pow, hsq, one_pow]
    rw [h6, inv_lt_inv₀ (pow_pos hUp 3) (pow_pos hUp 2)]
    calc ctx.U_dup ^ 2 = ctx.U_dup ^ 2 * 1 := (mul_one _).symm
      _ < ctx.U_dup ^ 2 * ctx.U_dup := mul_lt_mul_of_pos_left hU_gt1 (pow_pos hUp 2)
      _ = ctx.U_dup ^ 3 := (pow_succ ctx.U_dup 2).symm
  have hab_lt : ctx.H_val / (a * b) < ctx.U_dup⁻¹ := by
    have h1 : ctx.H_val / (a * b) = ctx.H_val ^ 4 / ctx.U_dup ^ 4 := by
      rw [div_eq_div_iff (mul_pos ctx.H.ap ctx.H.bp).ne' (pow_pos hUp 4).ne',
        ctx.hU4_abg, hg1_H3, show ctx.H_val ^ 4 = ctx.H_val * ctx.H_val ^ 3 from by rw [pow_succ', mul_comm]]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [h1, div_lt_iff₀ (pow_pos hUp 4),
      show ctx.U_dup⁻¹ * ctx.U_dup ^ 4 = ctx.U_dup ^ 3 by
        rw [show ctx.U_dup ^ 4 = ctx.U_dup * ctx.U_dup ^ 3 from by rw [pow_succ', mul_comm],
          ← mul_assoc, inv_mul_cancel₀ hUp.ne', one_mul]]
    -- Wait: H^4 = H * K^2 * U < H * 1 * U < U^2 < U^3!
    calc ctx.H_val ^ 4 = ctx.H_val * ctx.H_val ^ 3 := by rw [pow_succ', mul_comm]
      _ = ctx.H_val * (ctx.K_val ^ 2 * ctx.U_dup) := by rw [hK2U_H3]
      _ ≤ ctx.H_val * (1 * ctx.U_dup) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_lt_one₀ zero_le hK_lt1 (by decide : 2 ≠ 0)).le zero_le) zero_le
      _ < ctx.U_dup * ctx.U_dup := by rw [one_mul]; exact mul_lt_mul_of_pos_right hH_lt_U hUp
      _ = ctx.U_dup ^ 2 * 1 := by rw [pow_two, mul_one]
      _ < ctx.U_dup ^ 2 * ctx.U_dup := mul_lt_mul_of_pos_left hU_gt1 (pow_pos hUp 2)
      _ = ctx.U_dup ^ 3 := (pow_succ ctx.U_dup 2).symm
  have hb1_lt : V.valuation (b₁ - 1) < ctx.U_dup⁻¹ := ctx.hb1_err.trans_lt (max_lt (hufs_lt f₁ s₁ ctx.huf1s1_sq) hab_lt)
  have hb2_lt : V.valuation (b₂ - 1) < ctx.U_dup⁻¹ :=
    ctx.hb2_err.trans_lt (max_lt hs_div_b (max_lt (hufs_lt f₂ s₂ ctx.huf2s2_sq) hab_lt))
  have hb1_val : V.valuation b₁ = 1 := by
    have hlt1 := hb1_lt.trans (inv_lt_one_of_one_lt₀ hU_gt1)
    rw [show b₁ = (b₁ - 1) + 1 by ring, V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hlt1), map_one]
  have hb1_ne : b₁ ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hb1_val.symm)
  have hbrat_lt : V.valuation (b₂ / b₁ - 1) < ctx.U_dup⁻¹ := by
    rw [show b₂ / b₁ - 1 = ((b₂ - 1) - (b₁ - 1)) / b₁ by field_simp [hb1_ne]; ring,
      V.valuation.map_div, hb1_val, div_one]
    exact V.valuation.map_sub_lt hb2_lt hb1_lt
  have hH3ja_lt1 : ctx.H_val ^ 3 * (ctx.j_val / a) < 1 := by
    rw [ctx.hja_eq, mul_div_assoc', div_lt_one₀ (pow_pos hUp 2)]
    calc ctx.H_val ^ 3 * ctx.K_val ^ 2 = (ctx.K_val ^ 2 * ctx.U_dup) * ctx.K_val ^ 2 := by rw [← hK2U_H3]
      _ < (1 * ctx.U_dup) * 1 := by
          have hK2 : ctx.K_val ^ 2 < 1 := pow_lt_one₀ zero_le hK_lt1 (by decide : 2 ≠ 0)
          exact mul_lt_mul' (mul_lt_mul_of_pos_right hK2 hUp).le hK2 zero_le (mul_pos zero_lt_one hUp)
      _ = ctx.U_dup * 1 := by rw [one_mul]
      _ < ctx.U_dup * ctx.U_dup := mul_lt_mul_of_pos_left hU_gt1 hUp
      _ = ctx.U_dup ^ 2 := (pow_two ctx.U_dup).symm
  have hHja_lt1 : ctx.H_val * (ctx.j_val / a) < 1 := by
    calc ctx.H_val * (ctx.j_val / a) ≤ ctx.H_val ^ 3 * (ctx.j_val / a) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hH_gt1.le (by decide : 3 ≠ 0)) zero_le
      _ < 1 := hH3ja_lt1
  -- Constancy of energy: V(T + U) ≤ 1!
  have hTU_le1 : V.valuation (T + U) ≤ 1 := by
    have hrew : T + U = constC (c : ℂ) -
        (constC (c : ℂ) - ((u s₁ s₂ + u s₁ l₁ + u s₂ l₂) + (u f₁ l₁ + u f₂ l₂) +
          (u f₁ l₂ + u l₁ f₂) + (u f₁ f₂ + u l₁ l₂))) -
        (u s₁ s₂ + u s₁ l₁ + u s₂ l₂) - (u f₁ f₂ + u l₁ l₂) := by dsimp only [T, U]; ring
    rw [hrew]
    have hu_s12 : V.valuation (u s₁ s₂) = 1 := by
      have h := ctx.hL_s12.unit ctx.H.hv (by norm_num); rw [map_pow] at h
      exact (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (by rw [one_pow]; exact h)
    exact V.valuation.map_sub_le (V.valuation.map_sub_le (V.valuation.map_sub_le
      (const_unit ctx.H.hv (c : ℂ) (Complex.ofReal_ne_zero.mpr ctx.hc.ne')).le ctx.henergy.le)
      (V.valuation.map_add_le (V.valuation.map_add_le hu_s12.le ctx.hl1.le) ctx.hl2.le))
      (V.valuation.map_add_le (ctx.hK_eqP.trans_lt hK_lt1).le (ctx.hK_eqQ.trans_lt hK_lt1).le)
  -- From hf1_zrow: V(g₁ + 2 * A^3) ≤ 1! From heq19_3: V(A^3 + B^3) = 1!
  have hg1_A3_le1 : V.valuation (g₁ + 2 * u f₁ l₂ ^ 3) ≤ 1 := by
    rw [show g₁ + 2 * u f₁ l₂ ^ 3 = (g₁ + 2 * u f₁ l₂ ^ 3 + 2 * u f₁ f₂ ^ 3 - 1) - 2 * u f₁ f₂ ^ 3 + 1 by ring]
    exact V.valuation.map_add_le (V.valuation.map_sub_le (ctx.hf1_zrow.trans hH3ja_lt1.le)
      (by rw [map_mul, val_two ctx.H.hv, one_mul, map_pow, ctx.hK_eqP]
          exact (pow_lt_one₀ zero_le hK_lt1 (by decide : 3 ≠ 0)).le)) (by simp)
  have hAB3_eq1 : V.valuation (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) = 1 := by
    have hlt1 : V.valuation (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) < 1 := by
      rw [show u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1 =
        ((u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) + (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) - 1) - (u f₁ f₂ ^ 3 + u l₁ l₂ ^ 3) by ring]
      exact V.valuation.map_sub_lt (ctx.heq19_3.trans_lt hH3ja_lt1)
        (V.valuation.map_add_lt (by rw [map_pow, ctx.hK_eqP]; exact pow_lt_one₀ zero_le hK_lt1 (by decide : 3 ≠ 0))
          (by rw [map_pow, ctx.hK_eqQ]; exact pow_lt_one₀ zero_le hK_lt1 (by decide : 3 ≠ 0)))
    rw [show u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 = (u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3 - 1) + 1 by ring,
      V.valuation.map_add_eq_of_lt_right (by simpa [map_one] using hlt1), map_one]
  -- Core 2-pass estimate: if 1 ≤ M ≤ H_val and V(T) ≤ M, then V(T - U / 3) < M!
  have hTU_est : ∀ M : V.ValueGroup, 1 ≤ M → M ≤ ctx.H_val → V.valuation T ≤ M →
      V.valuation (T - U / 3) < M := by
    intro M hM1 hMH hTM
    have hMp : 0 < M := zero_lt_one.trans_le hM1
    have hM_lt_U : M < ctx.U_dup := hMH.trans_lt hH_lt_U
    set δ : K := T / u f₁ l₁
    have hδ_le : V.valuation δ ≤ M / ctx.U_dup := by
      dsimp only [δ]; rw [V.valuation.map_div, ctx.hU_eq1]
      exact div_le_div_of_nonneg_right hTM zero_le
    have hδ_lt1 : V.valuation δ < 1 := hδ_le.trans_lt ((div_lt_one₀ hUp).mpr hM_lt_U)
    have h3ne : (3 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_three ctx.H.hv).symm)
    have hq_eq : u f₂ l₂ / u f₁ l₁ = -1 + δ := by dsimp only [δ, T]; field_simp [hU1_ne]; ring
    -- Exact algebraic identity: (-1 + δ)^3 * (D' * g₁ * (v₁ + v₂) / 3) = T + (u f₁ l₁ / 3)*(b₂/b₁ - 1) + u f₁ l₁ * (-δ^2 + δ^3/3)!
    have hExact : (u f₂ l₂ / u f₁ l₁) ^ 3 * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3) =
        T + (u f₁ l₁ / 3) * (b₂ / b₁ - 1) + u f₁ l₁ * (-δ ^ 2 + δ ^ 3 / 3) := by
      have h1 : D * b₁ = u f₁ l₁ ^ 3 * (w f₁ - w l₁) := by dsimp only [b₁]; unfold force; exact mul_div_cancel₀ _ hD_ne
      have h2 : D * b₂ = u f₂ l₂ ^ 3 * (w f₂ - w l₂) := by dsimp only [b₂]; unfold force; exact mul_div_cancel₀ _ hD_ne
      have h3 : D' * g₁ * (w f₁ - w l₁) = u f₁ l₁ := by
        have hd := ctx.H.E.dist f₁ l₁ ctx.G.f1l1
        dsimp only [g₁]; unfold force; field_simp [hD'_ne]; linear_combination hd
      have h4 : u f₂ l₂ ^ 3 * ((w f₁ - w l₁) + (w f₂ - w l₂)) =
          u f₁ l₁ ^ 3 * (w f₁ - w l₁) * ((b₂ / b₁ - 1) + 3 * δ - 3 * δ ^ 2 + δ ^ 3) := by
        have hsum : u f₂ l₂ ^ 3 * ((w f₁ - w l₁) + (w f₂ - w l₂)) =
            (u f₂ l₂ / u f₁ l₁) ^ 3 * (D * b₁) + D * b₂ := by
          rw [h1, h2, div_pow]; field_simp [hU1_ne]
        rw [hsum, hq_eq, ← h1]; field_simp [hb1_ne]; ring
      have h5 : (u f₂ l₂ / u f₁ l₁) ^ 3 * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂))) =
          u f₁ l₁ * ((b₂ / b₁ - 1) + 3 * δ - 3 * δ ^ 2 + δ ^ 3) := by
        rw [div_pow, show (u f₂ l₂ ^ 3 / u f₁ l₁ ^ 3) * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂))) =
          (D' * g₁ * (u f₂ l₂ ^ 3 * ((w f₁ - w l₁) + (w f₂ - w l₂)))) / u f₁ l₁ ^ 3 by ring, h4,
          show (D' * g₁ * (u f₁ l₁ ^ 3 * (w f₁ - w l₁) * (b₂ / b₁ - 1 + 3 * δ - 3 * δ ^ 2 + δ ^ 3))) / u f₁ l₁ ^ 3 =
            (D' * g₁ * (w f₁ - w l₁)) * (b₂ / b₁ - 1 + 3 * δ - 3 * δ ^ 2 + δ ^ 3) * (u f₁ l₁ ^ 3 / u f₁ l₁ ^ 3) by ring,
          div_self (pow_ne_zero 3 hU1_ne), mul_one, h3]
      have hT_eq : u f₁ l₁ * δ = T := mul_div_cancel₀ _ hU1_ne
      calc (u f₂ l₂ / u f₁ l₁) ^ 3 * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3)
          = ((u f₂ l₂ / u f₁ l₁) ^ 3 * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)))) / 3 := by ring
        _ = (u f₁ l₁ * ((b₂ / b₁ - 1) + 3 * δ - 3 * δ ^ 2 + δ ^ 3)) / 3 := by rw [h5]
        _ = (u f₁ l₁ * δ) + (u f₁ l₁ / 3) * (b₂ / b₁ - 1) + u f₁ l₁ * (-δ ^ 2 + δ ^ 3 / 3) := by
            field_simp [h3ne]; ring
        _ = _ := by rw [hT_eq]
    have hq3_val : V.valuation ((u f₂ l₂ / u f₁ l₁) ^ 3) = 1 := by
      rw [map_pow, V.valuation.map_div, ctx.hU_eq2, ctx.hU_eq1, div_self hUp.ne', one_pow]
    -- Bound V(D' * g₁ * (v₁ + v₂) / 3) ≤ M!
    have hUδ2_lt : V.valuation (u f₁ l₁ * (-δ ^ 2 + δ ^ 3 / 3)) < M := by
      rw [map_mul, ctx.hU_eq1]
      have hle : V.valuation (-δ ^ 2 + δ ^ 3 / 3) ≤ V.valuation δ ^ 2 := by
        apply V.valuation.map_add_le (by rw [V.valuation.map_neg, map_pow])
        rw [V.valuation.map_div, val_three ctx.H.hv, div_one, map_pow, pow_succ]
        exact (mul_le_of_le_one_right zero_le hδ_lt1.le)
      calc ctx.U_dup * V.valuation (-δ ^ 2 + δ ^ 3 / 3) ≤ ctx.U_dup * V.valuation δ ^ 2 :=
            mul_le_mul_of_nonneg_left hle zero_le
        _ ≤ ctx.U_dup * (M / ctx.U_dup) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hδ_le 2) zero_le
        _ = M * (M / ctx.U_dup) := by
            rw [div_pow, mul_div_assoc', pow_two ctx.U_dup, mul_div_mul_left _ _ hUp.ne', pow_two, mul_div_assoc']
        _ < M * 1 := mul_lt_mul_of_pos_left ((div_lt_one₀ hUp).mpr hM_lt_U) hMp
        _ = M := mul_one M
    have hUb_lt : V.valuation ((u f₁ l₁ / 3) * (b₂ / b₁ - 1)) < M := by
      rw [map_mul, V.valuation.map_div, ctx.hU_eq1, val_three ctx.H.hv, div_one]
      calc ctx.U_dup * V.valuation (b₂ / b₁ - 1) < ctx.U_dup * ctx.U_dup⁻¹ := mul_lt_mul_of_pos_left hbrat_lt hUp
        _ = 1 := mul_inv_cancel₀ hUp.ne'
        _ ≤ M := hM1
    have hgv_leM : V.valuation (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3) ≤ M := by
      have h1 := congrArg V.valuation hExact
      rw [map_mul, hq3_val, one_mul] at h1
      rw [h1]
      exact V.valuation.map_add_le (V.valuation.map_add_le hTM hUb_lt.le) hUδ2_lt.le
    have hT_gv_lt : V.valuation (T + D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3) < M := by
      have hrew : T + D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3 =
          ((u f₂ l₂ / u f₁ l₁) ^ 3 + 1) * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3) -
          (u f₁ l₁ / 3) * (b₂ / b₁ - 1) - u f₁ l₁ * (-δ ^ 2 + δ ^ 3 / 3) := by
        linear_combination -hExact
      rw [hrew]
      apply V.valuation.map_sub_lt (V.valuation.map_sub_lt _ hUb_lt) hUδ2_lt
      rw [map_mul, val_pow3_add_one_eq ctx.H.hv ctx.hDup_lead]
      have hq_eq' : u f₂ l₂ / u f₁ l₁ + 1 = δ := by linear_combination hq_eq
      rw [hq_eq']
      calc V.valuation δ * V.valuation (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3)
          ≤ V.valuation δ * M := mul_le_mul_of_nonneg_left hgv_leM zero_le
        _ < 1 * M := mul_lt_mul_of_pos_right hδ_lt1 hMp
        _ = M := one_mul M
    -- Replace D' * g₁ by -2 D' * A^3 = -(z s₁ - z s₂) * A^3, then apply heq21 and exact identity!
    have h2D'_eq : 2 * D' = z s₁ - z s₂ := mul_div_cancel₀ _ (V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_two ctx.H.hv).symm))
    have hsub_A3 : V.valuation (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3 +
        u f₁ l₂ ^ 3 * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / 3) < M := by
      have hg1_ne : g₁ ≠ 0 := V.valuation.pos_iff.mp ((pow_pos hHp 3).trans_eq hg1_H3.symm)
      have hrew : D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3 +
          u f₁ l₂ ^ 3 * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / 3 =
          ((g₁ + 2 * u f₁ l₂ ^ 3) / g₁) * (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3) := by
        rw [← h2D'_eq]; field_simp [hg1_ne]
      rw [hrew, map_mul, V.valuation.map_div, hg1_H3]
      have hlt1 : V.valuation (g₁ + 2 * u f₁ l₂ ^ 3) / ctx.H_val ^ 3 < 1 :=
        (div_lt_one₀ (pow_pos hHp 3)).mpr (hg1_A3_le1.trans_lt (one_lt_pow₀ hH_gt1 (by decide : 3 ≠ 0)))
      calc V.valuation (g₁ + 2 * u f₁ l₂ ^ 3) / ctx.H_val ^ 3 *
            V.valuation (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3)
          ≤ V.valuation (g₁ + 2 * u f₁ l₂ ^ 3) / ctx.H_val ^ 3 * M := mul_le_mul_of_nonneg_left hgv_leM zero_le
        _ < 1 * M := mul_lt_mul_of_pos_right hlt1 hMp
        _ = M := one_mul M
    have h21 := ctx.heq21 ctx.H_val hHp hA_H hB_H
    have hsub_21 : V.valuation (u f₁ l₂ ^ 3 * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / 3 -
        u f₁ l₂ ^ 3 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) / 3) < M := by
      rw [show u f₁ l₂ ^ 3 * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / 3 -
        u f₁ l₂ ^ 3 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) / 3 =
        (u f₁ l₂ ^ 3 / 3) * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) - ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2)) by ring,
        map_mul, V.valuation.map_div, map_pow, hA_H, val_three ctx.H.hv, div_one]
      calc ctx.H_val ^ 3 * V.valuation ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂)) -
              ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2))
          ≤ ctx.H_val ^ 3 * (ctx.H_val⁻¹ ^ 2 * (ctx.j_val / a)) := mul_le_mul_of_nonneg_left h21 zero_le
        _ = ctx.H_val * (ctx.j_val / a) := by
            rw [inv_pow, ← mul_assoc, show ctx.H_val ^ 3 = ctx.H_val * ctx.H_val ^ 2 from by rw [pow_succ', mul_comm],
              mul_assoc ctx.H_val, mul_inv_cancel₀ (pow_pos hHp 2).ne', mul_one]
        _ < 1 := hHja_lt1
        _ ≤ M := hM1
    have hsub_id : V.valuation (u f₁ l₂ ^ 3 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) / 3 - U / 3) < M := by
      have hid : u f₁ l₂ ^ 3 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) / 3 - U / 3 =
          -(u f₁ l₂ ^ 3 + u l₁ f₂ ^ 3) / (3 * u l₁ f₂ ^ 2) := by
        dsimp only [U]; field_simp [hA_ne, hB_ne, h3ne]; ring
      rw [hid, V.valuation.map_div, V.valuation.map_neg, map_mul, val_three ctx.H.hv, one_mul,
        map_pow, hB_H, hAB3_eq1, one_div]
      exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hH_gt1 (by decide : 2 ≠ 0))).trans_le hM1
    rw [show T - U / 3 = (T + D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3) -
      (D' * g₁ * ((w f₁ - w l₁) + (w f₂ - w l₂)) / 3 + u f₁ l₂ ^ 3 * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / 3) +
      (u f₁ l₂ ^ 3 * ((z s₁ - z s₂) * ((w f₁ - w l₁) + (w f₂ - w l₂))) / 3 - u f₁ l₂ ^ 3 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) / 3) +
      (u f₁ l₂ ^ 3 * ((u f₁ l₂)⁻¹ ^ 2 - (u l₁ f₂)⁻¹ ^ 2) / 3 - U / 3) by ring]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt hT_gv_lt hsub_A3) hsub_21) hsub_id
  -- Pass 1 (M = H_val): V(T) ≤ H_val => V(T - U/3) < H_val => V(U) < H_val => B/A → -1 => V(U) = H⁻² < 1!
  have hT_leH : V.valuation T ≤ ctx.H_val := by
    rw [show T = (T + U) - U by ring]
    exact V.valuation.map_sub_le (hTU_le1.trans hH_gt1.le) (V.valuation.map_add_le hA_H.le hB_H.le)
  have hU_ltH : V.valuation U < ctx.H_val := by
    have h43 : (4 : K) / 3 * U = (T + U) - (T - U / 3) := by
      have h3ne' : (3 : K) ≠ 0 := V.valuation.pos_iff.mp (zero_lt_one.trans_eq (val_three ctx.H.hv).symm)
      field_simp [h3ne']; ring
    have hlt := V.valuation.map_sub_lt (hTU_le1.trans_lt hH_gt1) (hTU_est ctx.H_val hH_gt1.le le_rfl hT_leH)
    rw [← h43, map_mul, V.valuation.map_div, val_four ctx.H.hv, val_three ctx.H.hv, div_one, one_mul] at hlt
    exact hlt
  have hBA_lead : V.valuation (u l₁ f₂ / u f₁ l₂ + 1) < 1 := by
    rw [show u l₁ f₂ / u f₁ l₂ + 1 = U / u f₁ l₂ by dsimp only [U]; field_simp [hA_ne]; ring,
      V.valuation.map_div, hA_H, div_lt_one₀ hHp]
    exact hU_ltH
  have hU_lt1 : V.valuation U < 1 := by
    have hU_eq : V.valuation U = (ctx.H_val ^ 2)⁻¹ := by
      apply mul_right_cancel₀ (pow_pos hHp 2).ne'
      rw [inv_mul_cancel₀ (pow_pos hHp 2).ne', ← val_cube_add_eq ctx.H.hv hHp hA_H hBA_lead, hAB3_eq1]
    rw [hU_eq]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hH_gt1 (by decide : 2 ≠ 0))
  -- Pass 2 (M = 1): V(T) ≤ 1 => V(T - U/3) < 1 => V(T) < 1 => energy_contradiction!
  have hT_le1 : V.valuation T ≤ 1 := by
    rw [show T = (T + U) - U by ring]
    exact V.valuation.map_sub_le hTU_le1 hU_lt1.le
  have hT_lt1 : V.valuation T < 1 := by
    rw [show T = (T - U / 3) + U / 3 by ring]
    exact V.valuation.map_add_lt (hTU_est 1 le_rfl hH_gt1.le hT_le1)
      (by rw [V.valuation.map_div, val_three ctx.H.hv, div_one]; exact hU_lt1)
  exact energy_contradiction ctx hT_lt1 hK_lt1 (Lead.zero hU_lt1) (by norm_num)

/-! ### Part 5: Main Theorem — No equal-mass `[[2, 2], [1, 1]]` repeated-row configuration exists! -/

/-- Main Theorem: No equal-mass planar 6-body central configuration (`μ = 1`) can have a
`[[2, 2], [1, 1]]` repeated-row quiet cell pattern (`Cells 1 ∧ AllSix`). -/
theorem equal_repeated_row_impossible {s₁ s₂ x₁ y₁ x₂ y₂ : I}
    (G : RepeatedRowData V z w a b s₁ s₂ x₁ y₁ x₂ y₂)
    (H : Window 1 c u z w V a b) (hc : 0 < c)
    (strict : (5 * (2 + (1 : ℝ))) ^ 3 < (5 + (1 : ℝ)) * c ^ 3)
    (C : Cells 1 V u z w a b) (hall : AllSix V z w a b) : False := by
  have hkill_ctx {f₁ l₁ f₂ l₂ : I} (ctx : LinkedCtx V c u z w a b s₁ s₂ f₁ l₁ f₂ l₂) : False := by
    by_cases hH_gt1 : 1 < ctx.H_val
    · by_cases hK_ge1 : 1 ≤ ctx.K_val
      · exact case_divergent_H_big_K ctx hH_gt1 hK_ge1
      · exact case_divergent_H_small_K ctx hH_gt1 (lt_of_not_ge hK_ge1)
    · exact case_bounded_H ctx (le_antisymm (le_of_not_gt hH_gt1) ctx.hH_ge1)
  rcases G.col1_unique_vertical_link H C hall with ⟨hl1, hf1, hL1⟩ | ⟨hf1, hl1, hL1⟩
  · rcases G.flipCols.col1_unique_vertical_link H C hall with ⟨hl2, hf2, hL2⟩ | ⟨hf2, hl2, hL2⟩
    · exact hkill_ctx (G.build_linked_ctx H hc strict C hall hl1 hf1 hl2 hf2 hL1 hL2)
    · exact hkill_ctx (G.swapCol2.build_linked_ctx H hc strict C hall hl1 hf1 hf2 hl2 hL1 hL2)
  · rcases G.flipCols.col1_unique_vertical_link H C hall with ⟨hl2, hf2, hL2⟩ | ⟨hf2, hl2, hL2⟩
    · exact hkill_ctx (G.swapCol1.build_linked_ctx H hc strict C hall hf1 hl1 hl2 hf2 hL1 hL2)
    · exact hkill_ctx (G.swapCol1.swapCol2.build_linked_ctx H hc strict C hall hf1 hl1 hf2 hl2 hL1 hL2)

end RepeatedRowData

end
end Six.Radial
#print axioms Six.Radial.RepeatedRowData.equal_repeated_row_impossible


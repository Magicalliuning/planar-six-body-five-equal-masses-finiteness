import Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The platform fixes inertia. Dr.Jo, Zenodo 25166170 §1, fixes the force
coefficient. All maps below keep the labels and work on the collinear locus. -/
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

abbrev Config := Fin 6 → Vec2
abbrev Data15 := PairIdx → ℝ

def inertia (μ : ℝ) (q : Config) := ∑ i, mass μ i * ‖q i‖ ^ 2

def Bal (μ a : ℝ) (q : Config) : Prop :=
  ∀ i : Fin 6, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -a • q i

def UnitForce (μ : ℝ) (q : Config) : Prop :=
  Function.Injective q ∧ (∑ i, mass μ i • q i = 0) ∧ Bal μ 1 q

def shapes (μ : ℝ) : Set Data15 :=
  {d | ∃ q, UnitForce μ q ∧ d = squaredDistanceVector q}

def dil (s : ℝ) (q : Config) : Config := fun i => s • q i
def scale (s : ℝ) (d : Data15) : Data15 := fun e => s ^ 2 * d e

variable {μ a s : ℝ} {q : Config}

lemma erase_iff : Bal μ a q ↔ ∀ i, ∑ j ∈ Finset.univ.erase i,
    (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -a • q i := by
  simp [Bal, Finset.sum_erase_eq_sub (Finset.mem_univ _)]

lemma scale_dist (hs : 0 < s) (q : Config) :
    squaredDistanceVector (dil s q) = scale s (squaredDistanceVector q) := by
  funext e
  simp [squaredDistanceVector, dil, scale, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, mul_pow]

lemma scale_inertia (hs : 0 < s) :
    inertia μ (dil s q) = s ^ 2 * inertia μ q := by
  unfold inertia
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dil, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  ring

lemma scale_inj (hs : 0 < s) (h : Function.Injective q) :
    Function.Injective (dil s q) :=
  fun _ _ he => h (smul_right_injective _ hs.ne' he)

lemma scale_center (s : ℝ) (hc : ∑ i, mass μ i • q i = 0) :
    ∑ i, mass μ i • dil s q i = 0 := by
  simp_rw [dil, smul_comm (mass μ _) s, ← Finset.smul_sum, hc, smul_zero]

lemma scale_bal (hs : 0 < s) (h : Bal μ a q) : Bal μ (a / s ^ 3) (dil s q) := by
  intro i
  calc
    _ = (s / s ^ 3) • ∑ j : Fin 6,
        (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dil, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
        mul_pow, smul_smul, div_eq_mul_inv, mul_inv_rev]
      congr 1
      ring
    _ = _ := by
      rw [h i, dil, smul_smul, smul_smul]
      congr 1
      ring

lemma mass_pos (hm : 0 < μ) (i : Fin 6) : 0 < mass μ i := by
  unfold mass
  split <;> positivity

lemma inertia_pos (hm : 0 < μ) (h : Function.Injective q) : 0 < inertia μ q := by
  have hn : ∃ i, q i ≠ 0 := by
    by_contra! hh
    exact (by decide : (0 : Fin 6) ≠ 1) (h ((hh 0).trans (hh 1).symm))
  obtain ⟨i, hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (mass_pos hm j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (mass_pos hm i) (pow_pos (norm_pos_iff.mpr hi) _)⟩

def len (d : Data15) (i j : Fin 6) : ℝ :=
  if h : i < j then Real.sqrt (d ⟨(i,j),h⟩)
  else if h : j < i then Real.sqrt (d ⟨(j,i),h⟩) else 0

lemma len_dist (q : Config) (i j : Fin 6) :
    len (squaredDistanceVector q) i j = ‖q j - q i‖ := by
  unfold len
  split
  · simp [squaredDistanceVector, Real.sqrt_sq (norm_nonneg _), norm_sub_rev (q i)]
  · split
    · simp [squaredDistanceVector, Real.sqrt_sq (norm_nonneg _)]
    · have : i = j := by omega
      simp [this]

def potential (μ : ℝ) (d : Data15) : ℝ :=
  (∑ i, ∑ j, mass μ i * mass μ j / len d i j) / 2

lemma virial (h : Bal μ a q) :
    potential μ (squaredDistanceVector q) = a * inertia μ q := by
  let f := fun i j => mass μ i * inner ℝ (q i)
    ((mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i))
  have row : ∑ i, ∑ j, f i j = -(a * inertia μ q) := by
    rw [inertia, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [f]
    rw [← Finset.mul_sum, ← inner_sum, h i, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have pair (i j : Fin 6) : mass μ i * mass μ j / len (squaredDistanceVector q) i j =
      -(f i j + f j i) := by
    rw [len_dist]
    by_cases hij : q j = q i
    · simp [f, hij]
    have hn := (norm_sub_pos_iff.mpr hij).ne'
    have he : inner ℝ (q j) (q j - q i) - inner ℝ (q i) (q j - q i) =
        ‖q j - q i‖ ^ 2 := by rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    dsimp [f]
    rw [norm_sub_rev (q i), ← neg_sub (q j) (q i), real_inner_smul_right,
      real_inner_smul_right, inner_neg_right]
    field_simp
    linear_combination mass μ i * mass μ j * (-he)
  unfold potential
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i), row]
  ring

def toForce (μ : ℝ) (d : Data15) : Data15 :=
  scale (potential μ d ^ ((↑(3 : ℕ) : ℝ)⁻¹)) d

def toInertia (μ : ℝ) (d : Data15) : Data15 :=
  scale (Real.sqrt (potential μ d))⁻¹ d

theorem toForce_mem {d : Data15} (hd : d ∈ distanceSet μ) : toForce μ d ∈ shapes μ := by
  obtain ⟨q, ⟨hi,hc,hu,w,hw,h⟩,rfl⟩ := hd
  have hb : Bal μ (w^2) q := erase_iff.mpr h
  have hv : potential μ (squaredDistanceVector q) = w^2 := by
    rw [virial hb, show inertia μ q = 1 from hu, mul_one]
  let r := (w ^ 2) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have h3 : r ^ 3 = w^2 := Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide)
  have H := scale_bal hr hb
  rw [h3, div_self (by positivity : w^2 ≠ 0)] at H
  refine ⟨dil r q, ⟨scale_inj hr hi, scale_center r hc, H⟩, ?_⟩
  rw [toForce, hv, scale_dist hr]

theorem toInertia_mem (hm : 0 < μ) {d : Data15} (hd : d ∈ shapes μ) :
    toInertia μ d ∈ distanceSet μ := by
  obtain ⟨q, ⟨hi,hc,h⟩,rfl⟩ := hd
  have hp := inertia_pos hm hi
  let r := (Real.sqrt (inertia μ q))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hu : inertia μ (dil r q) = 1 := by
    rw [scale_inertia hr, show r = (Real.sqrt (inertia μ q))⁻¹ from rfl, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hb := scale_bal hr h
  refine ⟨dil r q, ⟨scale_inj hr hi, scale_center r hc, hu,
    Real.sqrt (1 / r ^ 3), by positivity, erase_iff.mp ?_⟩, ?_⟩
  · rw [Real.sq_sqrt (by positivity : 0 ≤ 1 / r ^ 3)]
    exact hb
  · rw [toInertia, virial h, one_mul, scale_dist hr]

lemma scale_cancel (hs : 0 < s) (d : Data15) : scale s⁻¹ (scale s d) = d := by
  funext e
  simp [scale, hs.ne']

theorem inertia_roundtrip {d : Data15} (hd : d ∈ distanceSet μ) :
    toInertia μ (toForce μ d) = d := by
  obtain ⟨q, ⟨_,_,hu,w,hw,h⟩,rfl⟩ := hd
  have hb : Bal μ (w^2) q := erase_iff.mpr h
  have hu' : inertia μ q = 1 := hu
  let r := (w ^ 2) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have h3 : r ^ 3 = w^2 := Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide)
  have H := scale_bal hr hb
  rw [h3, div_self (by positivity : w^2 ≠ 0)] at H
  have eq : toForce μ (squaredDistanceVector q) = squaredDistanceVector (dil r q) := by
    rw [toForce, virial hb, hu', mul_one, scale_dist hr]
  rw [eq, toInertia, virial H, one_mul, scale_inertia hr, hu', mul_one,
    Real.sqrt_sq hr.le, scale_dist hr, scale_cancel hr]

theorem force_roundtrip (hm : 0 < μ) {d : Data15} (hd : d ∈ shapes μ) :
    toForce μ (toInertia μ d) = d := by
  obtain ⟨q, ⟨hi,_,h⟩,rfl⟩ := hd
  have hp := inertia_pos hm hi
  let r := (Real.sqrt (inertia μ q))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hu : inertia μ (dil r q) = 1 := by
    rw [scale_inertia hr]
    unfold r
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have eq : toInertia μ (squaredDistanceVector q) = squaredDistanceVector (dil r q) := by
    rw [toInertia, virial h, one_mul, scale_dist hr]
  have hc : (1 / r ^ 3) ^ ((↑(3 : ℕ) : ℝ)⁻¹) = r⁻¹ := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide), inv_pow r, one_div]
  rw [eq, toForce, virial (scale_bal hr h), hu, mul_one, hc, scale_dist hr, scale_cancel hr]

theorem normalize_iff (hm : 0 < μ) : (distanceSet μ).Finite ↔ (shapes μ).Finite := by
  constructor
  · intro h
    exact (h.image (toForce μ)).subset fun d hd =>
      ⟨_, toInertia_mem hm hd, force_roundtrip hm hd⟩
  · intro h
    exact (h.image (toInertia μ)).subset fun d hd =>
      ⟨_, toForce_mem hd, inertia_roundtrip hd⟩

theorem shape_pos {d : Data15} (hd : d ∈ shapes μ) (e : PairIdx) : 0 < d e := by
  obtain ⟨q, h, rfl⟩ := hd
  exact pow_pos (norm_sub_pos_iff.mpr (h.1.ne e.property.ne)) _

end
end Six
#print axioms Six.normalize_iff
#print axioms Six.inertia_roundtrip
#print axioms Six.force_roundtrip

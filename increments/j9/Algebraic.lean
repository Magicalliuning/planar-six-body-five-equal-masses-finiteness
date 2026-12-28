import Bridge
import Energy

/-! Real configurations produce an algebraic obstruction over a valued
extension of ℂ. No conjugacy or positivity is assumed in the residue field.
The single constant c is constrained by a real, strict inequality. -/
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

abbrev Point := Fin 6 → K
abbrev Edges := Fin 6 → Fin 6 → K

def m (μ : ℝ) (i : Fin 6) := constC (mass μ i)
def sep (z w : Point) (e : PairIdx) :=
  (z e.val.1 - z e.val.2) * (w e.val.1 - w e.val.2)

def Rows (μ : ℝ) (u : Edges) (z : Point) : Prop :=
  ∑ i, m μ i * z i = 0 ∧ ∀ i, ∑ j, m μ j * u i j ^ 3 * (z i - z j) = z i

structure Equations (μ c : ℝ) (u : Edges) (z w : Point) : Prop where
  symm : ∀ i j, u i j = u j i
  diag : ∀ i, u i i = 0
  dist : ∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1
  left : Rows μ u z
  right : Rows μ u w
  energy : ∑ i, ∑ j, m μ i * m μ j * u i j = 2 * constC c

def AlgebraicPole (μ : ℝ) : Prop :=
  ∃ (c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K),
    0 < c ∧ (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 ∧ Equations μ c u z w ∧
    underC V ∧ Bad V (sep z w)

variable {μ : ℝ} {q : ℕ → Config}

def planar (a : ℂ) : Vec2 →ₗ[ℝ] ℂ where
  toFun x := x 0 + a * x 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring

lemma planar_mul (x : Vec2) :
    planar Complex.I x * planar (-Complex.I) x = (↑(‖x‖ ^ 2) : ℂ) := by
  simp [planar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  linear_combination - (x 1 : ℂ) ^ 2 * Complex.I_sq

def lifts (q : ℕ → Config) (a : ℂ) : Point := fun i => seqC fun n => planar a (q n i)
def invdist (q : ℕ → Config) : Edges :=
  fun i j => seqR fun n => ‖q n j - q n i‖⁻¹

lemma lift_rows (h : ∀ n, UnitForce μ (q n)) (a : ℂ) : Rows μ (invdist q) (lifts q a) := by
  let b : Fin 6 → ℕ → ℂ := fun i _ => mass μ i
  let p : Fin 6 → ℕ → ℂ := fun i n => planar a (q n i)
  let v : Fin 6 → Fin 6 → ℕ → ℂ := fun i j n => ((‖q n j - q n i‖ : ℂ))⁻¹
  have cen : ∑ i, b i * p i = 0 := by
    funext n
    have H := congrArg (planar a) (h n).2.1
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, b, p, map_sum, map_smul,
      map_zero, Complex.real_smul] using H
  have e (i) : ∑ j, b j * v i j ^ 3 * (p i - p j) = p i := by
    funext n
    have H := congrArg (planar a) ((h n).2.2 i)
    simp only [map_sum, map_smul, map_sub, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at H
    rw [Finset.sum_apply, ← neg_inj, ← H, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, b, p, v, div_eq_mul_inv, inv_pow]
    ring
  have Hv (i j) : invdist q i j = seqC (v i j) := by
    simp [invdist, seqR_as_C, v]
  constructor
  · change ∑ i, seqC (b i) * seqC (p i) = 0
    simpa only [map_sum, map_mul, map_zero] using congrArg seqC cen
  · intro i
    simp_rw [Hv]
    change ∑ j, seqC (b j) * seqC (v i j) ^ 3 * (seqC (p i) - seqC (p j)) = seqC (p i)
    simpa only [map_sum, map_mul, map_sub, map_pow] using congrArg seqC (e i)

lemma lift_sep (q : ℕ → Config) (i j : Fin 6) :
    (lifts q Complex.I i - lifts q Complex.I j) *
      (lifts q (-Complex.I) i - lifts q (-Complex.I) j) =
      seqR (fun n => ‖q n i - q n j‖ ^ 2) := by
  unfold lifts
  rw [← map_sub, ← map_sub, ← map_mul, seqR_as_C]
  congr 1
  funext n
  simp only [Pi.mul_apply, Pi.sub_apply, ← map_sub, planar_mul]

lemma lift_energy :
    ∑ i, ∑ j, m μ i * m μ j * invdist q i j =
      2 * seqR (fun n => potential μ (squaredDistanceVector (q n))) := by
  let b : Fin 6 → ℕ → ℝ := fun i _ => mass μ i
  let v : Fin 6 → Fin 6 → ℕ → ℝ := fun i j n => ‖q n j - q n i‖⁻¹
  have H : ∑ i, ∑ j, b i * b j * v i j =
      2 * (fun n => potential μ (squaredDistanceVector (q n))) := by
    funext n
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.ofNat_apply, b, v, potential,
      len_dist, div_eq_mul_inv]
    ring
  change ∑ i, ∑ j, seqR (b i) * seqR (b j) * seqR (v i j) = _
  simpa only [map_sum, map_mul, map_ofNat] using congrArg seqR H

theorem produce_equations (h : ∀ n, UnitForce μ (q n)) (c : ℝ)
    (hc : seqR (fun n => potential μ (squaredDistanceVector (q n))) = constC c) :
    Equations μ c (invdist q) (lifts q Complex.I) (lifts q (-Complex.I)) := by
  constructor
  · intro i j
    unfold invdist
    congr 1
    funext n
    rw [norm_sub_rev]
  · intro i
    simp [invdist, show (fun _ : ℕ => (0 : ℝ)) = 0 from rfl]
  · intro i j hij
    rw [lift_sep, invdist, ← map_pow, ← map_mul, ← map_one seqR]
    congr 1
    funext n
    have hn := (norm_sub_pos_iff.mpr ((h n).1.ne hij)).ne'
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply, norm_sub_rev (q n j),
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hn)]
  · exact lift_rows h _
  · exact lift_rows h _
  · rw [lift_energy, hc]

theorem algebraic_of_infinite (hm : 0 < μ) (h : (distanceSet μ).Infinite) :
    AlgebraicPole μ := by
  obtain ⟨d,V,hd,hV,hbad⟩ := (pole_iff hm).mp h
  choose q hq he using hd
  let f := fun n => potential μ (squaredDistanceVector (q n))
  obtain ⟨z,hz⟩ := finite_constantR (energy_finite hm) (f := f)
    (fun n => ⟨_, ⟨q n,hq n,rfl⟩, rfl⟩)
  obtain ⟨n,hn⟩ := (seqC_const_iff (f := fun n => (f n : ℂ)) |>.mp hz).exists
  have H : seqR f = constC (inertia μ (q n)) := by
    rw [hz, ← hn]
    simp only [f, virial (hq n).2.2, one_mul]
  refine ⟨_, _, _, _, V, inertia_pos hm (hq n).1, energy_cube hm (hq n),
    produce_equations hq _ H, hV, ?_⟩
  have E : sep (lifts q Complex.I) (lifts q (-Complex.I)) = lifted d := by
    funext e
    rw [sep, lift_sep, lifted]
    congr 1
    funext n
    rw [he n]
    rfl
  rw [E]
  exact hbad

end
end Six
#print axioms Six.algebraic_of_infinite

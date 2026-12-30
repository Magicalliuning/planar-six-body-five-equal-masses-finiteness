import TomarStatement
import Algebraic
/-! A statement-level comparison with Tejasvi Singh Tomar,
smale6-six-bodies, tag v1.2, statement/C133N6/StatementV1.lean.
Only the public statement file is imported. This module proves an
implication and invokes no external proof or numerical certificate. -/
namespace Six.Format
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open C133N6
noncomputable section
variable {μ : ℝ} {q : Config} {f g : Conf 6}

def encode (q : Config) : Conf 6 := fun i => planar Complex.I (q i)

lemma coord_re (x : Vec2) : (planar Complex.I x).re = x 0 := by simp [planar]
lemma coord_im (x : Vec2) : (planar Complex.I x).im = x 1 := by simp [planar]

lemma norm_coord (x : Vec2) : ‖planar Complex.I x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,coord_re,coord_im,
      EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  ring

lemma encode_dist (q : Config) (i j : Fin 6) :
    ‖encode q i-encode q j‖ = ‖q i-q j‖ := by
  rw [encode,encode,← map_sub,norm_coord]

lemma encode_isCC (h : IsCentralConfig μ q) : IsCC (mass μ) (encode q) := by
  have inj : CollisionFree (encode q) := by
    intro i j ij
    apply sub_ne_zero.mp
    apply norm_ne_zero_iff.mp
    rw [encode_dist]
    exact (norm_sub_pos_iff.mpr (h.1.ne ij)).ne'
  obtain ⟨ω,_,eq⟩ := h.2.2.2
  refine ⟨inj,ω^2,0,?_⟩
  intro i
  have row := congrArg (planar Complex.I) (eq i)
  simp only [map_sum,map_smul,Complex.real_smul,map_sub,Complex.ofReal_neg] at row
  rw [sub_zero,Complex.ofReal_mul,mul_comm _ (↑(mass μ i) : ℂ),mul_assoc]
  have expr : ((ω^2:ℝ):ℂ)*encode q i =
      -∑ j ∈ Finset.univ.erase i, ((mass μ j / ‖q j-q i‖^3:ℝ):ℂ) *
        (encode q j-encode q i) := by
    apply eq_neg_iff_add_eq_zero.mpr
    unfold encode
    rw [row,neg_mul,add_neg_cancel]
  rw [expr,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [encode_dist,norm_sub_rev (q i)]
  push_cast
  ring

def energyScale (μ : ℝ) (q : Conf 6) :=
  ∑ i, ∑ j, mass μ i * mass μ j * ‖q j-q i‖^2

lemma scale_normal (h : IsCentralConfig μ q) : energyScale μ (encode q) = 2*(5+μ) := by
  unfold energyScale
  simp_rw [encode_dist]
  rw [pair_inertia h.2.1,show inertia μ q=1 from h.2.2.1,mul_one]

lemma similar_factor {n : ℕ} {f g : Conf n} (h : Similar f g) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, ‖g i-g j‖^2 = r*‖f i-f j‖^2 := by
  obtain ⟨a,b,na,e⟩ := h
  refine ⟨‖a‖^2,pow_pos (norm_pos_iff.mpr na) 2,?_⟩
  intro i j
  rcases e with e|e
  · rw [e,e,add_sub_add_right_eq_sub,← mul_sub,norm_mul,mul_pow]
  · rw [e,e,add_sub_add_right_eq_sub,← mul_sub,← map_sub,norm_mul,Complex.norm_conj,mul_pow]

def readDistances (μ : ℝ) (q : Conf 6) : Data15 :=
  fun e => 2*(5+μ)*‖q e.val.1-q e.val.2‖^2 / energyScale μ q

lemma read_similar (hm : 0 < μ) (h : IsCentralConfig μ q) (s : Similar f (encode q)) :
    readDistances μ f = squaredDistanceVector q := by
  obtain ⟨r,_,e⟩ := similar_factor s
  have val : r*energyScale μ f = 2*(5+μ) := by
    rw [← scale_normal h,energyScale,energyScale,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e]; ring
  have nz : energyScale μ f ≠ 0 := fun h0 =>
    (show (0:ℝ) ≠ 2*(5+μ) by positivity) (by rwa [h0,mul_zero] at val)
  funext p
  unfold readDistances squaredDistanceVector
  rw [div_eq_iff nz]
  rw [← encode_dist,e,← val]
  ring

theorem of_representatives (hm : 0 < μ) (h : FinitelyManyCC (mass μ)) :
    (distanceSet μ).Finite := by
  obtain ⟨F,hF⟩ := h
  apply (F.finite_toSet.image (readDistances μ)).subset
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨f,hf,sim⟩ := hF _ (encode_isCC hq)
  exact ⟨f,hf,read_similar hm hq sim⟩

theorem of_Tomar_statement (h : MainTheorem6) :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite :=
  fun μ hm => of_representatives hm (h (mass μ) (mass_pos hm))

end
end Six.Format
#print axioms Six.Format.encode_isCC
#print axioms Six.Format.read_similar
#print axioms Six.Format.of_Tomar_statement

import Phases
import Mathlib.Algebra.Order.Chebyshev
/-! A planar test function for six points. Summing the corrections by
antisymmetry will give an upper bound for physical energy independent
of the algebraic exclusion of individual diagrams. -/
namespace Six.Plane
open Cut
noncomputable section

def GapBounds (r w : ℝ) : Prop := 41/100 * |r|^3 ≤ w ∧ w ≤ 41/20 * |r|^3

private lemma sorted (x : Fin 6 → ℝ) (h : Monotone x) :
    ∃ g : Fin 6 → ℝ, ∀ i j, i ≤ j →
      GapBounds (x j - x i) ((g j - g i) * (x j - x i)) := by
  let f := fun k : ℕ => x ⟨min k 5,by omega⟩
  let d := fun k => f (k+1) - f k
  have dp (k) : 0 ≤ d k := sub_nonneg.mpr (h (show (⟨min k 5,by omega⟩ : Fin 6) ≤
      ⟨min (k+1) 5,by omega⟩ from min_le_min_right _ (Nat.le_succ k)))
  have eq (k : Fin 6) : f k.val = x k := by
    unfold f
    congr 1
    exact Fin.ext (min_eq_left (by omega))
  refine ⟨fun i => 41/20 * ∑ k ∈ Finset.range i.val, d k ^ 2, ?_⟩
  intro i j le
  let J := Finset.Ico i.val j.val
  have ij : i.val ≤ j.val := le
  have sum : ∑ k ∈ J, d k = x j - x i := by
    unfold J d
    rw [Finset.sum_Ico_eq_sub _ ij,Finset.sum_range_sub,Finset.sum_range_sub,eq,eq]
    ring
  have low : (x j - x i)^2 ≤ 5 * ∑ k ∈ J, d k ^ 2 := by
    rw [← sum]
    have hc : (J.card : ℝ) ≤ 5 := by
      norm_cast
      unfold J
      rw [Nat.card_Ico]
      omega
    exact (sq_sum_le_card_mul_sum_sq ..).trans
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun k _ => sq_nonneg _))
  have high : ∑ k ∈ J, d k ^ 2 ≤ (x j - x i)^2 := by
    rw [← sum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => dp k
  have pos := sub_nonneg.mpr (h le)
  unfold GapBounds
  rw [abs_of_nonneg pos,← mul_sub,← Finset.sum_Ico_eq_sub _ ij]
  unfold J at low high
  constructor
  · linarith only [mul_le_mul_of_nonneg_right low pos]
  · linarith only [mul_le_mul_of_nonneg_right high pos]

theorem test_function (x : I → ℝ) : ∃ g : I → ℝ, ∀ i j,
    GapBounds (x i - x j) ((g i - g j)*(x i - x j)) := by
  let p := Tuple.sort x
  obtain ⟨f,h⟩ := sorted (x ∘ p) (Tuple.monotone_sort x)
  let g := f ∘ p.symm
  have dir (i j : I) (le : p.symm j ≤ p.symm i) :
      GapBounds (x i - x j) ((g i - g j)*(x i - x j)) := by
    simpa [Function.comp_def,g] using h _ _ le
  refine ⟨g,fun i j => ?_⟩
  rcases le_total (p.symm j) (p.symm i) with l|l
  · exact dir i j l
  have flip : (g i - g j)*(x i - x j) = (g j - g i)*(x j - x i) := by ring
  unfold GapBounds
  rw [flip,abs_sub_comm]
  exact dir j i l

lemma cubic_bounds {r x y : ℝ} (hp : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : r^2 = x^2 + y^2) :
    7/10*r^3 ≤ x^3+y^3 ∧ x^3+y^3 ≤ r^3 := by
  have eq : r^6 = (x^2+y^2)^3 := by rw [← e]; ring
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have ht := mul_nonneg (sq_nonneg (x-y))
      (show 0 ≤ x^4 + 2*x^3*y + 2*x*y^3 + y^4 by positivity)
    linarith only [ht,eq,show 0 ≤ r^6 by positivity]
  · have xr := (sq_le_sq₀ hx hp).mp (by rw [e]; exact le_add_of_nonneg_right (sq_nonneg _))
    have yr := (sq_le_sq₀ hy hp).mp (by rw [e]; exact le_add_of_nonneg_left (sq_nonneg _))
    linarith only [congrArg (fun a => r*a) e,mul_le_mul_of_nonneg_left xr (sq_nonneg x),
      mul_le_mul_of_nonneg_left yr (sq_nonneg y)]

private lemma max_at {r d : ℝ} (rp : 0 < r) (dp : 0 < d)
    (hk : d + 4 / (27*d^2) ≤ 21/10) : r^2 + d * (1-r^3) ≤ 21/10 := by
  apply le_trans _ hk
  have e : d + 4/(27*d^2) - (r^2+d*(1-r^3)) =
      (r-2/(3*d))^2 * (d*r+1/3) := by field_simp; ring
  exact sub_nonneg.mp (e.symm ▸ show 0 ≤ (r-2/(3*d))^2 * (d*r+1/3) by positivity)

lemma edge_upper {r x y u v : ℝ} (rp : 0 < r) (e : r^2 = x^2+y^2)
    (xu : GapBounds x u) (yv : GapBounds y v) :
    r^2 + (r⁻¹ ^ 3 - 1)*(u+v) ≤ 21/10 := by
  have h := cubic_bounds rp.le (abs_nonneg x) (abs_nonneg y) (by rwa [sq_abs,sq_abs])
  have lo : 287/1000 * r^3 ≤ u+v := by linarith only [h.1,xu.1,yv.1]
  have hi : u+v ≤ 41/20 * r^3 := by linarith only [h.2,xu.2,yv.2]
  have aux (d : ℝ) : (r⁻¹ ^ 3 - 1)*(d*r^3) = d*(1-r^3) := by
    rw [inv_pow]; field_simp
  rcases le_total 0 (r⁻¹ ^ 3 - 1) with hh|hh
  · have w := mul_le_mul_of_nonneg_left hi hh
    rw [aux] at w
    exact (add_le_add_right w _).trans (max_at rp (by norm_num) (by norm_num))
  · have w := mul_le_mul_of_nonpos_left lo hh
    rw [aux] at w
    exact (add_le_add_right w _).trans (max_at rp (by norm_num) (by norm_num))

end
end Six.Plane
#print axioms Six.Plane.test_function
#print axioms Six.Plane.edge_upper

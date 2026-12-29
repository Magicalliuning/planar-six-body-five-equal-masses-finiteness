import ScalarWork
/-! A complex core with one common affine slope on all edges having
nonzero stress satisfies the scalar estimate, even if its full configuration
is not collinear. All sums in this module count both orientations. -/
namespace Six
open Cut Gap
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {D T : I → I → ℂ} {e : ℂ}

def total (S : Finset I) (m : I → ℝ) := ∑ i ∈ S, m i

def PartRows (S : Finset I) (m : I → ℝ) (x : I → ℂ) (D : I → I → ℂ) : Prop :=
  ∀ i ∈ S, ∑ j ∈ S, (m j : ℂ) * D i j ^ 3 * (x i - x j) = x i

def OneSlope (S : Finset I) (m : I → ℝ) (x y : I → ℂ) (D : I → I → ℂ) : Prop :=
  ∃ k : ℂ, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (total S m : ℂ) * D i j ^ 3 ≠ 1 → x i - x j = k * (y i - y j)

lemma Chart.part (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (X : I → ℂ) (row : ∀ i, ∑ j, (m j : ℂ) * D i j ^ 3 * (X i - X j) = X i) :
    PartRows S m X D := by
  intro i hi
  have eq := row i
  rw [← Finset.sum_add_sum_compl S] at eq
  have van : ∑ j ∈ Sᶜ, (m j : ℂ) * D i j ^ 3 * (X i - X j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [h.split i j (fun hs => (Finset.mem_compl.mp hj) (hs.mp hi))]
    simp
  rwa [van,add_zero] at eq

lemma Chart.other (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (X : I → ℂ) (row : ∀ i, ∑ j, (m j : ℂ) * D i j ^ 3 * (X i - X j) = X i) :
    PartRows Sᶜ m X D := by
  intro i hi
  have eq := row i
  rw [← Finset.sum_add_sum_compl S] at eq
  have van : ∑ j ∈ S, (m j : ℂ) * D i j ^ 3 * (X i - X j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [h.split i j (fun hs => (Finset.mem_compl.mp hi) (hs.mpr hj))]
    simp
  rwa [van,zero_add] at eq

lemma PartRows.centered (r : PartRows S m x D) (sym : ∀ i j, D i j = D j i) :
    ∑ i ∈ S, (m i : ℂ) * x i = 0 := by
  let F := fun i j => (m i : ℂ) * ((m j : ℂ) * D i j ^ 3 * (x i - x j))
  have sum : (∑ i ∈ S, ∑ j ∈ S, F i j) = ∑ i ∈ S, (m i : ℂ) * x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold F
    rw [← Finset.mul_sum,r i hi]
  have flip (i j) : F i j = - F j i := by unfold F; rw [sym j i]; ring
  rw [← sum]
  have p : (∑ i ∈ S, ∑ j ∈ S, F i j) = -(∑ i ∈ S, ∑ j ∈ S, F i j) := by
    conv => lhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => flip j i
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp p

lemma PartRows.net (r : PartRows S m x D) (sym : ∀ i j, D i j = D j i)
    {a : ℝ} (ha : a ^ 3 = total S m) (t : ℂ) :
    ScalarRows S m (fun i => t * x i) (fun i j => a * D i j) := by
  intro i hi
  have eq : (a : ℂ) ^ 3 = ∑ j ∈ S, (m j : ℂ) := by
    rw [← Complex.ofReal_pow,ha,total,Complex.ofReal_sum]
  calc
    _ = ∑ j ∈ S, t * ((a : ℂ)^3 * (m j * D i j ^ 3 * (x i - x j)) -
        ((m j : ℂ) * x i - (m j : ℂ) * x j)) := by
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,r i hi,
        Finset.sum_sub_distrib,← Finset.sum_mul,r.centered sym,eq]
      ring

theorem core_bound (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) (line : OneSlope S m x y D)
    {a : ℝ} (ap : 0 < a) (ha : a ^ 3 = total S m) :
    a * (pairSum S m D).re ≤ 4/3 * weight S m := by
  obtain ⟨k,hk⟩ := line
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  have H := (h.part y h.yrow).net h.symm ha (t / a)
  have hs (i j) : (a : ℂ) * D i j = a * D j i := by rw [h.symm]
  have hd (i) : (a : ℂ) * D i i = 0 := by rw [h.diag,mul_zero]
  have eq : pairSum S m (fun i j => (a : ℂ) * D i j) = (a : ℂ) * pairSum S m D := by
    unfold pairSum
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← Complex.re_ofReal_mul,← eq]
  refine scalar_bound card hm hs hd H ?_
  intro i hi j hj ij active
  rw [mul_pow,← Complex.ofReal_pow,ha] at active
  have e := h.dist i j (iff_of_true hi hj) ij
  rw [hk i hi j hj ij active] at e
  have nz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ap.ne'
  rw [← mul_sub,mul_pow,mul_pow,div_pow,ht]
  calc
    _ = D i j ^ 2 * (k * (y i - y j) * (y i - y j)) := by field_simp
    _ = 1 := e

end
end Six
#print axioms Six.core_bound

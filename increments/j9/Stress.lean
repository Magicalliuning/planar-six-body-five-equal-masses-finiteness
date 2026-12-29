import NoLine
/-! The affine dependence space on a surviving four-body core.
The proof works entirely with relations on the given four indices. -/
namespace Six
open Cut Gap
noncomputable section
variable {S : Finset I} {m : I → ℝ} {x y : I → ℂ} {D T : I → I → ℂ} {e : ℂ}

def coeff (S : Finset I) (m : I → ℝ) (D : I → I → ℂ) (i j : I) :=
  (m i : ℂ) * m j * (1 - (total S m : ℂ) * D i j ^ 3)

def stress (S : Finset I) (m : I → ℝ) (D : I → I → ℂ) (i j : I) :=
  coeff S m D i j - if i = j then ∑ k ∈ S, coeff S m D i k else 0

def Relation (S : Finset I) (x y r : I → ℂ) : Prop :=
  ∀ k l : ℂ, ∑ i ∈ S, r i * (x i - k*y i - l) = 0

lemma stress_apply (f : I → ℂ) {i : I} (hi : i ∈ S) :
    ∑ j ∈ S, stress S m D i j * f j =
      ∑ j ∈ S, coeff S m D i j * (f j - f i) := by
  unfold stress
  simp only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq_of_mem _ i _ hi, mul_sub, Finset.sum_mul]

lemma stress_off {i j : I} (ne : i ≠ j) :
    stress S m D i j = coeff S m D i j := by simp [stress,ne]

lemma stress_symm (hs : ∀ i j, D i j = D j i) (i j : I) :
    stress S m D i j = stress S m D j i := by
  by_cases ne : i = j
  · rw [ne]
  rw [stress_off ne,stress_off (Ne.symm ne),coeff,coeff,hs i j,mul_comm (m i : ℂ)]

lemma stress_nonzero (hm : ∀ i, 0 < m i) {i j : I} (ne : i ≠ j)
    (a : (total S m : ℂ) * D i j ^ 3 ≠ 1) : stress S m D i j ≠ 0 := by
  rw [stress_off ne,coeff]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hm i).ne')
    (Complex.ofReal_ne_zero.mpr (hm j).ne')) (sub_ne_zero.mpr (Ne.symm a))

lemma stress_equilibrium (r : PartRows S m x D) (sym : ∀ i j, D i j = D j i)
    {i : I} (hi : i ∈ S) : ∑ j ∈ S, stress S m D i j * x j = 0 := by
  rw [stress_apply x hi]
  calc
    _ = ∑ j ∈ S, (m i : ℂ) * ((m j : ℂ)*x j - m j*x i +
        (total S m : ℂ) * (m j * D i j^3 * (x i - x j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold coeff
      ring
    _ = 0 := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,r i hi,r.centered sym, total,Complex.ofReal_sum]
      ring

lemma Chart.relation (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    {i : I} (hi : i ∈ S) : Relation S x y (stress S m D i) := by
  have hx := stress_equilibrium (h.part x h.xrow) h.symm hi
  have hy := stress_equilibrium (h.part y h.yrow) h.symm hi
  intro k l
  have hl : ∑ j ∈ S, stress S m D i j * l = 0 := by
    rw [stress_apply (fun _ => l) hi]; simp
  simp_rw [mul_sub,mul_left_comm (stress S m D i _) k,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,hx,hy,hl]; ring

lemma Chart.distinctY (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) : y i - y j ≠ 0 := by
  intro hz
  have E := h.dist i j (iff_of_true hi hj) ne
  rw [hz,mul_zero,mul_zero] at E
  exact zero_ne_one E

lemma Chart.no_three (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (hm : ∀ i, 0 < m i) (notLine : ¬ OneSlope S m x y D)
    {i : I} (hi : i ∈ S) (k l : ℂ)
    (other : ∀ j ∈ S, j ≠ i → x j - k*y j - l = 0) : False := by
  apply notLine
  refine ⟨k,?_⟩
  have vanish {p q : I} (hp : p ∈ S) (hq : q ∈ S) (hpq : stress S m D p q ≠ 0) :
      x p - k*y p - l = 0 := by
    by_cases he : p = i
    · subst p
      have eq := h.relation hq k l
      rw [← Finset.sum_erase_add _ _ hi] at eq
      have ez : ∑ j ∈ S.erase i, stress S m D q j * (x j - k*y j - l) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        rw [other j mem ne,mul_zero]
      rw [ez,zero_add,stress_symm h.symm q i] at eq
      exact (mul_eq_zero.mp eq).resolve_left hpq
    exact other _ hp he
  intro p hp q hq ne a
  have hn := stress_nonzero hm ne a
  have hp0 := vanish hp hq hn
  have hq0 := vanish hq hp (by rwa [stress_symm h.symm q p])
  linear_combination hp0 - hq0

/-- A nontrivial affine dependence cannot omit a core index. -/
lemma Chart.full_support (h : Chart (fun i => (m i : ℂ)) e S x y D T)
    (card : S.card = 4) (hm : ∀ i, 0 < m i) (notLine : ¬ OneSlope S m x y D)
    {r : I → ℂ} (rel : Relation S x y r) {i : I} (hi : i ∈ S) (ri : r i = 0) :
    ∀ j ∈ S, r j = 0 := by
  intro j hj
  by_contra rj
  have ne : j ≠ i := by intro e; subst j; contradiction
  have mem := Finset.mem_erase.mpr ⟨ne,hj⟩
  have card2 : ((S.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem mem,Finset.card_erase_of_mem hi,card]
  obtain ⟨p,q,pq,he⟩ := Finset.card_eq_two.mp card2
  have sub : ({p,q} : Finset I) ⊆ S := he ▸
    ((Finset.erase_subset j (S.erase i)).trans (Finset.erase_subset i S))
  have hp := sub (show p ∈ ({p,q} : Finset I) by simp)
  have hq := sub (show q ∈ ({p,q} : Finset I) by simp)
  let k := (x p-x q)/(y p-y q)
  let l := x p-k*y p
  have Ep : x p - k*y p - l = 0 := sub_self _
  have Eq : x q - k*y q - l = 0 := by
    have e : k * (y p-y q) = x p-x q := div_mul_cancel₀ _ (h.distinctY hp hq pq)
    unfold l
    linear_combination e
  have Ej := rel k l
  rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add _ _ mem,he,
    Finset.sum_pair pq,Ep,Eq,ri,mul_zero,mul_zero,add_zero,zero_add,zero_mul,add_zero] at Ej
  apply h.no_three hm notLine hi k l
  intro a ha ai
  by_cases aj : a = j
  · subst a; exact (mul_eq_zero.mp Ej).resolve_left rj
  have H := Finset.mem_erase.mpr ⟨aj,Finset.mem_erase.mpr ⟨ai,ha⟩⟩
  rw [he,Finset.mem_insert,Finset.mem_singleton] at H
  rcases H with rfl|rfl
  · exact Ep
  · exact Eq

end
end Six
#print axioms Six.Chart.full_support

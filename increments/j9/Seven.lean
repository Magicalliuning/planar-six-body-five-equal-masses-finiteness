import Scale
/-! Chen–Tong's seven-pair product and Dr.Jo's Kneser matrix.
The second incidence counts give a direct inverse without diagonalisation. -/
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def adj (e f : PairIdx) : Bool :=
  e == f || (e.val.1 != f.val.1 && e.val.1 != f.val.2 &&
    e.val.2 != f.val.1 && e.val.2 != f.val.2)

def block (e : PairIdx) := Finset.univ.filter (fun f => adj e f)

set_option maxHeartbeats 1000000 in
lemma count_col : ∀ f : PairIdx, (Finset.univ.filter fun e => f ∈ block e).card = 7 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma count_two : ∀ e f : PairIdx,
    ((block e).filter fun k => f ∈ block k).card = if e = f then 7 else 3 := by
  decide +kernel

variable {M : Type*} [CommMonoid M]
def seven (d : PairIdx → M) (e : PairIdx) := ∏ f ∈ block e, d f
def delta (d : PairIdx → M) := ∏ e, d e

lemma incidence (d : PairIdx → M) (s : Finset PairIdx) :
    ∏ e ∈ s, seven d e = ∏ f, d f ^ (s.filter fun e => f ∈ block e).card := by
  have row (e : PairIdx) : seven d e = ∏ f, if f ∈ block e then d f else 1 := by
    rw [← Finset.prod_filter]
    simp [seven]
  simp_rw [row]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]

theorem delta_seven (d : PairIdx → M) : delta (seven d) = delta d ^ 7 := by
  unfold delta
  rw [incidence]
  simp_rw [count_col]
  rw [Finset.prod_pow]

theorem seven_twice (d : PairIdx → M) (e : PairIdx) :
    seven (seven d) e = delta d ^ 3 * d e ^ 4 := by
  change (∏ k ∈ block e, seven d k) = _
  rw [incidence]
  have col (f : PairIdx) : d f ^ ((block e).filter fun k => f ∈ block k).card =
      d f ^ 3 * (if e = f then d f ^ 4 else 1) := by
    rw [count_two]
    split
    · exact pow_add (d f) 3 4
    · simp
  simp_rw [col]
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  simp [delta]

lemma seven_inj {d d' : Data15} (hd : ∀ e, 0 < d e) (hd' : ∀ e, 0 < d' e)
    (h : seven d = seven d') : d = d' := by
  have dp : 0 < delta d := Finset.prod_pos fun i _ => hd i
  have dp' : 0 < delta d' := Finset.prod_pos fun i _ => hd' i
  have de : delta d = delta d' := by
    apply (pow_left_inj₀ dp.le dp'.le (by decide : 7 ≠ 0)).mp
    rw [← delta_seven, ← delta_seven, h]
  funext e
  apply (pow_left_inj₀ (hd e).le (hd' e).le (by decide : 4 ≠ 0)).mp
  apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
  calc
    _ = seven (seven d) e := (seven_twice d e).symm
    _ = _ := by rw [h, seven_twice, de]

def products (μ : ℝ) (e : PairIdx) := (fun d => seven d e) '' shapes μ

theorem seven_iff {μ : ℝ} (hm : 0 < μ) :
    (distanceSet μ).Finite ↔ ∀ e, (products μ e).Finite := by
  rw [normalize_iff hm]
  refine ⟨fun h e => h.image _, fun h => ?_⟩
  have HF : (seven '' shapes μ).Finite := by
    apply (Set.Finite.pi' h).subset
    rintro _ ⟨d,hd,rfl⟩ e
    exact ⟨d,hd,rfl⟩
  exact HF.of_finite_image (fun _ hx _ hy => seven_inj (shape_pos hx) (shape_pos hy))

end
end Six
#print axioms Six.seven_twice
#print axioms Six.seven_iff
#print axioms Six.count_two

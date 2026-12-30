import TomarToPlatform
/-! A complete squared-distance test for the complex similarity relation
in the public six-body statement, for any number of labels. The proof
uses two reference points of choice and covers collinear and constant
tuples. No equations of motion are needed for this test. -/
namespace Six.Format
open C133N6
noncomputable section
variable {n : ℕ} {f g : Conf n} {i j : Fin n}

def gauge (f : Conf n) (i j : Fin n) : Conf n :=
  fun l => (f l - f i) / (f j - f i)

lemma gauge_first (f : Conf n) (i j : Fin n) : gauge f i j i = 0 := by
  simp [gauge]

lemma gauge_second (h : f j ≠ f i) : gauge f i j j = 1 :=
  div_self (sub_ne_zero.mpr h)

lemma gauge_gap (f : Conf n) (i j k l : Fin n) :
    ‖gauge f i j k - gauge f i j l‖^2 = ‖f k-f l‖^2 / ‖f j-f i‖^2 := by
  unfold gauge
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, div_pow]

lemma two_choices {u v : ℂ} (e : ‖u‖^2 = ‖v‖^2) (d : ‖u-1‖^2 = ‖v-1‖^2) :
    u=v ∨ u=starRingEnd ℂ v := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at e d
  have re : u.re = v.re := by linarith only [e,d]
  rw [re] at e
  have im : u.im^2 = v.im^2 := by simpa only [sq] using add_left_cancel e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp im with t|t
  · exact .inl (Complex.ext re t)
  · exact .inr (Complex.ext (by simpa using re) (by simpa using t))

/-- Mixing a reflected and an unreflected coordinate at unchanged
distance puts at least one of them on the reflection axis. -/
lemma one_reflection {u v : ℂ}
    (e : ‖starRingEnd ℂ u - v‖^2 = ‖u - v‖^2) :
    starRingEnd ℂ u = u ∨ starRingEnd ℂ v = v := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im] at e
  have h : u.im * v.im = 0 := by linarith only [e]
  rcases mul_eq_zero.mp h with h|h
  · left; apply Complex.ext <;> simp [h]
  · right; apply Complex.ext <;> simp [h]

lemma sync_reflection (p : ∀ k, g k = f k ∨ g k = starRingEnd ℂ (f k))
    (e : ∀ k l, ‖g k-g l‖^2 = ‖f k-f l‖^2) :
    (∀ k, g k = f k) ∨ (∀ k, g k = starRingEnd ℂ (f k)) := by
  by_cases h : ∀ k, g k = f k
  · exact .inl h
  push Not at h
  obtain ⟨k, hk⟩ := h
  have at_k := (p k).resolve_left hk
  right
  intro l
  rcases p l with el|el
  · have cross := e k l
    rw [at_k,el] at cross
    have same := (one_reflection cross).resolve_left (fun ht => hk (at_k.trans ht))
    exact el.trans same.symm
  · exact el

lemma recover (hf : f j ≠ f i) (hg : g j ≠ g i)
    (e : ∀ k, gauge g i j k = gauge f i j k) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ k, g k = a * f k + b := by
  let a := (g j-g i)/(f j-f i)
  have gn := sub_ne_zero.mpr hg
  have fn := sub_ne_zero.mpr hf
  refine ⟨a, g i-a*f i, div_ne_zero gn fn, ?_⟩
  intro k
  have s := (div_eq_div_iff gn fn).mp (e k)
  unfold a
  field_simp
  linear_combination s

lemma similar_of_gaps {r : ℝ} (hr : 0 < r) (hf : f j ≠ f i)
    (e : ∀ k l, ‖g k-g l‖^2 = r*‖f k-f l‖^2) : Similar f g := by
  have hg : g j ≠ g i := by
    have hp : 0 < ‖g j-g i‖^2 := by
      rw [e]; exact mul_pos hr (pow_pos (norm_sub_pos_iff.mpr hf) 2)
    intro h
    simp [h] at hp
  have gaps (k l) :
      ‖gauge g i j k-gauge g i j l‖^2 = ‖gauge f i j k-gauge f i j l‖^2 := by
    rw [gauge_gap,gauge_gap,e,e j i,mul_div_mul_left _ _ hr.ne']
  have p (k) : gauge g i j k = gauge f i j k ∨ gauge g i j k = starRingEnd ℂ (gauge f i j k) :=
    two_choices (by simpa only [gauge_first, sub_zero] using gaps k i)
      (by simpa only [gauge_second hf, gauge_second hg] using gaps k j)
  rcases sync_reflection p gaps with H|H
  · obtain ⟨a,b,na,e'⟩ := recover hf hg H
    exact ⟨a,b,na,.inl e'⟩
  · let fc : Conf n := fun k => starRingEnd ℂ (f k)
    have hf' : fc j ≠ fc i := (starRingEnd ℂ).injective.ne hf
    have eq (k) : gauge g i j k = gauge fc i j k := by
      rw [H]
      simp only [gauge,fc,map_div₀,map_sub]
    obtain ⟨a,b,na,e'⟩ := recover hf' hg eq
    exact ⟨a,b,na,.inr e'⟩

/-- The squared-distance characterization includes zero and one label,
coincident labels and configurations spanning an affine line. -/
theorem similar_iff_scaled :
    Similar f g ↔ ∃ r : ℝ, 0 < r ∧ ∀ i j, ‖g i-g j‖^2 = r*‖f i-f j‖^2 := by
  refine ⟨similar_factor, ?_⟩
  rintro ⟨r,hr,e⟩
  by_cases h : ∃ j i, f j ≠ f i
  · obtain ⟨j,i,hf⟩ := h
    exact similar_of_gaps hr hf e
  push Not at h
  rcases isEmpty_or_nonempty (Fin n) with empty | inhabited
  · exact ⟨1,0,one_ne_zero,.inl (fun i => (empty.false i).elim)⟩
  let k := Classical.choice inhabited
  refine ⟨1,g k-f k,one_ne_zero,.inl ?_⟩
  intro l
  have p := e l k
  rw [h l k,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at p
  have gl : g l = g k := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp p))
  rw [h l k,gl]; ring

end
end Six.Format
#print axioms Six.Format.sync_reflection
#print axioms Six.Format.similar_of_gaps
#print axioms Six.Format.similar_iff_scaled

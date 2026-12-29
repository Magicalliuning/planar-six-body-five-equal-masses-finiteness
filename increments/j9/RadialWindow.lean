import Moments
/-! Use a label maximizing its own squared radius, allowing the
separate column maxima to occur elsewhere. The scale ab is the
maximum product on a single label. This differs from balancing the
two global maxima in Jandhyala (Zenodo 25688389), section 4. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

structure Window (μ c : ℝ) (u : Edges) (z w : Point)
    (V : ValuationSubring K) (a b : V.ValueGroup) : Prop where
  hm : 0 < μ
  hv : underC V
  E : Equations μ c u z w
  ap : 0 < a
  bp : 0 < b
  large : 1 < a*b
  bound : ∀ i, V.valuation (z i)*V.valuation (w i) ≤ a*b
  attains : ∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b

lemma window_exists (hm : 0 < μ) (hv : underC V) (E : Equations μ c u z w)
    (p : z i*w i ∉ V) : ∃ a b, Window μ c u z w V a b := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => V.valuation (z k)*V.valuation (w k)) Finset.univ_nonempty
  rw [← V.valuation_le_one_iff,map_mul,not_le] at p
  have big := p.trans_le (hj i (Finset.mem_univ _))
  have pos := zero_lt_one.trans big
  exact ⟨_,_,hm,hv,E,pos_of_mul_pos_left pos zero_le,pos_of_mul_pos_right pos zero_le,
    big,fun k => hj _ (Finset.mem_univ _),⟨j,rfl,rfl⟩⟩

lemma Window.swap (H : Window μ c u z w V a b) : Window μ c u w z V b a := by
  obtain ⟨i,p,q⟩ := H.attains
  exact ⟨H.hm,H.hv,H.E.swap,H.bp,H.ap,by rw [mul_comm]; exact H.large,
    fun k => by rw [mul_comm,mul_comm b]; exact H.bound k,⟨i,q,p⟩⟩

lemma Window.cap (H : Window μ c u z w V a b) (e : V.valuation (w i) = b) :
    V.valuation (z i) ≤ a := by
  apply le_of_mul_le_mul_right _ H.bp
  exact (by simpa only [e] using H.bound i)

def corners (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :=
  level V z a ∩ level V w b

@[simp] lemma corner_iff : i ∈ corners V z w a b ↔
    V.valuation (z i) = a ∧ V.valuation (w i) = b := by simp [corners]

lemma corners_swap (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup) :
    corners V w z b a = corners V z w a b := Finset.inter_comm ..

lemma Window.corner (H : Window μ c u z w V a b) :
    (corners V z w a b).Nonempty := by
  obtain ⟨i,hi⟩ := H.attains
  exact ⟨i,corner_iff.mpr hi⟩

def fibre (V : ValuationSubring K) (w : Point) (b : V.ValueGroup) (i : I) :=
  Finset.univ.filter fun j => V.valuation (w j-w i) < b

@[simp] lemma fibre_iff : j ∈ fibre V w b i ↔ V.valuation (w j-w i) < b :=
  by simp [fibre]

lemma fibre_value (hi : V.valuation (w i) = b) (hj : j ∈ fibre V w b i) :
    V.valuation (w j) = b := by
  have e := V.valuation.map_add_eq_of_lt_right ((fibre_iff.mp hj).trans_eq hi.symm)
  rw [sub_add_cancel] at e
  exact e.trans hi

lemma fibre_eq (hj : j ∈ fibre V w b i) : fibre V w b j = fibre V w b i := by
  have close := fibre_iff.mp hj
  ext t
  rw [fibre_iff,fibre_iff]
  constructor
  · intro e
    simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e close
  · intro e
    rw [V.valuation.map_sub_swap] at close
    simpa only [sub_add_sub_cancel] using V.valuation.map_add_lt e close

lemma self_fibre (bp : 0 < b) (i : I) : i ∈ fibre V w b i := by simpa using bp

end
end Six.Radial
#print axioms Six.Radial.window_exists

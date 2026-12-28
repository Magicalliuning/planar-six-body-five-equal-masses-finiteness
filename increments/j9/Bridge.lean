import Seven
import Pole
import Speed
/-! Simultaneous poles over the complex ultrapower. A valuation here need
not have rank one. The input sequence stays physical. Its valuation need
not be compatible with the real order or with complex conjugation. -/
namespace Six
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ}

lemma energy_finite (hm : 0 < μ) : (potential μ '' shapes μ).Finite := by
  apply ((Jobiweiss.finiteSquared μ).image (fun x : ℝ => (x ^ ((↑(3 : ℕ) : ℝ)⁻¹)) ^ 2)).subset
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨q,hq,he⟩ := toInertia_mem hm hd
  have e := force_roundtrip hm hd
  rw [he] at e
  obtain ⟨w, hw, hb⟩ := hq.2.2.2
  have h : Bal μ (w^2) q := erase_iff.mpr hb
  refine ⟨w^2, ⟨q,hq,h⟩, ?_⟩
  let r := (w ^ 2) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have h3 : r ^ 3 = w^2 := Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide)
  have H := scale_bal hr h
  rw [h3, div_self (by positivity : w^2 ≠ 0)] at H
  have hu : inertia μ q = 1 := hq.2.2.1
  rw [toForce, virial h, hu, mul_one, ← scale_dist hr] at e
  rw [← e, virial H, one_mul, scale_inertia hr, hu, mul_one]

def lifted (d : ℕ → Data15) (e : PairIdx) := seqR fun n => d n e

lemma prod_lift (d : ℕ → Data15) (s : Finset PairIdx) :
    ∏ e ∈ s, lifted d e = seqR (fun n => ∏ e ∈ s, d n e) := by
  unfold lifted
  rw [← map_prod]
  congr 1
  funext n
  rw [Finset.prod_apply]

def Bad (V : ValuationSubring K) (d : PairIdx → K) : Prop :=
  (delta d)⁻¹ ∈ V ∧ ∃ e, seven d e ∉ V

lemma delta_bad {V : ValuationSubring K} {d : PairIdx → K}
    (h : delta d ∉ V) : Bad V d := by
  refine ⟨(V.mem_or_inv_mem _).resolve_left h, ?_⟩
  by_contra! h'
  have h7 : delta (seven d) ∈ V := prod_mem fun i _ => h' i
  rw [delta_seven] at h7
  have hi := (V.mem_or_inv_mem _).resolve_left h
  have hn : delta d ≠ 0 := fun he => h (he.symm ▸ V.zero_mem)
  have he : delta d ^ 7 * (delta d)⁻¹ ^ 6 = delta d := by
    rw [pow_succ, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
  exact h (he ▸ mul_mem h7 (pow_mem hi 6))

def RealPole (μ : ℝ) : Prop :=
  ∃ (d : ℕ → Data15) (V : ValuationSubring K), (∀ n, d n ∈ shapes μ) ∧
    underC V ∧ Bad V (lifted d)

theorem pole_iff (hm : 0 < μ) : (distanceSet μ).Infinite ↔ RealPole μ := by
  classical
  constructor
  · intro hinf
    by_cases hh : (delta '' shapes μ).Finite
    · have h : ¬ ∀ e, (products μ e).Finite := fun h => hinf ((seven_iff hm).mpr h)
      obtain ⟨e,he⟩ := not_forall.mp h
      obtain ⟨f,hf,V,hV,hx⟩ := infinite_place (T := products μ e) he
      choose d hd hd' using hf
      obtain ⟨z,hz⟩ := finite_constantR hh (f := fun n => delta (d n))
        (fun n => ⟨d n, hd n, rfl⟩)
      refine ⟨d,V,hd,hV,?_,e,?_⟩
      · unfold delta
        rw [prod_lift, show seqR (fun n => ∏ i, d n i) = constC z from hz, ← map_inv₀]
        exact hV z⁻¹
      · unfold seven
        rw [prod_lift, show (fun n => ∏ i ∈ block e, d n i) = f from funext hd']
        exact hx
    · obtain ⟨f,hf,V,hV,hx⟩ := infinite_place (T := delta '' shapes μ) hh
      choose d hd hd' using hf
      refine ⟨d,V,hd,hV,delta_bad ?_⟩
      unfold delta
      rw [prod_lift, show (fun n => ∏ i, d n i) = f from funext hd']
      exact hx
  · rintro ⟨d,V,hd,hV,_,e,he⟩ hfin
    obtain ⟨z,hz⟩ := finite_constantR ((seven_iff hm).mp hfin e)
      (f := fun n => seven (d n) e) (fun n => ⟨d n,hd n,rfl⟩)
    apply he
    unfold seven
    rw [prod_lift, show seqR (fun n => ∏ i ∈ block e, d n i) = constC z from hz]
    exact hV z

end
end Six
#print axioms Six.energy_finite
#print axioms Six.pole_iff

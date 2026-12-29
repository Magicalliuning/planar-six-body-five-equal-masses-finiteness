import FanCoefficient
/-! A closed four-label subregion and two exterior points. Both
coordinates outside the subregion can be arbitrarily large or small.
Separation of the eight cross interactions suffices. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint
variable {d : V.ValueGroup} {x y r s : I}

open Center
variable {p : ℝ}

structure Isolated (V : ValuationSubring K) (z w : Point)
    (a b : V.ValueGroup) (S : Finset I) : Prop where
  n : S.card = 4
  far : ∀ i ∈ S, ∀ j ∉ S, a ≤ V.valuation (z i-z j) ∧ b ≤ V.valuation (w i-w j)

lemma Isolated.rev (D : Isolated V z w a b S) : Isolated V w z b a S :=
  ⟨D.n,fun i hi j hj => (D.far i hi j hj).symm⟩

lemma full_isolated (H : Window μ c u z w V a b) (G : Global V z a)
    (n : (box V z w a b).card = 4)
    (full : ∀ i ∈ box V z w a b, V.valuation (z i) = a) :
    Isolated V z w a b (box V z w a b) := by
  refine ⟨n,?_⟩
  intro i hi j out
  have gt : b < V.valuation (w j) := lt_of_not_ge fun le => out (box_mem.mpr ⟨G j,le⟩)
  have e := full i hi
  rw [V.valuation.map_sub_eq_of_lt_left ((H.swap.cross_cap gt).trans_eq e.symm),e,
      V.valuation.map_sub_eq_of_lt_right ((box_mem.mp hi).2.trans_lt gt)]
  exact ⟨le_refl _,gt.le⟩

lemma Isolated.zone (D : Isolated V z w a b S) (H : Window μ c u z w V a b)
    (sub : S ⊆ box V z w a b) (inc : corners V z w a b ⊆ S) : Zone V u z w a b S := by
  refine ⟨sub,inc,fun i hi j hj => ?_⟩
  have g := D.far _ hi _ hj
  refine ⟨(H.far_force g.1 g.2).trans ?_,(H.swap.far_force g.2 g.1).trans ?_⟩
  · apply lt_of_mul_lt_mul_right _ H.bp.le
    rw [inv_mul_cancel₀ H.bp.ne']; exact H.large
  · apply lt_of_mul_lt_mul_right _ H.ap.le
    rw [inv_mul_cancel₀ H.ap.ne']; exact H.swap.large

lemma Isolated.tail (D : Isolated V z w a b S) (H : Window μ c u z w V a b)
    (pair : Sᶜ = {i,j}) : Solo V u z b⁻¹ i j := by
  intro t ti tj
  have hi : i ∉ S := Finset.mem_compl.mp (by rw [pair]; simp)
  have ht : t ∈ S := Finset.notMem_compl.mp (by simp [pair,ti,tj])
  have g := D.far _ ht _ hi
  rw [force_flip H.E V t i]
  exact H.far_force g.1 g.2

lemma Isolated.out_pair (D : Isolated V z w a b S) (H : Window μ c u z w V a b)
    (pair : Sᶜ = {i,j}) (ne : i ≠ j) :
    V.valuation (u i j) < 1 ∨
    V.valuation (1 - realK (mass μ i + mass μ j) * u i j ^ 3) < 1 := by
  rcases lt_or_ge (V.valuation (u i j)) 1 with t|live
  · exact .inl t
  right
  have pair' := pair.trans (Finset.pair_comm i j)
  have s := slope_error H.E H.hm H.hv (inv_pos.mpr H.bp) ne (D.tail H pair) (D.tail H pair')
  have t := slope_error H.E.swap H.hm H.hv (inv_pos.mpr H.ap) ne
    (D.rev.tail H.swap pair) (D.rev.tail H.swap pair')
  have e := congrArg V.valuation (H.E.dist i j ne)
  rw [map_mul,map_pow,map_mul,map_one] at e
  let l := V.valuation (1-realK (mass μ i + mass μ j)*u i j ^ 3)
  have q : l^2 * (V.valuation (z i-z j) * V.valuation (w i-w j)) < 1 := by
    have f : b⁻¹*a⁻¹ < 1 := by rw [← mul_inv_rev]; exact inv_lt_one_of_one_lt₀ H.large
    rw [sq,mul_mul_mul_comm]
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos s t.le zero_le (inv_pos.mpr H.ap)).trans f
  have lt : l < V.valuation (u i j) := by
    by_contra! le
    exact q.not_ge (e.symm.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le le 2) zero_le))
  rcases live.eq_or_lt with h|h
  · exact lt.trans_eq h.symm
  have big : V.valuation (u i j) ≤ V.valuation (realK (mass μ i+mass μ j)*u i j^3) := by
    rw [map_mul,map_pow,const_val H.hv
      (add_pos (mass_pos H.hm i) (mass_pos H.hm j)).ne',one_mul,pow_succ]
    exact le_mul_of_one_le_left zero_le (one_le_pow₀ live)
  have eq : l = V.valuation (realK (mass μ i+mass μ j)*u i j^3) :=
    V.valuation.map_sub_eq_of_lt_right ((map_one V.valuation).trans_lt (h.trans_le big))
  exact (lt.not_ge (big.trans_eq eq.symm)).elim

def charge (μ p : ℝ) (i j : I) : ℝ := if i = 5 ∨ j = 5 then μ*p⁻¹ else 1

lemma paid (hm : 0 < μ) (hv : underC V) (ne : i ≠ j)
    (hp : 0 < p) (cube : p^3=1+μ)
    (rule : V.valuation (u i j) < 1 ∨
      V.valuation (1 - realK (mass μ i + mass μ j) * u i j ^ 3) < 1) :
    Estimate V (Cut.pair (m μ) u i j) (charge μ p i j) := by
  have ip := mass_pos hm i
  have jp := mass_pos hm j
  rw [Cut.pair,← real_mass,← real_mass,← map_mul]
  obtain ⟨n,np,n3⟩ := positive_cube_root (add_pos ip jp)
  have h : Estimate V (u i j) n⁻¹ := rule.elim
    (fun sm => (Estimate.small sm).mono (inv_pos.mpr np).le)
    (cube_bound hv np n3)
  apply (h.scale hv (mul_pos ip jp).le).mono
  have mixed (e : mass μ i + mass μ j = 1+μ) (f : mass μ i*mass μ j=μ) :
      mass μ i*mass μ j*n⁻¹ = μ*p⁻¹ := by
    rw [f,(pow_left_inj₀ np.le hp.le (by decide : 3 ≠ 0)).mp ((n3.trans e).trans cube.symm)]
  unfold charge
  split
  next h =>
    apply le_of_eq
    apply mixed
    · rcases h with e|e
      · rw [ordinary μ (show j ≠ 5 from fun f => ne (e.trans f.symm)),e,Disk.last_mass,add_comm]
      · rw [ordinary μ (show i ≠ 5 from fun f => ne (f.trans e.symm)),e,Disk.last_mass]
    · rcases h with e|e
      · rw [ordinary μ (show j ≠ 5 from fun f => ne (e.trans f.symm)),e,Disk.last_mass,mul_one]
      · rw [ordinary μ (show i ≠ 5 from fun f => ne (f.trans e.symm)),e,Disk.last_mass,one_mul]
  next miss =>
    rw [ordinary μ (not_or.mp miss).1,ordinary μ (not_or.mp miss).2] at n3 ⊢
    rw [one_mul,one_mul]
    exact inv_le_one_of_one_le₀ ((pow_le_pow_iff_left₀ zero_le_one np.le
      (by decide : 3 ≠ 0)).mp (by rw [n3]; norm_num))

end
end Six.Radial
#print axioms Six.Radial.Isolated.out_pair
#print axioms Six.Radial.paid

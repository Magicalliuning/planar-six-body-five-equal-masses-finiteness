import AxisErrors
/-! Delete the three labels outside the selected box, control
the two endpoint rows and take ratios without a rank-one assumption. -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c M N L : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k l : I} {a b d : V.ValueGroup} {x y p q : K}

def frac (z : Point) (i j k : I) := (z i-z k)/(z i-z j)
def ratioU (u : Edges) (i j k : I) := u i k/u i j

lemma frac_compl (h : z i-z j ≠ 0) (k : I) : frac z j i k = 1-frac z i j k := by
  unfold frac
  rw [← neg_sub (z i) (z j)]
  field_simp
  ring

lemma frac_metric (E : Equations μ c u z w) (ij : i ≠ j) (ik : i ≠ k) :
    ratioU u i j k ^2 * (frac z i j k * frac w i j k) = 1 := by
  unfold ratioU frac
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,E.dist _ _ ik,E.dist _ _ ij,div_one]

lemma factored (E : Equations μ c u z w) (ij : i ≠ j) (k : I) :
    m μ j*force u z i j + m μ k*force u z i k =
      (realK (mass μ j)+realK (mass μ k)*ratioU u i j k ^3*frac z i j k)*force u z i j := by
  have h := inv_ne E ij
  have n : z i-z j ≠ 0 := by
    intro d; have e := E.dist _ _ ij; rw [d,zero_mul,mul_zero] at e; exact zero_ne_one e
  rw [real_mass,real_mass]
  unfold force ratioU frac
  field_simp

lemma two_error (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (ap : 0 < a) (jk : j ≠ k)
    (low : ∀ t, t ≠ j → t ≠ k → V.valuation (force u z i t) < a) :
    V.valuation (z i - (m μ j*force u z i j + m μ k*force u z i k)) < a := by
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  let f t := m μ t*force u z i t
  have e : ∑ t, f t = z i := L.row i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (show k ∈ Finset.univ.erase j by simp [jk.symm])] at e
  change V.valuation (z i-(f j+f k)) < a
  rw [show z i-(f j+f k) = ∑ t ∈ (Finset.univ.erase j).erase k, f t by linear_combination -e]
  apply smallSum ap
  intro t ht
  unfold f
  rw [map_mul,mval hv hm,one_mul]
  exact low t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1

lemma end_low (H : Window μ c u z w V a b) (ij : i ≠ j) (jk : j ≠ k)
    (zi : V.valuation (z i) = a) (far : V.valuation (z i-z j)=a)
    (low : ∀ t, t ≠ j → t ≠ k → V.valuation (force u z i t) < a) :
    Err V (V.valuation (u i j)) (realK (mass μ j) +
      realK (mass μ k)*ratioU u i j k ^3*frac z i j k) := by
  have h := two_error H.E H.hm H.hv H.ap jk low
  have le := V.valuation.map_sub_le zi.le h.le
  rw [sub_sub_cancel,factored H.E ij,map_mul,force,map_mul,map_pow,far,← mul_assoc] at le
  exact le_of_mul_le_mul_right (le.trans_eq (one_mul _).symm) H.ap

lemma end_high (g : Ends V z w a b i j k) (H : Window μ c u z w V a b) :
    1 < V.valuation (realK (mass μ j)+realK (mass μ k)*ratioU u i j k ^3*frac w i j k) *
      V.valuation (u i j) := by
  have zi := (corner_iff.mp g.first).1
  have wi := (corner_iff.mp g.first).2
  have h := two_error H.E.swap H.hm H.hv H.bp g.jk
    (fun t tj tk => (g.tail H zi g.shape t tj tk).2)
  have eq := V.valuation.map_sub_eq_of_lt_left (h.trans_eq wi.symm)
  rw [sub_sub_cancel,factored H.E.swap g.ij,map_mul,wi] at eq
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  rw [← L.work i j g.ij,map_mul,g.far,← mul_assoc,eq]
  exact H.swap.large

lemma end_center (g : Ends V z w a b i j k) (H : Window μ c u z w V a b) :
    V.valuation ((realK (mass μ i)+realK (mass μ j))*frac z i j k - realK (mass μ j)) < 1 := by
  have s := H.zsum g.top
  rw [g.shape,Finset.sum_insert (by simp [g.ij,g.ik]),Finset.sum_pair g.jk,← add_assoc] at s
  have e := V.valuation.map_sub_lt s
    (show V.valuation (m μ k*z k) < a by rw [map_mul,mval H.hv H.hm,one_mul]; exact g.low)
  rw [add_sub_cancel_right] at e
  have nz := V.valuation.pos_iff.mp (H.ap.trans_eq g.far.symm)
  have sm : V.valuation ((m μ i+m μ j)*z k) < a := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (V.valuation.map_add_le
      (mval H.hv H.hm _).le (mval H.hv H.hm _).le)).trans_lt g.low
  rw [real_mass,real_mass,frac,show (m μ i+m μ j)*((z i-z k)/(z i-z j))-m μ j =
    ((m μ i*z i+m μ j*z j)-(m μ i+m μ j)*z k)/(z i-z j) by field_simp; ring,
    V.valuation.map_div,g.far,div_lt_one₀ H.ap]
  exact V.valuation.map_sub_lt e sm

end
end Six.Midpoint
#print axioms Six.Midpoint.end_low
#print axioms Six.Midpoint.end_high

import OneEdge
import PhysicalSigns
/-! The two-edge comparison of Jandhyala §15 over an arbitrary value
group. The fourth powers remove all choices of square roots. -/
namespace Six.Angle
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

lemma cube_sum_fourth {L : Type*} [Field L] {x y m : L}
    (hn : m ≠ 0) (hx : m*x^2 = 1) (hy : m*y^2 = -1) :
    m^6 * (x^3+y^3)^4 = -4 := by
  have e : x^2 + y^2 = 0 := by
    apply mul_left_cancel₀ hn
    rw [mul_add,hx,hy,mul_zero,add_neg_cancel]
  have sq : (x^3+y^3)^2 = 2*x^3*y^3 := by
    linear_combination (x^4 - x^2*y^2 + y^4)*e
  calc
    _ = m^6 * ((x^3+y^3)^2)^2 := by ring
    _ = 4*(m*x^2)^3*(m*y^2)^3 := by rw [sq]; ring
    _ = _ := by rw [hx,hy]; ring

lemma distinct_phase {L : Type*} [Field L] (f : ℂ →+* L) {a b c : L} {t : ℝ}
    (tp : 0 < t) (ha : 1 * a^2 = -1) (hb : f t * b^2 = -1)
    (hc : f t * c^2 = 1) (eq : 1 + a^3 = b^3+c^3) : t = 1 := by
  have hn : f t ≠ 0 := (map_ne_zero f).mpr (Complex.ofReal_ne_zero.mpr tp.ne')
  have left := cube_sum_fourth (x := (1:L)) one_ne_zero (by ring) ha
  rw [one_pow,one_pow,one_mul,eq,add_comm] at left
  have right := cube_sum_fourth hn hc hb
  rw [left] at right
  have n4 : (-4 : L) ≠ 0 := by
    rw [← map_ofNat f 4,← map_neg]
    exact (map_ne_zero f).mpr (by norm_num)
  have e : f t ^ 6 = 1 := mul_right_cancel₀ n4 (right.trans (one_mul _).symm)
  apply (pow_left_inj₀ tp.le zero_le_one (by decide : 6 ≠ 0)).mp
  apply Complex.ofReal_injective
  apply f.injective
  simp only [Complex.ofReal_pow,Complex.ofReal_one,map_pow,map_one,one_pow,e]

variable {V : ValuationSubring K}

lemma ratio_limit (hv : underC V) {a b A B : K} {l k : ℂ}
    (la : l ≠ 0) (ha : a^2*A = 1) (hb : b^2*B = 1) (small : V.valuation b < 1)
    (fin : constC l*A + constC k*B ∈ V) :
    ∃ r : V, r.val = b/a ∧ baseMap hv l * residue V r ^ 2 = -baseMap hv k := by
  have s : V.valuation (constC l * (b/a)^2 + constC k) < 1 := by
    have e : (b/a)^2 = b^2*A := by
      rw [div_pow,div_eq_mul_inv,inv_eq_of_mul_eq_one_right ha]
    have w : constC l * (b/a)^2 + constC k = b^2*(constC l*A + constC k*B) := by
      rw [e]
      linear_combination -constC k*hb
    rw [w,map_mul,map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr fin))
      ((pow_lt_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mpr small)
  have mem : b/a ∈ V := by
    have lo := V.valuation.map_sub_le s.le ((V.valuation_le_one_iff _).mpr (hv k))
    rw [add_sub_cancel_right,map_mul,const_unit hv _ la,one_mul,map_pow,
      pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)] at lo
    exact (V.valuation_le_one_iff _).mp lo
  let r : V := ⟨b/a,mem⟩
  let u : V := ⟨constC l,hv l⟩
  let v : V := ⟨constC k,hv k⟩
  have e : residue V (u*r^2+v) = 0 := (res_zero _).mpr s
  rw [map_add,map_mul,map_pow] at e
  exact ⟨r,rfl,eq_neg_of_add_eq_zero_left e⟩

lemma ratio_compare (hv : underC V) {a b c d A B C D : K} {t : ℝ}
    (tp : 0 < t) (ha : a^2*A = 1) (hb : b^2*B = 1) (hc : c^2*C = 1) (hd : d^2*D = 1)
    (sb : V.valuation b < 1) (sc : V.valuation c < 1) (sd : V.valuation d < 1)
    (ab : A+B ∈ V) (ac : constC t*A+C ∈ V) (ad : constC t*A-D ∈ V)
    (eq : a^3 + b^3 = c^3 + d^3) : t = 1 := by
  have tn := Complex.ofReal_ne_zero.mpr tp.ne'
  obtain ⟨x,hx,ex⟩ := ratio_limit hv (l := 1) (k := 1) one_ne_zero ha hb sb (by simpa)
  obtain ⟨y,hy,ey⟩ := ratio_limit hv (k := 1) tn ha hc sc (by simpa)
  obtain ⟨z,hz,ez⟩ := ratio_limit hv (k := -1) tn ha hd sd (by simpa [sub_eq_add_neg] using ad)
  simp only [map_one,map_neg,neg_neg] at ex ey ez
  have an : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul] at ha
    exact zero_ne_one ha
  have e : 1 + x^3 = y^3+z^3 := by
    apply Subtype.ext
    change 1 + x.val^3 = y.val^3 + z.val^3
    rw [hx,hy,hz,div_pow,div_pow,div_pow]
    field_simp
    linear_combination eq
  have e' := congrArg (residue V) e
  simp only [map_one,map_add,map_pow] at e'
  exact distinct_phase (baseMap hv) tp ex ey ez e'

end
end Six.Angle
#print axioms Six.Angle.ratio_compare

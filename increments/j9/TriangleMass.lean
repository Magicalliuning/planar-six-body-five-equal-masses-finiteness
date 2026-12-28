import Balance
/-! Residue-field test for the mass of a force-free triangle.
We keep signed complex inverse distances. All constants enter through
an injective field map, including the positive exceptional mass. -/
namespace Six.Triangle
open Cut IsLocalRing
noncomputable section

lemma fourth {L : Type*} [Field L] (f : ℝ →+* L) {r : ℝ} (hr : 0 < r)
    {y z : L} (s : 1 + y + z = 0) (ey : y^4 = f r ^ 2) (ez : z^4 = f r ^ 2) :
    r = 1/4 := by
  have factor : (y - z)*(y + z)*(y^2 + z^2) = 0 := by
    linear_combination ey - ez
  rcases mul_eq_zero.mp factor with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have yy : 2*y = -1 := by linear_combination s + h
      have val : f (16*r^2) = f 1 := by
        rw [map_mul,map_ofNat,map_pow,map_one,← ey]
        calc
          _ = (2*y)^4 := by ring
          _ = 1 := by rw [yy]; ring
      have hh := f.injective val
      nlinarith
    · have e : (1 : L) = 0 := by linear_combination s - h
      exact (one_ne_zero e).elim
  · have sqr : (y + z)^2 = 1 := by
      have e : y + z = -1 := by linear_combination s
      rw [e]; ring
    have h2 : 2*y*z = 1 := by linear_combination sqr - h
    have imp : f (1+4*r^2) = f 0 := by
      rw [map_add,map_one,map_mul,map_ofNat,map_pow,map_zero,← ey]
      linear_combination 4*y^2*h - (2*y*z+1)*h2
    have hh := f.injective imp
    nlinarith [sq_nonneg r]

variable {V : ValuationSubring K}

lemma residual_test (hV : underC V) {r : ℝ} (hr : 0 < r) {A B C : K}
    (ha : 0 < V.valuation A) (hb : V.valuation B ≤ V.valuation A)
    (hc : V.valuation C ≤ V.valuation A)
    (s : V.valuation (A + constC r * B + constC r * C) < V.valuation A)
    (eb : V.valuation (A^4 - constC r ^ 2 * B^4) < V.valuation A ^ 4)
    (ec : V.valuation (A^4 - constC r ^ 2 * C^4) < V.valuation A ^ 4) :
    r = 1/4 := by
  let g : ℝ →+* V := (constC.comp Complex.ofRealHom).codRestrict V (fun x => hV x)
  let f : ℝ →+* ResidueField V := (residue V).comp g
  have hn := V.valuation.pos_iff.mp ha
  have ratio (X : K) (h : V.valuation X ≤ V.valuation A) : X / A ∈ V := by
    rwa [← V.valuation_le_one_iff,V.valuation.map_div,div_le_one₀ ha]
  let b : V := ⟨B/A,ratio B hb⟩
  let c : V := ⟨C/A,ratio C hc⟩
  have zero (x : V) (hx : V.valuation x.val < 1) : residue V x = 0 :=
    (residue_eq_zero_iff x).mpr ((V.valuation_lt_one_iff x).mpr hx)
  have add : 1 + f r * residue V b + f r * residue V c = 0 := by
    change 1 + residue V (g r) * _ + residue V (g r) * _ = 0
    rw [← map_mul,← map_mul,← map_one (residue V),← map_add,← map_add]
    apply zero
    change V.valuation (1 + constC r * (B/A) + constC r * (C/A)) < 1
    rw [show (1 + constC r * (B/A) + constC r * (C/A)) =
        (A + constC r * B + constC r * C) / A by field_simp,
      V.valuation.map_div,div_lt_one₀ ha]
    exact s
  have lift (X : K) (x : V) (hx : x.val = X/A)
      (ex : V.valuation (A^4 - constC r ^ 2 * X^4) < V.valuation A ^ 4) :
      (f r * residue V x)^4 = f r ^ 2 := by
    have t : 1 - f r ^ 2 * residue V x ^ 4 = 0 := by
      change 1 - residue V (g r) ^ 2 * residue V x ^ 4 = 0
      rw [← map_pow (residue V),← map_pow (residue V),← map_mul,← map_one (residue V),← map_sub]
      apply zero
      change V.valuation (1 - constC r ^ 2 * x.val^4) < 1
      rw [hx,show 1 - constC r ^ 2 * (X/A)^4 = (A^4 - constC r ^ 2 * X^4) / A^4 by
        field_simp,V.valuation.map_div,map_pow,div_lt_one₀ (pow_pos ha 4)]
      exact ex
    linear_combination -(f r ^ 2) * t
  exact fourth f hr add (lift B b rfl eb) (lift C c rfl ec)

end
end Six.Triangle
#print axioms Six.Triangle.residual_test

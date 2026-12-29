import ResidueLeading
/-! Pass the original signed distance equations and cyclic gap
relations to the common residue field. No positivity of the distance
roots is imposed. -/
namespace Six.Cancellation
open Cut IsLocalRing
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y X Y : K} {f g : ResidueField V}

lemma rep_force {p q : K} (U : Rep V (p/q) f) (Z : Rep V (x/y) g) :
    Rep V ((p^3*x)/(q^3*y)) (f^3*g) := by
  rw [mul_div_mul_comm,← div_pow]
  exact (U.pow 3).mul Z

lemma ratio_metric {X Y x y p t : K} {r s d : ResidueField V}
    (e : p^2*(x*y)=1) (e' : t^2*(X*Y)=1)
    (D : Rep V (p/t) d) (Z : Rep V (x/X) r) (W : Rep V (y/Y) s) :
    d^2*(r*s) = 1 := by
  have h := (D.pow 2).mul (Z.mul W)
  rw [div_pow,div_mul_div_comm x,div_mul_div_comm,e,e',div_one] at h
  exact h.unique (Rep.one V)

lemma cyc (x y z : K) : (x-y)+(y-z)+(z-x)=0 := by ring

structure Uniform (V : ValuationSubring K) (u : Edges) (z w : Point) (i j k : I) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k
  du : V.valuation (u j k) = V.valuation (u i j)
  eu : V.valuation (u k i) = V.valuation (u i j)
  dz : V.valuation (z j-z k) = V.valuation (z i-z j)
  ez : V.valuation (z k-z i) = V.valuation (z i-z j)
  dw : V.valuation (w j-w k) = V.valuation (w i-w j)
  ew : V.valuation (w k-w i) = V.valuation (w i-w j)

theorem Uniform.inconsistent (h : Uniform V u z w i j k) (E : Equations μ c u z w)
    (hv : underC V)
    (small : V.valuation (u i j+u j k+u k i) < V.valuation (u i j))
    (left : Net V (force u z i j) (force u z j k) (force u z k i) (V.valuation (force u z i j)))
    (right : Net V (force u w i j) (force u w j k) (force u w k i) (V.valuation (force u w i j))) :
    False := by
  have : CharZero (ResidueField V) := charZero_of_injective_ringHom (baseMap hv).injective
  have nz : u i j ^ 2*((z i-z j)*(w i-w j)) ≠ 0 := (E.dist _ _ h.ij).trans_ne one_ne_zero
  have f := mul_ne_zero_iff.mp nz
  have up : 0 < V.valuation (u i j) := V.valuation.pos_iff.mpr (by
    intro e; exact f.1 (by rw [e]; exact zero_pow (by decide)))
  have zp := V.valuation.pos_iff.mpr (mul_ne_zero_iff.mp f.2).1
  have wp := V.valuation.pos_iff.mpr (mul_ne_zero_iff.mp f.2).2
  obtain ⟨x,X⟩ := ratio up h.du.le
  obtain ⟨y,Y⟩ := ratio up h.eu.le
  obtain ⟨r,R⟩ := ratio zp h.dz.le
  obtain ⟨s,S⟩ := ratio zp h.ez.le
  obtain ⟨t,T⟩ := ratio wp h.dw.le
  obtain ⟨l,L⟩ := ratio wp h.ew.le
  have pz : 0 < V.valuation (force u z i j) := by
    rw [force,map_mul,map_pow]; exact mul_pos (pow_pos up _) zp
  have pw : 0 < V.valuation (force u w i j) := by
    rw [force,map_mul,map_pow]; exact mul_pos (pow_pos up _) wp
  exact impossible (X.sum_zero Y up small)
    (R.sum_zero S zp (by rwa [cyc,map_zero])) (T.sum_zero L wp (by rwa [cyc,map_zero]))
    (ratio_metric (E.dist _ _ h.jk) (E.dist _ _ h.ij) X R T)
    (ratio_metric (E.dist _ _ h.ik.symm) (E.dist _ _ h.ij) Y S L)
    ((rep_force X R).net (rep_force Y S) pz left)
    ((rep_force X T).net (rep_force Y L) pw right)

end
end Six.Cancellation
#print axioms Six.Cancellation.Uniform.inconsistent

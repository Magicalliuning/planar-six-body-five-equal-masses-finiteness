import Alternating
/-! An odd cycle of successive opposite directions has a positive
determinant, even if the residue field is larger than the constants.
This gives the short side of the grid in Jandhyala section 8. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center

lemma scale_small (hv : underC V) (r : ℝ) {x : K} (lt : V.valuation x < a) :
    V.valuation (realK r * x) < a := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le
    ((V.valuation_le_one_iff (realK r)).mpr (hv _))).trans_lt lt

lemma transport (hv : underC V) {p q : ℝ} {x y X Y : K}
    (xy : V.valuation (realK p*x + realK q*y) < a)
    (hx : V.valuation (x-X) < a) (hy : V.valuation (y-Y) < a) :
    V.valuation (realK p*X + realK q*Y) < a := by
  have e := V.valuation.map_sub_lt xy
    (V.valuation.map_add_lt (scale_small hv p hx) (scale_small hv q hy))
  convert e using 2
  ring

lemma opposite_cycle (hv : underC V) {p q r s t u : ℝ} {X Y Z : K}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (top : V.valuation X = a)
    (xy : V.valuation (realK p*X + realK q*Y) < a)
    (zx : V.valuation (realK r*Z + realK s*X) < a)
    (zy : V.valuation (realK t*Z + realK u*Y) < a) : False := by
  have e := V.valuation.map_sub_lt
    (V.valuation.map_add_lt (scale_small hv (r*u) xy) (scale_small hv (q*t) zx))
    (scale_small hv (q*r) zy)
  have lt : V.valuation (realK (p*r*u + q*s*t) * X) < a := by
    convert e using 2
    simp only [map_add,map_mul]
    ring
  rw [map_mul,const_val hv (by positivity : p*r*u+q*s*t ≠ 0),one_mul,top] at lt
  exact lt_irrefl _ lt

lemma Centred.two_sum (C : Centred μ V z w a b) (hi : i ∈ corners V z w a b)
    (ij : i ≠ j) (p : group V z w a b i = {i,j}) :
    V.valuation (realK (mass μ i)*z i + realK (mass μ j)*z j) < a := by
  have e := C i hi
  rw [p,Finset.sum_pair ij] at e
  exact e

theorem Window.short_side (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a) :
    Few (corners V z w a b) (group V z w a b) ∨
    Few (corners V w z b a) (group V w z b a) := by
  have P := C.partition H
  have Q := D.partition H.swap
  have d := D.transverse H.swap
  rw [corners_swap V z w] at Q d ⊢
  by_contra! wide
  obtain ⟨i,hi,j,_,x,hx,y,hy,k,_,l,_,rj,kx,ly,yx,ki,lj,ij,xk,yl⟩ :=
    alternating P Q wide.1 wide.2 (C.transverse H) d H.corner
  have first := C.two_sum hi ij (P.only wide.1 hi rj ij)
  have second := C.two_sum hx xk (P.only wide.1 hx kx xk)
  have third := C.two_sum hy yl (P.only wide.1 hy ly yl)
  have xeq : V.valuation (z x-z x) < a := by simpa using H.ap
  have e₂ := transport H.hv second xeq (fibre_iff.mp (group_iff.mp ki).1)
  have e₃ := transport H.hv third (fibre_iff.mp (group_iff.mp yx).1)
    (fibre_iff.mp (group_iff.mp lj).1)
  exact opposite_cycle H.hv (mass_pos H.hm i) (mass_pos H.hm j) (mass_pos H.hm x)
    (mass_pos H.hm k) (mass_pos H.hm y) (mass_pos H.hm l)
    (corner_iff.mp hi).1 first e₂ e₃

end
end Six.Radial
#print axioms Six.Radial.Window.short_side

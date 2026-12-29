import Opposite
/-! The two repeated cells have the same leading squared moment
to the precision of one additional inverse-distance factor. Combining
this with the eighth-power comparison removes their internal energy. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

open Center
variable {d : V.ValueGroup}

lemma Opposite.center (G : Opposite V z w a b i j k l t) (H : Window 4 c u z w V a b)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (di : V.valuation (u i j) = d) (dk : V.valuation (u k l) = d) :
    Fine V d a (z t) (-(2*z 5)) := by
  have four : d^4=b*a := by rw [← di,G.left.fourth H P Q,mul_comm]
  have e := G.sum H.ap H.bp (fun v => m 4 v*z v)
  rw [H.E.left.1,← real_mass,← real_mass,← real_mass,← real_mass,← real_mass,← real_mass,
    ordinary 4 G.left.i5,ordinary 4 G.left.j5,ordinary 4 G.right.i5,ordinary 4 G.right.j5,
    ordinary 4 G.t5,Disk.last_mass,map_one,map_ofNat] at e
  have h := ((((G.left.ver.position H.swap Q di four).add
    (G.left.flip.ver.position H.swap Q ((congrArg V.valuation (H.E.symm j i)).trans di) four)).add
    (G.right.ver.position H.swap Q dk four)).add
    (G.right.flip.ver.position H.swap Q ((congrArg V.valuation (H.E.symm l k)).trans dk) four))
  have unit : V.valuation (-3) = 1 := by
    rw [V.valuation.map_neg,← map_ofNat constC 3]; exact const_unit H.hv _ (by norm_num)
  apply Fine.factor _ unit
  unfold Fine at *
  convert h using 3
  linear_combination e

lemma Opposite.product (G : Opposite V z w a b i j k l t) (H : Window 4 c u z w V a b)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (di : V.valuation (u i j) = d) (dk : V.valuation (u k l) = d) :
    Fine V d (a*b) (z i*w i) (z k*w k) := by
  have four : d^4=a*b := by rw [← di,G.left.fourth H P Q]
  have four' := four.trans (mul_comm ..)
  have zi := (G.left.ver.position H.swap Q di four').trans (G.center H P Q di dk)
  have wi := G.left.hor.position H P di four
  have zk := G.right.ver.position H.swap Q dk four'
  have wk := (G.right.hor.position H P dk four).trans (G.swap.center H.swap Q P dk di)
  have z5 := (corner_iff.mp G.left.hor.third).1
  have left := zi.mul wi H.ap H.bp
    (by rw [V.valuation.map_neg,map_mul,val_two H.hv,one_mul,z5])
    (corner_iff.mp G.left.hor.first).2.le
  have right := zk.mul wk H.ap H.bp z5.le (corner_iff.mp G.right.hor.first).2.le
  rw [show -(2*z 5)*w 5 = z 5 * -(2*w 5) by ring] at left
  exact left.trans right.symm

lemma Opposite.cancel (G : Opposite V z w a b i j k l t) (H : Window 4 c u z w V a b)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (bound : V.valuation (u i j+u k l) ≤ 1) : V.valuation (u i j+u k l) < 1 := by
  have f := G.left.fourth H P Q
  have eq := (pow_left_inj₀ zero_le zero_le (by decide : 4 ≠ 0)).mp
    ((G.right.fourth H P Q).trans f.symm)
  have sqval (i) (h : i ∈ corners V z w a b) : V.valuation (z i*w i) ≤ a*b := by
    rw [map_mul,(corner_iff.mp h).1,(corner_iff.mp h).2]
  have g := (G.product H P Q rfl eq).square (mul_pos H.ap H.bp)
    (sqval _ G.left.hor.first) (sqval _ G.right.hor.first)
  apply eighth_cancel H.hv (G.left.hor.pole H P) rfl eq bound
  rw [f]
  exact ((G.left.eighth H P Q rfl).trans g).trans (G.right.eighth H P Q eq).symm

end
end Six.Radial
#print axioms Six.Radial.Opposite.cancel

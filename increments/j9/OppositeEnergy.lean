import OppositeMoments
import SingleCharge
/-! Energy accounting for two opposite doubled ordinary cells with
exterior masses four and one. No differentiation of a local parameter. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation
variable {x y t : I}

open Center

lemma DoubleRow.shares (g : DoubleRow V z w a b i j x) :
    V.valuation (w x-w i) < b := fibre_iff.mp (by rw [g.row]; simp)

lemma DoubleCell.diagonal (g : DoubleCell V z w a b i j x y)
    (f : DoubleCell V z w a b k l y x) (H : Window μ c u z w V a b) :
    V.valuation (u i k) < 1 := by
  apply small_inv H
  · rw [shift' (f.ver.shares.trans_eq g.hor.far.symm),g.hor.far]
  · rw [V.valuation.map_sub_swap]
    rw [shift' (g.hor.shares.trans_eq f.ver.far.symm),f.ver.far]

lemma DoubleCell.single_far (g : DoubleCell V z w a b i j x y)
    (H : Window μ c u z w V a b) : V.valuation (u x y) < 1 := by
  apply small_inv H
  · rw [V.valuation.map_sub_swap,shift (g.ver.shares.trans_eq g.hor.far.symm),g.hor.far]
  · rw [shift (g.hor.shares.trans_eq g.ver.far.symm),g.ver.far]

def faceCost (u : Edges) (i j k l t : I) :=
  4*(u i 5+u j 5) + (u i t+u j t) + (u k t+u l t) + 4*(u k 5+u l 5) +
  (u i k + u i l + u j k + u j l + 4*u 5 t)

lemma Opposite.estimate (G : Opposite V z w a b i j k l t) (H : Window 4 c u z w V a b)
    (C : Cells 4 V u z w a b) :
    Estimate V (faceCost u i j k l t) 10 := by
  have A := G.left.hor.charge H C.left C.rows G.left.i5 G.left.j5
  have B := G.left.ver.charge H.swap C.right C.cols G.left.i5 G.left.j5
  have D := G.right.hor.charge H C.left C.rows G.right.i5 G.right.j5
  have F := G.right.ver.charge H.swap C.right C.cols G.right.i5 G.right.j5
  have diag : Estimate V (u i k + u i l + u j k + u j l + 4*u 5 t) 0 := by
    apply Estimate.small
    apply V.valuation.map_add_lt
    · exact V.valuation.map_add_lt (V.valuation.map_add_lt
        (V.valuation.map_add_lt (G.left.diagonal G.right H) (G.left.diagonal G.right.flip H))
          (G.left.flip.diagonal G.right H)) (G.left.flip.diagonal G.right.flip H)
    · rw [map_mul,← map_ofNat constC 4,const_unit H.hv _ (by norm_num),one_mul]
      exact G.left.single_far H
  have all := ((((A.scale H.hv (by norm_num : (0:ℝ) ≤ 4)).add B).add D).add
    (F.scale H.hv (by norm_num : (0:ℝ) ≤ 4))).add diag
  rw [map_ofNat,show (4:ℝ)*1+1+1+4*1+0=10 by norm_num] at all
  exact all

lemma Opposite.sum_cost (G : Opposite V z w a b i j k l t) (H : Window 4 c u z w V a b) :
    realK c = (u i j+u k l) + faceCost u i j k l t := by
  have m1 (s : I) (h : s ≠ 5) : m 4 s = 1 := by simp [m,ordinary 4 h]
  have m4 : m 4 5 = 4 := by rw [← real_mass,Disk.last_mass,map_ofNat]
  have e := H.E.energy
  simp only [G.sum H.ap H.bp,m1 i G.left.i5,m1 j G.left.j5,m1 k G.right.i5,m1 l G.right.j5,
    m1 t G.t5,m4,H.E.diag,H.E.symm j i,H.E.symm k i,H.E.symm k j,H.E.symm l i,
    H.E.symm l j,H.E.symm l k,H.E.symm 5 i,H.E.symm 5 j,H.E.symm 5 k,H.E.symm 5 l,
    H.E.symm t i,H.E.symm t j,H.E.symm t k,H.E.symm t l,H.E.symm t 5] at e
  apply mul_left_cancel₀ twice_ne
  change 2*constC c = _
  rw [← e]
  unfold faceCost
  ring

theorem Opposite.impossible (G : Opposite V z w a b i j k l t) (H : Window 4 c u z w V a b)
    (C : Cells 4 V u z w a b) (strict : (5*(2+(4:ℝ)))^3 < (5+4)*c^3) : False := by
  obtain ⟨z,hz,sz⟩ := G.estimate H C
  have e := G.sum_cost H
  have bd : V.valuation (u i j+u k l) ≤ 1 := by
    have f := V.valuation.map_add_le hz.le ((V.valuation_le_one_iff _).mpr (H.hv z))
    rw [sub_add_cancel] at f
    rw [eq_sub_of_add_eq e.symm]
    exact V.valuation.map_sub_le ((V.valuation_le_one_iff _).mpr (H.hv _)) f
  have h := G.cancel H C.left C.right bd
  have total : Estimate V (realK c) 10 := by
    rw [e]
    simpa only [zero_add] using (Estimate.small h).add
      (show Estimate V (faceCost u i j k l t) 10 from ⟨z,hz,sz⟩)
  have cap := total.bound H.hv
  have low : c < 11 := by linarith
  have cmp : c^3 < (11:ℝ)^3 := (Odd.strictMono_pow (show Odd (3:ℕ) from ⟨1,rfl⟩)) low
  linarith only [cmp,strict]

end
end Six.Radial
#print axioms Six.Radial.Opposite.impossible

import CrossCharge
/-! Account for all fifteen edges using two internal three-body sums
and one sum of cross interactions. The potential counts both orientations. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Center
variable {x y : I} {r s t : ℝ} {T : Finset I}

def sectionEnergy (μ : ℝ) (u : Edges) (S T : Finset I) :=
  ∑ i ∈ S, ∑ j ∈ T, Cut.pair (m μ) u i j

lemma energy_partition (E : Equations μ c u z w) (cover : Sᶜ = T) :
    sectionEnergy μ u S S + sectionEnergy μ u T T +
      (sectionEnergy μ u S T + sectionEnergy μ u S T) = realK (2*c) := by
  have sym (i j : I) : Cut.pair (m μ) u i j = Cut.pair (m μ) u j i := by
    rw [Cut.pair,Cut.pair,E.symm i j,mul_comm (m μ i)]
  have swap : sectionEnergy μ u T S = sectionEnergy μ u S T := by
    unfold sectionEnergy
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sym j i
  have row (A : Finset I) : sectionEnergy μ u A S + sectionEnergy μ u A T =
      ∑ i ∈ A, ∑ j, Cut.pair (m μ) u i j := by
    rw [sectionEnergy,sectionEnergy,← Finset.sum_add_distrib,← cover]
    simp_rw [Finset.sum_add_sum_compl]
  calc
    _ = (sectionEnergy μ u S S + sectionEnergy μ u S T) +
        (sectionEnergy μ u T S + sectionEnergy μ u T T) := by rw [swap]; ring
    _ = _ := by
      rw [row,row,← cover,Finset.sum_add_sum_compl,map_mul,map_ofNat]
      exact E.energy

lemma Strip.inside (g : Strip V z w a b i j x)
    (H : Window μ c u z w V a b) (Q : Quiet V z w u a b)
    (ns : (5:I) ∉ corners V z w a b)
    (cube : r^3 = mass μ x + 3/8) :
    Estimate V (sectionEnergy μ u {i,j,x} {i,j,x}) (2*r^2 + 2*r^2) := by
  have mi := ordinary μ (show i ≠ 5 from fun e => ns (e ▸ g.first))
  have mj := ordinary μ (show j ≠ 5 from fun e => ns (e ▸ g.second))
  have h := g.data H Q mi mj
  have p := h.price (s := r) (by linarith [mass_pos H.hm x]) (by linarith)
  have eq : sectionEnergy μ u {i,j,x} {i,j,x} = Tri.total (mass μ x) (u i j) (u i x) (u j x) +
      Tri.total (mass μ x) (u i j) (u i x) (u j x) := by
    unfold sectionEnergy
    simp only [Finset.sum_insert (show i ∉ ({j,x}:Finset I) by simp [g.apart,g.ix]),
      Finset.sum_pair g.jx,Cut.pair,H.E.diag,H.E.symm j i,H.E.symm x i,H.E.symm x j,
      ← real_mass,mi,mj,map_one,Tri.total]
    ring
  rw [eq]
  exact p.add p

lemma Layout.outside (L : Layout V z w a b i j k l x y)
    (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a) (Q : Quiet V w z u b a)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (tp : 0 < t) (tc : t^3 = 1+μ) :
    Estimate V (sectionEnergy μ u {i,j,x} {k,l,y}) (1 + (1 + μ*t⁻¹)) := by
  rw [sectionEnergy,Finset.sum_insert (by simp [L.left.apart,L.left.ix]),Finset.sum_pair L.left.jx]
  exact (L.outer.across H C D Q n ns L.left.first (L.across _ (by simp))).add
    ((L.outer.across H C D Q n ns L.left.second (L.across _ (by simp))).add
      (transversal_bound H (mul_pos H.hm (inv_pos.mpr tp)).le L.outer.close_z
        (L.outer.price H Q ns tp tc) (L.across _ (by simp))))

theorem Layout.upper (L : Layout V z w a b i j k l x y)
    (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (ra : r^3 = mass μ x + 3/8) (sb : s^3 = mass μ y + 3/8)
    (tp : 0 < t) (tc : t^3 = 1+μ) :
    c ≤ 2*r^2 + 2*s^2 + 2 + μ*t⁻¹ := by
  have p := L.outside H C D Q n ns tp tc
  have all := ((L.left.inside H P ns ra).add (L.right.inside H P ns sb)).add (p.add p)
  rw [energy_partition H.E L.cover] at all
  linarith only [Estimate.bound H.hv all]

end
end Six.Radial
#print axioms Six.Radial.Layout.upper

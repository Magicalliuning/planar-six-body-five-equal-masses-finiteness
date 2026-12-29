import NoFive
import RadialDominance
/-! Relabelling at a quiet maximum. Equal masses make the special
index arbitrary, forcing all six labels to attain both scales. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

def relabel (u : Edges) (π : Equiv.Perm I) : Edges := fun i j => u (π i) (π j)

lemma permute_rows (π : Equiv.Perm I) (pres : ∀ i, m μ (π i) = m μ i)
    (r : Rows μ u z) : Rows μ (relabel u π) (z ∘ π) := by
  constructor
  · simpa only [Function.comp_apply,pres] using
      (Equiv.sum_comp π (fun i => m μ i*z i)).trans r.1
  · intro i
    simpa only [Function.comp_apply,pres,relabel] using
      (Equiv.sum_comp π (fun j => m μ j*u (π i) j^3*(z (π i)-z j))).trans (r.2 (π i))

lemma Window.permute (H : Window μ c u z w V a b) (π : Equiv.Perm I)
    (pres : ∀ i, m μ (π i) = m μ i) :
    Window μ c (relabel u π) (z ∘ π) (w ∘ π) V a b := by
  obtain ⟨k,hk⟩ := H.attains
  refine ⟨H.hm,H.hv,?_,H.ap,H.bp,H.large,fun i => H.bound (π i),
    ⟨π.symm k,by simpa only [Function.comp_apply,π.apply_symm_apply] using hk⟩⟩
  refine ⟨fun i j => H.E.symm _ _,fun i => H.E.diag _,fun i j ne =>
    H.E.dist _ _ (π.injective.ne ne),permute_rows π pres H.E.left,permute_rows π pres H.E.right,?_⟩
  have inner (i) : ∑ j, m μ i*m μ j*relabel u π i j = ∑ j, m μ (π i)*m μ j*u (π i) j := by
    simpa only [pres,relabel] using Equiv.sum_comp π (fun j => m μ (π i)*m μ j*u (π i) j)
  simp_rw [inner]
  exact (Equiv.sum_comp π (fun i => ∑ j, m μ i*m μ j*u i j)).trans H.E.energy

lemma quiet_permute (P : Quiet V z w u a b) (π : Equiv.Perm I) :
    Quiet V (z ∘ π) (w ∘ π) (relabel u π) a b :=
  fun i hi j hj => P (π i) hi (π j) hj

lemma quiet_cells (H : Window μ c u z w V a b)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a) :
    Cells μ V u z w a b := by
  rcases H.split with ⟨i,j,h,_⟩|⟨i,j,h,_⟩|C
  · exact (h.high.not_gt (P i h.wi j h.cross)).elim
  · exact (h.high.not_gt (Q i h.wi j h.cross)).elim
  · exact C

lemma Cells.selected (C : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) :
    (5:I) ∈ corners V z w a b := by
  by_contra ns
  obtain ⟨i,hi⟩ := H.corner
  obtain ⟨_,_,_,_,P⟩ := H.profile_of_few C.rows C.cols (two_if_missing C.rows H ns)
    (two_if_missing C.cols H.swap (by rwa [corners_swap V z w])) hi
  exact no_ordinary_rectangle H C (P.ordinary_four ns) ns hc strict

theorem Cells.equal_all (C : Cells 1 V u z w a b) (H : Window 1 c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+(1:ℝ)))^3 < (5+1)*c^3) :
    corners V z w a b = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  let π := Equiv.swap (5:I) i
  have pre (j) : m 1 (π j) = m 1 j := by simp only [m,mass_uniform]
  have Hp := H.permute π pre
  have Cp := quiet_cells Hp (quiet_permute C.left π) (quiet_permute C.right π)
  have h := corner_iff.mp (Cp.selected Hp hc strict)
  simpa only [corner_iff,Function.comp_apply,π,Equiv.swap_apply_left] using h

end
end Six.Radial
#print axioms Six.Radial.Cells.equal_all

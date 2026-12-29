import AxisErrors
import AxisAlgebra
/-! Pass the two large z rows to the common residue field and use
a signed representative on every cube-root branch. -/
namespace Six.Midpoint
open Cut Angle Center Radial
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c M N L : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k l : I} {a b d : V.ValueGroup} {x y p q : K}

lemma cube_rep (hv : underC V) (lp : 0 < L)
    (h : V.valuation (realK L*x^3+(realK M+realK N)) < 1) :
    ∃ X : ℂ, Lead V x X ∧ (L:ℂ)*X^3 = -((M:ℂ)+N) := by
  have ln := Complex.ofReal_ne_zero.mpr lp.ne'
  let r : ℂ := -((M:ℂ)+N) / L
  have eq : (L:ℂ)*r = -((M:ℂ)+N) := mul_div_cancel₀ _ ln
  have e : realK L * constC r = -(realK M+realK N) := by
    have t := congrArg constC eq
    rw [map_mul,map_neg,map_add] at t
    exact t
  have l : Lead V (x^3) r := by
    have t : realK L*(x^3-constC r) = realK L*x^3+(realK M+realK N) := by rw [mul_sub,e,sub_neg_eq_add]
    rw [← t,map_mul,const_val hv lp.ne',one_mul] at h
    exact h
  obtain ⟨X,rX,xx⟩ := l.root3
  exact ⟨X,xx,by rw [rX,eq]⟩

lemma Test.roots (h : Test V d M N L x y p q) :
    ∃ X : ℂ, Lead V x X ∧ Lead V y X ∧
      (M:ℂ)*N+(L:ℂ)*(M*X+N*X) = 0 ∧ (M*N)^3=L^2*(M+N)^4 := by
  have Hx : V.valuation (realK L*x^3+(realK M+realK N)) < 1 := by
    have eq := V.valuation.map_add_lt (h.first.small h.big) h.scalar
    rw [show realK N + realK L*x^3*p + ((realK M + realK N)*p-realK N) =
      p*(realK L*x^3+(realK M+realK N)) by ring,map_mul,h.pu,one_mul] at eq
    exact eq
  have Hy : V.valuation (realK L*y^3+(realK M+realK N)) < 1 := by
    have eq := V.valuation.map_sub_lt (h.second.small h.big) h.scalar
    rw [show realK M + realK L*y^3*(1-p) - ((realK M + realK N)*p-realK N) =
      (1-p)*(realK L*y^3+(realK M+realK N)) by ring,map_mul,h.p_other,one_mul] at eq
    exact eq
  obtain ⟨X,xl,xc⟩ := cube_rep h.hv h.lp Hx
  obtain ⟨Y,yl,yc⟩ := cube_rep h.hv h.lp Hy
  have A := Lead.exact_value V (M:ℂ)
  have B := Lead.exact_value V (N:ℂ)
  have C := Lead.exact_value V (L:ℂ)
  have sum := (A.mul B h.hv).add (C.mul ((A.mul xl h.hv).add (B.mul yl h.hv)) h.hv)
  have eq := sum.unique (Lead.zero (h.work.small h.big)) h.hv
  obtain ⟨mass,same⟩ := mass_rule h.mp h.np h.lp xc yc eq
  subst Y
  exact ⟨X,xl,yl,eq,mass⟩

lemma mass_gap (p : 0 < M) : M^3 < (M+1)^4 := by
  have e := pow_lt_pow_left₀ (show M < M+1 by linarith) p.le (by decide : 3 ≠ 0)
  rw [pow_succ (M+1) 3]
  exact e.trans (lt_mul_of_one_lt_right (by positivity) (by linarith))

theorem Test.forces_mass (h : Test V d (mass μ i) (mass μ j) (mass μ k) x y p q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    mass μ i = 1 ∧ mass μ j = 1 ∧ mass μ k = 1/4 := by
  obtain ⟨_,_,_,_,e⟩ := h.roots
  by_cases hi : i = 5
  · have t := mass_gap h.mp
    rw [ordinary μ (show j ≠ 5 from fun f => ij (hi.trans f.symm)),
        ordinary μ (show k ≠ 5 from fun f => ik (hi.trans f.symm)),mul_one,one_pow,one_mul] at e
    exact (t.ne e).elim
  by_cases hj : j = 5
  · have t := mass_gap h.np
    rw [ordinary μ hi,ordinary μ (show k ≠ 5 from fun f => jk (hj.trans f.symm)),
        one_mul,one_pow,one_mul,add_comm] at e
    exact (t.ne e).elim
  rw [ordinary μ hi,ordinary μ hj] at e
  refine ⟨ordinary μ hi,ordinary μ hj,?_⟩
  nlinarith only [h.lp,e]

lemma Test.mid_lead (h : Test V d 1 1 (1/4) x y p q) :
    Lead V x (-2) ∧ Lead V y (-2) := by
  obtain ⟨X,hx,hy,e,_⟩ := h.roots
  have eq : X = -2 := by push_cast at e; linear_combination 2*e
  exact eq ▸ And.intro hx hy

end
end Six.Midpoint
#print axioms Six.Midpoint.Test.forces_mass
#print axioms Six.Midpoint.Test.mid_lead

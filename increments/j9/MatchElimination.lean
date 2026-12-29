import MatchShape
/-! Two disjoint occurring edges are impossible with physical signs.
The comparison of the two sums of inverse cubes is made in the residue
field, without invoking a Euclidean absolute value on that field. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges}
  {i j k a b : I} {V : ValuationSubring K}

lemma equal_signs (E : Equations μ c u z w) (hs : PhysicalSigns u)
    (ia : i ≠ a) (jb : j ≠ b) (jz : z j = -z i) (jw : w j = -w i)
    (bz : z b = -z a) (bw : w b = -w a) : u i a = u j b := by
  apply hs
  have t := E.dist j b jb
  rw [jz,jw,bz,bw,neg_sub_neg,neg_sub_neg,← neg_sub (z i) (z a),
    ← neg_sub (w i) (w a),neg_mul_neg] at t
  exact (inv_eq_of_mul_eq_one_left (E.dist i a ia)).symm.trans (inv_eq_of_mul_eq_one_left t)

lemma Layout.sum_eq (L : Layout i j k a b) (R : Rows μ u z)
    (op : z j = -z i ∧ z k = -(m μ 5*z 5) ∧ z b = -z a)
    (ia : u i a = u j b) (ib : u i b = u j a) (ij : u i j = u j i) :
    (m μ 5 * (u i 5 ^ 3 - u j 5 ^ 3) + (u i k ^ 3 - u j k ^ 3)) * z i =
      m μ 5 * ((u i 5 ^ 3 + u j 5 ^ 3) - (u i k ^ 3 + u j k ^ 3)) * z 5 := by
  have A := R.2 i
  have B := R.2 j
  rw [L.sum] at A B
  simp only [mone μ L.i5,mone μ L.j5,mone μ L.k5,mone μ L.left.2.2.1,
    mone μ L.right.2.2.1,op.1,op.2.1,op.2.2,ia,ib,ij] at A B
  linear_combination A+B

lemma two_pairs (s : Setting μ q z w u) (mt : Matching z)
    (hs : PhysicalSigns u) (L : Layout i j k a b)
    (hv : underC V) (B : Binary V z i j) (ek : Edge z 5 k) : μ = 1 := by
  have E := s.F.eqs
  have H := s.units hv
  have sep := B.separates L.i5.symm L.j5.symm
  obtain ⟨e₁,e₂⟩ := s.isolated mt (show Edge z i j from ⟨V,hv,B⟩)
  obtain ⟨e₃,e₄⟩ := s.isolated mt ek
  have left := L.centred E.left e₁ e₃
  have right := L.centred E.right e₂ e₄
  have ia := equal_signs E hs L.left.1.symm L.right.2.1.symm
    left.1 right.1 left.2.2 right.2.2
  have ib := equal_signs E hs L.right.1.symm L.left.2.1.symm
    left.1 right.1 (by rw [left.2.2,neg_neg]) (by rw [right.2.2,neg_neg])
  have hz := L.sum_eq E.left left ia ib (E.symm i j)
  have hw := L.sum_eq E.right right ia ib (E.symm i j)
  have eq : u i 5 ^ 3 + u j 5 ^ 3 = u i k ^ 3 + u j k ^ 3 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (mass_nz s.hm 5) (H.independent sep))
    rw [mul_zero]
    linear_combination w i*hz - z i*hw
  have ee : V.valuation (z i) ≠ V.valuation (z k) := B.separates L.ki L.kj
  refine ratio_compare hv s.hm (E.dist i 5 L.i5) (E.dist j 5 L.j5)
    (E.dist i k L.ki.symm) (E.dist j k L.kj.symm)
    (H.cross_inv E (by rwa [B.pair_val])) (H.cross_inv E ee)
    (H.cross_inv E (by rwa [B.pair_val])) ?_ ?_ ?_ eq
  all_goals
    have fixed (p : I) : z p*w p ∈ V := by rw [s.rad p]; exact hv _
    have mm : m μ 5 ∈ V := hv _
    have he : constC (μ : ℂ) = m μ 5 := by rw [m,Disk.last_mass]
  · rw [left.1,right.1]
    convert add_mem (add_mem (fixed i) (fixed i)) (add_mem (fixed 5) (fixed 5)) using 1
    ring
  · rw [left.2.1,right.2.1,he]
    convert add_mem (mul_mem (add_mem mm V.one_mem) (fixed i))
      (mul_mem (add_mem mm (mul_mem mm mm)) (fixed 5)) using 1
    ring
  · rw [left.1,right.1,left.2.1,right.2.1,he]
    convert add_mem (mul_mem (sub_mem mm V.one_mem) (fixed i))
      (mul_mem (sub_mem mm (mul_mem mm mm)) (fixed 5)) using 1
    ring

theorem no_matching (s : Setting μ q z w u) (hs : PhysicalSigns u)
    (edge : ∃ i j, Edge z i j) : ¬Matching z := by
  intro mt
  obtain ⟨i,j,e⟩ := edge
  obtain ⟨ne,p,r,k,ep,ek,p5,r5,kp,kr⟩ := s.match_shape mt e
  obtain ⟨v,hv,B⟩ := ep
  obtain ⟨a,b,L⟩ := complete_layout B.distinct p5 r5 ek.ne.symm kp kr
  exact ne (two_pairs s mt hs L hv B ek)

theorem only_star (hm : 0 < μ) (F : FamilyPoint μ q z w u) (hs : PhysicalSigns u)
    (A : AngularCase q z w) (off : ∀ k, q k ≠ 0) : 1 < μ ∧ Star z := by
  obtain ⟨e,alt⟩ := angular_graph hm F A off
  exact alt.resolve_left (fun h => no_matching ⟨hm,F,A.1,off⟩ hs e h.1)

end
end Six.Angle
#print axioms Six.Angle.no_matching
#print axioms Six.Angle.only_star

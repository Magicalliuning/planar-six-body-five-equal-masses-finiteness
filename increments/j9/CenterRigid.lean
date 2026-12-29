import CenterAlignment
/-! An exactly centred triple with nonzero, constant squared radii
is rigid. Its remaining force from a separated binary must vanish. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

variable {t : I}

lemma Duo.fixed_rest (P : Duo V z o i j) (D : Centered μ q o z w u)
    (cz : lin μ z i j = 0) (cw : lin μ w i j = 0) (hv : underC V)
    (hk : k ∈ rest o i j) : ∀ a ∈ rest o i j, Fixed (z k / z a) := by
  obtain ⟨l,t,T⟩ := P.triple hk
  have Q := P.reverse D hv
  have ko := (in_rest.mp hk).1
  have fix {l t} (U : Trio o i j k l t) : Fixed (z k / z l) := by
    have sz := U.balance P D
    have sw := U.balance Q D.swap
    rw [cz,zero_add,lin] at sz
    rw [cw,zero_add,lin] at sw
    exact relation_fixed (a := mass μ k) (d := mass μ l) (f := mass μ t)
      D ko (in_rest.mp U.members.2.1).1 (mass_pos D.hm _).ne' (mass_pos D.hm _).ne' sz sw
  intro a ha
  rw [T.2.2.2] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rw [div_self (D.nonzero ko)]
    exact fixed_one
  · exact fix T
  · exact fix T.flip

lemma Duo.zero_force (P : Duo V z o i j) (D : Centered μ q o z w u)
    (cz : lin μ z i j = 0) (cw : lin μ w i j = 0)
    (hv : underC V) (hk : k ∈ rest o i j) :
    m μ i * force u z k i + m μ j * force u z k j = 0 := by
  obtain ⟨ko,ki,kj⟩ := in_rest.mp hk
  have zk := D.nonzero ko
  have fz := P.fixed_rest D cz cw hv hk
  have fz' (l) (hl : l ∈ rest o i j) : Fixed (z l/z k) := P.fixed_rest D cz cw hv hl _ hk
  have fu (l) (hl : l ∈ rest o i j) : Fixed (u k l) :=
    inverse_fixed D.E D.rad zk (D.nonzero (in_rest.mp hl).1) (fz _ hl) (fz' _ hl)
  let F := m μ i * force u z k i + m μ j * force u z k j
  have internal : F + ∑ l ∈ rest o i j, m μ l * force u z k l =
      realK (coeff μ q o k) * z k := by
    have e := D.off_row k
    rw [← Finset.sum_erase_add _ _ (show i ∈ Finset.univ.erase o by simp [P.ioff]),
        ← Finset.sum_erase_add _ _
          (show j ∈ (Finset.univ.erase o).erase i by simp [P.ne.symm,P.joff])] at e
    unfold F rest
    linear_combination e
  have fixed : Fixed (F / z k) := by
    have id : F / z k = realK (coeff μ q o k) -
        ∑ l ∈ rest o i j, m μ l * u k l ^ 3 * (1-z l/z k) := by
      rw [eq_sub_of_add_eq internal,sub_div,mul_div_cancel_right₀ _ zk,Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold force
      field_simp
    rw [id]
    exact fix_sub (fixed_real _) (fix_sum fun l hl => fix_mul
      (fix_mul (show Fixed (m μ l) from ⟨_,rfl⟩) (fix_pow (fu _ hl) 3))
      (fix_sub fixed_one (fz' _ hl)))
  have sm : V.valuation (F/z k) < 1 := by
    rw [V.valuation.map_div,div_lt_one₀ (D.pos hv ko)]
    apply V.valuation.map_add_lt
    · rw [map_mul,mval hv D.hm,one_mul]
      exact D.cross_force hv ko P.ioff (P.sep _ ki kj).symm
    · rw [map_mul,mval hv D.hm,one_mul]
      exact D.cross_force hv ko P.joff (P.flip.sep _ kj ki).symm
  exact (div_eq_zero_iff.mp (small_const hv fixed sm)).resolve_right zk

end
end Six.Center
#print axioms Six.Center.Duo.zero_force

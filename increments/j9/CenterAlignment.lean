import CenterOrder
/-! The rigid pair and the last body have the same squared moment.
Comparing their exact alignment with that of the extreme binary forces
both weighted sums of the binary to vanish in the original field. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

variable {t : I}

lemma TopPair.align (B : TopPair V z i j) (D : Centered μ q o z w u)
    (hv : underC V) : lin μ z i j * w i = lin μ w i j * z j := by
  obtain ⟨mi,mj⟩ := B.masses D hv
  have h : z i * w i = z j * w j := by rw [D.rad,D.rad,B.equal_radii D hv]
  rw [lin,lin,mi,mj]
  linear_combination h

theorem Trio.full_center (T : Trio o i j k l t) (B : TopPair V z i j)
    (D : Centered μ q o z w u) (hv : underC V)
    (fz : Fixed (z k/z l)) (fw : Fixed (w k/w l)) :
    lin μ z i j = 0 ∧ lin μ w i j = 0 := by
  have P := B.duo D
  have Q := P.reverse D hv
  obtain ⟨hk,hl,ht⟩ := T.members
  have ko := (in_rest.mp hk).1
  have lo' := (in_rest.mp hl).1
  have to' := (in_rest.mp ht).1
  have ord := T.order B D hv fw
  have eq := D.level_eq hv ko lo' fz
  have le := (lin_le hv D.hm z k l).trans (max_le ord (eq.ge.trans ord))
  have bound : ∀ x ∈ rest o i j, V.valuation (z x) ≤ V.valuation (z t) := by
    intro x hx
    rw [T.2.2.2] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ord
    · exact eq.ge.trans ord
    · exact le_rfl
  have small := B.tail_lt D hv (D.pos hv to') bound
  have opp := B.opp D hv ht
  have small' := (Q.center D.swap hv (B.equal_radii D hv)).trans opp
  have sz := T.balance P D
  have sw := T.balance Q D.swap
  have id : lin μ z k l * lin μ w k l - m μ t^2 * (z t*w t) =
      m μ t * w t * lin μ z i j - lin μ z k l * lin μ w i j := by
    linear_combination lin μ z k l*sw - m μ t*w t*sz
  have align : m μ t * w t * lin μ z i j = lin μ z k l * lin μ w i j := by
    apply sub_eq_zero.mp
    rw [← id]
    apply small_const hv (fix_sub (lin_fixed_product D lo' fz fw)
      (fix_mul (fix_pow (show Fixed (m μ t) from ⟨_,rfl⟩) 2) ⟨_,D.rad t⟩))
    rw [id]
    apply V.valuation.map_sub_lt
    · rw [map_mul,map_mul,mval hv D.hm,one_mul]
      exact (mul_lt_mul_of_pos_left small (D.swap.pos hv to')).trans_eq (D.swap.unit hv to')
    · rw [map_mul]
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos le small' zero_le
        (D.pos hv to')).trans_eq (D.unit hv to')
  have al := B.align D hv
  have zero : lin μ z i j = 0 := by
    by_contra nz
    have e : m μ t * w t * z j = lin μ z k l * w i := by
      apply mul_right_cancel₀ nz
      linear_combination z j*align - lin μ z k l*al
    have h := congrArg V.valuation e
    rw [map_mul,map_mul,map_mul,mval hv D.hm,one_mul,B.eq] at h
    have right : V.valuation (lin μ z k l)*V.valuation (w i) < 1 :=
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos le opp zero_le
        (D.pos hv to')).trans_eq (D.unit hv to')
    have left := (D.swap.unit hv P.ioff).symm.trans_lt
      (mul_lt_mul_of_pos_right opp (D.pos hv P.ioff))
    exact left.not_ge (h.trans_le right.le)
  rw [zero,zero_mul] at al
  exact ⟨zero,(mul_eq_zero.mp al.symm).resolve_right (D.nonzero P.joff)⟩

end
end Six.Center
#print axioms Six.Center.Trio.full_center

import CenterRest
/-! Two nonzero coefficients in a three-term relation in both columns
force the corresponding angular ratio to be a complex constant.
The test ranges over all valuations, including those of higher rank. -/
namespace Six.Center
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {o i j k l : I} {b : V.ValueGroup}

variable {a d f : ℝ}

lemma relation_gap (hv : underC V) (ha : a ≠ 0) (hd : d ≠ 0)
    (s : realK a*z i + realK d*z j + realK f*z k = 0)
    (gt : V.valuation (z j) < V.valuation (z i)) :
    V.valuation (z i) ≤ V.valuation (z k) := by
  have e := congrArg V.valuation (eq_neg_of_add_eq_zero_right s)
  rw [V.valuation.map_neg,V.valuation.map_add_eq_of_lt_left
      (show V.valuation (realK d*z j) < V.valuation (realK a*z i) by
        rw [map_mul,map_mul,const_val hv hd,const_val hv ha,one_mul,one_mul]; exact gt),
    map_mul,map_mul,const_val hv ha,one_mul] at e
  exact e.symm.trans_le (mul_le_of_le_one_left zero_le
    ((V.valuation_le_one_iff (realK f)).mpr (hv _)))

lemma relation_fixed (D : Centered μ q o z w u) (hi : i ≠ o) (hj : j ≠ o)
    (ha : a ≠ 0) (hd : d ≠ 0)
    (s : realK a*z i + realK d*z j + realK f*z k = 0)
    (t : realK a*w i + realK d*w j + realK f*w k = 0) :
    Fixed (z i / z j) := by
  rw [fixed_iff_bounded]
  intro v hv
  rw [← v.valuation_le_one_iff,v.valuation.map_div,div_le_one₀ (D.pos hv hj)]
  by_contra! gt
  have lt : v.valuation (w i) < v.valuation (w j) := by
    rw [D.rev hv,D.rev hv]
    exact (inv_lt_inv₀ (D.pos hv hi) (D.pos hv hj)).mpr gt
  have t' : realK d*w j + realK a*w i + realK f*w k = 0 := by rwa [add_comm (realK d*_)]
  have hs := relation_gap hv ha hd s gt
  have ht := relation_gap hv hd ha t' lt
  exact ((D.unit hv hj).symm.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (gt.trans_le hs) ht zero_le ((D.swap.pos hv hj).trans_le ht))).not_ge (D.rad.units hv k)

def Trio (o i j k l t : I) :=
  k ≠ l ∧ k ≠ t ∧ l ≠ t ∧ rest o i j = {k,l,t}

variable {t : I}

lemma Trio.members (T : Trio o i j k l t) :
    k ∈ rest o i j ∧ l ∈ rest o i j ∧ t ∈ rest o i j := by
  rw [T.2.2.2]; simp

lemma Trio.flip (T : Trio o i j k l t) : Trio o i j k t l :=
  ⟨T.2.1,T.1,T.2.2.1.symm,by rw [T.2.2.2,Finset.pair_comm l t]⟩

lemma Trio.sum (T : Trio o i j k l t) (f : I → K) :
    ∑ a ∈ rest o i j, f a = f k + f l + f t := by
  rw [T.2.2.2,Finset.sum_insert (by simp [T.1,T.2.1]),Finset.sum_pair T.2.2.1,add_assoc]

lemma Duo.triple (P : Duo V z o i j) (hk : k ∈ rest o i j) :
    ∃ a b, Trio o i j k a b := by
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp
    (show ((rest o i j).erase k).card = 2 by rw [Finset.card_erase_of_mem hk,P.rest_size])
  have nk : k ∉ ({a,b} : Finset I) := by rw [← e]; exact Finset.notMem_erase _ _
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nk
  exact ⟨a,b,nk.1,nk.2,ne,by rw [← e,Finset.insert_erase hk]⟩

lemma TopPair.rigid (B : TopPair V z i j) (D : Centered μ q o z w u) (hv : underC V) :
    ∃ k l t, Trio o i j k l t ∧ Fixed (z k/z l) ∧ Fixed (w k/w l) := by
  have P := B.duo D
  have Q := P.reverse D hv
  have same := B.equal_radii D hv
  obtain ⟨k,hk,fk⟩ := B.outer D hv
  obtain ⟨l,t,T⟩ := P.triple hk
  have e := P.eliminate D same
  have e' := Q.eliminate D.swap same
  have rigidity {l t} (U : Trio o i j k l t) (fl : factor μ q i l ≠ 0) :
      Fixed (z k/z l) ∧ Fixed (w k/w l) := by
    have ko := (in_rest.mp hk).1
    have lo' := (in_rest.mp U.members.2.1).1
    rw [U.sum] at e e'
    exact ⟨relation_fixed D ko lo' fk fl e e',relation_fixed D.swap ko lo' fk fl e' e⟩
  by_cases fl : factor μ q i l = 0
  · have ft : factor μ q i t ≠ 0 := by
      intro ft
      rw [T.sum,fl,ft,map_zero,zero_mul,zero_mul,add_zero,add_zero] at e
      exact (mul_ne_zero ((map_ne_zero realK).mpr fk) (D.nonzero (in_rest.mp hk).1)) e
    exact ⟨k,t,l,T.flip,rigidity T.flip ft⟩
  exact ⟨k,l,t,T,rigidity T fl⟩

end
end Six.Center
#print axioms Six.Center.TopPair.rigid

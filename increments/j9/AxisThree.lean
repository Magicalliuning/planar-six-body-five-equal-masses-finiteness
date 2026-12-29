import BoxThree
/-! The three-label box would have exactly two labels at the global
z maximum. Their z gaps to each other and the third point attain a.
A large inverse occurs on the edge joining them. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

structure Ends (V : ValuationSubring K) (z w : Point) (a b : V.ValueGroup)
    (i j k : I) : Prop where
  top : Global V z a
  first : i ∈ corners V z w a b
  second : V.valuation (z j) = a
  third : k ∈ box V z w a b
  low : V.valuation (z k) < a
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  far : V.valuation (z i-z j) = a
  shape : box V z w a b = {i,j,k}

lemma Window.ends (H : Window μ c u z w V a b)
    (G : Global V z a) (n : (box V z w a b).card = 3) :
    ∃ i j k, Ends V z w a b i j k := by
  obtain ⟨i,hi⟩ := H.corner
  have zi := (corner_iff.mp hi).1
  obtain ⟨k,hk,low⟩ := H.three_low G n
  have ik : i ≠ k := fun e => low.ne (e ▸ zi)
  obtain ⟨j,hj,ji,jk⟩ := choose_third n (corner_in hi) hk ik
  have sub : ({i,j,k} : Finset I) ⊆ box V z w a b := by
    rw [Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨corner_in hi,hj,hk⟩
  have eq : box V z w a b = {i,j,k} :=
    (Finset.eq_of_subset_of_card_le sub (by rw [n]; simp [ji.symm,jk,ik])).symm
  have cent := H.zsum G
  rw [eq,Finset.sum_insert (by simp [ji.symm,ik]),Finset.sum_pair jk,← add_assoc] at cent
  have e := V.valuation.map_sub_lt cent
    (show V.valuation (m μ k*z k) < a by rw [map_mul,mval H.hv H.hm,one_mul]; exact low)
  rw [add_sub_cancel_right] at e
  have p : V.valuation (m μ i*z i) = a := by rw [map_mul,mval H.hv H.hm,one_mul,zi]
  have zj := V.valuation.map_sub_eq_of_lt_right (e.trans_eq p.symm)
  rw [add_sub_cancel_left,p,map_mul,mval H.hv H.hm,one_mul] at zj
  have unit := mass_unit (S := {i,j}) H.hm H.hv (by simp)
  rw [Finset.sum_pair ji.symm] at unit
  have val : V.valuation ((m μ i+m μ j)*z i) = a := by rw [map_mul,unit,one_mul,zi]
  have far := V.valuation.map_sub_eq_of_lt_left (e.trans_eq val.symm)
  rw [val,show (m μ i+m μ j)*z i-(m μ i*z i+m μ j*z j)=m μ j*(z i-z j) by ring,
    map_mul,mval H.hv H.hm,one_mul] at far
  exact ⟨i,j,k,G,hi,zj,hk,low,ji.symm,ik,jk,far,eq⟩

lemma Ends.tail (g : Ends V z w a b i j k) (H : Window μ c u z w V a b)
    {r s : I} (top : V.valuation (z r) = a) (shape : box V z w a b = {r,s,k})
    (t : I) (ts : t ≠ s) (tk : t ≠ k) :
    V.valuation (force u z r t) < a ∧ V.valuation (force u w r t) < b := by
  by_cases tr : t = r
  · subst t; simpa [force] using And.intro H.ap H.bp
  exact H.outside_small g.top top (by simp [shape,tr,ts,tk])

lemma Ends.initial (g : Ends V z w a b i j k) (H : Window μ c u z w V a b) :
    a*b ≤ V.valuation (u i j) ∨ a*b ≤ V.valuation (u i k) := by
  have zi := (corner_iff.mp g.first).1
  have wi := (corner_iff.mp g.first).2
  have gap := (V.valuation.map_sub_eq_of_lt_left (g.low.trans_eq zi.symm)).trans zi
  obtain ⟨l,_,hi⟩ := high_row H.E.swap H.hm H.hv H.bp wi
  have L : Laws (m μ) w z u := cut_laws H.E.swap (Equiv.refl _)
  by_cases lj : l = j
  · subst l; left
    rw [← L.work i j g.ij,map_mul,g.far,mul_comm a]
    exact mul_le_mul_of_nonneg_right hi zero_le
  by_cases lk : l = k
  · subst l; right
    rw [← L.work i k g.ik,map_mul,gap,mul_comm a]
    exact mul_le_mul_of_nonneg_right hi zero_le
  exact (hi.not_gt (g.tail H zi g.shape l lj lk).2).elim

theorem Ends.large (g : Ends V z w a b i j k) (H : Window μ c u z w V a b) :
    a*b ≤ V.valuation (u i j) ∧ V.valuation (u i k) = V.valuation (u i j) ∧
    V.valuation (u j k) = V.valuation (u i j) := by
  have zi := (corner_iff.mp g.first).1
  have ik := (V.valuation.map_sub_eq_of_lt_left (g.low.trans_eq zi.symm)).trans zi
  have jk := (V.valuation.map_sub_eq_of_lt_left (g.low.trans_eq g.second.symm)).trans g.second
  have first : a*b ≤ V.valuation (u i j) := by
    rcases g.initial H with h|h
    · exact h
    have gt : a < V.valuation (force u z i k) := by
      rw [force,map_mul,map_pow,ik]
      exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ (H.large.trans_le h) (by decide))
    have t := two_balance H.E H.hv H.hm g.jk.symm (zi.trans_lt gt) rfl
      (fun l lk lj => (g.tail H zi g.shape l lj lk).1.trans gt)
    have e := t.second
    rw [force,force,map_mul,map_mul,map_pow,map_pow,g.far,ik] at e
    exact h.trans_eq ((pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp
      (mul_right_cancel₀ H.ap.ne' e)).symm
  have gt : a < V.valuation (force u z i j) := by
    rw [force,map_mul,map_pow,g.far]
    exact lt_mul_of_one_lt_left H.ap (one_lt_pow₀ (H.large.trans_le first) (by decide))
  have t := two_balance H.E H.hv H.hm g.jk (zi.trans_lt gt) rfl
    (fun l lj lk => (g.tail H zi g.shape l lj lk).1.trans gt)
  have q := two_balance H.E H.hv H.hm g.ik (g.second.trans_lt gt) (force_flip H.E V i j)
    (fun l li lk => (g.tail H g.second (by rw [g.shape,Finset.insert_comm]) l li lk).1.trans gt)
  have e := t.second
  have f := q.second
  rw [force,force,map_mul,map_mul,map_pow,map_pow,ik,g.far] at e
  rw [force,force,map_mul,map_mul,map_pow,map_pow,jk,g.far] at f
  exact ⟨first,(pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' e),
    (pow_left_inj₀ zero_le zero_le (by decide : 3 ≠ 0)).mp (mul_right_cancel₀ H.ap.ne' f)⟩

end
end Six.Radial
#print axioms Six.Radial.Window.ends
#print axioms Six.Radial.Ends.large

import LevelCenter
namespace Six.Angle
open Cut
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S : Finset I} {b : V.ValueGroup} {i j k : I}

lemma Units.another (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hi : i ∈ level V z b)
    (hj : j ∈ level V z b) (pole : 1 < V.valuation (u i j)) :
    ∃ k ∈ level V z b, k ≠ i ∧ k ≠ j ∧ 1 < V.valuation (u i k) := by
  have ne : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at pole; exact one_pos.not_gt pole
  have hi' := mem_level.mp hi
  have hj' := mem_level.mp hj
  have bp := (H.left i).trans_eq hi'
  have L : Laws (m μ) z w u := cut_laws E (Equiv.refl _)
  by_contra! hf
  let f := fun l => m μ l * force u z i l
  have small : V.valuation (∑ l ∈ Finset.univ.erase j, f l) ≤ b := by
    apply V.valuation.map_sum_le
    intro l hl
    unfold f
    rw [map_mul,mval hv hm,one_mul]
    by_cases mem : l ∈ level V z b
    · by_cases e : l = i
      · subst l; simp [force]
      have le := hf l mem e (Finset.mem_erase.mp hl).1
      rw [force,map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le le)).trans
        (V.valuation.map_sub_le hi'.le (mem_level.mp mem).le)
    · exact (H.cross_force E (fun e => mem (mem_level.mpr (e.symm.trans hi')))).le.trans hi'.le
  have e : f j = z i - ∑ l ∈ Finset.univ.erase j, f l := by
    rw [← L.row i]
    exact eq_sub_of_add_eq (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j))
  have le : V.valuation (f j) ≤ b := e.symm ▸ V.valuation.map_sub_le hi'.le small
  unfold f at le
  rw [map_mul,mval hv hm,one_mul] at le
  have tw : V.valuation (w i - w j) ≤ b⁻¹ := V.valuation.map_sub_le
    (by rw [H.rev,hi']) (by rw [H.rev,hj'])
  apply pole.not_ge
  rw [← L.work i j ne,map_mul]
  exact (mul_le_mul le tw zero_le zero_le).trans_eq (mul_inv_cancel₀ bp.ne')

lemma three_cover (c : S.card ≤ 3) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) {l} (hl : l ∈ S) :
    l = i ∨ l = j ∨ l = k := by
  by_contra! hn
  have incl : ({l,k,i,j} : Finset I) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hl,hk,hi,hj⟩
  have lt := (Finset.card_le_card incl).trans c
  simp [hn.1,hn.2.1,hn.2.2,ki,kj,ij] at lt

lemma Units.coincident (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (card : (level V z b).card ≤ 3)
    (hi : i ∈ level V z b) (hj : j ∈ level V z b)
    (pole : 1 < V.valuation (u i j)) (close : V.valuation (z i - z j) < b) : False := by
  obtain ⟨k,hk,ki,kj,pik⟩ := H.another E hv hm hi hj pole
  have ij : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at pole; exact one_pos.not_gt pole
  have cov := @three_cover _ _ _ _ card hi hj hk ij ki kj
  have pjk : 1 < V.valuation (u j k) := by
    rw [E.symm] at pole
    obtain ⟨l,hl,lj,li,h⟩ := H.another E hv hm hj hi pole
    have e : l = k := ((cov hl).resolve_left li).resolve_left lj
    exact e ▸ h
  have eq : V.valuation (z k - z i) = b ∧ V.valuation (z k - z j) = b := by
    obtain ⟨l,hl,el⟩ := H.far E hv hm hk
    rcases cov hl with rfl|rfl|rfl
    · exact ⟨el,(shift' (close.trans_eq el.symm)).trans el⟩
    · rw [V.valuation.map_sub_swap] at close
      exact ⟨(shift' (close.trans_eq el.symm)).trans el,el⟩
    · rw [sub_self,map_zero] at el
      exact (((H.left _).trans_eq (mem_level.mp hk)).ne el).elim
  have no (l : I) (ne : k ≠ l) (po : 1 < V.valuation (u l k))
      (ez : V.valuation (z k - z l) = b) (ew : V.valuation (w k - w l) = b⁻¹) : False := by
    have bp := (H.left k).trans_eq (mem_level.mp hk)
    have he := congrArg V.valuation (E.dist k l ne)
    rw [map_mul,map_mul,map_pow,ez,ew,mul_inv_cancel₀ bp.ne',mul_one,E.symm k l] at he
    exact (one_lt_pow₀ po (by decide : 2 ≠ 0)).ne he.symm
  have hw : k ∈ level V w b⁻¹ := by rwa [H.inverse_level]
  obtain ⟨l,hl,el⟩ := H.swap.far E.swap hv hm hw
  rw [H.inverse_level] at hl
  rcases cov hl with rfl|rfl|rfl
  · exact no _ ki pik eq.1 el
  · exact no _ kj pjk eq.2 el
  · rw [sub_self,map_zero] at el
    exact ((H.swap.left _).trans_eq (mem_level.mp hw)).ne el

theorem Units.regular (H : Units V z w) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (card : (level V z b).card ≤ 3)
    (hi : i ∈ level V z b) (hj : j ∈ level V z b) : V.valuation (u i j) ≤ 1 := by
  by_contra! pole
  have zi := mem_level.mp hi
  have zj := mem_level.mp hj
  have bp := (H.left i).trans_eq zi
  have ne : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at pole; exact one_pos.not_gt pole
  have zle := V.valuation.map_sub_le zi.le zj.le
  have wle : V.valuation (w i - w j) ≤ b⁻¹ := V.valuation.map_sub_le
    (by rw [H.rev,zi]) (by rw [H.rev,zj])
  rcases zle.eq_or_lt with ez|ez
  · rcases wle.eq_or_lt with ew|ew
    · have he := congrArg V.valuation (E.dist i j ne)
      rw [map_mul,map_mul,map_pow,ez,ew,mul_inv_cancel₀ bp.ne',mul_one] at he
      exact (one_lt_pow₀ pole (by decide : 2 ≠ 0)).ne he.symm
    · exact H.swap.coincident E.swap hv hm (b := b⁻¹) (by rwa [H.inverse_level])
        (by rwa [H.inverse_level]) (by rwa [H.inverse_level]) pole ew
  · exact H.coincident E hv hm card hi hj pole ez

end
end Six.Angle
#print axioms Six.Angle.Units.regular

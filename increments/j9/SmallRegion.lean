import ThirdRow
/-! A region of at most three labels. The z-coordinate of one distinguished
label may vanish and its external z-force need not be small. The other
column suffices to exclude all internal poles. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {V : ValuationSubring K} {z w : Point} {u : Edges}
  {S : Finset I} {o i j k : I}

structure Region (μ : ℝ) (V : ValuationSubring K) (u : Edges) (z w : Point)
    (S : Finset I) (o : I) : Prop where
  card : S.card ≤ 3
  special : o ∈ S → z o = 0 ∧ S.card = 3
  left : ∀ i ∈ S, i ≠ o → V.valuation (z i) = 1
  right : ∀ i ∈ S, i ≠ o → V.valuation (w i) = 1
  bound : ∀ i ∈ S, V.valuation (w i) ≤ 1
  extZ : ∀ i ∈ S, i ≠ o → V.valuation (outsideForce μ u z S i) < 1
  extW : ∀ i ∈ S, V.valuation (outsideForce μ u w S i) < 1

lemma Region.boundZ (G : Region μ V u z w S o) (hi : i ∈ S) : V.valuation (z i) ≤ 1 := by
  by_cases e : i = o
  · subst i; rw [(G.special hi).1,map_zero]; exact zero_le_one
  exact (G.left i hi e).le

lemma region_far (E : Equations μ c u z w) (hv : underC V) (hm : 0 < μ)
    (bound : ∀ l ∈ S, V.valuation (z l) ≤ 1)
    (outside : ∀ l ∈ S, V.valuation (outsideForce μ u z S l) < 1)
    (hi : i ∈ S) (unit : V.valuation (z i) = 1) :
    ∃ j ∈ S, V.valuation (z i-z j) = 1 := by
  have nz : 0 < ∑ j ∈ S, mass μ j := Finset.sum_pos (fun j _ => mass_pos hm j) ⟨i,hi⟩
  have e : V.valuation (∑ j ∈ S, m μ j) = 1 := by
    simpa only [m,Complex.ofReal_sum,map_sum] using
      const_unit hv _ (Complex.ofReal_ne_zero.mpr nz.ne')
  by_contra! hn
  have sm : V.valuation (∑ j ∈ S, m μ j * (z i-z j)) < 1 := by
    apply smallSum one_pos
    intro j hj
    rw [map_mul,mval hv hm,one_mul]
    exact (V.valuation.map_sub_le unit.le (bound j hj)).lt_of_ne (hn j hj)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at sm
  have h : V.valuation (∑ j ∈ S, m μ j*z j) < 1 := by
    rw [center_cut E]
    apply smallSum one_pos
    intro j hj
    rw [map_mul,mval hv hm,one_mul]
    exact outside j hj
  have p := V.valuation.map_add_lt sm h
  rw [sub_add_cancel,map_mul,e,one_mul,unit] at p
  exact lt_irrefl _ p

lemma Region.farZ (G : Region μ V u z w S o) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hi : i ∈ S) (no : i ≠ o) :
    ∃ j ∈ S, V.valuation (z i-z j) = 1 := by
  by_cases p : o ∈ S
  · exact ⟨o,p,by rw [(G.special p).1,sub_zero,G.left i hi no]⟩
  exact region_far E hv hm (fun _ hj => G.boundZ hj)
    (fun j hj => G.extZ j hj (fun e => p (e ▸ hj))) hi (G.left i hi no)

lemma Region.another (G : Region μ V u z w S o) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hi : i ∈ S) (hj : j ∈ S)
    (pole : 1 < V.valuation (u i j)) :
    ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ 1 < V.valuation (u i k) := by
  have ij : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at pole; exact one_pos.not_gt pole
  by_contra! no
  let f := fun k => m μ k * force u w i k
  have le : V.valuation (∑ k ∈ S.erase j, f k) ≤ 1 := by
    apply V.valuation.map_sum_le
    intro k hk
    obtain ⟨kj,hks⟩ := Finset.mem_erase.mp hk
    unfold f
    rw [map_mul,mval hv hm,one_mul]
    by_cases ki : k = i
    · subst k; simp [force]
    rw [force,map_mul,map_pow]
    exact mul_le_one₀ (pow_le_one₀ zero_le (no k hks ki kj))
      zero_le (V.valuation.map_sub_le (G.bound i hi) (G.bound k hks))
  have eq : f j = (w i - outsideForce μ u w S i) - ∑ k ∈ S.erase j, f k := by
    rw [← cut_identity E.swap S i, add_sub_cancel_right]
    exact eq_sub_of_add_eq (Finset.add_sum_erase S f hj)
  have lf : V.valuation (f j) ≤ 1 := by
    rw [eq]
    exact V.valuation.map_sub_le (V.valuation.map_sub_le (G.bound i hi) (G.extW i hi).le) le
  unfold f at lf
  rw [map_mul,mval hv hm,one_mul] at lf
  have L : Laws (m μ) w z u := cut_laws E.swap (Equiv.refl _)
  apply pole.not_ge
  rw [← L.work i j ij,map_mul]
  exact mul_le_one₀ lf zero_le (V.valuation.map_sub_le (G.boundZ hi) (G.boundZ hj))

lemma Region.incident (G : Region μ V u z w S o) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hi : i ∈ S) (hj : j ∈ S)
    (pole : 1 < V.valuation (u i j)) (hk : k ∈ S) (ki : k ≠ i) :
    1 < V.valuation (u i k) := by
  have ij : i ≠ j := by rintro rfl; rw [E.diag,map_zero] at pole; exact one_pos.not_gt pole
  obtain ⟨t,ht,ti,tj,htp⟩ := G.another E hv hm hi hj pole
  rcases three_cover G.card hi hj ht ij ti tj hk with e|e|e
  · exact (ki e).elim
  · rwa [e]
  · rwa [e]

lemma not_pole_two_units (E : Equations μ c u z w)
    (vz : V.valuation (z i-z j) = 1) (vw : V.valuation (w i-w j) = 1)
    (pole : 1 < V.valuation (u i j)) : False := by
  have ij : i ≠ j := by rintro rfl; simp at vz
  have eq := congrArg V.valuation (E.dist i j ij)
  rw [map_mul,map_pow,map_mul,vz,vw,one_mul,mul_one,map_one] at eq
  exact (one_lt_pow₀ pole (by decide : 2 ≠ 0)).ne eq.symm

private lemma transfer_unit {x y s : K} (hi : V.valuation (x-y) = 1)
    (lo : V.valuation (x-s) < 1) (le : V.valuation (y-s) ≤ 1) :
    V.valuation (y-s) = 1 := by
  apply le.eq_of_not_lt
  intro low
  have sub := V.valuation.map_sub_lt lo low
  rw [sub_sub_sub_cancel_right,hi] at sub
  exact lt_irrefl _ sub

lemma Region.regular_off (G : Region μ V u z w S o) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hi : i ∈ S) (hj : j ∈ S)
    (no : i ≠ o) (pole : 1 < V.valuation (u i j)) : False := by
  obtain ⟨r,hr,zr⟩ := G.farZ E hv hm hi no
  obtain ⟨s,hs,ws⟩ := region_far E.swap hv hm G.bound G.extW hi (G.right i hi no)
  have ri : r ≠ i := by rintro rfl; simp at zr
  have si : s ≠ i := by rintro rfl; simp at ws
  have pr := G.incident E hv hm hi hj pole hr ri
  have ps := G.incident E hv hm hi hj pole hs si
  have wr := (V.valuation.map_sub_le (G.bound i hi) (G.bound r hr)).lt_of_ne
    (fun e => not_pole_two_units E zr e pr)
  have zs := (V.valuation.map_sub_le (G.boundZ hi) (G.boundZ hs)).lt_of_ne
    (fun e => not_pole_two_units E e ws ps)
  have zrs := transfer_unit zr zs (V.valuation.map_sub_le (G.boundZ hr) (G.boundZ hs))
  have wsr := transfer_unit ws wr (V.valuation.map_sub_le (G.bound s hs) (G.bound r hr))
  have sr : s ≠ r := by rintro rfl; simp at wsr
  rw [V.valuation.map_sub_swap] at wsr
  rw [E.symm] at pr
  exact not_pole_two_units E zrs wsr (G.incident E hv hm hr hi pr hs sr)

theorem Region.regular (G : Region μ V u z w S o) (E : Equations μ c u z w)
    (hv : underC V) (hm : 0 < μ) (hi : i ∈ S) (hj : j ∈ S) :
    V.valuation (u i j) ≤ 1 := by
  by_contra! pole
  by_cases no : i = o
  · have jo : j ≠ o := by rintro rfl; rw [no,E.diag,map_zero] at pole; exact one_pos.not_gt pole
    rw [E.symm] at pole
    exact G.regular_off E hv hm hj hi jo pole
  exact G.regular_off E hv hm hi hj no pole

end
end Six.Angle
#print axioms Six.Angle.Region.another
#print axioms Six.Angle.Region.regular

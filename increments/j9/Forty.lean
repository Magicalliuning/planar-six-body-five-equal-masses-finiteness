import Pattern

/-! Exclusion of Chang–Chen #40, following the corrected reading in
Dr.Jo §3, with a single argument valid in arbitrary ordered value groups. -/
namespace Six.Cut
noncomputable section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {m z w : Coords F} {u : Matrix6 F} {v : Valuation F Γ} {a b : Γ}

lemma no_single_pole (hv : Frame v m u)
    (tri : v (pair m u 3 4 + pair m u 3 5 + pair m u 4 5) ≤ 1)
    (h0 : ∀ j, j ≠ 0 → v (u 0 j) ≤ 1)
    (h12 : v (u 1 2) ≤ 1) (h13 : v (u 1 3) ≤ 1) (h15 : v (u 1 5) ≤ 1)
    (h2 : ∀ j, 3 ≤ j → v (u 2 j) ≤ 1) : v (u 1 4) ≤ 1 := by
  let s := pair m u 0 1 + pair m u 0 2 + pair m u 0 3 + pair m u 0 4 + pair m u 0 5 +
    pair m u 1 2 + pair m u 1 3 + pair m u 1 5 +
    pair m u 2 3 + pair m u 2 4 + pair m u 2 5
  have hs : v s ≤ 1 := by
    unfold s
    repeat' apply v.map_add_le
    all_goals rw [hv.pair]
    all_goals first | assumption | exact h0 _ (by decide) | exact h2 _ (by decide)
  have E : pair m u 1 4 = pot m u - (s + (pair m u 3 4 + pair m u 3 5 + pair m u 4 5)) := by
    unfold pot s
    ring
  rw [← hv.pair 1 4,E]
  exact v.map_sub_le hv.bounded (v.map_add_le hs tri)

lemma row_dominant (h : Laws m z w u) (hv : Frame v m u) (i k : I)
    (ha : 0 < a) (hi : v (z i) = a)
    (hf : ∀ j, j ≠ k → v (force u z i j) < a ∨ v (force u z i j) < v (force u z i k)) :
    v (force u z i k) = a := by
  rcases lt_trichotomy (v (force u z i k)) a with lt|e|gt
  · have hh : v (∑ j, m j * force u z i j) < a := by
      apply smallSum ha
      intro j _
      rw [hv.coeff]
      by_cases ne : j = k
      · exact ne.symm ▸ lt
      exact (hf j ne).elim id (fun a => a.trans lt)
    rw [h.row,hi] at hh
    exact (lt_irrefl _ hh).elim
  · exact e
  · exact (lt_irrefl _ (removeTerm h hv i k (ha.trans gt) (hi.trans_lt gt)
      (fun j hj => (hf j hj).elim (fun t => t.trans gt) id))).elim

set_option maxHeartbeats 850000 in
theorem forty (h : Laws m z w u) (hv : Frame v m u) (g : Picture v z w u b) : False := by
  obtain ⟨a,ap,al,ab,T,p,q,x,y,t⟩ := first h g
  have ab' := al.trans g.large
  have one_ne : ∀ k : I, 3 ≤ k → 1 ≠ k := by decide
  have diag (i : I) : v (force u z i i) < a := by simpa [force] using ap
  have flip (i j : I) : v (force u z j i) = v (force u z i j) := by
    rw [h.flip j i, v.map_neg]
  have far (i j : I) (hw : v (w i - w j) = b) :
      v (u i j) ≤ 1 ∧ v (force u z i j) < a := by
    have ne : i ≠ j := by
      intro e
      rw [e,sub_self,map_zero] at hw
      exact (zero_lt_one.trans g.large).ne hw
    exact h.far i j ne ab hw (g.cap ..)
  have f0 (j : I) (ne : j ≠ 0) := far 0 j
    ((v.map_sub_eq_of_lt_right (g.off.trans_eq (g.on j ne).symm)).trans (g.on j ne))
  have f2 (j : I) (hj : 3 ≤ j) : v (u 2 j) ≤ 1 ∧ v (force u z 2 j) < a := by
    apply far
    by_cases e : j = 5
    · rwa [e]
    rw [shift',t]
    rw [(T 5 j (by decide) hj (Ne.symm e)).2,t]
    exact ab'
  have z0 : v (z 0) < a := by
    rw [← h.row 0]
    apply smallSum ap
    intro j _
    rw [hv.coeff]
    by_cases e : j = 0
    · subst j; exact diag 0
    exact (f0 j e).2
  have z2 : v (z 2) < a := by
    rw [← sub_sub_cancel (z 0) (z 2)]
    exact (v.map_sub ..).trans_lt (max_lt z0 x)
  have z5 : v (z 5) < a := by
    rw [← sub_sub_cancel (z 0) (z 5)]
    exact (v.map_sub ..).trans_lt (max_lt z0 y)
  have zmid (i : I) (hi : 3 ≤ i) (ne : i ≠ 5) : v (z i) = a := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hg
    · exact ((v.map_sub ..).trans_lt (max_lt hl z5)).ne (T i 5 hi (by decide) ne).1
    · exact hg.ne ((T i 5 hi (by decide) ne).1.symm.trans
        (v.map_sub_eq_of_lt_left (z5.trans hg)))
  have z1 : v (z 1) = a := by
    have he := zmid 4 (by decide) (by decide)
    rw [← sub_add_cancel (z 1) (z 4), v.map_add_eq_of_lt_right (p.trans_eq he.symm),he]
  have f21 : v (force u z 2 1) < a := by
    apply removeTerm h hv 2 1 ap z2
    intro j ne
    by_cases hj : 3 ≤ j
    · exact (f2 j hj).2
    rcases ((by decide : ∀ j : I, j ≠ 1 → ¬ 3 ≤ j → j = 0 ∨ j = 2) j ne hj) with rfl|rfl
    · rw [flip 0 2]; exact (f0 2 (by decide)).2
    exact diag 2
  have near (k : I) (hk : 3 ≤ k) (ne : k ≠ 4) :
      v (z 1 - z k) = a ∧ v (w 1 - w k) = v (w 1 - w 4) ∧
        v (force u z 1 k) < v (force u z 1 4) := by
    obtain ⟨dz,dw⟩ := T 4 k (by decide) hk ne.symm
    have ez := (shift (p.trans_eq dz.symm)).trans dz
    have ew := shift' (dw.trans_lt q)
    exact ⟨ez, ew, (h.weaker 1 4 k (by decide) (one_ne k hk) (p.trans_eq ez.symm) ew.symm).2⟩
  have dom : v (force u z 1 4) = a := by
    apply row_dominant h hv 1 4 ap z1
    intro j ne
    by_cases hj : 3 ≤ j
    · exact Or.inr (near j hj ne).2.2
    left
    rcases ((by decide : ∀ j : I, ¬ 3 ≤ j → j = 0 ∨ j = 1 ∨ j = 2) j hj) with rfl|rfl|rfl
    · rw [flip 0 1]; exact (f0 1 (by decide)).2
    · exact diag 1
    · rwa [flip 2 1]
  have pole : 1 < v (u 1 4) := by
    by_contra! hu
    rw [force,map_mul,map_pow] at dom
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)).not_gt (p.trans_eq dom.symm)
  have aw : 1 < a * v (w 1 - w 4) := by
    rw [← dom,← map_mul,h.work 1 4 (by decide)]
    exact pole
  have small (k : I) (hk : 3 ≤ k) (ne : k ≠ 4) : v (u 1 k) ≤ 1 := by
    obtain ⟨ez,ew,_⟩ := near k hk ne
    have he := congrArg v (h.metric 1 k (one_ne k hk))
    rw [map_mul,map_mul,map_pow,map_one,ez,ew] at he
    by_contra! hu
    exact aw.not_ge ((le_mul_of_one_le_left zero_le (one_le_pow₀ hu.le)).trans_eq he)
  have wsmall : v (w 1 - w 4) < b := by
    have he := g.stroke25
    rw [force,map_mul,map_pow] at he
    have hp : 0 < v (w 1 - w 4) := ap.trans q
    exact (lt_mul_of_one_lt_left hp (one_lt_pow₀ pole (by decide : 3 ≠ 0))).trans_eq he
  have u12 : v (u 1 2) ≤ 1 := by
    apply (far 1 2 ?_).1
    rw [v.map_sub_swap,shift',t]
    rw [t]
    rw [v.map_sub_swap]
    exact (shift' (show v (w 4 - w 5) < v (w 1 - w 4) by
      rw [(T 4 5 (by decide) (by decide) (by decide)).2]; exact q)).trans_lt wsmall
  have core (i : I) (hi : 3 ≤ i) (ne : i ≠ 5) :
      v (m i * (w i - w 5) * (z i - ext m u z i)) ≤ 1 := by
    have hi1 : v (force u z i 1) ≤ a := by
      rw [flip 1 i]
      by_cases eq : i = 4
      · subst i; exact dom.le
      exact (near i hi eq).2.2.trans_eq dom |>.le
    have E : v (ext m u z i) ≤ a := by
      unfold ext
      refine v.map_add_le (v.map_add_le ?_ ?_) ?_
      · rw [hv.coeff,flip 0 i]; exact (f0 i ((by decide : ∀ k : I, 3 ≤ k → k ≠ 0) i hi)).2.le
      · rwa [hv.coeff]
      · rw [hv.coeff,flip 2 i]; exact (f2 i hi).2.le
    rw [map_mul,hv.coeff,(T i 5 hi (by decide) ne).2]
    exact mul_le_one₀ al.le zero_le ((v.map_sub_le (zmid i hi ne).le E).trans al.le)
  have tri : v (pair m u 3 4 + pair m u 3 5 + pair m u 4 5) ≤ 1 := by
    rw [h.triangle]
    exact v.map_add_le (core 3 (by decide) (by decide)) (core 4 (by decide) (by decide))
  exact pole.not_ge (no_single_pole hv tri (fun j ne => (f0 j ne).1) u12
    (small 3 (by decide) (by decide)) (small 5 (by decide) (by decide))
    (fun j hj => (f2 j hj).1))

end
end Six.Cut
#print axioms Six.Cut.forty

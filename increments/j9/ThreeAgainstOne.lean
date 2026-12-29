import ZonePeak
/-! In a four-label region a maximal crossing gives three distinct
leading w values in a single z class. The fourth point lies in another
z class and must have just one nonvanishing inverse-distance link. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

open Cancellation Midpoint
variable {d : V.ValueGroup} {x y r s : I}

structure Fan (V : ValuationSubring K) (u : Edges) (z w : Point) (a b : V.ValueGroup)
    (S : Finset I) (i j k r : I) : Prop where
  frame : Quad S i j k r
  top : V.valuation (z r) = a
  near : ∀ p ∈ ({i,j,k} : Finset I), ∀ q ∈ ({i,j,k} : Finset I),
    V.valuation (z p-z q) < a
  far : ∀ p ∈ ({i,j,k} : Finset I), V.valuation (z r-z p) = a
  vertical : ∀ p ∈ ({i,j,k} : Finset I), ∀ q ∈ ({i,j,k} : Finset I), p ≠ q →
    V.valuation (w p-w q) = b ∧ 1 < V.valuation (u p q)

lemma Major.triple (h : Major V u z w a b d S i j) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) (p : Quad S i j k r)
    (dik : V.valuation (z i-z k) < a) (dir : V.valuation (z i-z r) = a) :
    Fan V u z w a b S i j k r := by
  let T : Finset I := {i,j,k}
  have near (l) (hl : l ∈ T) : V.valuation (z l-z i) < a := by
    rw [V.valuation.map_sub_swap]
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with e|e|e
    · simpa [e] using H.ap
    · rw [e]; exact h.near H
    · rwa [e]
  have top : V.valuation (z r) = a := by
    apply G.top H (k := i) p.mem.2.2.2
    intro l hl lr
    rw [p.cut,Finset.mem_insert] at hl
    exact near l (hl.resolve_left lr)
  have far (s) (hs : s ∈ T) : V.valuation (z r-z s) = a := by
    rw [V.valuation.map_sub_swap,shift ((near _ hs).trans_eq dir.symm),dir]
  have low {s} (hs : s ∈ T) (l) (hl : l ∉ T) : V.valuation (force u w s l) < d^3*b := by
    by_cases m : l ∈ S
    · have m' := m
      rw [p.cut,Finset.mem_insert] at m'
      have lr := m'.resolve_right hl
      exact h.away H G (p.inside hs) m (by rw [lr,V.valuation.map_sub_swap]; exact far _ hs)
    exact (G.ext _ (p.inside hs) _ m).2.trans (h.high H)
  have lt (s) : V.valuation (force u w s s) < d^3*b := by
    rw [force,sub_self,mul_zero,map_zero]; exact H.bp.trans (h.high H)
  have f₁ := two_balance H.E.swap H.hv H.hm p.jk
    ((G.swap.bound h.iS).trans_lt (h.high H)) h.peak
    (fun l lj lk => if e : l=i then by rw [e]; exact lt _ else
      low (s:=i) (by simp [T]) l (by simp [T,e,lj,lk]))
  have f₂ := two_balance H.E.swap H.hv H.hm p.ik
    ((G.swap.bound h.jS).trans_lt (h.high H)) (h.flip H.E).peak
    (fun l li lk => if e : l=j then by rw [e]; exact lt _ else
      low (s:=j) (by simp [T]) l (by simp [T,e,li,lk]))
  have eq : V.valuation (force u w k i) = V.valuation (force u w k j) := by
    rw [force_flip H.E.swap V i k,force_flip H.E.swap V j k,f₁.second,f₂.second]
  have ik : V.valuation (w i-w k) = b :=
    (V.valuation.map_sub_le (G.swap.bound h.iS) (G.swap.bound p.mem.2.2.1)).antisymm
      (h.gap.ge.trans (triangle_gaps H.E.swap p.ik p.ij p.jk.symm
        (f₁.second.trans f₁.first.symm) eq))
  have jk : V.valuation (w j-w k) = b :=
    (V.valuation.map_sub_le (G.swap.bound h.jS) (G.swap.bound p.mem.2.2.1)).antisymm
      ((h.flip H.E).gap.ge.trans (triangle_gaps H.E.swap p.jk p.ij.symm p.ik.symm
        (f₂.second.trans f₂.first.symm) eq.symm))
  have big {s t} (e : V.valuation (force u w s t) = d^3*b)
      (v : V.valuation (w s-w t) = b) : 1 < V.valuation (u s t) := by
    by_contra! le
    rw [force,map_mul,map_pow,v] at e
    exact (h.high H).not_ge (e.symm.trans_le (mul_le_of_le_one_left zero_le
      (pow_le_one₀ zero_le le)))
  refine ⟨p,top,?_,far,?_⟩
  · intro l hl s hs
    simpa only [sub_sub_sub_cancel_right] using V.valuation.map_sub_lt (near _ hl) (near _ hs)
  · intro s hs t ht st
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs ht
    have ij := And.intro h.gap (big h.peak h.gap)
    have ik' := And.intro ik (big f₁.second ik)
    have jk' := And.intro jk (big f₂.second jk)
    rcases hs with e|e|e <;> rcases ht with f|f|f <;> rw [e,f] <;>
      first | exact (st (e.trans f.symm)).elim | assumption |
        rw [V.valuation.map_sub_swap,H.E.symm]; assumption

lemma Fan.link (F : Fan V u z w a b S i j k r) (H : Window μ c u z w V a b)
    (G : Zone V u z w a b S) :
    ∃ x ∈ ({i,j,k}:Finset I), V.valuation (u r x) = 1 ∧
       Solo V u z a r x ∧ ∀ y ∈ ({i,j,k}:Finset I), y ≠ x → V.valuation (u r y) < 1 := by
  obtain ⟨t,rt,gt⟩ := high_row H.E H.hm H.hv H.ap F.top
  have ts : t ∈ S := by_contra fun n => gt.not_gt (G.ext r F.frame.mem.2.2.2 t n).1
  rw [F.frame.cut,Finset.mem_insert] at ts
  have ht := ts.resolve_left rt.symm
  have live : 1 ≤ V.valuation (u r t) := by
    rw [force,map_mul,map_pow,F.far t ht] at gt
    by_contra! lt
    exact gt.not_gt (mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le lt (by decide)))
  have near : V.valuation (w r-w t) < b := lt_of_not_ge fun le =>
    live.not_gt (small_inv H (F.far _ ht).ge le)
  have outside (y) (hy : y ∈ ({i,j,k}:Finset I)) (yt : y ≠ t) :
      V.valuation (u r y) < 1 := by
    have h := (F.vertical t ht y hy yt.symm).1
    exact small_inv H (F.far y hy).ge ((shift (near.trans_eq h.symm)).trans h).ge
  have iso : Solo V u z a r t := by
    intro y yr yt
    by_cases s : y ∈ S
    · rw [F.frame.cut,Finset.mem_insert] at s
      have hy := s.resolve_left yr
      rw [force,map_mul,map_pow,F.far y hy]
      exact mul_lt_of_lt_one_left H.ap (pow_lt_one₀ zero_le (outside _ hy yt) (by decide))
    exact (G.ext r F.frame.mem.2.2.2 y s).1
  have p := iso.error H.E H.hm H.hv H.ap rt
  have e := V.valuation.map_sub_eq_of_lt_left (p.trans_eq F.top.symm)
  rw [sub_sub_cancel,map_mul,mval H.hv H.hm,one_mul,force,map_mul,map_pow,F.far t ht,F.top] at e
  have eq : V.valuation (u r t) = 1 :=
    (pow_left_inj₀ zero_le zero_le_one (by decide : 3 ≠ 0)).mp
      (by rw [one_pow]; exact mul_right_cancel₀ H.ap.ne' (e.trans (one_mul _).symm))
  exact ⟨t,ht,eq,iso,outside⟩

end
end Six.Radial
#print axioms Six.Radial.Major.triple
#print axioms Six.Radial.Fan.link

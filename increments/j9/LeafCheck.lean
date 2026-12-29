import KCheck
namespace Six.EqualCore
open Link

variable {s : State} {b : Box}

/-- An upper test for the extra term in the mixed energy. -/
def Box.checkExtra (b : Box) (z : Q) :=
  (b.P*b.W.sq*b.H).le z.cube

lemma State.least (s : State) (i : Link) :
    s.p * s.p * s.q ≤ g s.r s.p s.q i := by
  have p := s.H.plo.le
  have q := s.H.qlo.le
  have r := s.H.rlo
  have e := s.H.phi
  have f := s.H.qhi
  have pp := mul_le_of_le_one_right p e
  have pq := mul_le_of_le_one_right (mul_nonneg p p) f
  have pr := le_mul_of_one_le_left p r
  cases i <;> simp only [g,six]
  · exact pq.trans (pp.trans (e.trans r))
  · exact pq.trans (pp.trans pr)
  · exact mul_le_mul_of_nonneg_right (pp.trans pr) q
  · exact pq.trans pp
  · exact mul_le_mul_of_nonneg_right pp q
  · exact le_rfl

lemma Fits.extra (f : Fits s b) {z : Q} (h : b.checkExtra z = true) :
    s.p*s.q/s.t ≤ z.val := by
  simp only [Box.checkExtra,Q.le_iff,Q.val_mul,Q.val_sq,Q.val_cube] at h
  have p := s.H.plo
  have q := s.H.qlo
  have t := s.H.tpos
  apply (pow_le_pow_iff_left₀ (by positivity) z.nonneg (by decide : 3 ≠ 0)).mp
  calc
    _ = (s.p * s.q^2) * (s.p * s.p * s.q / s.t^3) := by ring
    _ ≤ (s.p * s.q^2) * s.h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (s.least s.J) (pow_pos t 3).le) (by positivity)
    _ ≤ _ := (mul_le_mul (mul_le_mul f.P (pow_le_pow_left₀ q.le f.W 2)
      (sq_nonneg _) b.P.nonneg) f.H s.hp.le (mul_nonneg b.P.nonneg (sq_nonneg _))).trans h

lemma Fits.barrier (f : Fits s b) {t L : Q} (ht : s.t ≤ t.val) (hl : s.k ab ≤ L.val)
    (h : (L.cube*(b.cap+t.cube).sq).lt b.r.cube = true) : False := by
  simp only [Q.lt_iff,Q.val_mul,Q.val_cube,Q.val_sq,Q.val_add] at h
  have e := pow_le_pow_left₀ b.r.nonneg f.r 3
  have k := pow_le_pow_left₀ (s.H.kpos ab) hl 3
  have ht₃ := pow_le_pow_left₀ s.H.tpos.le ht 3
  exact h.not_ge (e.trans (s.H.klb.trans
    (mul_le_mul k (pow_le_pow_left₀ (add_nonneg s.rpos.le (pow_pos s.H.tpos 3).le)
      (add_le_add f.cap ht₃) 2) (sq_nonneg _) (pow_nonneg L.nonneg _))))

def every (f : Link → Bool) : Bool := f ab && f ac && f ad && f bc && f bd && f cd

lemma every_iff (f : Link → Bool) : every f = true ↔ ∀ i, f i = true := by
  simp only [every,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ i
    cases i <;> assumption
  · exact fun h => ⟨⟨⟨⟨⟨h _,h _⟩,h _⟩,h _⟩,h _⟩,h _⟩

lemma sum_le {x : Link → ℝ} {y : Link → Q} (h : ∀ i, x i ≤ (y i).val) :
    add6 x ≤ (add6 y).val := by
  simp only [add6,Q.val_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (h _) (h _)) (h _)) (h _)) (h _)) (h _)

inductive Leaf where
  | empty
  | safeAnchor
  | energy (x : Link → Q)
  | dualEnergy (y : Link → Q)
  | mix (d : KBound) (u v w z : Q)
  | comp (d : KBound)
  | tri (d : KBound)

def Leaf.check (J : Link) (b : Box) : Leaf → Bool
  | .empty => b.cap.lt b.r
  | .safeAnchor => b.mask J
  | .energy x => (add6 x).le goal && every (fun i => b.checkA J i (x i))
  | .dualEnergy y => (add6 y).le goal && every (fun i => b.checkB J i (y i))
  | .mix d u v w z =>
    d.check b J && b.checkA J ad u && b.checkA J bd v && b.checkA J cd w &&
    b.checkB J ab (d.y ab) && b.checkB J ac (d.y ac) && b.checkB J bc (d.y bc) &&
    b.checkExtra z && (u+v+w+d.y ab+d.y ac+d.y bc+d.c*z).le goal
  | .comp d =>
    let L := d.k cd + d.c*(b.P+b.P*b.W)
    d.check b J && d.valid b J cd && (L.cube * (b.cap+d.t.cube).sq).lt b.r.cube
  | .tri d =>
    let L := d.k ac + d.k bc + d.c*(b.P*b.W)
    d.check b J && d.valid b J ac && d.valid b J bc &&
      (L.cube * (b.cap+d.t.cube).sq).lt b.r.cube

theorem Leaf.sound (f : Fits s b) (l : Leaf) (cert : Leaf.check s.J b l = true) : False := by
  cases l <;> simp only [check,Bool.and_eq_true,every_iff] at cert
  · exact (Q.lt_iff .. |>.mp cert).not_ge (f.r.trans f.cap)
  · exact s.small.not_ge (f.mark s.J cert)
  · exact s.H.sumA.not_ge ((sum_le (fun i => f.checkA (cert.2 i))).trans
      (((Q.le_iff ..).mp cert.1).trans_eq goal_val))
  · exact s.H.sumB.not_ge ((sum_le (fun i => f.checkB (cert.2 i))).trans
      (((Q.le_iff ..).mp cert.1).trans_eq goal_val))
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc,ha⟩,hb⟩,hd⟩,he⟩,hf⟩,hg⟩,hz⟩,tot⟩ := cert
    have hC := (f.c_upper hc).2
    have pd := mul_le_mul hC (f.extra hz)
      (div_nonneg (mul_nonneg s.H.plo.le s.H.qlo.le) s.H.tpos.le) (Q.nonneg _)
    simp only [Q.le_iff,Q.val_mul,Q.val_add,goal_val] at tot
    exact s.H.sumMix.not_ge ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (f.checkA ha) (f.checkA hb)) (f.checkA hd)) (f.checkB he)) (f.checkB hf))
        (f.checkB hg)) pd).trans tot)
  · obtain ⟨⟨hc,hk⟩,hb⟩ := cert
    obtain ⟨ht,hC⟩ := f.c_upper hc
    refine f.barrier ht ?_ hb
    simp only [Q.val_mul,Q.val_add]
    have pq := mul_le_mul f.P f.W s.H.qlo.le b.P.nonneg
    exact s.H.lower₁.trans (add_le_add (f.k_upper ht hk)
      (mul_le_mul hC (add_le_add f.P pq)
        (add_nonneg s.H.plo.le (mul_nonneg s.H.plo.le s.H.qlo.le)) (Q.nonneg _)))
  · obtain ⟨⟨⟨hc,hk⟩,hl⟩,hb⟩ := cert
    obtain ⟨ht,hC⟩ := f.c_upper hc
    refine f.barrier ht ?_ hb
    simp only [Q.val_mul,Q.val_add]
    exact s.H.lower₂.trans (add_le_add (add_le_add (f.k_upper ht hk) (f.k_upper ht hl))
      (mul_le_mul hC (mul_le_mul f.P f.W s.H.qlo.le b.P.nonneg)
        (mul_nonneg s.H.plo.le s.H.qlo.le) (Q.nonneg _)))

end Six.EqualCore
#print axioms Six.EqualCore.Leaf.sound

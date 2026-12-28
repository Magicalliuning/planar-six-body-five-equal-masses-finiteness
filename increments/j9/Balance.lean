import Cover

/-! Put both sets of forces on the same valuation scale by a complex
rotation. No discrete uniformizer, rank assumption or real leading sign. -/
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}

def rescale (r : K) (x : Point) : Point := fun i => r * x i

lemma Rows.rescale (h : Rows μ u z) (r : K) : Rows μ u (Six.rescale r z) := by
  constructor
  · unfold Six.rescale
    simp_rw [mul_left_comm (m μ _) r,← Finset.mul_sum,h.1,mul_zero]
  · intro i
    unfold Six.rescale
    simp_rw [← mul_sub,mul_left_comm (m μ _ * u i _ ^ 3) r,← Finset.mul_sum,h.2]

lemma product_rescale {r : K} (hr : r ≠ 0) (z w : Point) (i j : I) :
    (rescale r z i - rescale r z j) * (rescale r⁻¹ w i - rescale r⁻¹ w j) =
    (z i - z j) * (w i - w j) := by
  unfold rescale
  rw [← mul_sub,← mul_sub,mul_mul_mul_comm,mul_inv_cancel₀ hr,one_mul]

lemma Equations.rotate (H : Equations μ c u z w) {r : K} (hr : r ≠ 0) :
    Equations μ c u (rescale r z) (rescale r⁻¹ w) := by
  refine ⟨H.symm,H.diag,?_,H.left.rescale _,H.right.rescale _,H.energy⟩
  intro i j ne
  rw [product_rescale hr,H.dist i j ne]

lemma squareRoot (k : K) : ∃ r : K, r ^ 2 = k := by
  induction k using Filter.Germ.inductionOn with
  | _ f =>
    choose r hr using fun n => IsAlgClosed.exists_pow_nat_eq (f n) (by decide : 0 < 2)
    refine ⟨seqC r, ?_⟩
    change seqC r ^ 2 = seqC f
    rw [← map_pow]
    exact congrArg seqC (funext hr)

def Peak (V : ValuationSubring K) (u : Edges) (z : Point)
    (b : V.ValueGroup) : Prop :=
  (∀ i j, V.valuation (force u z i j) ≤ b) ∧
    ∃ i j, V.valuation (force u z i j) = b

lemma have_peak (V : ValuationSubring K) (u : Edges) (z : Point) :
    ∃ s : K, Peak V u z (V.valuation s) := by
  obtain ⟨⟨i,j⟩,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun p : I × I => V.valuation (force u z p.1 p.2)) Finset.univ_nonempty
  exact ⟨force u z i j, fun k l => hi (k,l) (Finset.mem_univ _),i,j,rfl⟩

lemma Peak.coords {b} (p : Peak V u z b) (h : Rows μ u z) (hV : underC V) (i : I) :
    V.valuation (z i) ≤ b := by
  rw [← h.2 i]
  apply V.valuation.map_sum_le
  intro j _
  rw [mul_assoc,map_mul]
  exact (mul_le_of_le_one_left zero_le
    ((V.valuation_le_one_iff _).mpr (hV (mass μ j)))).trans (p.1 i j)

lemma Peak.scale {b} (p : Peak V u z b) (r : K) :
    Peak V u (rescale r z) (V.valuation r * b) := by
  have e (i j : I) :
      V.valuation (force u (rescale r z) i j) = V.valuation r * V.valuation (force u z i j) := by
    unfold force rescale
    rw [← mul_sub,mul_left_comm,map_mul]
  obtain ⟨i,j,h⟩ := p.2
  refine ⟨fun k l => ?_,i,j,?_⟩
  · rw [e]
    exact mul_le_mul_of_nonneg_left (p.1 k l) zero_le
  · rw [e,h]

lemma big_product (H : Equations μ c u z w) (hV : underC V)
    (hb : Bad V (sep z w)) {b d} (p : Peak V u z b) (q : Peak V u w d) : 1 < b * d := by
  obtain ⟨e,he⟩ := hb.2
  by_contra! h
  apply he
  rw [← V.valuation_le_one_iff,seven,map_prod]
  refine Finset.prod_le_one (fun _ _ => zero_le) ?_
  intro f _
  rw [sep,map_mul]
  exact (mul_le_mul (V.valuation.map_sub_le (p.coords H.left hV _) (p.coords H.left hV _))
    (V.valuation.map_sub_le (q.coords H.right hV _) (q.coords H.right hV _))
      zero_le zero_le).trans h

lemma same_scale (H : Equations μ c u z w) (hV : underC V)
    (hb : Bad V (sep z w)) :
    ∃ (Z W : Point) (b : V.ValueGroup), Equations μ c u Z W ∧ sep Z W = sep z w ∧
      1 < b ∧ Peak V u Z b ∧ Peak V u W b := by
  obtain ⟨s,p⟩ := have_peak V u z
  obtain ⟨t,q⟩ := have_peak V u w
  have big := big_product H hV hb p q
  have sn : s ≠ 0 := by intro e; simp [e] at big
  have tn : t ≠ 0 := by intro e; simp [e] at big
  obtain ⟨r,hr⟩ := squareRoot (t / s)
  have rn : r ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact div_ne_zero tn sn hr.symm
  have eq : r * s = r⁻¹ * t := by
    apply mul_left_cancel₀ rn
    rw [← mul_assoc,← sq,hr,div_mul_cancel₀ _ sn,← mul_assoc,mul_inv_cancel₀ rn,one_mul]
  have pe := p.scale r
  have qe := q.scale r⁻¹
  rw [← map_mul,← eq,map_mul] at qe
  have dist : sep (rescale r z) (rescale r⁻¹ w) = sep z w :=
    funext fun e => product_rescale rn z w e.val.1 e.val.2
  refine ⟨_,_,_,H.rotate rn,dist,?_,pe,qe⟩
  rw [← dist] at hb
  apply (one_lt_pow_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
  rw [sq]
  exact big_product (H.rotate rn) hV hb pe qe

/-- The common hypotheses of both remaining algebraic tests. -/
structure Balanced (μ c : ℝ) (u : Edges) (z w : Point) (V : ValuationSubring K)
    (b : V.ValueGroup) : Prop where
  positive : 0 < c
  strict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3
  eqs : Equations μ c u z w
  constants : underC V
  poles : Bad V (sep z w)
  large : 1 < b
  left : Peak V u z b
  right : Peak V u w b
  exc : ¬ HasForty V u z w
  exc' : ¬ HasForty V u w z

lemma balance (hm : 0 < μ) (hc : 0 < c) (hs : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (H : Equations μ c u z w) (hV : underC V) (hb : Bad V (sep z w)) :
    ∃ Z W b, Balanced μ c u Z W V b ∧ sep Z W = sep z w := by
  obtain ⟨Z,W,b,E,hd,hb',p,q⟩ := same_scale H hV hb
  exact ⟨Z,W,b,⟨hc,hs,E,hV,hd.symm ▸ hb,hb',p,q,not_forty hm E hV,
    not_forty hm E.swap hV⟩,hd⟩

/-- A scalar Δ with infinitely many physical values yields a strict pole,
including after the change of gauge. -/
theorem growing_delta (hm : 0 < μ) (hd : (delta '' shapes μ).Infinite) :
    ∃ c u z w V b, Balanced μ c u z w V b ∧ delta (sep z w) ∉ V := by
  obtain ⟨f,hf,V,hV,hx⟩ := infinite_place hd
  choose d hD hd' using hf
  choose q hq he using hD
  let F := fun n => potential μ (squaredDistanceVector (q n))
  obtain ⟨z,hz⟩ := finite_constantR (energy_finite hm) (f := F)
    (fun n => ⟨_, ⟨q n,hq n,rfl⟩, rfl⟩)
  obtain ⟨n,hn⟩ := (seqC_const_iff (f := fun n => (F n : ℂ)) |>.mp hz).exists
  have H : seqR F = constC (inertia μ (q n)) := by
    rw [hz, ← hn]
    simp only [F, virial (hq n).2.2, one_mul]
  have eqs := produce_equations hq _ H
  have E : sep (lifts q Complex.I) (lifts q (-Complex.I)) = lifted d := by
    funext e
    rw [sep, lift_sep, lifted]
    congr 1
    funext n
    rw [he n]
    rfl
  have out : delta (sep (lifts q Complex.I) (lifts q (-Complex.I))) ∉ V := by
    rw [E,delta,prod_lift,show (fun n => ∏ i, d n i) = f from funext hd']
    exact hx
  obtain ⟨Z,W,b,hbal,heq⟩ := balance hm (inertia_pos hm (hq n).1) (energy_cube hm (hq n))
    eqs hV (delta_bad out)
  exact ⟨_,_,_,_,_,_,hbal,by rw [heq]; exact out⟩

/-- This dichotomy is necessary, not stated as a converse for abstract
complex solutions. The two cases use possibly different valuations. -/
theorem split_poles (hm : 0 < μ) (h : (distanceSet μ).Infinite) :
    ∃ c u z w V b, Balanced μ c u z w V b ∧
      (delta (sep z w) ∉ V ∨
        (∃ t : ℝ, 0 < t ∧ delta (sep z w) = constC t ∧ ¬ Covered V z w u)) := by
  classical
  by_cases hd : (delta '' shapes μ).Finite
  · obtain ⟨c,u,z,w,V,t,hc,hl,H,hV,hb,tp,et,_⟩ := fixed_product_branch hm hd h
    obtain ⟨Z,W,b,B,eq⟩ := balance hm hc hl H hV hb
    have fixed : delta (sep Z W) = constC t := by rw [eq,et]
    refine ⟨_,_,_,_,_,_,B,.inr ⟨t,tp,fixed,?_⟩⟩
    intro g
    apply covered_delta_pole hm B.eqs hV B.poles g
    rw [fixed]
    exact hV _
  · obtain ⟨c,u,z,w,V,b,B,hp⟩ := growing_delta hm hd
    exact ⟨c,u,z,w,V,b,B,.inl hp⟩

theorem two_tests
    (bounded : ∀ μ : ℝ, 0 < μ → ∀ c u z w V b, Balanced μ c u z w V b → delta (sep z w) ∈ V)
    (cover : ∀ μ : ℝ, 0 < μ → ∀ c u z w V b, Balanced μ c u z w V b →
      ∀ t : ℝ, 0 < t → delta (sep z w) = constC t → Covered V z w u) :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  intro μ hm
  by_contra h
  obtain ⟨c,u,z,w,V,b,B,hp|⟨t,ht,eq,hg⟩⟩ := split_poles hm h
  · exact hp (bounded μ hm c u z w V b B)
  · exact hg (cover μ hm c u z w V b B t ht eq)

end
end Six
#print axioms Six.same_scale
#print axioms Six.split_poles
#print axioms Six.two_tests

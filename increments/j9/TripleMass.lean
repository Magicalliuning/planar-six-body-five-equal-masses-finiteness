import OuterPair
/-! Residue-level mass restriction for any three-label triple whose three
inverse distances share a scale d, whose z-gaps share a scale a, and
whose pairwise internal forces cancel below d^3 * a at two vertices. -/
namespace Six.Radial
open Cut Angle Center Midpoint
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {i j k : I} {a d : V.ValueGroup}

lemma triple_mass_rule (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (ap : 0 < a) (dp : 0 < d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (uij : V.valuation (u i j) = d) (uik : V.valuation (u i k) = d)
    (ujk : V.valuation (u j k) = d)
    (zij : V.valuation (z i - z j) = a) (zik : V.valuation (z i - z k) = a)
    (zjk : V.valuation (z j - z k) = a)
    (scalar : V.valuation ((realK (mass μ i) + realK (mass μ j)) * frac z i j k -
      realK (mass μ j)) < 1)
    (fi : V.valuation (m μ j * force u z i j + m μ k * force u z i k) < d ^ 3 * a)
    (fj : V.valuation (m μ i * force u z j i + m μ k * force u z j k) < d ^ 3 * a) :
    mass μ i = 1 ∧ mass μ j = 1 ∧ mass μ k = 1 / 4 ∧ μ = 1 / 4 ∧ k = 5 := by
  let x := ratioU u i j k
  let y := ratioU u j i k
  let p := frac z i j k
  let q := frac w i j k
  have zn : z i - z j ≠ 0 := V.valuation.pos_iff.mp (ap.trans_eq zij.symm)
  have wn : w i - w j ≠ 0 := V.valuation.pos_iff.mp (Cancellation.gap_pos E.swap V ij)
  have px : V.valuation x = 1 := by
    rw [show x = u i k / u i j from rfl, V.valuation.map_div, uik, uij, div_self dp.ne']
  have py : V.valuation y = 1 := by
    rw [show y = u j k / u j i from rfl, V.valuation.map_div, ujk, E.symm j i, uij, div_self dp.ne']
  have pp : V.valuation p = 1 := by
    rw [show p = (z i - z k) / (z i - z j) from rfl, V.valuation.map_div, zik, zij, div_self ap.ne']
  have pcomp : frac z j i k = 1 - p := frac_compl zn k
  have qcomp : frac w j i k = 1 - q := frac_compl wn k
  have pp' : V.valuation (1 - p) = 1 := by
    rw [← pcomp, frac, V.valuation.map_div, zjk, (V.valuation.map_sub_swap ..).trans zij,
      div_self ap.ne']
  have met1 : x ^ 2 * (p * q) = 1 := frac_metric E ij ik
  have met2 : y ^ 2 * ((1 - p) * (1 - q)) = 1 := by
    rw [← pcomp, ← qcomp]
    exact frac_metric E ij.symm jk
  have pq : V.valuation q = 1 := by
    have e := congrArg V.valuation met1
    rw [map_mul, map_pow, px, one_pow, one_mul, map_mul, pp, one_mul, map_one] at e
    exact e
  have pq' : V.valuation (1 - q) = 1 := by
    have e := congrArg V.valuation met2
    rw [map_mul, map_pow, py, one_pow, one_mul, map_mul, pp', one_mul, map_one] at e
    exact e
  have da : 0 < d ^ 3 * a := mul_pos (pow_pos dp 3) ap
  have first : V.valuation (realK (mass μ j) + realK (mass μ k) * x ^ 3 * p) < 1 := by
    rw [factored E ij k, map_mul, force, map_mul, map_pow, uij, zij] at fi
    exact lt_of_mul_lt_mul_right (fi.trans_eq (one_mul _).symm) da.le
  have second : V.valuation (realK (mass μ i) + realK (mass μ k) * y ^ 3 * (1 - p)) < 1 := by
    rw [factored E ij.symm k, pcomp, map_mul, force, map_mul, map_pow, E.symm j i, uij,
      (V.valuation.map_sub_swap ..).trans zij] at fj
    exact lt_of_mul_lt_mul_right (fj.trans_eq (one_mul _).symm) da.le
  have work : V.valuation (realK (mass μ i) * realK (mass μ j) +
      realK (mass μ k) * (realK (mass μ i) * x + realK (mass μ j) * y)) < 1 := by
    have eq : realK (mass μ i) * realK (mass μ j) +
        realK (mass μ k) * (realK (mass μ i) * x + realK (mass μ j) * y) =
        realK (mass μ i) * (q * (realK (mass μ j) + realK (mass μ k) * x ^ 3 * p)) +
        realK (mass μ j) * ((1 - q) * (realK (mass μ i) + realK (mass μ k) * y ^ 3 * (1 - p))) := by
      linear_combination -realK (mass μ i) * realK (mass μ k) * x * met1 -
        realK (mass μ j) * realK (mass μ k) * y * met2
    rw [eq]
    refine V.valuation.map_add_lt ?_ ?_
    · rw [map_mul, map_mul, pq, one_mul]
      exact scale_small hv (mass μ i) first
    · rw [map_mul, map_mul, pq', one_mul]
      exact scale_small hv (mass μ j) second
  have Hx : V.valuation (realK (mass μ k) * x ^ 3 + (realK (mass μ i) + realK (mass μ j))) < 1 := by
    have eq := V.valuation.map_add_lt first scalar
    rw [show realK (mass μ j) + realK (mass μ k) * x ^ 3 * p +
        ((realK (mass μ i) + realK (mass μ j)) * p - realK (mass μ j)) =
        p * (realK (mass μ k) * x ^ 3 + (realK (mass μ i) + realK (mass μ j))) by ring,
      map_mul, pp, one_mul] at eq
    exact eq
  have Hy : V.valuation (realK (mass μ k) * y ^ 3 + (realK (mass μ i) + realK (mass μ j))) < 1 := by
    have eq := V.valuation.map_sub_lt second scalar
    rw [show realK (mass μ i) + realK (mass μ k) * y ^ 3 * (1 - p) -
        ((realK (mass μ i) + realK (mass μ j)) * p - realK (mass μ j)) =
        (1 - p) * (realK (mass μ k) * y ^ 3 + (realK (mass μ i) + realK (mass μ j))) by ring,
      map_mul, pp', one_mul] at eq
    exact eq
  obtain ⟨X, xl, xc⟩ := cube_rep hv (mass_pos hm k) Hx
  obtain ⟨Y, yl, yc⟩ := cube_rep hv (mass_pos hm k) Hy
  have A := Lead.exact_value V (mass μ i : ℂ)
  have B := Lead.exact_value V (mass μ j : ℂ)
  have C := Lead.exact_value V (mass μ k : ℂ)
  have sum := (A.mul B hv).add (C.mul ((A.mul xl hv).add (B.mul yl hv)) hv)
  have eq := sum.unique (Lead.zero work) hv
  obtain ⟨meq, _⟩ := mass_rule (mass_pos hm i) (mass_pos hm j) (mass_pos hm k) xc yc eq
  by_cases hi : i = 5
  · have t := mass_gap (mass_pos hm i)
    rw [ordinary μ (show j ≠ 5 from fun f => ij (hi.trans f.symm)),
      ordinary μ (show k ≠ 5 from fun f => ik (hi.trans f.symm)), mul_one, one_pow, one_mul] at meq
    exact (t.ne meq).elim
  by_cases hj : j = 5
  · have t := mass_gap (mass_pos hm j)
    rw [ordinary μ hi, ordinary μ (show k ≠ 5 from fun f => jk (hj.trans f.symm)),
      one_mul, one_pow, one_mul, add_comm] at meq
    exact (t.ne meq).elim
  rw [ordinary μ hi, ordinary μ hj] at meq
  have mk : mass μ k = 1 / 4 := by nlinarith only [mass_pos hm k, meq]
  have hk5 : k = 5 := by
    by_contra h5
    rw [ordinary μ h5] at mk
    norm_num at mk
  have hμ : μ = 1 / 4 := by rwa [hk5, Disk.last_mass] at mk
  exact ⟨ordinary μ hi, ordinary μ hj, mk, hμ, hk5⟩

lemma triple_scalar_small (hm : 0 < μ) (hv : underC V) (ap : 0 < a)
    (zij : V.valuation (z i - z j) = a) (zk : V.valuation (z k) < a)
    (pair : V.valuation (m μ i * z i + m μ j * z j) < a) :
    V.valuation ((realK (mass μ i) + realK (mass μ j)) * frac z i j k -
      realK (mass μ j)) < 1 := by
  have sm : V.valuation ((m μ i + m μ j) * z k) < a := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le
      (V.valuation.map_add_le (mval hv hm _).le (mval hv hm _).le)).trans_lt zk
  have nz : z i - z j ≠ 0 := V.valuation.pos_iff.mp (ap.trans_eq zij.symm)
  rw [real_mass, real_mass, frac,
    show (m μ i + m μ j) * ((z i - z k) / (z i - z j)) - m μ j =
      ((m μ i * z i + m μ j * z j) - (m μ i + m μ j) * z k) / (z i - z j) by field_simp; ring,
    V.valuation.map_div, zij, div_lt_one₀ ap]
  exact V.valuation.map_sub_lt pair sm

lemma triple_force_cancel (E : Equations μ c u z w) (hm : 0 < μ) (hv : underC V)
    (ap : 0 < a) (dp : 0 < d) (_ij : i ≠ j) (_ik : i ≠ k) (jk : j ≠ k)
    (zi : V.valuation (z i) < d ^ 3 * a)
    (out : ∀ t, t ≠ i → t ≠ j → t ≠ k → V.valuation (force u z i t) < d ^ 3 * a) :
    V.valuation (m μ j * force u z i j + m μ k * force u z i k) < d ^ 3 * a := by
  have h := two_error E hm hv (mul_pos (pow_pos dp 3) ap) jk
    (fun t tj tk => by
      by_cases ti : t = i
      · rw [ti, force, sub_self, mul_zero, map_zero]; exact mul_pos (pow_pos dp 3) ap
      · exact out t ti tj tk)
  have eq : m μ j * force u z i j + m μ k * force u z i k =
      z i - (z i - (m μ j * force u z i j + m μ k * force u z i k)) := by ring
  rw [eq]
  exact V.valuation.map_sub_lt zi h

lemma outer_triple_mass {b : V.ValueGroup} (H : Window μ c u z w V a b) (G : Global V z a)
    {e₁ e₂ g : I} (pair : (box V z w a b)ᶜ = {e₁, e₂}) (ne : e₁ ≠ e₂)
    (hg : g ∈ box V z w a b)
    (ueg : 1 < V.valuation (u e₁ g))
    (ue12 : V.valuation (u e₁ e₂) = V.valuation (u e₁ g))
    (ue2g : V.valuation (u e₂ g) = V.valuation (u e₁ g))
    (other : ∀ t, t ≠ e₁ → t ≠ e₂ → t ≠ g →
      V.valuation (force u w e₁ t) < V.valuation (u e₁ g) ^ 3 * V.valuation (w e₁) ∧
      V.valuation (force u w e₂ t) < V.valuation (u e₁ g) ^ 3 * V.valuation (w e₁)) :
    mass μ e₁ = 1 ∧ mass μ e₂ = 1 ∧ mass μ g = 1 / 4 ∧ μ = 1 / 4 ∧ g = 5 := by
  obtain ⟨weq, gt₁, wgap, _, _⟩ := outer_balance H G pair ne
  let B := V.valuation (w e₁)
  let D := V.valuation (u e₁ g)
  have Bpos : 0 < B := H.bp.trans gt₁
  have Dpos : 0 < D := zero_lt_one.trans ueg
  have out₁ : e₁ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have out₂ : e₂ ∉ box V z w a b := Finset.mem_compl.mp (by rw [pair]; simp)
  have e₁g : e₁ ≠ g := fun h => out₁ (h ▸ hg)
  have e₂g : e₂ ≠ g := fun h => out₂ (h ▸ hg)
  have wg : V.valuation (w g) ≤ b := (box_mem.mp hg).2
  have g₁g : V.valuation (w e₁ - w g) = B := V.valuation.map_sub_eq_of_lt_left (wg.trans_lt gt₁)
  have g₂g : V.valuation (w e₂ - w g) = B :=
    (V.valuation.map_sub_eq_of_lt_left (wg.trans_lt (gt₁.trans_eq weq))).trans weq.symm
  have big : B < D ^ 3 * B := lt_mul_of_one_lt_left Bpos (one_lt_pow₀ ueg (by decide))
  have wpair : V.valuation (m μ e₁ * w e₁ + m μ e₂ * w e₂) < B := by
    have e := Finset.sum_add_sum_compl (box V z w a b) (fun s => m μ s * w s)
    rw [pair, Finset.sum_pair ne, H.E.right.1] at e
    rw [eq_neg_of_add_eq_zero_right e, V.valuation.map_neg]
    refine (V.valuation.map_sum_le fun s hs => ?_).trans_lt gt₁
    rw [map_mul, mval H.hv H.hm, one_mul]
    exact (box_mem.mp hs).2
  exact triple_mass_rule H.E.swap H.hm H.hv Bpos Dpos ne e₁g e₂g ue12 rfl ue2g wgap g₁g g₂g
    (triple_scalar_small H.hm H.hv Bpos wgap (wg.trans_lt gt₁) wpair)
    (triple_force_cancel H.E.swap H.hm H.hv Bpos Dpos ne e₁g e₂g big
      fun t t1 t2 tg => (other t t1 t2 tg).1)
    (triple_force_cancel H.E.swap H.hm H.hv Bpos Dpos ne.symm e₂g e₁g (weq.symm.trans_lt big)
      fun t t2 t1 tg => (other t t1 t2 tg).2)

end
end Six.Radial
#print axioms Six.Radial.triple_mass_rule
#print axioms Six.Radial.outer_triple_mass

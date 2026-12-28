import TriangleMass

/-! An isolated double triangle as in Chang–Chen diagram 7.
Only two of its three vertices have to be free of additional leading
forces. This proof is valid for arbitrary rank, including collinear data. -/
namespace Six.Triangle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {V : ValuationSubring K} {μ c : ℝ} {u : Edges} {z w : Point}
  {i j k : I} {b : V.ValueGroup}

structure Two (V : ValuationSubring K) (b : V.ValueGroup) (u : Edges) (x : Point)
    (i j k : I) : Prop where
  small : V.valuation (x i) < b
  first : V.valuation (force u x i j) = b
  second : V.valuation (force u x i k) = b
  outside : ∀ l, l ≠ j → l ≠ k → V.valuation (force u x i l) < b

lemma initial (hV : underC V) (p : 0 < b) (h : Rows μ u z)
    (g : Two V b u z i j k) (ne : j ≠ k) (mj : mass μ j = 1) :
    V.valuation (force u z i j + m μ k * force u z i k) < b := by
  let f := fun l => m μ l * force u z i l
  let S := (Finset.univ.erase j).erase k
  have sm : V.valuation (∑ l ∈ S, f l) < b := by
    apply smallSum p
    intro l hl
    obtain ⟨lk,hj⟩ := Finset.mem_erase.mp hl
    unfold f
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
      ((V.valuation_le_one_iff _).mpr (hV (mass μ l)))) (g.outside l (Finset.mem_erase.mp hj).1 lk)
  have row : (∑ l, f l) = z i := by
    simpa only [f,force,mul_assoc] using h.2 i
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ j),
    ← Finset.sum_erase_add _ f (show k ∈ Finset.univ.erase j by simp [ne.symm])] at row
  have e : force u z i j + m μ k * force u z i k = z i - ∑ l ∈ S, f l := by
    rw [← row]
    change _ = (∑ l ∈ S, f l) + f k + f j - _
    have e1 : f j = force u z i j := by simp [f,m,mj]
    rw [e1,show f k = m μ k * force u z i k from rfl]
    ring
  rw [e]
  exact V.valuation.map_sub_lt g.small sm

lemma product (h : Equations μ c u z w) (ne : i ≠ j) :
    force u z i j * force u w i j = u i j ^ 4 := by
  unfold force
  linear_combination u i j ^ 4 * h.dist i j ne

lemma powers (h : Equations μ c u z w) (ne : i ≠ j)
    (hz : V.valuation (force u z i j) = b) (hw : V.valuation (force u w i j) = b) :
    V.valuation (u i j) ^ 4 = b * b := by
  rw [← map_pow,← product h ne,map_mul,hz,hw]

lemma leading (h : Equations μ c u z w) (hV : underC V) (hm : 0 < μ) (p : 0 < b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (mj : mass μ j = 1)
    (gz : Two V b u z i j k) (gw : Two V b u w i j k) :
    V.valuation (u i j ^ 4 - m μ k ^ 2 * u i k ^ 4) < b * b := by
  have e : u i j ^ 4 - m μ k ^ 2 * u i k ^ 4 =
      (force u z i j + m μ k * force u z i k) * force u w i j -
      (m μ k * force u z i k) * (force u w i j + m μ k * force u w i k) := by
    rw [← product h ij,← product h ik]
    ring
  have hv : V.valuation (m μ k) = 1 :=
    const_unit hV _ (Complex.ofReal_ne_zero.mpr (mass_pos hm k).ne')
  rw [e]
  apply V.valuation.map_sub_lt
  · rw [map_mul,gw.first]
    exact mul_lt_mul_of_pos_right (initial hV p h.left gz jk mj) p
  · rw [map_mul,map_mul,hv,one_mul,gz.second]
    exact mul_lt_mul_of_pos_left (initial hV p h.right gw jk mj) p

lemma mass_test (h : Equations μ c u z w) (hV : underC V) (hm : 0 < μ) (p : 0 < b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (mi : mass μ i = 1) (mj : mass μ j = 1)
    (gz : Two V b u z i j k) (gw : Two V b u w i j k)
    (fz : Two V b u z j i k) (fw : Two V b u w j i k) :
    mass μ k = 1/4 := by
  have L : Laws (m μ) z w u := cut_laws h (Equiv.refl _)
  have eA := powers h ij gz.first gw.first
  have eB := powers h ik gz.second gw.second
  have eC := powers h jk fz.second fw.second
  have ha : 0 < V.valuation (u i j) := pos_of_ne_zero (by
    intro e; rw [e,zero_pow (by decide : 4 ≠ 0)] at eA; exact (mul_pos p p).ne eA)
  have hb := (pow_left_inj₀ zero_le zero_le (by decide : 4 ≠ 0)).mp (eB.trans eA.symm)
  have hc := (pow_left_inj₀ zero_le zero_le (by decide : 4 ≠ 0)).mp (eC.trans eA.symm)
  apply residual_test hV (mass_pos hm k) ha hb.le hc.le
  · have e : u i j + m μ k * u i k + m μ k * u j k =
        (force u z i j + m μ k * force u z i k) * (w i - w k) +
        (force u z j i + m μ k * force u z j k) * (w j - w k) := by
      rw [L.flip j i]
      linear_combination -L.work i j ij - m μ k * L.work i k ik - m μ k * L.work j k jk
    change V.valuation (u i j + m μ k * u i k + m μ k * u j k) < _
    rw [e]
    apply V.valuation.map_add_lt
    · have ht := congrArg V.valuation (L.work i k ik)
      rw [map_mul,gz.second,hb] at ht
      have hp : 0 < V.valuation (w i - w k) := pos_of_ne_zero (by
        intro e; rw [e,mul_zero] at ht; exact ha.ne ht)
      rw [map_mul]
      exact (mul_lt_mul_of_pos_right (initial hV p h.left gz jk mj) hp).trans_eq ht
    · have ht := congrArg V.valuation (L.work j k jk)
      rw [map_mul,fz.second,hc] at ht
      have hp : 0 < V.valuation (w j - w k) := pos_of_ne_zero (by
        intro e; rw [e,mul_zero] at ht; exact ha.ne ht)
      rw [map_mul]
      exact (mul_lt_mul_of_pos_right (initial hV p h.left fz ik mi) hp).trans_eq ht
  · rw [eA]
    exact leading h hV hm p ij ik jk mj gz gw
  · have H := leading h hV hm p ij.symm jk ik mi fz fw
    rw [h.symm j i] at H
    rw [eA]
    exact H

/-- No assumptions on the other three vertices except through the forces
incident to this triple. The labels i,j,k may be in any order. -/
def Island (V : ValuationSubring K) (b : V.ValueGroup) (u : Edges) (z w : Point)
    (i j k : I) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  Two V b u z i j k ∧ Two V b u w i j k ∧
  Two V b u z j i k ∧ Two V b u w j i k ∧
  Two V b u z k i j ∧ Two V b u w k i j

lemma Two.flip {x : Point} (g : Two V b u x i j k) : Two V b u x i k j :=
  ⟨g.small, g.second, g.first,fun l lk lj => g.outside l lj lk⟩

theorem island_mass (h : Equations μ c u z w) (hV : underC V) (hm : 0 < μ) (p : 0 < b)
    (G : Island V b u z w i j k) : μ = 1/4 ∧ (i = 5 ∨ j = 5 ∨ k = 5) := by
  obtain ⟨ij,ik,jk,iz,iw,jz,jw,kz,kw⟩ := G
  have unit (l : I) (ne : l ≠ 5) : mass μ l = 1 := by
    exact if_pos ((by decide : ∀ a : Fin 6, a ≠ 5 → a.val < 5) l ne)
  have fifth : mass μ 5 = μ := by simp [mass]
  by_cases ei : i = 5
  · subst i
    have t := mass_test h hV hm p jk ij.symm ik.symm (unit j ij.symm) (unit k ik.symm)
      jz.flip jw.flip kz.flip kw.flip
    exact ⟨fifth.symm.trans t,.inl rfl⟩
  by_cases ej : j = 5
  · subst j
    have t := mass_test h hV hm p ik ij jk.symm (unit i ei) (unit k jk.symm)
      iz.flip iw.flip kz kw
    exact ⟨fifth.symm.trans t,.inr (.inl rfl)⟩
  have t := mass_test h hV hm p ij ik jk (unit i ei) (unit j ej) iz iw jz jw
  by_cases ek : k = 5
  · subst k; exact ⟨fifth.symm.trans t,.inr (.inr rfl)⟩
  rw [unit k ek] at t
  norm_num at t

theorem split_with_triangle (hm : 0 < μ) (h : (distanceSet μ).Infinite) :
    ∃ c u z w V b, Balanced μ c u z w V b ∧
      (∀ i j k, Island V b u z w i j k → μ = 1/4 ∧ (i = 5 ∨ j = 5 ∨ k = 5)) ∧
      (delta (sep z w) ∉ V ∨
        (∃ t : ℝ, 0 < t ∧ delta (sep z w) = constC t ∧ ¬ Covered V z w u)) := by
  obtain ⟨c,u,z,w,V,b,B,hp⟩ := split_poles hm h
  exact ⟨c,u,z,w,V,b,B,fun _ _ _ => island_mass B.eqs B.constants hm
    (zero_lt_one.trans B.large),hp⟩

end
end Six.Triangle
#print axioms Six.Triangle.mass_test
#print axioms Six.Triangle.island_mass
#print axioms Six.Triangle.split_with_triangle

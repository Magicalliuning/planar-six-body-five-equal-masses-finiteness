import BinaryPlaces
import NoCrowding
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

def Edge (z : Point) (i j : I) : Prop :=
  ∃ V : ValuationSubring K, underC V ∧ Binary V z i j

variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {i j k : I}

lemma Edge.symm (e : Edge z i j) : Edge z j i := by
  obtain ⟨v,hv,B⟩ := e
  exact ⟨v,hv,B.symm⟩

lemma Edge.ne (e : Edge z i j) : i ≠ j := by
  obtain ⟨_,_,B⟩ := e
  exact B.distinct

def partnerRadius (m a : ℝ) := a^6 / (m+a)^4

lemma partner_strict {m a b : ℝ} (mp : 0 < m) (ap : 0 < a) (lt : a < b) :
    partnerRadius m a < partnerRadius m b := by
  have bp := ap.trans lt
  unfold partnerRadius
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : a*(m+b) < b*(m+a) := by linarith only [mul_lt_mul_of_pos_left lt mp]
  have t := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0))
    (pow_pos ap 2)
  have v := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt ap.le (by decide : 2 ≠ 0))
    (pow_pos (show 0 < b*(m+a) by positivity) 4)
  linarith only [t,v]

lemma Edge.radius (e : Edge z i j) (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (r : radii q z w) (off : ∀ t, q t ≠ 0) :
    ‖q i‖ ^ 6 = partnerRadius (mass μ i) (mass μ j) := by
  obtain ⟨V,hv,B⟩ := e
  have h := B.radius hm F r off hv
  unfold partnerRadius
  have s := add_pos (mass_pos hm i) (mass_pos hm j)
  rw [eq_div_iff (pow_pos s 4).ne',mul_comm]
  rwa [← pow_mul] at h

lemma Edge.same_mass (ej : Edge z i j) (ek : Edge z i k) (hm : 0 < μ)
    (F : FamilyPoint μ q z w u) (r : radii q z w) (off : ∀ t, q t ≠ 0) :
    mass μ j = mass μ k := by
  have e := (ej.radius hm F r off).symm.trans (ek.radius hm F r off)
  exact le_antisymm
    (le_of_not_gt (fun h => (partner_strict (mass_pos hm i) (mass_pos hm k) h).ne e.symm))
    (le_of_not_gt (fun h => (partner_strict (mass_pos hm i) (mass_pos hm j) h).ne e))

lemma Edge.tiny (ej : Edge z i j) (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (r : radii q z w) (off : ∀ t, q t ≠ 0) (mi : mass μ i = 1) (mj : mass μ j ≤ 1) :
    ‖q i‖ ≤ 63/100 := by
  have h := ej.radius hm F r off
  rw [mi] at h
  have le : partnerRadius 1 (mass μ j) ≤ partnerRadius 1 1 := by
    rcases mj.eq_or_lt with e|e
    · rw [e]
    exact (partner_strict one_pos (mass_pos hm j) e).le
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 6 ≠ 0)).mp
  exact (h.trans_le le).trans (by norm_num [partnerRadius])

def crowded (q : Config) : Finset I :=
  Finset.univ.filter fun i => i ≠ 5 ∧ ‖q i‖ ≤ 63/100

theorem crowded_card (hm : 0 < μ) (h : UnitForce μ q) : (crowded q).card ≤ 3 :=
  Disk.small_card hm h (by simp [crowded]) fun _ hi => (Finset.mem_filter.mp hi).2.2

lemma ordinary (μ : ℝ) {i : I} (h : i ≠ 5) : mass μ i = 1 :=
  if_pos ((by decide : ∀ i : Fin 6, i ≠ 5 → i.val < 5) i h)

lemma Edge.crowded (e : Edge z i j) (hm : 0 < μ) (F : FamilyPoint μ q z w u)
    (r : radii q z w) (off : ∀ t, q t ≠ 0) (ni : i ≠ 5) (nj : j ≠ 5 ∨ μ ≤ 1) :
    i ∈ Angle.crowded q := by
  have le : mass μ j ≤ 1 := by
    rcases nj with ne|ht
    · rw [ordinary μ ne]
    by_cases eq : j = 5
    · rwa [eq,Disk.last_mass]
    · rw [ordinary μ eq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni,e.tiny hm F r off (ordinary μ ni) le⟩

end
end Six.Angle
#print axioms Six.Angle.Edge.same_mass
#print axioms Six.Angle.crowded_card

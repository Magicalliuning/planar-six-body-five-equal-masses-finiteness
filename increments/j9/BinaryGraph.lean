import ThreeFactors
/-! Across all places, two edges with a common endpoint force a star
centered at the exceptional mass, with at least four leaves. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges} {i j k l : I}

lemma Setting.fourth (s : Setting μ q z w u) (ij : Edge z i j)
    (ik : Edge z i k) (jk : j ≠ k) :
    ∃ t, t ≠ i ∧ t ≠ j ∧ t ≠ k ∧ (Edge z i t ∨ Edge z j t ∨ Edge z k t) := by
  have nz : product3 μ z w i j i k j k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (s.nonzero ik ij.ne.symm jk) (s.nonzero ij ik.ne.symm jk.symm))
      (s.nonzero ij.symm jk.symm ik.ne.symm)
  obtain ⟨v,hv,nij,nik,njk,sep⟩ := s.escape ij nz
  have out : (∃ a, Binary v z i a) ∨ (∃ a, Binary v z j a) ∨ ∃ a, Binary v z k a := by
    rcases sep with e|e|e
    · exact (s.split hv e).imp_right Or.inl
    · exact (s.split hv e).imp_right Or.inr
    · exact .inr (s.split hv e)
  rcases out with ⟨a,B⟩|⟨a,B⟩|⟨a,B⟩
  · exact ⟨a,B.distinct.symm,fun e => nij (e ▸ B),fun e => nik (e ▸ B),.inl ⟨v,hv,B⟩⟩
  · exact ⟨a,fun e => nij (e ▸ B.symm),B.distinct.symm,fun e => njk (e ▸ B),
      .inr (.inl ⟨v,hv,B⟩)⟩
  · exact ⟨a,fun e => nik (e ▸ B.symm),fun e => njk (e ▸ B.symm),
      B.distinct.symm,.inr (.inr ⟨v,hv,B⟩)⟩

lemma not_four {T : Finset I} (le : T.card ≤ 3)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) : False :=
  (three_cover le hi hj hk ij ik.symm jk.symm hl).elim li (fun e => e.elim lj lk)

lemma Setting.equal_matching (s : Setting 1 q z w u)
    (ij : Edge z i j) (ik : Edge z i k) : j = k := by
  by_contra jk
  obtain ⟨t,ti,tj,tk,e⟩ := s.fourth ij ik jk
  have mem {a b} (h : Edge z a b) : a ∈ allTiny q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.tiny s.hm s.F s.rad s.off
      (mass_uniform _) (mass_uniform _).le⟩
  have mt : t ∈ allTiny q := e.elim (fun u => mem u.symm)
    (fun e => e.elim (fun u => mem u.symm) (fun u => mem u.symm))
  exact not_four (allTiny_card s.F.physical) (mem ij) (mem ij.symm) (mem ik.symm)
    mt ij.ne ik.ne jk ti tj tk

lemma Setting.light_matching (s : Setting μ q z w u)
    (ij : Edge z i j) (ik : Edge z i k) (ni : i ≠ 5) (nj : j ≠ 5) : j = k := by
  by_cases eq : μ = 1
  · subst μ; exact s.equal_matching ij ik
  have light {a b c} (ab : Edge z a b) (ac : Edge z a c) (nb : b ≠ 5) : c ≠ 5 := by
    rintro rfl
    have h := ac.same_mass ab s.hm s.F s.rad s.off
    rw [Disk.last_mass,ordinary μ nb] at h
    exact eq h
  have nk := light ij ik nj
  by_contra jk
  obtain ⟨t,ti,tj,tk,e⟩ := s.fourth ij ik jk
  have mem {a b} (h : Edge z a b) (pa : a ≠ 5) (pb : b ≠ 5) : a ∈ crowded q :=
    h.crowded s.hm s.F s.rad s.off pa (.inl pb)
  have mt : t ∈ crowded q := by
    rcases e with e|e|e
    · exact mem e.symm (light ij e nj) ni
    · exact mem e.symm (light ij.symm e ni) nj
    · exact mem e.symm (light ik.symm e ni) nk
  exact not_four (crowded_card s.hm s.F.physical) (mem ij ni nj) (mem ij.symm nj ni)
    (mem ik.symm nk ni) mt ij.ne ik.ne jk ti tj tk

lemma Setting.light_leaf (s : Setting μ q z w u)
    (ij : Edge z i j) (ik : Edge z i k) (ni : i ≠ 5) : j = k := by
  by_cases nj : j = 5
  · by_cases nk : k = 5
    · exact nj.trans nk.symm
    exact (s.light_matching ik ij ni nk).symm
  exact s.light_matching ij ik ni nj

lemma Setting.extra_leaf (s : Setting μ q z w u) (j5 : Edge z 5 j)
    (k5 : Edge z 5 k) (jk : j ≠ k) (l5 : Edge z 5 l) :
    ∃ t, Edge z 5 t ∧ t ≠ j ∧ t ≠ k ∧ t ≠ l := by
  have nz : product3 μ z w 5 j 5 k 5 l ≠ 0 := by
    have n₁ := s.nonzero k5 j5.ne.symm jk
    have n₂ := s.nonzero j5 k5.ne.symm jk.symm
    by_cases e : l = j
    · subst l; exact mul_ne_zero (mul_ne_zero n₁ n₂) n₁
    exact mul_ne_zero (mul_ne_zero n₁ n₂) (s.nonzero j5 l5.ne.symm e)
  obtain ⟨v,hv,nj,nk,nl,sep⟩ := s.escape j5 nz
  have at5 {a} (ea : Edge z 5 a) (e : v.valuation (z 5) ≠ v.valuation (z a)) :
      ∃ t, Binary v z 5 t := by
    rcases s.split hv e with h|⟨t,B⟩
    · exact h
    have eq := s.light_leaf ea.symm (show Edge z a t from ⟨v,hv,B⟩) ea.ne.symm
    exact (e (eq.symm ▸ B.pair_val)).elim
  obtain ⟨t,B⟩ := sep.elim (at5 j5) (fun h => h.elim (at5 k5) (at5 l5))
  exact ⟨t,⟨v,hv,B⟩,fun e => nj (e ▸ B),fun e => nk (e ▸ B),fun e => nl (e ▸ B)⟩

def Star (z : Point) := ∃ a b c d, Edge z 5 a ∧ Edge z 5 b ∧ Edge z 5 c ∧ Edge z 5 d ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Matching (z : Point) := ∀ i j k, Edge z i j → Edge z i k → j = k

theorem Setting.graph (s : Setting μ q z w u) : Matching z ∨ (1 < μ ∧ Star z) := by
  classical
  by_cases h : Matching z
  · exact .inl h
  unfold Matching at h
  push Not at h
  obtain ⟨i,j,k,ij,ik,jk⟩ := h
  have e : i = 5 := by_contra fun ne => jk (s.light_leaf ij ik ne)
  subst i
  obtain ⟨l,el,lj,lk,_⟩ := s.extra_leaf ij ik jk ik
  obtain ⟨d,ed,dj,dk,dl⟩ := s.extra_leaf ij ik jk el
  refine .inr ⟨?_,j,k,l,d,ij,ik,el,ed,jk,lj.symm,dj.symm,lk.symm,dk.symm,dl.symm⟩
  by_contra! le
  have mem {a} (h : Edge z 5 a) : a ∈ crowded q :=
    h.symm.crowded s.hm s.F s.rad s.off h.ne.symm (.inr le)
  exact not_four (crowded_card s.hm s.F.physical) (mem ij) (mem ik) (mem el) (mem ed)
    jk lj.symm lk.symm dj dk dl

end
end Six.Angle
#print axioms Six.Angle.Setting.graph

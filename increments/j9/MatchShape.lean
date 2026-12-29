import RatioResidue

/-! The only possible nonempty matching would contain an ordinary
pair and a pair containing the special label. Centering then supplies
the third pair. -/
namespace Six.Angle
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ : ℝ} {q : Config} {z w : Point} {u : Edges}
    {i j k l : I}

lemma Setting.two_edges (s : Setting μ q z w u)
    (ij : Edge z i j) (kl : Edge z k l)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    μ ≠ 1 ∧ (i = 5 ∨ j = 5 ∨ k = 5 ∨ l = 5) := by
  have mem {a b : I} (e : Edge z a b) (ha : mass μ a = 1) (hb : mass μ b = 1) :
      a ∈ allTiny q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e.tiny s.hm s.F s.rad s.off ha hb.le⟩
  have z5 : μ ≠ 1 := by
    intro eq
    have unit (a : I) : mass μ a = 1 := by rw [eq,mass_uniform]
    have ct := s.F.physical
    rw [eq] at ct
    exact not_four (allTiny_card ct) (mem ij (unit i) (unit j))
      (mem ij.symm (unit j) (unit i)) (mem kl (unit k) (unit l))
      (mem kl.symm (unit l) (unit k)) ij.ne ki.symm kj.symm li lj kl.ne.symm
  refine ⟨z5,?_⟩
  by_contra! h
  obtain ⟨a,b,c,d⟩ := h
  exact not_four (crowded_card s.hm s.F.physical)
    (ij.crowded s.hm s.F s.rad s.off a (.inl b))
    (ij.symm.crowded s.hm s.F s.rad s.off b (.inl a))
    (kl.crowded s.hm s.F s.rad s.off c (.inl d))
    (kl.symm.crowded s.hm s.F s.rad s.off d (.inl c))
    ij.ne ki.symm kj.symm li lj kl.ne.symm

lemma Setting.match_shape (s : Setting μ q z w u) (mt : Matching z)
    (e : Edge z i j) :
    μ ≠ 1 ∧ ∃ a b c, Edge z a b ∧ Edge z 5 c ∧ a ≠ 5 ∧ b ≠ 5 ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨k,l,kl,ki,kj,li,lj⟩ := s.second mt e
  obtain ⟨ne,d⟩ := s.two_edges e kl ki kj li lj
  refine ⟨ne,?_⟩
  rcases d with rfl|rfl|rfl|rfl
  · exact ⟨k,l,j,kl,e,ki,li,kj.symm,lj.symm⟩
  · exact ⟨k,l,i,kl,e.symm,kj,lj,ki.symm,li.symm⟩
  · exact ⟨i,j,l,e,kl,ki.symm,kj.symm,li,lj⟩
  · exact ⟨i,j,k,e,kl.symm,li.symm,lj.symm,ki,kj⟩

structure Layout (i j k a b : I) : Prop where
  ij : i ≠ j
  i5 : i ≠ 5
  j5 : j ≠ 5
  k5 : k ≠ 5
  ki : k ≠ i
  kj : k ≠ j
  ab : a ≠ b
  ext : ({i,j,5,k} : Finset I)ᶜ = {a,b}

lemma complete_layout (ij : i ≠ j) (i5 : i ≠ 5) (j5 : j ≠ 5) (k5 : k ≠ 5)
    (ki : k ≠ i) (kj : k ≠ j) : ∃ a b, Layout i j k a b := by
  have card : ({i,j,5,k} : Finset I).card = 4 := by
    simp [ij,i5,j5,ki.symm,kj.symm,k5.symm]
  have c : (({i,j,5,k} : Finset I)ᶜ).card = 2 := by
    rw [Finset.card_compl,card]; decide
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp c
  exact ⟨a,b,ij,i5,j5,k5,ki,kj,ab,e⟩

variable {a b : I}

lemma Layout.left (L : Layout i j k a b) : a ≠ i ∧ a ≠ j ∧ a ≠ 5 ∧ a ≠ k := by
  have t : a ∈ ({i,j,5,k} : Finset I)ᶜ := by rw [L.ext]; simp
  simpa using t

lemma Layout.right (L : Layout i j k a b) : b ≠ i ∧ b ≠ j ∧ b ≠ 5 ∧ b ≠ k := by
  have t : b ∈ ({i,j,5,k} : Finset I)ᶜ := by rw [L.ext]; simp
  simpa using t

lemma Layout.sum (L : Layout i j k a b) (f : I → K) :
    ∑ r, f r = f i + f j + f 5 + f k + (f a + f b) := by
  have ci : i ∉ ({j,5,k} : Finset I) := by simp [L.ij,L.i5,L.ki.symm]
  have cj : j ∉ ({5,k} : Finset I) := by simp [L.j5,L.kj.symm]
  rw [← Finset.sum_add_sum_compl ({i,j,5,k} : Finset I),L.ext,
    Finset.sum_pair L.ab,Finset.sum_insert ci,Finset.sum_insert cj,Finset.sum_pair L.k5.symm]
  ac_rfl

lemma mone (μ : ℝ) {r : I} (ne : r ≠ 5) : m μ r = 1 := by
  simp [m,ordinary μ ne]

lemma Layout.centred (L : Layout i j k a b)
    (R : Rows μ u z) (e₁ : lin μ z i j = 0) (e₂ : lin μ z 5 k = 0) :
    z j = -z i ∧ z k = -(m μ 5*z 5) ∧ z b = -z a := by
  have s := R.1
  rw [L.sum] at s
  unfold lin at e₁ e₂
  rw [mone μ L.i5,mone μ L.j5,one_mul,one_mul] at e₁
  rw [mone μ L.k5,one_mul] at e₂
  rw [mone μ L.i5,mone μ L.j5,mone μ L.k5,mone μ L.left.2.2.1,
    mone μ L.right.2.2.1,one_mul,one_mul,one_mul,one_mul,one_mul] at s
  exact ⟨eq_neg_of_add_eq_zero_right e₁,eq_neg_of_add_eq_zero_right e₂,
    eq_neg_of_add_eq_zero_right (by linear_combination s-e₁-e₂)⟩

end
end Six.Angle

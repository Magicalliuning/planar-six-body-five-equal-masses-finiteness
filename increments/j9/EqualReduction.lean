import FourData

namespace Six.EqualCore
open Cut Gap Link
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {S : Finset I} {μ c : ℝ} {x y p : I → ℂ} {D T : I → I → ℂ} {a : ℝ}

lemma units_of_total (_hm : 0 < μ) (card : S.card = 4) (eq : total S (mass μ) = 4) :
    ∀ i ∈ S, mass μ i = 1 := by
  intro i hi
  by_cases hi5 : i = 5
  · subst i
    have h : ∑ j ∈ S.erase 5, mass μ j = 3 := by
      calc
        _ = ∑ _j ∈ S.erase 5, (1:ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact if_pos ((by decide : ∀ k : Fin 6, k ≠ 5 → k.val < 5) j (Finset.mem_erase.mp hj).1)
        _ = 3 := by rw [Finset.sum_const,Finset.card_erase_of_mem hi,card]; norm_num
    unfold total at eq
    rw [← Finset.sum_erase_add _ _ hi,h] at eq
    linarith
  exact if_pos ((by decide : ∀ k : Fin 6, k ≠ 5 → k.val < 5) i hi5)

lemma link_property {i j k l : I} (card : S.card = 4) (s : S = {i,j,k,l})
    {α : Type*} {f : I → I → α} (P : α → Prop)
    (h : ∀ r ∈ S, ∀ t ∈ S, r ≠ t → P (f r t)) :
    ∀ e, P (quad f i j k l e) := by
  obtain ⟨a,b,c,d,e,g⟩ := four_distinct card s
  have hi : i ∈ S := by simp [s]
  have hj : j ∈ S := by simp [s]
  have hk : k ∈ S := by simp [s]
  have hl : l ∈ S := by simp [s]
  intro t
  cases t
  · exact h i hi j hj a
  · exact h i hi k hk b
  · exact h i hi l hl c
  · exact h j hj k hk d
  · exact h j hj l hl e
  · exact h k hk l hl g

set_option maxHeartbeats 1200000 in
theorem data_of_chart (hm : 0 < μ) (card : S.card = 4)
    (h : Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S x y D T)
    (st : CoreStress S (mass μ) x y D p)
    (ap : 0 < a) (ha : a^3 = total S (mass μ)) (eq : total S (mass μ) = 4)
    (large : 4*(23/5) < a*(pairSum S (mass μ) D).re) :
    ∃ A B C D' d R, Data A B C D' d R := by
  have ones := units_of_total hm card eq
  obtain ⟨i,j,k,l,s,h₃,h₂,h₁⟩ := sort4 S card p
  have hi : i ∈ S := by simp [s]
  have hj : j ∈ S := by simp [s]
  have hk : k ∈ S := by simp [s]
  have hl : l ∈ S := by simp [s]
  have mi := ones i hi
  have mj := ones j hj
  have mk := ones k hk
  have ml := ones l hl
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := four_distinct card s
  obtain ⟨M,r⟩ := st.rowK
  let F := fun u v => (a : ℂ)*D u v
  let d := quad F i j k l
  have an : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ap.ne'
  have ae : (a : ℂ)^3 = (total S (mass μ) : ℂ) := by rw [← Complex.ofReal_pow,ha]
  have kt {u v} (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) :
      edgeK (mass μ) p D u v = (a : ℂ)^2 * (((F u v)^2)⁻¹ - F u v) := by
    rw [st.edge_formula hu hv ne,ones u hu,ones v hv,Complex.ofReal_one,one_mul,
      one_mul,← ae,squareArray]
    unfold F
    rw [mul_pow,mul_inv_rev]
    have e : (a : ℂ)^2*((D u v ^ 2)⁻¹*((a:ℂ)^2)⁻¹) = (D u v ^ 2)⁻¹ := by
      rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero 2 an),mul_one]
    rw [mul_sub,e]
    ring
  have r₀ := r i hi
  have r₁ := r j hj
  have r₂ := r k hk
  have r₃ := r l hl
  simp only [sum_four card s,mi,mj,mk,ml,Complex.ofReal_one,one_mul,
    edgeK_diag h.diag,edgeK_sym h.symm (mass μ) p j i,edgeK_sym h.symm (mass μ) p k i,
    edgeK_sym h.symm (mass μ) p l i,edgeK_sym h.symm (mass μ) p k j,
    edgeK_sym h.symm (mass μ) p l j,edgeK_sym h.symm (mass μ) p l k,
    kt hi hj ij, kt hi hk ik, kt hi hl il, kt hj hk jk, kt hj hl jl, kt hk hl kl,
    zero_add,add_zero,← mul_add] at r₀ r₁ r₂ r₃
  have cvt {z w : ℂ} (H : (a:ℂ)^2 * z = M * w) : z = M / (a:ℂ)^2 * w := by
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 an),mul_comm]
    exact H
  have sumD : 2 * add6 d = (a:ℂ) * pairSum S (mass μ) D := by
    rw [← pair_quad card ones (show ∀ u v, F u v = F v u by
      intro u v; unfold F; rw [h.symm]) (by intro u; simp [F,h.diag]) s]
    unfold pairSum F
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  refine ⟨p i,p j,p k,p l,d,M/(a:ℂ)^2,h₁,h₂,h₃,norm_pos_iff.mpr (st.stress_eq.1 l hl),
    ?_,?_,?_,?_,?_,cvt r₀,cvt r₁,cvt r₂,cvt r₃⟩
  · have t := st.stress_eq.2.2.1
    simpa only [sum_four card s,mi,mj,mk,ml,Complex.ofReal_one,one_mul] using t
  · have te {u v} (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) :
        F u v ^ 3 = 1 - p u * p v := by
      unfold F
      rw [← st.stress_eq.2.1 u hu v hv ne,sub_sub_cancel,mul_pow,ae]
    intro z
    cases z
    · exact te hi hj ij
    · exact te hi hk ik
    · exact te hi hl il
    · exact te hj hk jk
    · exact te hj hl jl
    · exact te hk hl kl
  · apply link_property card s (f := F) (fun t => t ≠ 0)
    intro u hu v hv ne
    apply mul_ne_zero an
    intro ed
    have b := h.dist u v (iff_of_true hu hv) ne
    rw [ed,zero_pow (by decide : 2 ≠ 0),zero_mul] at b
    exact zero_ne_one b
  · have b := congrArg Complex.re sumD
    rw [two_mul,Complex.add_re,Complex.re_ofReal_mul] at b
    linarith only [large,b]
  · have E : 2 * add6 (dual d) = pairSum S (mass μ) (squareArray F) := by
      have sym (u v) : squareArray F u v = squareArray F v u := by
        unfold squareArray F;rw [h.symm]
      have di (u) : squareArray F u u = 0 := by simp [squareArray,F,h.diag]
      rw [pair_quad card ones sym di s]
      rfl
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [E,sumD]
    have scale : pairSum S (mass μ) (squareArray F) =
        ((a:ℂ)^2)⁻¹ * pairSum S (mass μ) (squareArray D) := by
      unfold pairSum squareArray F
      simp_rw [Finset.mul_sum,mul_pow,mul_inv_rev]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [scale,st.energy,← ae,← mul_assoc]
    congr 1
    field_simp

end
end Six.EqualCore
#print axioms Six.EqualCore.data_of_chart

import LocalBlock
/-! Completion of the remaining row of a three-label block over a field.
A single coordinate at the distinguished label may vanish. Symmetry of
the couplings suffices, with no sign or conjugacy condition. -/
namespace Six.Angle
open Cut
noncomputable section
variable {L : Type*} [Field L]

lemma close_third {a b e p q r x X y Y w : L} (ne : e ≠ 0)
    (nb : b ≠ 0) (nr : r ≠ 0) (ny : y ≠ 0)
    (hx : e*p*x+b*r*(x-X) = x) (hX : e*q*X+a*r*(X-x) = X)
    (hy : e*p*(y-w)+b*r*(y-Y) = y) (hY : e*q*(Y-w)+a*r*(Y-y) = Y)
    (hw : a*p*(w-y)+b*q*(w-Y) = w) :
    a*p*(0-x)+b*q*(0-X) = 0 := by
  suffices a*p*x+b*q*X = 0 by linear_combination -this
  by_cases h : w = 0
  · subst w
    have det : x*Y-y*X = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero nb nr)
      linear_combination y * hx - x * hy
    apply mul_left_cancel₀ ny
    linear_combination -x * hw - b*q * det
  · apply mul_left_cancel₀ (mul_ne_zero ne h)
    linear_combination a*y*hx - a*x*hy + b*Y*hX - b*X*hY

theorem complete_block {S : Finset I} {o : I}
    {M P x y : I → L} {d : I → I → L}
    (nz : ∀ i, M i ≠ 0) (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (rad : ∀ i ∈ S, x i*y i = P i)
    (tie : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i j^2*((x i-x j)*(y i-y j)) = 1)
    (cx : ∀ i ∈ S, i ≠ o → ∑ j ∈ S, M j*d i j^3*(x i-x j) = x i)
    (cy : ∀ i ∈ S, ∑ j ∈ S, M j*d i j^3*(y i-y j) = y i)
    (special : o ∈ S → x o = 0 ∧ S.card = 3)
    (units : ∀ i ∈ S, i ≠ o → y i ≠ 0) : Block M P S x y d := by
  refine ⟨sym,diag,rad,tie,?_,cy⟩
  intro k hk
  by_cases ko : k = o
  · subst k
    obtain ⟨zero,card⟩ := special hk
    obtain ⟨i,j,ij,eq⟩ := Finset.card_eq_two.mp
      (show (S.erase o).card = 2 by rw [Finset.card_erase_of_mem hk,card])
    have hi : i ∈ S.erase o := by rw [eq]; simp
    have hj : j ∈ S.erase o := by rw [eq]; simp
    obtain ⟨io,si⟩ := Finset.mem_erase.mp hi
    obtain ⟨jo,sj⟩ := Finset.mem_erase.mp hj
    have eqS : S = {o,i,j} := by rw [← eq,Finset.insert_erase hk]
    have nr : d i j ≠ 0 := by
      intro z
      have f := tie i si j sj ij
      simp [z] at f
    have xi := cx i si io
    have xj := cx j sj jo
    have yi := cy i si
    have yj := cy j sj
    have yo := cy o hk
    have notin : o ∉ ({i,j} : Finset I) := by simp [io.symm,jo.symm]
    simp only [eqS,Finset.sum_insert notin,Finset.sum_pair ij,sub_self,mul_zero,add_zero,
      zero_add,zero,sub_zero,sym i o,sym j o,sym j i] at xi xj yi yj yo ⊢
    exact close_third (nz o) (nz j) (pow_ne_zero 3 nr) (units _ si io) xi xj yi yj yo
  · exact cx k hk ko

end
end Six.Angle
#print axioms Six.Angle.close_third
#print axioms Six.Angle.complete_block

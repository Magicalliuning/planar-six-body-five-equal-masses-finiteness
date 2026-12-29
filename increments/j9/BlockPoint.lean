import LocalBlock
namespace Six.Angle
open Cut Gap
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

section Transport
variable {A B : Type*} [CommRing A] [CommRing B] {M P : I → A}
    {S : Finset I} {x y : I → A} {d : I → I → A}

lemma Block.map (h : Block M P S x y d) (f : A →+* B) :
    Block (fun i => f (M i)) (fun i => f (P i)) S (fun i => f (x i)) (fun i => f (y i))
      (fun i j => f (d i j)) := by
  constructor
  · exact fun i j => congrArg f (h.sym i j)
  · intro i; rw [h.diag,map_zero]
  · intro i hi; rw [← map_mul,h.rad i hi]
  · intro i hi j hj ne
    simpa only [map_pow,map_mul,map_sub,map_one] using congrArg f (h.tie i hi j hj ne)
  · intro i hi
    simpa only [map_sum,map_pow,map_mul,map_sub] using congrArg f (h.zrow i hi)
  · intro i hi
    simpa only [map_sum,map_pow,map_mul,map_sub] using congrArg f (h.wrow i hi)

lemma Block.reflect (f : A →+* B) (hf : Function.Injective f)
    (h : Block (fun i => f (M i)) (fun i => f (P i)) S (fun i => f (x i)) (fun i => f (y i))
      (fun i j => f (d i j))) : Block M P S x y d := by
  constructor
  · exact fun i j => hf (h.sym i j)
  · intro i; apply hf; rw [map_zero]; exact h.diag i
  · intro i hi; apply hf; rw [map_mul]; exact h.rad i hi
  · intro i hi j hj ne
    apply hf; simp only [map_pow,map_mul,map_sub,map_one]; exact h.tie i hi j hj ne
  · intro i hi
    apply hf; simp only [map_sum,map_pow,map_mul,map_sub]; exact h.zrow i hi
  · intro i hi
    apply hf; simp only [map_sum,map_pow,map_mul,map_sub]; exact h.wrow i hi

end Transport

lemma block_specialize {L : Type*} [Field L] (f : ℂ →+* L)
    {M P : I → ℂ} {S : Finset I} {x y : I → L} {d : I → I → L}
    (h : Block (fun i => f (M i)) (fun i => f (P i)) S x y d) :
    ∃ X Y D, Block M P S X Y D := by
  let : Algebra ℂ L := f.toAlgebra
  let U := Set.range x ∪ Set.range y ∪ Set.range (Function.uncurry d)
  have fin : U.Finite := ((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range _)
  let R := Algebra.adjoin ℂ U
  have : Algebra.FiniteType ℂ R := Algebra.FiniteType.adjoin_of_finite fin
  let X : I → R := fun i => ⟨x i,Algebra.subset_adjoin (show x i ∈ U from .inl (.inl ⟨i,rfl⟩))⟩
  let Y : I → R := fun i => ⟨y i,Algebra.subset_adjoin (show y i ∈ U from .inl (.inr ⟨i,rfl⟩))⟩
  let D : I → I → R := fun i j => ⟨d i j,Algebra.subset_adjoin
    (show d i j ∈ U from .inr ⟨(i,j),rfl⟩)⟩
  have hr : Block (fun i => algebraMap ℂ R (M i)) (fun i => algebraMap ℂ R (P i)) S X Y D := by
    apply Block.reflect R.val.toRingHom (show Function.Injective R.val.toRingHom from
      fun _ _ e => Subtype.ext e)
    exact h
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ J)
  let ψ := (IsAlgClosed.lift (M := ℂ) (R := ℂ) (S := R ⧸ J)).comp (Ideal.Quotient.mkₐ ℂ J)
  have hp := hr.map ψ.toRingHom
  have co (a : ℂ) : ψ.toRingHom (algebraMap ℂ R a) = a := ψ.commutes a
  simp only [co] at hp
  exact ⟨_,_,_,hp⟩

variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S : Finset I} {b : V.ValueGroup}

def Local (μ : ℝ) (q : Config) (S : Finset I) :=
  ∃ X Y D, Block (fun i => (mass μ i : ℂ)) (fun i => ((‖q i‖ ^ 2 : ℝ) : ℂ)) S X Y D

lemma off_center_local (hv : underC V) (E : Equations μ c u z w)
    (hm : 0 < μ) (r : radii q z w) (off : ∀ i, q i ≠ 0)
    (es : S = level V z b) (card : S.card ≤ 3) (ne : S.Nonempty) :
    Local μ q S := by
  obtain ⟨x,y,d,h⟩ := (units_of_off_center hv r off).residue_block E hv hm r es card ne
  exact block_specialize (baseMap hv) (M := fun i => (mass μ i : ℂ))
    (P := fun i => ((‖q i‖ ^ 2 : ℝ) : ℂ)) h

def portion (S : Finset I) (m : I → ℝ) (q : Config) := ∑ i ∈ S, m i * ‖q i‖^2

lemma Block.virial {m : I → ℝ} {x y : I → ℂ} {d : I → I → ℂ}
    (h : Block (fun i => (m i : ℂ)) (fun i => ((‖q i‖ ^ 2 : ℝ) : ℂ)) S x y d) :
    (pairSum S m d).re = 2 * portion S m q := by
  let f := fun i j => (m i : ℂ)*y i * (m j * d i j ^ 3 * (x i - x j))
  have row : (∑ i ∈ S, ∑ j ∈ S, f i j) = (portion S m q : ℂ) := by
    rw [portion,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold f
    rw [← Finset.mul_sum,h.zrow i hi,Complex.ofReal_mul,← h.rad i hi]
    ring
  have row' : (∑ i ∈ S, ∑ j ∈ S, f j i) = (portion S m q : ℂ) := by
    rw [Finset.sum_comm]; exact row
  have pair : pairSum S m d = (portion S m q : ℂ) + (portion S m q : ℂ) := by
    conv => rhs; lhs; rw [← row]
    conv => rhs; rhs; rw [← row']
    unfold pairSum
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    by_cases ne : i = j
    · subst j; simp [f,h.diag]
    unfold f
    rw [h.sym j i,Complex.ofReal_mul]
    linear_combination -(m i : ℂ) * m j * d i j * h.tie i hi j hj ne
  rw [pair,Complex.add_re,Complex.ofReal_re,two_mul]

end
end Six.Angle
#print axioms Six.Angle.off_center_local
#print axioms Six.Angle.Block.virial

import Chart
import Mathlib.RingTheory.Nullstellensatz
/-! Specialization of the simultaneous signed chart. Although the residue
field can contain transcendental elements over ℂ, only finitely many entries
are needed. The maximal-ideal quotient of the algebra they generate suffices.
All nonvanishing conditions needed here are built into product identities. -/
namespace Six
open Cut
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section

section Transport
variable {A B : Type*} [CommRing A] [CommRing B] {M : I → A} {e : A}
    {S : Finset I} {x y : I → A} {d t : I → I → A}

theorem Chart.map (h : Chart M e S x y d t) (f : A →+* B) :
    Chart (fun i => f (M i)) (f e) S (fun i => f (x i)) (fun i => f (y i))
      (fun i j => f (d i j)) (fun i j => f (t i j)) := by
  constructor
  · exact fun i j => congrArg f (h.symm i j)
  · intro i; rw [h.diag,map_zero]
  · intro i j ne; rw [h.split i j ne,map_zero]
  · intro i j hs ne
    simpa only [map_pow,map_mul,map_sub,map_one] using congrArg f (h.dist i j hs ne)
  · intro i
    simpa only [map_sum,map_pow,map_mul,map_sub] using congrArg f (h.xrow i)
  · intro i
    simpa only [map_sum,map_pow,map_mul,map_sub] using congrArg f (h.yrow i)
  · simpa only [map_sum,map_mul,map_ofNat] using congrArg f h.energy
  · intro i hi j hj
    simpa only [map_pow,map_mul,map_neg,map_one] using congrArg f (h.ties i hi j hj)
  · simpa only [map_sum,map_mul,map_zero] using congrArg f h.torque

theorem Chart.reflect (f : A →+* B) (hf : Function.Injective f)
    (h : Chart (fun i => f (M i)) (f e) S (fun i => f (x i)) (fun i => f (y i))
      (fun i j => f (d i j)) (fun i j => f (t i j))) : Chart M e S x y d t := by
  constructor
  · exact fun i j => hf (h.symm i j)
  · intro i; apply hf; rw [map_zero]; exact h.diag i
  · intro i j ne; apply hf; rw [map_zero]; exact h.split i j ne
  · intro i j hs ne
    apply hf; simp only [map_pow,map_mul,map_sub,map_one]; exact h.dist i j hs ne
  · intro i
    apply hf; simp only [map_sum,map_pow,map_mul,map_sub]; exact h.xrow i
  · intro i
    apply hf; simp only [map_sum,map_pow,map_mul,map_sub]; exact h.yrow i
  · apply hf; simp only [map_sum,map_mul,map_ofNat]; exact h.energy
  · intro i hi j hj
    apply hf; simp only [map_pow,map_mul,map_neg,map_one]; exact h.ties i hi j hj
  · apply hf; simp only [map_sum,map_mul,map_zero]; exact h.torque

end Transport

theorem chart_specialize {L : Type*} [Field L] (f : ℂ →+* L)
    {M : I → ℂ} {e : ℂ} {S : Finset I} {x y : I → L} {d t : I → I → L}
    (h : Chart (fun i => f (M i)) (f e) S x y d t) :
    ∃ X Y D T, Chart M e S X Y D T := by
  let : Algebra ℂ L := f.toAlgebra
  let U := Set.range x ∪ Set.range y ∪ Set.range (Function.uncurry d) ∪
    Set.range (Function.uncurry t)
  have fin : U.Finite :=
    (((Set.finite_range x).union (Set.finite_range y)).union
      (Set.finite_range _)).union (Set.finite_range _)
  let R := Algebra.adjoin ℂ U
  have : Algebra.FiniteType ℂ R := Algebra.FiniteType.adjoin_of_finite fin
  let X : I → R := fun i => ⟨x i,Algebra.subset_adjoin
    (show x i ∈ U from .inl (.inl (.inl ⟨i,rfl⟩)))⟩
  let Y : I → R := fun i => ⟨y i,Algebra.subset_adjoin
    (show y i ∈ U from .inl (.inl (.inr ⟨i,rfl⟩)))⟩
  let D : I → I → R := fun i j => ⟨d i j,Algebra.subset_adjoin
    (show d i j ∈ U from .inl (.inr ⟨(i,j),rfl⟩))⟩
  let T : I → I → R := fun i j => ⟨t i j,Algebra.subset_adjoin
    (show t i j ∈ U from .inr ⟨(i,j),rfl⟩)⟩
  have hr : Chart (fun i => algebraMap ℂ R (M i)) (algebraMap ℂ R e) S X Y D T := by
    apply Chart.reflect R.val.toRingHom (show Function.Injective R.val.toRingHom from
      fun _ _ e => Subtype.ext e)
    exact h
  obtain ⟨P, hP⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field P
  have := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ P)
  let ψ := (IsAlgClosed.lift (M := ℂ) (R := ℂ) (S := R ⧸ P)).comp (Ideal.Quotient.mkₐ ℂ P)
  have hp := hr.map ψ.toRingHom
  have co (a : ℂ) : ψ.toRingHom (algebraMap ℂ R a) = a := ψ.commutes a
  simp only [co] at hp
  exact ⟨_,_,_,_,hp⟩

def ComplexChart (μ c : ℝ) (S : Finset I) : Prop :=
  ∃ X Y D T, Chart (fun i => (mass μ i : ℂ)) (c : ℂ) S X Y D T

theorem complex_chart {μ c : ℝ} {u : Edges} {z w : Point} {V : ValuationSubring K}
    {b : V.ValueGroup} {S : Finset I}
    (hm : 0 < μ) (B : Balanced μ c u z w V b) (g : Cover V z w u b S Sᶜ) :
    ComplexChart μ c S := by
  obtain ⟨i,j,ha⟩ := B.left.2
  obtain ⟨x,y,d,t,h⟩ := residue_chart g B.eqs hm B.constants ha
  exact chart_specialize (baseMap B.constants) (M := fun k => (mass μ k : ℂ)) (e := c) h

end
end Six
#print axioms Six.chart_specialize
#print axioms Six.complex_chart

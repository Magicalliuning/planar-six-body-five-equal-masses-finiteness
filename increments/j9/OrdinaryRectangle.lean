import StripEnergy
/-! No four ordinary corner labels at a quiet maximum squared radius,
whether or not an exterior label shares a leading row or column. -/
namespace Six.Radial
open Cut Angle
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
variable {μ c : ℝ} {q : Config} {z w : Point} {u : Edges} {V : ValuationSubring K}
  {S A : Finset I} {i j k l : I} {a b : V.ValueGroup}

variable {x y : I}

theorem Layout.impossible (L : Layout V z w a b i j k l x y)
    (H : Window μ c u z w V a b)
    (C : Centred μ V z w a b) (D : Centred μ V w z b a)
    (P : Quiet V z w u a b) (Q : Quiet V w z u b a)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : False := by
  have hm := H.hm
  obtain ⟨r,rp,rr⟩ := positive_cube_root (by positivity : 0 < μ+3/8)
  obtain ⟨s,sp,ss⟩ := positive_cube_root (by norm_num : (0:ℝ) < 1+3/8)
  obtain ⟨t,tp,tt⟩ := positive_cube_root (by positivity : 0 < 1+μ)
  obtain ⟨d,dp,dd⟩ := positive_cube_root (by positivity : 0 < 5+μ)
  have low : 5*(2+μ) < d*c := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow d c,dd]
  have bound := double_price hm rp rr sp ss tp tt dp dd
  have mem := Finset.mem_compl.mpr ns
  rw [L.outer.out,Finset.mem_insert,Finset.mem_singleton] at mem
  have up : c ≤ 2*r^2+2*s^2+2+μ*t⁻¹ := by
    rcases mem with h₁|h₂
    · have e : y ≠ 5 := fun he => L.outer.ne (h₁.symm.trans he.symm)
      exact L.upper H C D P Q n ns
        (by rw [← h₁,Disk.last_mass,rr]) (by rw [ordinary μ e,ss]) tp tt
    · have e : x ≠ 5 := fun he => L.outer.ne (he.trans h₂)
      rw [add_comm (2*r^2)]
      exact L.upper H C D P Q n ns
        (by rw [ordinary μ e,ss]) (by rw [← h₂,Disk.last_mass,rr]) tp tt
  exact bound.not_ge (low.le.trans (mul_le_mul_of_nonneg_left up dp.le))

theorem no_ordinary_rectangle (H : Window μ c u z w V a b) (C : Cells μ V u z w a b)
    (n : (corners V z w a b).card = 4) (ns : (5:I) ∉ corners V z w a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : False := by
  have g := no_detached H C n ns hc strict
  unfold Detached at g
  push Not at g
  obtain ⟨i,hi,x,hx,d⟩ := g
  rcases lt_or_ge (V.valuation (z i-z x)) a with h|h
  · obtain ⟨j,k,l,y,L⟩ := attach H.swap C.cols C.rows
      (by rwa [corners_swap V z w]) (by rwa [corners_swap V z w])
      (i := i) (x := x) (by rwa [corners_swap V z w]) (by rwa [corners_swap V z w]) h
    exact L.impossible H.swap C.cols C.rows C.right C.left (by rwa [corners_swap V z w])
      (by rwa [corners_swap V z w]) hc strict
  · obtain ⟨j,k,l,y,L⟩ := attach H C.rows C.cols n ns hi hx (d h)
    exact L.impossible H C.rows C.cols C.left C.right n ns hc strict

theorem Cells.exceptional (C : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) : Exceptional μ := by
  by_contra e
  exact no_ordinary_rectangle H C (C.usual e).2 (C.usual e).1 hc strict

theorem Cells.sixth (C : Cells μ V u z w a b) (H : Window μ c u z w V a b)
    (hc : 0 < c) (strict : (5*(2+μ))^3 < (5+μ)*c^3) (ne : μ ≠ 1) :
    5 ∈ corners V z w a b := by
  by_contra ns
  obtain ⟨i,hi⟩ := H.corner
  obtain ⟨_,_,_,_,P⟩ := C.grid ne i hi
  exact no_ordinary_rectangle H C (P.ordinary_four ns) ns hc strict

end
end Six.Radial
#print axioms Six.Radial.no_ordinary_rectangle
#print axioms Six.Radial.Cells.exceptional
#print axioms Six.Radial.Cells.sixth

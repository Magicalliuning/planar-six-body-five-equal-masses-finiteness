import QuarterExceptions
import LeadingValues
import CenterData
import CrossResidue

/-! Interpret the finite exceptional set over the actual valuation ring.
Only the middle residue needs to be lifted. The other two residues
may a priori be transcendental over the complex constants. -/
namespace Six.Radial
open IsLocalRing Center
noncomputable section
variable {V : ValuationSubring K} {c : ℝ} {x y u z w D W : K}

def ExceptionalRadius (V : ValuationSubring K) (c : ℝ) (t : K) : Prop :=
  ∃ r ∈ Eliminant.exceptions c, Lead V t r

theorem ExceptionalRadius.unit {t : K} (e : ExceptionalRadius V c t)
    (hv : underC V) (hc : 6 < c) : V.valuation t = 1 := by
  obtain ⟨r,hr,l⟩ := e
  refine l.unit hv ?_
  rintro rfl
  have h := Eliminant.left_half_plane hc hr
  simp at h

theorem no_exception_real (hv : underC V) (hc : 6 < c) {t : K}
    (h : t ∈ V → ∃ r : ℝ, 0 ≤ r ∧ t = constC r) : ¬ ExceptionalRadius V c t := by
  rintro ⟨r,hr,l⟩
  obtain ⟨a,ha,eq⟩ := h ((V.valuation_le_one_iff t).mp (l.bound hv))
  rw [eq] at l
  have e := l.unique (Lead.exact_value V a) hv
  exact Eliminant.avoids_nonnegative hc ha (e ▸ hr)

lemma Lead.minus {a b : ℂ} (h : Lead V x a) (g : Lead V y b) :
    Lead V (x-y) (a-b) := by
  unfold Lead at *
  rw [map_sub constC a b,show x-y-(constC a-constC b) = (x-constC a)-(y-constC b) by ring]
  exact V.valuation.map_sub_lt h g

theorem project_link (hv : underC V) (hc : 6 < c)
    (hx : V.valuation x = 1) (hy : V.valuation y = 1) (hu : V.valuation u = 1)
    (hs : V.valuation (x+y+realK (1/4)*u-constC c) < 1)
    (ht : V.valuation (x^3+y^3+realK (1/4)*u^3-realK (17/21)) < 1)
    (hm : V.valuation (x⁻¹^2+y⁻¹^2-2*u⁻¹^2) < 1) :
    ∃ r ∈ Eliminant.links c, Lead V u r := by
  let X : V := ⟨x,(V.valuation_le_one_iff _).mp hx.le⟩
  let Y : V := ⟨y,(V.valuation_le_one_iff _).mp hy.le⟩
  let U : V := ⟨u,(V.valuation_le_one_iff _).mp hu.le⟩
  let f := baseMap hv
  have quarter : residue V ⟨realK (1/4),hv _⟩ = f (1/4) := by
    change f ((1/4:ℝ):ℂ) = f (1/4)
    push_cast
    rfl
  have h₁ : residue V X + residue V Y + f (1/4)*residue V U = f c := by
    have h := (res_zero (X+Y+⟨realK (1/4),hv _⟩ * U - ⟨constC c,hv _⟩)).mpr hs
    rw [map_sub,map_add,map_add,map_mul,quarter] at h
    exact sub_eq_zero.mp h
  have h₃ : residue V X ^ 3 + residue V Y ^ 3 + f (1/4)*residue V U ^ 3 = f (17/21) := by
    have val : residue V ⟨realK (17/21),hv _⟩ = f (17/21) := by
      change f ((17/21:ℝ):ℂ) = f (17/21)
      push_cast
      rfl
    have h := (res_zero (X^3+Y^3+⟨realK (1/4),hv _⟩ * U^3 - ⟨realK (17/21),hv _⟩)).mpr ht
    simp only [map_sub,map_add,map_mul,map_pow,quarter,val] at h
    exact sub_eq_zero.mp h
  have cross : (residue V Y*residue V U)^2 + (residue V X*residue V U)^2 -
      2*(residue V X*residue V Y)^2 = 0 := by
    have hn : V.valuation ((x*y*u)^2*(x⁻¹^2+y⁻¹^2-2*u⁻¹^2)) < 1 := by
      rw [map_mul,map_pow,map_mul,map_mul,hx,hy,hu,one_mul,one_mul,one_pow,one_mul]
      exact hm
    have nx := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hx.symm)
    have ny := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hy.symm)
    have nu := V.valuation.pos_iff.mp (zero_lt_one.trans_eq hu.symm)
    have eq : (x*y*u)^2*(x⁻¹^2+y⁻¹^2-2*u⁻¹^2) =
        (y*u)^2+(x*u)^2-2*(x*y)^2 := by field_simp [nx,ny,nu]
    rw [eq] at hn
    have h := (res_zero ((Y*U)^2+(X*U)^2-2*(X*Y)^2)).mpr hn
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat] using h
  obtain ⟨r,hr,eq,_⟩ := Eliminant.finite_projection f (Eliminant.first_bound hc)
    Eliminant.third_bound h₁ h₃ cross
  let R : V := ⟨constC r,hv _⟩
  have er : residue V (U-R) = 0 := by rw [map_sub,eq]; exact sub_self _
  exact ⟨r,hr,(res_zero _).mp er⟩

theorem project_radius (hv : underC V) (hc : 6 < c)
    (hz : z ≠ 0) (hd : Lead V (D/z) (-(21/4))) (hw : Lead V (D*W) c)
    (dist : u^2*(D*(W-w)) = 1)
    (proj : ∃ r ∈ Eliminant.links c, Lead V u r) :
    ExceptionalRadius V c (z*w) := by
  obtain ⟨r,hr,hu⟩ := proj
  have rn := (one_pos.trans (Eliminant.link_large hc hr)).ne'
  have nr : r ≠ 0 := norm_ne_zero_iff.mp rn
  have lead := (hu.pow hv 2).inv hv (pow_ne_zero 2 nr)
  rw [← eq_inv_of_mul_eq_one_right dist] at lead
  have h := (hw.minus lead).div hd hv (by norm_num)
  have nd : D ≠ 0 := by
    intro e
    simp [e] at dist
  have eq : (D*W - D*(W-w))/(D/z) = z*w := by field_simp [nd,hz]; ring
  rw [eq] at h
  exact ⟨Eliminant.radius c r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,h⟩

end
end Six.Radial
#print axioms Six.Radial.project_link
#print axioms Six.Radial.project_radius
#print axioms Six.Radial.no_exception_real

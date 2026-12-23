import IE24Planar.Parts
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology

/-- Coordinates in axial and transverse order, optionally interchanged. -/
def xy {α : Type} (b : Bool) (x y : α) : α × α := if b then (y,x) else (x,y)

/-- Exchanging the axes preserves the sup distance. -/
lemma xy_dist (b : Bool) (x y u v : ℝ) :
    dist (xy b x y) (xy b u v) = max |x-u| |y-v| := by
  cases b <;> simp [xy,Prod.dist_eq,Real.dist_eq,max_comm]

/-- Every pair has coordinates in either axis order. -/
lemma xy_repr {α : Type} (b : Bool) (z : α × α) : ∃ x y, z = xy b x y := by
  cases b
  · exact ⟨z.1,z.2,rfl⟩
  · exact ⟨z.2,z.1,rfl⟩

/-- A smooth domain is open as a strict sublevel set. -/
lemma domain_open (ho : SmoothDomain Ω) : IsOpen Ω := by
  obtain ⟨_,_,ρ,hρ,rfl,_⟩ := ho
  exact isOpen_lt (hρ 1).continuous continuous_const

/-- Within the box, a signed axial displacement at least twice the transverse distance preserves
membership. -/
def InCone (Ω : Set (ℝ × ℝ)) (b : Bool) (σ X Y R : ℝ) : Prop :=
  ∀ x y u v : ℝ, |x-X| < R → |y-Y| < R → |u-X| < R → |v-Y| < R →
    xy b x y ∈ Ω → 2*|v-y| ≤ σ*(u-x) → xy b u v ∈ Ω

/-- A linear functional is the sum of the coordinate contributions in either axis order. -/
lemma split_map (D : (ℝ × ℝ) →L[ℝ] ℝ) (b : Bool) (x y : ℝ) :
    D (xy b x y) = x * D (xy b 1 0) + y * D (xy b 0 1) := by
  have ht : xy b x y = x • xy b (1:ℝ) 0 + y • xy b (0:ℝ) 1 := by
    cases b <;> simp [xy]
  rw [ht,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

section
variable {z : ℝ × ℝ} {ρ : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
  {σ X Y : ℝ} {b : Bool}

/-- A dominant derivative component gives a cone in the direction of decreasing defining function. -/
lemma tangent_cone (hd : HasStrictFDerivAt ρ D z) (hxy : z = xy b X Y)
    (hs : σ = -1 ∨ σ = 1) (hn : σ * D (xy b 1 0) < 0)
    (hb : |D (xy b 0 1)| ≤ |D (xy b 1 0)|) :
    ∃ R > (0:ℝ), InCone {u | ρ u < 0} b σ X Y R := by
  let m := |D (xy b 1 0)|
  have hm : 0 < m := abs_pos.mpr (by intro hz; rw [hz,mul_zero] at hn; exact lt_irrefl _ hn)
  have hσ : D (xy b 1 0) = -σ*m := by
    unfold m
    rcases hs with rfl|rfl
    · rw [abs_of_nonneg (by linarith : 0 ≤ D (xy b 1 0))]; ring
    · rw [abs_of_nonpos (by linarith : D (xy b 1 0) ≤ 0)]; ring

  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def (show 0 < m/4 by positivity))
  refine ⟨R,hR,?_⟩
  intro x y u v hx hy hu hv hmem ht
  have h := hball (y := (xy b u v,xy b x y)) (by
    rw [Prod.dist_eq,hxy]
    exact max_lt (by simpa [xy_dist] using And.intro hu hv) (by simpa [xy_dist] using And.intro hx hy))
  change ‖ρ (xy b u v) - ρ (xy b x y) - D (xy b u v - xy b x y)‖ ≤
    m/4 * ‖xy b u v - xy b x y‖ at h
  have he : |u-x| = σ*(u-x) := by
    rcases hs with rfl|rfl
    · rw [abs_of_nonpos (by linarith [abs_nonneg (v-y)] : u-x ≤ 0)]; ring
    · rw [abs_of_nonneg (by linarith [abs_nonneg (v-y)] : 0 ≤ u-x)]; ring
  rw [← dist_eq_norm (xy b u v) (xy b x y),xy_dist,he,max_eq_left (by linarith [abs_nonneg (v-y)]),
    map_sub,split_map D b u v,split_map D b x y,hσ,Real.norm_eq_abs] at h
  have ht' := (le_abs_self ((v-y)*D (xy b 0 1))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
  change _ ≤ |v-y| * m at ht'
  change ρ (xy b x y) < 0 at hmem
  change ρ (xy b u v) < 0
  linarith only [ht',hmem,(abs_le.mp h).2,mul_le_mul_of_nonneg_right ht hm.le,
    mul_nonneg (abs_nonneg (v-y)) hm.le]

end

/-- At every boundary point a dominant derivative component gives an inward cone on a positive
radius. -/
theorem inward_cone (ho : SmoothDomain Ω) {z : ℝ × ℝ} (hz : z ∈ closure Ω) (hz' : z ∉ Ω) :
    ∃ b σ X Y R, z = xy b X Y ∧ (σ = (-1:ℝ) ∨ σ = 1) ∧ 0 < R ∧ InCone Ω b σ X Y R := by
  obtain ⟨_,_,ρ,hρ,rfl,hreg⟩ := ho
  have hle := closure_minimal (show {x | ρ x < 0} ⊆ {x | ρ x ≤ 0} from
    fun x h => le_of_lt (show ρ x < 0 from h)) (isClosed_le (hρ 1).continuous continuous_const) hz
  have hzero : ρ z = 0 := le_antisymm hle (not_lt.mp hz')
  let D := fderiv ℝ ρ z
  obtain ⟨b,hb⟩ : ∃ b, |D (xy b 0 1)| ≤ |D (xy b 1 0)| := by
    rcases le_total |D (0,1)| |D (1,0)| with ht|ht
    · exact ⟨false,ht⟩
    · exact ⟨true,ht⟩
  let m := |D (xy b 1 0)|
  have hm : 0 < m := by
    by_contra! hn
    have h1 := abs_nonpos_iff.mp hn
    have h2 := abs_nonpos_iff.mp (hb.trans hn)
    apply hreg z hzero
    change D = 0
    apply ContinuousLinearMap.ext
    intro p
    obtain ⟨x,y,rfl⟩ := xy_repr b p
    simp [split_map D b x y,h1,h2]
  obtain ⟨σ,hs,hσ⟩ : ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ D (xy b 1 0) = -σ*m := by
    rcases le_total 0 (D (xy b 1 0)) with h|h
    · exact ⟨-1,.inl rfl,by simp [m,abs_of_nonneg h]⟩
    · exact ⟨1,.inr rfl,by simp [m,abs_of_nonpos h]⟩
  obtain ⟨X,Y,hxy⟩ := xy_repr b z
  have hd : HasStrictFDerivAt ρ D z :=
    (hρ 1).contDiffAt.hasStrictFDerivAt (by simp)
  have hn : σ * D (xy b 1 0) < 0 := by
    rw [hσ]
    rcases hs with rfl|rfl <;> linarith
  obtain ⟨R,hR,hcone⟩ := tangent_cone hd hxy hs hn hb
  exact ⟨b,σ,X,Y,R,hxy,hs,hR,hcone⟩
end NLA.Statements.IE24Planar
end

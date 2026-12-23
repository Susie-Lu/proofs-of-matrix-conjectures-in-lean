import IE24Planar.Injection
import IE24Planar.SumLayer
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Stencil
variable {R x y X Y : ℝ} {b : Bool}

/-- The two grazing cones preserve membership under southeast movement inside the box. -/
lemma southeast (hc : InCone Ω b 1 X Y R) (hd : InCone Ω (!b) (-1) Y X R)
    {u v : ℝ} (hx : |x-X| < R) (hy : |y-Y| < R) (hu : |u-X| < R) (hv : |v-Y| < R)
    (hm : xy b x y ∈ Ω) (h1 : x ≤ u) (h2 : v ≤ y) : xy b u v ∈ Ω := by
  have ha : xy b u y ∈ Ω := hc _ _ _ _ hx hy hu hy hm (by rw [sub_self,abs_zero]; linarith)
  rw [← swap_xy] at ha ⊢
  exact hd _ _ _ _ hy hu hv hu ha (by rw [sub_self,abs_zero]; linarith)

/-- The two grazing cones imply all transport conditions and degree at most six times outgoing mass. -/
lemma geometry_good (ho : SmoothDomain Ω) (hh : 0 < h) (hs : h < R/8)
    (hc : InCone Ω b 1 X Y R) (hd : InCone Ω (!b) (-1) Y X R)
    (p : Pt h Ω) (hp : dist (posn h p.val) (xy b X Y) < R/8) : GoodStencil b p := by
  obtain ⟨i,j,hij⟩ := xy_repr b p.val
  rw [hij,xy_posn,xy_dist,max_lt_iff] at hp
  have hx := box_span hh hs hp.1
  have hy := box_span hh hs hp.2
  obtain ⟨d,hd0,_,ha,hface⟩ := inward_faces ho hh p hij (.inr rfl) hc hx hy
  have hd1 : d ≤ face Ω b h i j :=
    hface _ (shift_in_box hh hs hp.1 ⟨by linarith,by linarith⟩) (by linarith)
  have hu := hd0.trans_le hd1
  have hv := face_nn (Ω := Ω) hh (!b) j i
  have hf : 0 < face Ω (!b) h j i → face Ω b h i j = 1 := by
    intro htop
    have hm : (slice Ω (!b) h (j*h+h/2) (i*h)).Nonempty := by
      by_contra hn
      simp [face,frac,Set.not_nonempty_iff_eq_empty.mp hn] at htop
    obtain ⟨t,ht,hm⟩ := hm
    rw [swap_xy] at hm
    apply full_frac hh
    intro v htv
    exact southeast hc hd (hx t ht) (hy _ ⟨by linarith,le_rfl⟩)
      (hx _ ⟨by linarith,le_rfl⟩) (hy v htv) hm ht.2 htv.2
  refine ⟨?_,by rw [outMass_eq ho hh b p,hij,axialWeight_xy,crossWeight_xy]; linarith⟩
  rw [hij]
  refine ⟨by rw [axialWeight_xy]; exact hu,by rw [crossWeight_xy]; exact hv,by rw [crossWeight_xy]; exact frac_le hh,
    by rw [axialWeight_xy,crossWeight_xy]; exact hf,?_,?_⟩
  · obtain ⟨x,hx',y,hy',hm⟩ := (grid_mem ho hh).mp (hij ▸ p.property : xy b i j ∈ retained h Ω)
    have he : xy b i j + layerStep b = xy b (i+1) (j-1) := by
      cases b <;> simp [xy,layerStep,axialStep,crossStep,Prod.ext_iff] <;> omega
    rw [he,axialWeight_xy,crossWeight_xy]
    have hse := fun {u v : ℝ} (hu : |u-X| < R) (hv : |v-Y| < R) =>
      southeast hc hd (hx x hx') (hy y hy') hu hv hm
    obtain ⟨hx1,hx2⟩ := Set.mem_Icc.mp hx'
    obtain ⟨hy1,hy2⟩ := Set.mem_Icc.mp hy'
    constructor
    · apply full_frac hh
      rintro t ⟨h1,h2⟩
      push_cast at h1 h2 ⊢
      exact hse (shift_in_box hh hs hp.1 ⟨by linarith,by linarith⟩)
        (shift_in_box hh hs hp.2 ⟨by linarith,by linarith⟩) (by linarith) (by linarith)
    · apply full_frac hh
      rintro t ⟨h1,h2⟩
      rw [swap_xy]
      push_cast at h1 h2 ⊢
      exact hse (shift_in_box hh hs hp.1 ⟨by linarith,by linarith⟩)
        (shift_in_box hh hs hp.2 ⟨by linarith,by linarith⟩) (by linarith) (by linarith)
  · have he : xy b i j + crossStep b = xy b i (j+1) := by cases b <;> simp [xy,crossStep]
    have hy' : ∀ t ∈ spanI h ((j+1:ℤ)*h), |t-Y| < R := by
      rintro t ⟨h1,h2⟩
      push_cast at h1 h2
      exact shift_in_box hh hs hp.2 ⟨by linarith,by linarith⟩
    have hv' : face Ω (!b) h j i ≤ 2*face Ω b h i (j+1) :=
      cross_frac hh (.inr rfl) (by ring) hc hx hy' (.inl (by push_cast; ring))
    unfold diffWeight forwardSum
    rw [he,axialWeight_xy,crossWeight_xy,axialWeight_xy,crossWeight_xy]
    have hu' := face_nn (Ω := Ω) hh b i (j+1)
    have hn := face_nn (Ω := Ω) hh (!b) (j+1) i
    rcases hv.eq_or_lt with hz|hz
    · rw [← hz,zero_div,mul_zero]; positivity
    rw [hf hz,← mul_div_assoc]
    have hl : face Ω (!b) h j i ≤ 1 := frac_le hh
    apply le_min
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hu' hv,mul_nonneg hn hv]
end NLA.Statements.IE24Planar
end

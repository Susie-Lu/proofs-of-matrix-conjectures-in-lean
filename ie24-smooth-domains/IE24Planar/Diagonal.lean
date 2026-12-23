import IE24Planar.Two
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Stencil
variable {z : ℝ × ℝ} {R σ x y X Y : ℝ} {b : Bool}

/-- Within the ball, diagonal translations of the indicated sign preserve membership. -/
def Diag (Ω : Set (ℝ × ℝ)) (z : ℝ × ℝ) (R σ : ℝ) : Prop :=
  ∀ u v : ℝ × ℝ, dist u z < R → dist v z < R → u ∈ Ω →
    ∀ t : ℝ, 0 ≤ σ*t → v-u = (t,t) → v ∈ Ω

/-- With h and center offset below R/8, shifts of at most 2h stay in the radius-R box. -/
lemma shift_in_box (hh : 0 < h) (hs : h < R/8) (hx : |x-X| < R/8)
    {u : ℝ} (hu : x-2*h ≤ u ∧ u ≤ x+2*h) : |u-X| < R := by
  rw [abs_lt] at hx ⊢
  constructor <;> linarith

/-- The whole coordinate span of a nearby cell stays in the box. -/
lemma box_span (hh : 0 < h) (hs : h < R/8) (hx : |x-X| < R/8) :
    ∀ t ∈ spanI h x, |t-X| < R := by
  rintro t ⟨h1,h2⟩
  exact shift_in_box hh hs hx ⟨by linarith,by linarith⟩

/-- Reflection into a finite-length set bounds the original length by the target length. -/
lemma mirror {s t : Set ℝ} (d : ℝ) (ht : volume t ≠ ⊤)
    (hm : ∀ u ∈ s, d-u ∈ t) : volume.real s ≤ volume.real t := by
  apply ENNReal.toReal_mono ht
  have he := (volume.measurePreserving_sub_left d).measure_preimage_emb
    (MeasurableEquiv.subLeft d).measurableEmbedding t
  exact (measure_mono (show s ⊆ (fun u => d-u) ⁻¹' t from hm)).trans he.le

/-- Diagonal monotonicity compares the negative axial and positive transverse faces by reflection. -/
lemma matched (hh : 0 < h) (hs : h < R/8) (hc : dist (xy b x y) z < R/8)
    (hm : Diag Ω z R σ) (hσ : σ = 1 ∨ σ = -1) :
    σ * frac Ω b h (x-h/2) y ≤ σ * frac Ω (!b) h (y+h/2) x := by
  have near (u v : ℝ) (hu : u ∈ spanI h x) (hv : v ∈ spanI h y) :
      dist (xy b u v) z < R := by
    apply lt_of_le_of_lt (dist_triangle _ (xy b x y) _)
    rw [xy_dist]
    obtain ⟨_,_⟩ := Set.mem_Icc.mp hu
    obtain ⟨_,_⟩ := Set.mem_Icc.mp hv
    have hx : |u-x| ≤ h/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hy : |v-y| ≤ h/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith [max_le hx hy]
  have sw (u v : ℝ) : xy (!b) v u = xy b u v := by cases b <;> rfl
  rcases hσ with rfl|rfl
  · rw [one_mul,one_mul]
    apply div_le_div_of_nonneg_right _ hh.le
    apply mirror (x+y) slice_fin
    rintro t ⟨ht,hΩ⟩
    obtain ⟨ht1,ht2⟩ := Set.mem_Icc.mp ht
    have hu : x+y-t ∈ spanI h x := ⟨by linarith,by linarith⟩
    refine ⟨hu,?_⟩
    rw [sw]
    apply hm _ _ (near _ _ ⟨le_rfl,by linarith⟩ ht) (near _ _ hu ⟨by linarith,le_rfl⟩)
      hΩ (y+h/2-t) (by linarith)
    cases b <;> simp [xy,Prod.ext_iff] <;> ring
  · rw [neg_one_mul,neg_one_mul,neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ hh.le
    apply mirror (x+y) slice_fin
    rintro t ⟨ht,hΩ⟩
    obtain ⟨ht1,ht2⟩ := Set.mem_Icc.mp ht
    have hu : x+y-t ∈ spanI h y := ⟨by linarith,by linarith⟩
    refine ⟨hu,?_⟩
    rw [sw] at hΩ
    apply hm _ _ (near _ _ ht ⟨by linarith,le_rfl⟩) (near _ _ ⟨le_rfl,by linarith⟩ hu)
      hΩ (x-h/2-t) (by linarith)
    cases b <;> simp [xy,Prod.ext_iff] <;> ring

/-- Positive diagonal monotonicity gives nonpositive imbalance and negative monotonicity reverses
the sign. -/
lemma flux_sign (ho : SmoothDomain Ω) (hh : 0 < h) (hs : h < R/8)
    (hm : Diag Ω z R σ) (hσ : σ = 1 ∨ σ = -1)
    (p : Pt h Ω) (hp : dist (posn h p.val) z < R/8) : σ*imbalance p ≤ 0 := by
  let i := p.val.1
  let j := p.val.2
  have h1 := matched (b := false) (x := i*h) (y := j*h) hh hs hp hm hσ
  have h2 := matched (b := true) (x := j*h) (y := i*h) hh hs hp hm hσ
  have he : p.val = xy false i j := rfl
  rw [imbalance,diag_faces ho hh p he,outMass_eq ho hh false p,he,axialWeight_xy,crossWeight_xy,left_face,left_face]
  simp only [Bool.not_true,Bool.not_false,face] at h1 h2 ⊢
  linarith only [h1,h2]
end NLA.Statements.IE24Planar
end

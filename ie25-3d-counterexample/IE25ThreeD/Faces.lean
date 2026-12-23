import IE25ThreeD.Graph
import IE25ThreeD.Cap
/-! # Relative balance of transverse weights near grazing -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory Filter
open scoped Classical Topology
variable {h : ℝ}

/-- The x-face weight is the normalized area of its planar patch. -/
lemma wX_frac (p : Pt h) :
    wX h p.val = frac h (p.val.2.1*h) (p.val.2.2*h) (p.val.1*h) := by
  unfold wX frac patch seg
  rw [measureReal_def]
  congr 3
  ext b
  simp only [Set.mem_ofPred_eq]
  rw [add_assoc,add_comm (_^2) (b.1^2+b.2^2)]

/-- The y-face weight is the normalized area of its planar patch. -/
lemma wY_frac (p : Pt h) :
    wY h p.val = frac h (p.val.1*h) (p.val.2.2*h) (p.val.2.1*h) := by
  unfold wY frac patch seg
  rw [measureReal_def]
  congr 3
  ext b
  simp only [Set.mem_ofPred_eq]
  rw [add_right_comm]

/-- The z-face weight is the normalized area of its planar patch. -/
lemma wZ_frac (p : Pt h) :
    wZ h p.val = frac h (p.val.1*h) (p.val.2.1*h) (p.val.2.2*h) := rfl

/-- Every retained cube in the indicated cap geometry has positive x-face area. -/
lemma cap_x_pos (hh : 0 < h) (p : Pt h) (hx : (p.val.1:ℝ)*h+h/2 ≤ -(1/2)) :
    0 < wX h p.val ∧ wX h p.val ≤ outMass p := by
  obtain ⟨⟨x,y,z⟩,⟨hx',hy,hz⟩,hd⟩ := (mem_retained_iff hh p.val).mp p.property
  change x^2+y^2+z^2 < 1 at hd
  have ha : x ≤ (p.val.1:ℝ)*h+h/2 := hx'.2
  have hx2 : ((p.val.1:ℝ)*h+h/2)^2 ≤ x^2 := by nlinarith
  obtain ⟨q,hq,hw⟩ := plusX hh p y z hy hz (by linarith)
  rw [← W_X hq]
  exact ⟨hw,forward_le_outMass hh p q⟩

/-- The cap has positive outgoing mass, a dominant x-face and relative transverse imbalance bounded by a
constant times |v|. -/
theorem cap_face_bounds : FacesPart := by
  intro D hD
  refine ⟨256,by norm_num,?_⟩
  filter_upwards [cap_small D] with h ha
  obtain ⟨hh,hs,hd⟩ := ha
  intro p hc
  obtain ⟨hx,hy,hy',hz,hz'⟩ := cap_coords hh hs hd p hc
  have hw := cap_x_pos hh p hx
  rw [wX_frac] at hw
  rw [wX_frac,wY_frac,wZ_frac]
  obtain ⟨h1,h2,h3,h4⟩ := face_compare hh hx hy hy' hz hz'
  have hp := hw.1.trans_le hw.2
  refine ⟨hp,h1,h2,?_⟩
  let Y := (p.val.2.1:ℝ)*h
  let Z := (p.val.2.2:ℝ)*h
  let X := (p.val.1:ℝ)*h
  by_cases hv : 0 < frac h X Z Y ∨ 0 < frac h X Y Z
  · have hl := (h4 hv).trans hw.2
    have hdiff : |Y-Z| = |v p| * Real.sqrt 2 := by
      rw [v,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt 2),
        div_mul_cancel₀ _ (by positivity)]
      unfold Y Z
      rw [sub_mul]
    apply h3.trans
    rw [hdiff]
    have hr : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hl (abs_nonneg (v p)),
      mul_le_mul_of_nonneg_left hr (abs_nonneg (v p))]
  · push Not at hv
    have hn (a b : ℝ) : 0 ≤ frac h X a b := div_nonneg measureReal_nonneg (sq_nonneg _)
    rw [le_antisymm hv.1 (hn Z Y),le_antisymm hv.2 (hn Y Z),sub_zero,abs_zero]
    positivity

end NLA.Statements.IE25ThreeD
end

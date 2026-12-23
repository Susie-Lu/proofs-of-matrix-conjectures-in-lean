import IE25ThreeD.FaceGeom
/-! # Comparison of lost and gained projections by circular slices -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory
open scoped Classical ENNReal
variable {x y z c a b h : ℝ}

/-- Each planar patch is Lebesgue measurable. -/
lemma measurable_patch : MeasurableSet (patch h x z y) := by
  have h1 : MeasurableSet (seg x h) := measurableSet_Icc
  have h2 : MeasurableSet (seg z h) := measurableSet_Icc
  exact (measurable_fst h1).inter ((measurable_snd h2).inter
    (measurableSet_lt (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1^2+p.2^2+(y+h/2)^2)) measurable_const))

/-- Slice of the projection lost between the two y-faces. -/
def lostY (h x y z c : ℝ) :=
  (fun t => (t,c)) ⁻¹' (patch h x z (y-h) \ patch h x z y)

/-- Slice of the projection gained between the two x-faces. -/
def gainX (h x y z c : ℝ) :=
  (fun t => (t,c)) ⁻¹' (patch h y z x \ patch h y z (x-h))

/-- Height of the positive circular arc at a fixed third coordinate. -/
def radY (c a : ℝ) := Real.sqrt (1-c^2-a^2)

/-- A lost abscissa has circular height between the two y endpoints. -/
lemma lostY_info (hy : 0 < y-h/2) (ha : a ∈ lostY h x y z c) :
    x-h/2 ≤ a ∧ a ≤ x+h/2 ∧ c ∈ seg z h ∧ y-h/2 < radY c a ∧
    radY c a ≤ y+h/2 ∧ radY c a ^ 2 = 1-c^2-a^2 := by
  obtain ⟨⟨⟨hl,hu⟩,hz,hi⟩,ho⟩ := ha
  change a^2+c^2+(y-h+h/2)^2 < 1 at hi
  have ho' : 1 ≤ a^2+c^2+(y+h/2)^2 := le_of_not_gt (fun ht => ho ⟨⟨hl,hu⟩,hz,ht⟩)
  have he : radY c a ^ 2 = 1-c^2-a^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (y-h+h/2)])
  have hr : 0 ≤ radY c a := Real.sqrt_nonneg _
  refine ⟨hl,hu,hz,?_,?_,he⟩
  · nlinarith
  · have hh : 0 ≤ h := by
      change x-h/2 ≤ a at hl
      change a ≤ x+h/2 at hu
      linarith
    nlinarith

/-- Two lost abscissae span a distance controlled by the gained slice length and the ratio of endpoint
coordinates. -/
lemma slice_pair (hx : x+h/2 < 0) (hy : 0 < y-h/2)
    (ha : a ∈ lostY h x y z c) (hb : b ∈ lostY h x y z c) (hab : a ≤ b) :
    edist a b ≤ ENNReal.ofReal ((y+h/2)/(-(x+h/2))) * volume (gainX h x y z c) := by
  obtain ⟨hal,hau,hc,hra,hra',hea⟩ := lostY_info hy ha
  obtain ⟨hbl,hbu,_,hrb,hrb',heb⟩ := lostY_info hy hb
  have hr : radY c a ≤ radY c b := by
    have hsq : a^2 ≥ b^2 := by nlinarith
    nlinarith
  have hsub : Set.Ioo (radY c a) (radY c b) ⊆ gainX h x y z c := by
    intro t ht
    obtain ⟨hta,htb⟩ := ht
    have htseg : t ∈ seg y h := ⟨by linarith,by linarith⟩
    have hxa : (x-h/2)^2 ≥ a^2 := by nlinarith
    have hxb : (x+h/2)^2 ≤ b^2 := by nlinarith
    have ht1 : t^2 < radY c b ^ 2 := by nlinarith
    have ht2 : radY c a ^ 2 < t^2 := by nlinarith
    refine ⟨⟨htseg,hc,?_⟩,?_⟩
    · change t^2+c^2+(x+h/2)^2 < 1
      linarith
    · intro hm
      have hn : t^2+c^2+(x-h+h/2)^2 < 1 := hm.2.2
      linarith
  have hs : b-a ≤ (y+h/2)/(-(x+h/2)) * (radY c b-radY c a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right (show 2*(-(x+h/2)) ≤ -a-b by linarith)
        (sub_nonneg.mpr hab),hea,heb,
      mul_le_mul_of_nonneg_right (show radY c b+radY c a ≤ 2*(y+h/2) by linarith)
        (sub_nonneg.mpr hr)]
  rw [edist_dist,Real.dist_eq,abs_of_nonpos (by linarith),neg_sub]
  apply (ENNReal.ofReal_le_ofReal hs).trans
  rw [ENNReal.ofReal_mul (by exact div_nonneg (by linarith) (by linarith)),← Real.volume_Ioo]
  exact mul_le_mul_right (measure_mono hsub) _

/-- The length lost in a y slice is at most the endpoint ratio times the length gained in x. -/
lemma flux_slice (hx : x+h/2 < 0) (hy : 0 < y-h/2) (z c : ℝ) :
    volume (lostY h x y z c) ≤
      ENNReal.ofReal ((y+h/2)/(-(x+h/2))) * volume (gainX h x y z c) := by
  apply (Real.volume_le_diam _).trans
  apply Metric.ediam_le
  intro a ha b hb
  rcases le_total a b with hab|hab
  · exact slice_pair hx hy ha hb hab
  · rw [edist_comm]; exact slice_pair hx hy hb ha hab

/-- Integrating the slice inequality controls the y-face loss by the x-face gain. -/
theorem flux_compare (hh : 0 < h) (hx : x+h/2 < 0) (hy : 0 < y-h/2) (z : ℝ) :
    0 ≤ frac h x z (y-h) - frac h x z y ∧
    frac h x z (y-h) - frac h x z y ≤
      ((y+h/2)/(-(x+h/2))) * (frac h y z x - frac h y z (x-h)) := by
  have hy' : patch h x z y ⊆ patch h x z (y-h) := by
    rintro p ⟨ha,hb,hc⟩
    refine ⟨ha,hb,?_⟩
    nlinarith
  have hx' : patch h y z (x-h) ⊆ patch h y z x := by
    rintro p ⟨ha,hb,hc⟩
    refine ⟨ha,hb,?_⟩
    nlinarith
  unfold frac
  rw [← sub_div,← sub_div,← measureReal_sdiff hy' measurable_patch patch_fin,
    ← measureReal_sdiff hx' measurable_patch patch_fin,← mul_div_assoc]
  refine ⟨div_nonneg measureReal_nonneg (sq_nonneg _),div_le_div_of_nonneg_right ?_ (sq_nonneg _)⟩
  have hm : volume (patch h x z (y-h) \ patch h x z y) ≤
      ENNReal.ofReal ((y+h/2)/(-(x+h/2))) * volume (patch h y z x \ patch h y z (x-h)) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply_symm (measurable_patch.diff measurable_patch),
      Measure.prod_apply_symm (measurable_patch.diff measurable_patch),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (flux_slice hx hy z)
  have ht : volume (patch h y z x \ patch h y z (x-h)) ≠ ∞ :=
    ne_top_of_le_ne_top patch_fin (measure_mono Set.sdiff_subset)
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))] at hu
  exact hu

end NLA.Statements.IE25ThreeD
end

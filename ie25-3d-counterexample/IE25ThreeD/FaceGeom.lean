import IE25ThreeD.Parts
/-! # Area comparisons by translation of planar patches -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory
open scoped Classical
variable {x y z h : ℝ}

/-- Closed interval of length h about a coordinate. -/
def seg (x h : ℝ) := Set.Icc (x-h/2) (x+h/2)

/-- Part of a positive face lying inside the ball, in planar coordinates. -/
def patch (h x z y : ℝ) := {p : ℝ × ℝ | p.1 ∈ seg x h ∧ p.2 ∈ seg z h ∧
    p.1^2 + p.2^2 + (y+h/2)^2 < 1}

/-- Area of the patch divided by h². -/
def frac (h x z y : ℝ) := volume.real (patch h x z y) / h^2

/-- A face patch has finite area. -/
lemma patch_fin : volume (patch h x z y) ≠ ⊤ := by
  apply ne_of_lt
  exact lt_of_le_of_lt (measure_mono (show patch h x z y ⊆ seg x h ×ˢ seg z h
    from fun _ hp => ⟨hp.1,hp.2.1⟩)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- Rectangle area is the product of its side lengths. -/
lemma rect_area {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Set.Icc a b ×ˢ Set.Icc c d) = (b-a)*(d-c) := by
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr hcd)]

/-- Interchanging planar coordinates preserves the face fraction. -/
lemma frac_swap (h x z y : ℝ) : frac h x z y = frac h z x y := by
  have he : patch h x z y = Prod.swap ⁻¹' patch h z x y := by
    ext p
    simp only [patch, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm (p.2^2), and_left_comm]
  unfold frac
  rw [he,measureReal_def,measureReal_def,Measure.volume_eq_prod]
  have hh : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.prod volume)
      (volume.prod volume) := Measure.measurePreserving_swap
  rw [hh.measure_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding]

/-- The positive x-face dominates the positive y-face in the indicated octant. -/
lemma frac_order (hx : x+h/2 ≤ -(1/2)) (hy : 1/4 ≤ y-h/2) :
    frac h x z y ≤ frac h y z x := by
  have hs : patch h x z y ⊆ (fun p : ℝ × ℝ => p+(y-x,0)) ⁻¹' patch h y z x := by
    rintro ⟨a,b⟩ ⟨⟨hl,hu⟩,hb,hd⟩
    change x-h/2 ≤ a at hl
    change a ≤ x+h/2 at hu
    change a^2+b^2+(y+h/2)^2 < 1 at hd
    change a+(y-x) ∈ seg y h ∧ b+0 ∈ seg z h ∧ (a+(y-x))^2+(b+0)^2+(x+h/2)^2 < 1
    rw [add_zero]
    refine ⟨⟨by linarith,by linarith⟩,hb,?_⟩
    have ha : (x+h/2)^2 ≤ a^2 := by nlinarith
    have hc : (a+(y-x))^2 ≤ (y+h/2)^2 := by
      apply pow_le_pow_left₀ <;> linarith
    linarith
  apply div_le_div_of_nonneg_right _ (sq_nonneg h)
  have hm := measureReal_mono (μ := volume) hs (by rw [measure_preimage_add_right]; exact patch_fin)
  simpa only [measureReal_def,measure_preimage_add_right] using hm

/-- A positive y-face forces at least a sixty-fourth of the x-face inside the ball. -/
lemma frac_large (hh : 0 < h) (hx : x+h/2 ≤ -(1/2)) (hy : 1/4 ≤ y-h/2)
    (hz : 1/4 ≤ z-h/2) (hz' : z+h/2 ≤ 1) (hv : 0 < frac h x z y) :
    1/64 ≤ frac h y z x := by
  have hn : (patch h x z y).Nonempty := by
    by_contra hn
    simp [frac, Set.not_nonempty_iff_eq_empty.mp hn] at hv
  obtain ⟨⟨a,b⟩,⟨_,ha⟩,⟨hb,hb'⟩,hd⟩ := hn
  change a ≤ x+h/2 at ha
  change z-h/2 ≤ b at hb
  change b ≤ z+h/2 at hb'
  change a^2+b^2+(y+h/2)^2 < 1 at hd
  have hs : Set.Icc (y-h/2) y ×ˢ Set.Icc (z-h/2) (z-h/2+h/32) ⊆ patch h y z x := by
    rintro ⟨c,d⟩ ⟨⟨hc,hc'⟩,⟨hd1,hd2⟩⟩
    change y-h/2 ≤ c at hc
    change c ≤ y at hc'
    change z-h/2 ≤ d at hd1
    change d ≤ z-h/2+h/32 at hd2
    refine ⟨⟨hc,show c ≤ y+h/2 by linarith⟩,⟨hd1,show d ≤ z+h/2 by linarith⟩,?_⟩
    change c^2+d^2+(x+h/2)^2 < 1
    have ha' : (x+h/2)^2 ≤ a^2 := by nlinarith
    have hcy : c^2+h/4 ≤ (y+h/2)^2 := by
      nlinarith [mul_le_mul (show h/2 ≤ y+h/2-c by linarith)
        (show 1/2 ≤ y+h/2+c by linarith) (by norm_num) (by linarith)]
    have hdz : d^2 ≤ b^2+h/16 := by
      nlinarith [mul_le_mul (show d-b ≤ h/32 by linarith)
        (show d+b ≤ 2 by linarith) (by linarith) (by positivity)]
    linarith
  have hm := measureReal_mono hs patch_fin
  rw [rect_area (by linarith) (by linarith)] at hm
  rw [frac, le_div_iff₀ (by positivity)]
  linarith

/-- The y-face fraction exceeds the z-face fraction by at most twice the centre coordinate difference in
absolute value. -/
lemma frac_shift (hh : 0 < h) (hx : x+h/2 ≤ -(1/2)) (y z : ℝ) :
    frac h x z y ≤ frac h x y z + 2*|y-z| := by
  let b := 2*h*|y-z|
  have hb : 0 ≤ b := by unfold b; positivity
  let T := (fun p : ℝ × ℝ => p+(b,y-z)) ⁻¹' patch h x y z
  let S := Set.Icc (x+h/2-b) (x+h/2) ×ˢ seg z h
  have hs : patch h x z y ⊆ T ∪ S := by
    rintro ⟨a,d⟩ ⟨⟨hl,hu⟩,⟨hd,hd'⟩,ha⟩
    change x-h/2 ≤ a at hl
    change a ≤ x+h/2 at hu
    change z-h/2 ≤ d at hd
    change d ≤ z+h/2 at hd'
    change a^2+d^2+(y+h/2)^2 < 1 at ha
    by_cases hc : x+h/2-b ≤ a
    · exact Or.inr ⟨⟨hc,hu⟩,hd,hd'⟩
    left
    change a+b ∈ seg x h ∧ d+(y-z) ∈ seg y h ∧ (a+b)^2+(d+(y-z))^2+(z+h/2)^2 < 1
    refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
    have hax : (a+b)^2+b ≤ a^2 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb (show 2*a+b+1 ≤ 0 by linarith)]
    have hdz : (d+(y-z))^2+(z+h/2)^2 ≤ d^2+(y+h/2)^2+b := by
      have hm := mul_le_mul (neg_le_abs (y-z))
        (show z+h/2-d ≤ h by linarith) (by linarith) (abs_nonneg _)
      unfold b
      linarith
    linarith
  have ht : volume T ≠ ⊤ := by unfold T; rw [measure_preimage_add_right]; exact patch_fin
  have hsf : volume S ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hm := (measureReal_mono (μ := volume) hs (measure_union_ne_top ht hsf)).trans
      (measureReal_union_le T S)
  have hT : volume.real T = volume.real (patch h x y z) := by
    simp only [T,measureReal_def,measure_preimage_add_right]
  have hS : volume.real S = b*h := by
    unfold S seg
    rw [rect_area (by linarith) (by linarith)]
    ring
  rw [hT,hS] at hm
  unfold frac
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  unfold b at hm
  linarith

/-- The x-face dominates both transverse faces, which differ by at most twice the transverse coordinate
gap. -/
theorem face_compare (hh : 0 < h) (hx : x+h/2 ≤ -(1/2)) (hy : 1/4 ≤ y-h/2)
    (hy' : y+h/2 ≤ 1) (hz : 1/4 ≤ z-h/2) (hz' : z+h/2 ≤ 1) :
    frac h x z y ≤ frac h y z x ∧ frac h x y z ≤ frac h y z x ∧
    |frac h x z y - frac h x y z| ≤ 2 * |y-z| ∧
    (0 < frac h x z y ∨ 0 < frac h x y z → 1/64 ≤ frac h y z x) := by
  refine ⟨frac_order hx hy,by rw [frac_swap h y z]; exact frac_order hx hz,?_,?_⟩
  · have hl := frac_shift hh hx z y
    rw [abs_sub_comm z] at hl
    exact abs_le.mpr ⟨by linarith,by linarith [frac_shift hh hx y z]⟩
  · rintro (hv|hv)
    · exact frac_large hh hx hy hz hz' hv
    · rw [frac_swap h y z]
      exact frac_large hh hx hz hy hy' hv

end NLA.Statements.IE25ThreeD
end

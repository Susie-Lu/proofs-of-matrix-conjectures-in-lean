import IE25ThreeD.Flux
/-! # Quantitative imbalance of face flux on the inflow side -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory
open scoped Classical
variable {x y z h d : ℝ}

/-- The two transverse comparisons imply a mass deficit and a bound for the incoming normal combination. -/
lemma margin_aux {U V Z X Y W : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hx' : x ≤ 2) (hu : y+z ≤ x-d/8)
    (ha : 0 ≤ U-X) (hv : V ≤ U) (hz : Z ≤ U)
    (hb : Y-V ≤ y/x*(U-X)) (hc : W-Z ≤ z/x*(U-X)) :
    (X+Y+W) + d*(U-X)/16 ≤ U+V+Z ∧ -2*X+Y+W ≤ 3*(U-X) := by
  have hrel : y/x + z/x ≤ 1-d/16 := by
    rw [← add_div,div_le_iff₀ hx]
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hrel ha
  constructor
  · linarith
  · linarith [mul_nonneg hd.le ha]

/-- Incoming mass falls short by at least δ/16 times the x gain, which also controls the incoming normal
drift. -/
theorem margin (hh : 0 < h) (hd : 0 < d) (hx : x+h/2 ≤ -(1/2)) (hx' : -2 ≤ x+h/2)
    (hy : 1/4 ≤ y-h/2) (hz : 1/4 ≤ z-h/2) (hu : x+y+z+3*h/2 ≤ -d/8) :
    let U := frac h y z x
    let V := frac h x z y
    let Z := frac h x y z
    let X := frac h y z (x-h)
    let Y := frac h x z (y-h)
    let W := frac h x y (z-h)
    0 ≤ U-X ∧ (X+Y+W)+d*(U-X)/16 ≤ U+V+Z ∧ -2*X+Y+W ≤ 3*(U-X) := by
  have ha : 0 ≤ frac h y z x - frac h y z (x-h) := by
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    apply measureReal_mono _ patch_fin
    rintro p ⟨hl,hr,hq⟩
    refine ⟨hl,hr,?_⟩
    nlinarith
  have hb := (flux_compare hh (by linarith : x+h/2 < 0) (by linarith : 0 < y-h/2) z).2
  have hc := (flux_compare hh (by linarith : x+h/2 < 0) (by linarith : 0 < z-h/2) y).2
  rw [frac_swap h z y x,frac_swap h z y (x-h)] at hc
  have hw := frac_order (z:=y) hx hz
  rw [frac_swap h z y x] at hw
  exact ⟨ha,margin_aux hd (by linarith) (by linarith) (by linarith)
    ha (frac_order hx hy) hw hb hc⟩

end NLA.Statements.IE25ThreeD
end

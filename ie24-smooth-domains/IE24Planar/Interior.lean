import IE24Planar.Lines
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology

/-- Physical position of an integer grid point. -/
def posn (h : ℝ) (p : ℤ × ℤ) : ℝ × ℝ := (p.1*h,p.2*h)

/-- Coordinate exchange commutes with multiplication by the mesh width. -/
lemma xy_posn (b : Bool) (i j : ℤ) :
    posn h (xy b i j) = xy b (i*h) (j*h) := by cases b <;> rfl

/-- Rounding down to the grid moves a coordinate by less than one mesh width. -/
lemma round_dist (hh : 0 < h) (x : ℝ) : |(⌊x/h⌋:ℝ)*h-x| < h := by
  rw [abs_lt]
  constructor <;> linarith [(le_div_iff₀ hh).mp (Int.floor_le (x/h)),
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))]

/-- A cell witness is at sup distance at most h/2 from the center. -/
lemma cell_dist {z : ℝ × ℝ} {p : ℤ × ℤ} (hz : z ∈ cell h p) :
    dist (posn h p) z ≤ h/2 := by
  simp only [cell,Set.mem_prod,Set.mem_Icc] at hz
  simp only [posn,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hz
  constructor <;> constructor <;> linarith

/-- An intervening face lies between the two facing sides of the endpoint cells. -/
lemma between_bounds (hh : 0 < h) {i k l : ℤ} (hl : l ∈ betweenI i k) :
    (i*h+h/2 ≤ l*h+h/2 ∧ l*h+h/2 ≤ k*h-h/2) ∨
    (k*h+h/2 ≤ l*h+h/2 ∧ l*h+h/2 ≤ i*h-h/2) := by
  rw [betweenI,mem_Ico] at hl
  have key (a b : ℤ) (hab : a ≤ l ∧ l < b) :
      a*h+h/2 ≤ l*h+h/2 ∧ l*h+h/2 ≤ b*h-h/2 := by
    have ht := mul_le_mul_of_nonneg_right (show (l:ℝ)+1 ≤ b by exact_mod_cast hab.2) hh.le
    constructor <;> linarith [mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ l by exact_mod_cast hab.1) hh.le]
  rcases le_total i k with h1|h1
  · left; exact key _ _ (by simpa [min_eq_left h1,max_eq_right h1] using hl)
  · right; exact key _ _ (by simpa [min_eq_right h1,max_eq_left h1] using hl)

/-- A length-h interval centered in the half box stays in the box when h < R. -/
lemma span_close {t x X R : ℝ} (ht : t ∈ spanI h x)
    (hx : |x-X| < R/2) (hs : h < R) : |t-X| < R := by
  obtain ⟨hl,hu⟩ := Set.mem_Icc.mp ht
  rw [abs_lt] at hx ⊢
  constructor <;> linarith [hx.1,hx.2]

/-- Squared differences with a common nonnegative weight concatenate at cost twice the sum. -/
lemma join_sq {a b c C D : ℝ} (hh : 0 ≤ h) (ha : h*(a-b)^2 ≤ C)
    (hb : h*(b-c)^2 ≤ D) : h*(a-c)^2 ≤ 2*(C+D) := by
  linarith only [ha,hb,mul_nonneg hh (sq_nonneg (a-2*b+c))]

end NLA.Statements.IE24Planar
end

import IE24Planar.Parts
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
namespace Layer

/-- The squared forced average is bounded by the average squares plus a flux difference and twice
the forcing squares. -/
lemma interior (x y e f : ℝ) :
    ((x+y)/2+f-e)^2 ≤ (x^2+y^2)/2 + 2*y*f - 2*x*e + 2*(e^2+f^2) := by
  linarith only [sq_nonneg ((x-y)/2-(e+f))]

/-- At a missing second face, b ≤ min(1,8s) pays for the old squared difference with forcing cost
40. -/
lemma advance {b s : ℝ} (hb : 0 < b) (h1 : b ≤ 1) (h8 : b ≤ 8*s) (y e f : ℝ) :
    b*(y/2+f-e)^2 ≤ y^2/2 + 2*y*f + 40*s*e^2 + 40*f^2 := by
  let z := y/2+f
  have split : b*(z-e)^2 ≤ 2*z^2 + 2*b*e^2 := by
    linarith only [mul_nonneg hb.le (sq_nonneg (z+e)),
      mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg z)]
  unfold z at split
  linarith only [split,mul_le_mul_of_nonneg_right h8 (sq_nonneg e),
    mul_nonneg hb.le (sq_nonneg e),sq_nonneg f]

/-- With 2θ ≤ B ≤ 1 and s ≥ 1 the next difference of weight B absorbs the θ term at forcing cost 40. -/
lemma stay {θ B s : ℝ} (ht : 0 ≤ θ) (hB : 2*θ ≤ B) (h1 : B ≤ 1)
    (hs : 1 ≤ s) (x y e f : ℝ) :
    (θ*x+y/2+f-e)^2 ≤ B*x^2 + y^2/2 + 2*y*f + 40*s*e^2 + 40*f^2 := by
  have hx : 4*θ^2 ≤ B := by nlinarith
  let z := y/2+f
  have split : (θ*x+z-e)^2 ≤ 4*θ^2*x^2 + 4/3*(z-e)^2 := by
    linarith only [sq_nonneg (3*(θ*x)-(z-e))]
  have force : 4/3*(z-e)^2 ≤ 2*z^2+4*e^2 := by
    linarith only [sq_nonneg (z+2*e)]
  unfold z at split force
  linarith only [split,force,mul_le_mul_of_nonneg_right hx (sq_nonneg x),
    mul_le_mul_of_nonneg_right hs (sq_nonneg e),sq_nonneg e,sq_nonneg f]

/-- Scalar hypotheses for a missing second face or a full first face. -/
def Event (b B s θ : ℝ) : Prop :=
  (θ = 0 ∧ 0 ≤ B ∧ 0 < b ∧ b ≤ 1 ∧ b ≤ 8*s) ∨
  (b = 1 ∧ 1 ≤ s ∧ 0 ≤ θ ∧ 2*θ ≤ B ∧ B ≤ 1)

/-- Either endpoint configuration controls the weighted squared difference by Bx², the next flux and
40se². -/
lemma endpoint {b B s θ : ℝ} (h : Event b B s θ) (x y e f : ℝ) :
    b*(θ*x+y/2+f-e)^2 ≤ B*x^2 + y^2/2 + 2*y*f + 40*s*e^2 + 40*f^2 := by
  rcases h with ⟨rfl,hB,hb,h1,h8⟩|⟨rfl,hs,ht,hB,h1⟩
  · rw [zero_mul,zero_add]
    linarith only [advance hb h1 h8 y e f,mul_nonneg hB (sq_nonneg x)]
  · rw [one_mul]
    exact stay ht hB h1 hs x y e f

/-- Subtract two reconstructed values to express the transverse difference by next differences and
forcing. -/
lemma difference (u v x y z w a b : ℝ) (h : x = v*y + (1-v)*z + a)
    (h' : w = (z+u)/2 + b) :
    w-x = v*(z-y)+(u-z)/2+b-a := by linarith

/-- Two outgoing edge energies split into squared drift over mass and a variance with coefficient
UV/(U+V). -/
lemma variance_bound {U V B : ℝ} (hs : 0 < U+V) (hB : U*V/(U+V) ≤ B)
    (x y z : ℝ) :
    U*(x-z)^2+V*(x-y)^2 ≤ (U*(x-z)+V*(x-y))^2/(U+V) + B*(z-y)^2 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (sq_nonneg (z-y))))
  apply le_of_eq
  field_simp
  ring

end Layer
end NLA.Statements.IE24Planar
end

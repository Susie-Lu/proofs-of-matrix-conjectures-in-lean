import IE24Planar.Transport
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
namespace Layer

/-- Quadratic flux x²/2 + 2xe + 40e² along the layer. -/
def flux (x e : ℝ) := x^2/2+2*x*e+40*e^2

/-- The transverse flux is nonnegative. -/
lemma flux_nn (x e : ℝ) : 0 ≤ flux x e := by
  unfold flux
  linarith [sq_nonneg (x+2*e),sq_nonneg e]

/-- Full and partial pairs obey one weighted transport inequality with flux present only on full
pairs. -/
lemma point {U V B : ℝ} (hu : 0 < U) (hv : 0 ≤ V) (hv' : V ≤ 1)
    (hf : 0 < V → U = 1) (hb : 2*(V/(U+V)) ≤ B) (hb' : B ≤ 1)
    (x y a b : ℝ) :
    min 1 (8*(U+V)) * (V/(U+V)*x+y/2+b-a)^2 +
        (if U = 1 ∧ V = 1 then flux x a else 0) ≤
      B*x^2 + flux y b + 40*((U+V)*a^2) := by
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    norm_num at hb ⊢
    unfold flux
    linarith only [interior x y a b,sq_nonneg a,sq_nonneg b,
      mul_le_mul_of_nonneg_right hb (sq_nonneg x)]
  next =>
    have he : Event (min 1 (8*(U+V))) B (U+V) (V/(U+V)) := by
      rcases hv.eq_or_lt with h|h
      · subst V
        simp at hb
        exact .inl ⟨by simp,hb,by positivity,min_le_left _ _,min_le_right _ _⟩
      · have h1 := hf h
        exact .inr ⟨min_eq_left (by linarith),by linarith,by positivity,hb,hb'⟩
    unfold flux
    linarith only [endpoint he x y a b]

/-- Recover a value as the weighted successor average plus normalized drift. -/
lemma reconstruct {U V : ℝ} (hs : 0 < U+V) (x y z : ℝ) :
    x = V/(U+V)*y + (1-V/(U+V))*z + (U*(x-z)+V*(x-y))/(U+V) := by
  field_simp
  ring
end Layer

end NLA.Statements.IE24Planar
end

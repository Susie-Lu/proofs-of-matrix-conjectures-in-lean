import IE24Planar.Inward
import IE24Planar.Quadratic
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}

/-- Forward differences on a half-open integer interval sum to the endpoint difference. -/
lemma telescope_int (f : ℤ → ℝ) {i t : ℤ} (ht : i ≤ t) :
    ∑ z ∈ Ico i t, (f (z+1) - f z) = f t - f i := by
  have hj : ∑ z ∈ Ico i t, f (z+1) = ∑ z ∈ Ioc i t, f z := by
    apply sum_bij' (fun z _ => z+1) (fun z _ => z-1)
    all_goals intro z hz; simp only [mem_Ico,mem_Ioc] at hz ⊢ <;> first | rfl | omega
  rw [sum_sub_distrib,hj]
  linarith [add_sum_Ioc_eq_sum_Icc (f := f) ht,sum_Ico_add_eq_sum_Icc (f := f) ht]

/-- Lower indices of the unit steps between two integers, in either order. -/
def betweenI (i k : ℤ) := Ico (min i k) (max i k)

end NLA.Statements.IE24Planar
end

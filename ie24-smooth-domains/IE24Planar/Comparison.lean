import IE24Planar.Lower
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}

/-- Pivot surplus remaining after subtracting the contributions propagated from predecessors. -/
def residual (e : Pt h Ω → ℝ) (p : Pt h Ω) :=
  e p - outMass p - ∑ q, forward q p / e q * (e q - outMass q)

/-- The residual equals the pivot minus the degree plus the incoming full elimination correction. -/
lemma residual_eq (hp : ∀ p, 0 < e p) (p : Pt h Ω) :
    residual e p = e p - a h Ω p + ∑ q, forward q p / e q * outMass q := by
  have hx : (∑ q, forward q p / e q * (e q - outMass q)) =
      (∑ q, forward q p) - ∑ q, forward q p / e q * outMass q := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    have := hp q
    field_simp
  rw [residual,hx,a_eq]
  ring

/-- RILU leaves a residual equal to the sum of r W(s−W)/e over incoming edges. -/
lemma rilu_residual (hh : 0 < h) (hp : ∀ p, 0 < e p) (he : IsRILU h Ω r e) (p : Pt h Ω) :
    residual e p = ∑ q, r * (forward q p * (outMass q-forward q p)) / e q := by
  rw [residual_eq hp, rilu_eq hh he p, sub_right_comm,sub_self,zero_sub,neg_add_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  ring

/-- At equal positive perturbations the PMILU residual dominates the RILU residual. -/
lemma residual_compare (hh : 0 < h) (hs : GraphOK h Ω) (hr : 0 < r)
    (he : IsRILU h Ω r e) (hf : IsPMILU h Ω r f) (p : Pt h Ω) :
    residual e p ≤ residual f p := by
  have hp := pivot_pos hh hs hr (.inl he)
  have hq := pivot_pos hh hs hr (.inr hf)
  rw [rilu_residual hh hp he,residual_eq hq]
  calc
    _ ≤ ∑ q, r * forward q p := by
      refine sum_le_sum fun q _ => (div_le_iff₀ (hp q)).mpr ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (forward_nonneg hh q p)).trans (surplus hh hr (.inl he) q))
        (mul_nonneg hr.le (forward_nonneg hh q p))
    _ ≤ _ := by
      have ht := pmilu_ge hh hr hf p
      rw [sum_sub_distrib,← sum_mul] at ht
      rw [← mul_sum,a_eq]
      linarith

/-- Monotonicity of pivots and residuals gives the quadratic form ordering M_R ≤ M_P. -/
theorem compare_forms : ComparisonPart := by
  intro Ω h r e f hh hs hr _ he hf x
  have hp := pivot_pos hh hs hr (.inl he)
  have hq := pivot_pos hh hs hr (.inr hf)
  have hres := residual_compare hh hs hr he hf
  have hm (p) : e p ≤ f p := by
    induction p using (measure GridOrder.rank).wf.induction with
    | h p ih =>
      have hle := hres p
      rw [residual_eq hp,residual_eq hq] at hle
      have aux : ∑ q, forward q p / f q * outMass q ≤ ∑ q, forward q p / e q * outMass q := by
        refine sum_le_sum fun q _ => ?_
        rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
        · simp [← hz]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hz.le (hp q) (ih q (rank_lt (before_of_forward_pos hz)))) (outMass_nonneg hh q)
      linarith
  rw [energy_eq hp,energy_eq hq]
  apply add_le_add
  · refine sum_le_sum fun p _ => ?_
    rw [row_eq hp,row_eq hq]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (variance_nonneg hh x p) (hp p) (hm p)) _
  · exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hres p) (sq_nonneg _)

/-- For RILU with 0 < r < 1, the diagonal residual covers enough variance to give r A ≤ 2 M. -/
lemma elementary_rilu (hh : 0 < h) (hs : GraphOK h Ω) (hr : 0 < r) (hr' : r < 1)
    (he : IsRILU h Ω r e) (x : Pt h Ω → ℝ) :
    r * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤ 2 * (x ⬝ᵥ (M h Ω e *ᵥ x)) := by
  have hp := pivot_pos hh hs hr (.inl he)
  have hx : (∑ p, residual e p * x p^2) =
      ∑ q, r*(∑ p, forward q p * (outMass q-forward q p) * x p^2) / e q := by
    simp only [rilu_residual hh hp he,sum_mul,mul_sum,sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
    ring
  rw [A_energy,energy_eq hp]
  change _ ≤ 2 * ((∑ p, rowEnergy e x p) + ∑ p, residual e p * x p^2)
  rw [hx,← sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hn : 0 ≤ rowEnergy e x p := by
    have hQ : 0 ≤ edgeEnergy x p := sum_nonneg fun q _ => mul_nonneg (forward_nonneg hh p q) (sq_nonneg _)
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr (surplus hh hr (.inl he) p)) hQ)
      (sq_nonneg _)) (hp p).le
  have ht := mul_le_mul_of_nonneg_right (show r ≤ 2 by linarith) hn
  rw [row_eq hp] at ht ⊢
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (variance_upper hh x p) hr.le) (hp p).le
  simp only [div_eq_mul_inv] at hv ht ⊢
  linarith only [hv,ht]

end NLA.Statements.IE24Planar
end

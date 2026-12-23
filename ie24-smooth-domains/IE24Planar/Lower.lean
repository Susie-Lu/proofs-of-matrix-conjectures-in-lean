import IE24Planar.Quadratic
/-! The upper estimate for the preconditioner, modulo constants. -/

set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset
open scoped Classical
open GridOrder
variable {h : ℝ} {Ω : Set (ℝ × ℝ)}

variable {e : Pt h Ω → ℝ} {r : ℝ}

/-- A cell has nonnegative weighted degree. -/
lemma diag_nn (hh : 0 < h) (p : Pt h Ω) : 0 ≤ a h Ω p := by
  rw [a_eq]
  exact add_nonneg (outMass_nonneg hh p) (sum_nonneg fun q _ => forward_nonneg hh q p)

/-- Even at the first point PMILU is bounded by the perturbed update. -/
lemma pmilu_upper (hh : 0 < h) (hr : 0 < r) (he : IsPMILU h Ω r e) (p : Pt h Ω) :
    e p ≤ (1+r)*a h Ω p - ∑ q, forward q p / e q * outMass q := by
  rw [he p]
  split_ifs with hp
  · have hz (q : Pt h Ω) : forward q p = 0 := ite_eq_right (hp q)
    simp only [hz,zero_div,zero_mul,sum_const_zero,sub_zero]
    nlinarith [mul_nonneg hr.le (diag_nn hh p)]
  rw [sum_filter]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro q _
  rw [w_symm p.val q.val,out_sum]
  by_cases hb : Before q p
  · have hw : forward q p = w h Ω q.val p.val := ite_eq_left hb
    rw [← hw]
    rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
    · simp [← hz]
    · rw [ite_eq_left ⟨hb,hz⟩]
  · simp [forward,hb]

/-- For either recurrence the diagonal residual is at most the perturbation times the degree. -/
lemma residual_upper (hh : 0 < h) (hs : GraphOK h Ω) (hr : 0 < r)
    (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e) (p : Pt h Ω) :
    e p - outMass p - ∑ q, forward q p / e q * (e q - outMass q) ≤ r * a h Ω p := by
  have hp := pivot_pos hh hs hr he
  have hu := surplus hh hr he
  have hx : (∑ q, forward q p / e q * (e q - outMass q)) =
      (∑ q, forward q p) - ∑ q, forward q p / e q * outMass q := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    have := hp q
    field_simp
  rw [hx]
  rcases he with he|he
  · have hb : (∑ q, forward q p / e q * outMass q) -
        (∑ q, forward q p / e q * (outMass q - r * (outMass q - forward q p))) ≤
        r * ∑ q, forward q p := by
      rw [← sum_sub_distrib,mul_sum]
      apply sum_le_sum
      intro q _
      have hq := hp q
      have hw := forward_nonneg hh q p
      have hl : outMass q - forward q p ≤ e q := by linarith [hu q]
      have hmul := mul_le_mul_of_nonneg_left hl (mul_nonneg hr.le hw)
      field_simp
      linarith
    linarith [rilu_eq hh he p,a_eq p, mul_le_mul_of_nonneg_left
      (show (∑ q, forward q p) ≤ a h Ω p by rw [a_eq]; exact le_add_of_nonneg_left (outMass_nonneg hh p)) hr.le]
  · linarith [pmilu_upper hh hr he p,a_eq p]

/-- With positive pivots each row contribution is at most its outgoing edge energy. -/
lemma row_upper (hh : 0 < h) (hp : ∀ p, 0 < e p) (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    rowEnergy e x p ≤ edgeEnergy x p := by
  rw [row_eq hp]
  exact sub_le_self _ (div_nonneg (variance_nonneg hh x p) (hp p).le)

/-- Either preconditioner is bounded by A plus the degree diagonal scaled by the perturbation. -/
theorem M_upper (hh : 0 < h) (hs : GraphOK h Ω) (hr : 0 < r)
    (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e) (x : Pt h Ω → ℝ) :
    x ⬝ᵥ (M h Ω e *ᵥ x) ≤ x ⬝ᵥ (A h Ω *ᵥ x) + r * ∑ p, a h Ω p * x p ^ 2 := by
  have hp := pivot_pos hh hs hr he
  rw [energy_eq hp,A_energy,mul_sum]
  apply add_le_add (sum_le_sum fun p _ => row_upper hh hp x p)
  apply sum_le_sum
  intro p _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (residual_upper hh hs hr he p) (sq_nonneg _)

/-- Subtracting a constant preserves A and can only increase M on the M-orthogonal complement. -/
lemma shift_forms (hp : ∀ p, 0 < e p) (x : Pt h Ω → ℝ)
    (ho : x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1 : ℝ))) = 0) (b : ℝ) :
    let y := fun p => x p - b
    x ⬝ᵥ (M h Ω e *ᵥ x) ≤ y ⬝ᵥ (M h Ω e *ᵥ y) ∧ y ⬝ᵥ (A h Ω *ᵥ y) = x ⬝ᵥ (A h Ω *ᵥ x) := by
  let o : Pt h Ω → ℝ := fun _ => 1
  have hm : (M h Ω e).IsSymm := by
    unfold IsSymm M
    simp only [transpose_mul,transpose_add,diagonal_transpose,transpose_transpose]
    rw [add_comm (L h Ω),add_comm (diagonal e) (L h Ω)ᵀ,Matrix.mul_assoc]
  have ho' : o ⬝ᵥ (M h Ω e *ᵥ x) = 0 := hm.dotProduct_mulVec_comm.trans ho
  have hn : 0 ≤ o ⬝ᵥ (M h Ω e *ᵥ o) := by
    rw [M_energy]
    exact sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (hp p).le
  constructor
  · have hy : (fun p => x p - b) = x - b • o := by ext p; simp [o]
    rw [hy]
    change _ ≤ (x - b • o) ⬝ᵥ (M h Ω e *ᵥ (x - b • o))
    change x ⬝ᵥ (M h Ω e *ᵥ o) = 0 at ho
    rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,
      smul_dotProduct,dotProduct_sub,dotProduct_smul,ho,ho',smul_eq_mul,smul_eq_mul,smul_eq_mul]
    linarith [mul_nonneg (sq_nonneg b) hn]
  · rw [A_energy,A_energy]
    simp only [edgeEnergy,show ∀ u v : ℝ, u-b-(v-b) = u-v from fun _ _ => by ring]

/-- Shift by a Poincaré center to bound the scaled M form by (1+cP) times A. -/
theorem complement_bound (N : ℕ) : LowerPart N := by
  intro Ω h c P e hh hs hg hc hpc he x ho
  have hr : 0 < c*h^2 := by positivity
  have hp := pivot_pos hh hg hr he
  obtain ⟨b,hb⟩ := hpc x
  obtain ⟨hm,ha⟩ := shift_forms hp x ho b
  have ht := hm.trans (M_upper hh hg hr he _)
  rw [ha] at ht
  have hw : h ^ ((N:ℝ)/12) ≤ 1 := Real.rpow_le_one hh.le hs.le (by positivity)
  apply (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hh.le ((N:ℝ)/12))).trans
  linarith only [mul_le_mul_of_nonneg_right hw (A_nn hh x),mul_le_mul_of_nonneg_left hb hc.le]

end NLA.Statements.IE24Planar
end

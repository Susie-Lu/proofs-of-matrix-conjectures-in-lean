import IE24Planar.Pivots
/-! The quadratic forms and the propagated surplus. -/

set_option autoImplicit false

noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset
open scoped Classical
open GridOrder
variable {h : ℝ} {Ω : Set (ℝ × ℝ)}

/-- Q is the sum of weighted squared differences on outgoing edges. -/
def edgeEnergy (x : Pt h Ω → ℝ) (p : Pt h Ω) := ∑ q, forward p q * (x p - x q)^2

/-- T is the weighted sum of values at successors. -/
def neighborSum (x : Pt h Ω → ℝ) (p : Pt h Ω) := ∑ q, forward p q * x q

/-- g is the sum of weighted differences on outgoing edges. -/
def drift (x : Pt h Ω → ℝ) (p : Pt h Ω) := outMass p * x p - neighborSum x p

/-- U is the weighted sum of squared values at successors. -/
def neighborSquares (x : Pt h Ω → ℝ) (p : Pt h Ω) := ∑ q, forward p q * (x q)^2

/-- Expand Q into its diagonal, mixed and successor terms. -/
lemma Q_expand (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    edgeEnergy x p = outMass p * x p ^ 2 - 2 * x p * neighborSum x p + neighborSquares x p := by
  unfold edgeEnergy outMass neighborSum neighborSquares
  rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

/-- A row of the Neumann operator sums the incident weighted differences. -/
lemma A_row (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    (A h Ω *ᵥ x) p = ∑ q : Pt h Ω, w h Ω p.val q.val * (x p - x q) := by
  have he (q : Pt h Ω) : A h Ω p q * x q =
      (if p = q then a h Ω p * x p else 0) - w h Ω p.val q.val * x q := by
    by_cases hz : p = q
    · subst q; simp [A,w,Prod.ext_iff]
    · simp [A,hz]
  simp only [mulVec,dotProduct,he,sum_sub_distrib,mul_sub, sum_ite_eq,mem_univ,
    ite_true,← sum_mul,a]

/-- Pairing the two orientations counts every edge square exactly once. -/
lemma A_energy (x : Pt h Ω → ℝ) : x ⬝ᵥ (A h Ω *ᵥ x) = ∑ p, edgeEnergy x p := by
  simp only [dotProduct,A_row,← forward_add_reverse,add_mul,sum_add_distrib,mul_add,mul_sum]
  rw [sum_comm (f := fun p q => x p * (forward q p * (x p - x q))),← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

/-- The lower triangular part is minus the transpose of the forward weights. -/
lemma L_eq (p q : Pt h Ω) : L h Ω q p = - forward p q := by
  by_cases hb : Before p q
  · have hn : q ≠ p := fun he => by subst q; exact lt_irrefl _ hb
    simp [L,A,hb,hn,forward,w_symm q.val p.val]
  · simp [L,forward,hb]

/-- The upper factor acts by pivot scaling minus the weighted successor sum. -/
lemma factor_row (x e : Pt h Ω → ℝ) (p : Pt h Ω) :
    ((diagonal e + (L h Ω)ᵀ) *ᵥ x) p = e p * x p - neighborSum x p := by
  rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
  simp [mulVec,dotProduct,L_eq,neighborSum,sub_eq_add_neg]

/-- The quadratic form of M is a sum of squares divided by the pivots. -/
lemma M_energy (x e : Pt h Ω → ℝ) :
    x ⬝ᵥ (M h Ω e *ᵥ x) = ∑ p, (e p * x p - neighborSum x p)^2 / e p := by
  have he : L h Ω + diagonal e = (diagonal e + (L h Ω)ᵀ)ᵀ := by
    rw [transpose_add, transpose_transpose, add_comm]; simp
  rw [M,he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold dotProduct
  apply sum_congr rfl
  intro p _
  rw [mulVec_diagonal,factor_row]
  ring

variable {e : Pt h Ω → ℝ} {r : ℝ}

/-- H is the sum of surplus times Q and squared drift, divided by the pivot. -/
def rowEnergy (e x : Pt h Ω → ℝ) (p : Pt h Ω) :=
  ((e p - outMass p) * edgeEnergy x p + drift x p ^ 2) / e p

/-- After removing H, the residual is diagonal with coefficient k minus propagated surplus. -/
lemma energy_eq (hp : ∀ p, 0 < e p) (x : Pt h Ω → ℝ) :
    x ⬝ᵥ (M h Ω e *ᵥ x) = (∑ p, rowEnergy e x p) +
      ∑ p, (e p - outMass p - ∑ q, forward q p / e q * (e q - outMass q)) * (x p)^2 := by
  have hf (p : Pt h Ω) : (∑ q, forward p q / e p * (e p - outMass p) * x q ^ 2) =
      (e p - outMass p) * neighborSquares x p / e p := by
    rw [neighborSquares,mul_sum,sum_div]
    apply sum_congr rfl
    intros
    ring
  rw [M_energy]
  simp only [sub_mul (e _ - outMass _) (∑ _, _), sum_sub_distrib, sum_mul]
  rw [sum_comm (f := fun p q => forward q p / e q * (e q - outMass q) * x p ^ 2),← add_sub_assoc,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [hf,rowEnergy,Q_expand,drift]
  have he := hp p
  field_simp
  ring

/-- The sum of row contributions is bounded by M since the residual is nonnegative. -/
lemma energy_le (hh : 0 < h) (hs : GraphOK h Ω) (hr : 0 < r)
    (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e) (x : Pt h Ω → ℝ) :
    ∑ p, rowEnergy e x p ≤ x ⬝ᵥ (M h Ω e *ᵥ x) := by
  have hp := pivot_pos hh hs hr he
  rw [energy_eq hp]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro p _
  apply mul_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  apply le_trans _ (le_sub_iff_add_le'.mpr (surplus_step hh hr he p (fun q _ => surplus hh hr he q)))
  apply sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr (forward_le_outMass hh q p))))
    (div_nonneg (forward_nonneg hh q p) (hp q).le)

/-- Outgoing variance times the square of the outgoing mass, expressed as sQ − g². -/
def variance (x : Pt h Ω → ℝ) (p : Pt h Ω) :=
  outMass p * edgeEnergy x p - drift x p ^ 2

/-- Twice the variance numerator is the sum of pairwise squared differences with product weights. -/
lemma variance_eq (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    2*variance x p = ∑ i, ∑ j, forward p i * forward p j * (x i - x j)^2 := by
  have aux (i j) : forward p i * forward p j * (x i - x j)^2 =
      forward p i * x i ^ 2 * forward p j + forward p i * (forward p j * x j ^ 2)
        - 2 * (forward p i * x i) * (forward p j * x j) := by ring
  rw [variance,Q_expand,drift]
  unfold outMass neighborSum neighborSquares
  simp only [aux,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

/-- The outgoing variance numerator is nonnegative. -/
lemma variance_nonneg (hh : 0 < h) (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    0 ≤ variance x p := by
  have ht : 0 ≤ 2*variance x p := by
    rw [variance_eq]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (forward_nonneg hh p i) (forward_nonneg hh p j)) (sq_nonneg _)
  linarith

/-- Bound the variance numerator by twice the successor squares weighted by W(s−W). -/
lemma variance_upper (hh : 0 < h) (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    variance x p ≤ 2*∑ i, forward p i * (outMass p-forward p i) * x i ^ 2 := by
  let b (i j : Pt h Ω) := forward p i * (forward p j - if i = j then forward p j else 0) * x i ^ 2
  have hb (i) : ∑ j, b i j = forward p i * (outMass p-forward p i) * x i ^ 2 := by
    simp [b,← sum_mul,← mul_sum,sum_sub_distrib,outMass]
  have hh' : 2 * variance x p ≤ ∑ i, ∑ j, 2 * (b i j + b j i) := by
    rw [variance_eq]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j; simp [b]
    simp only [b,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
    linarith [mul_nonneg (mul_nonneg (forward_nonneg hh p i) (forward_nonneg hh p j)) (sq_nonneg (x i + x j))]
  simp only [← mul_sum,sum_add_distrib] at hh'
  rw [sum_comm (f := fun i j => b j i)] at hh'
  simp only [hb] at hh'
  linarith

/-- The row contribution is Q minus the variance numerator divided by the pivot. -/
lemma row_eq (hp : ∀ p, 0 < e p) (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    rowEnergy e x p = edgeEnergy x p - variance x p / e p := by
  have := hp p
  unfold rowEnergy variance
  field_simp
  ring

/-- The Neumann quadratic form is nonnegative. -/
lemma A_nn (hh : 0 < h) (x : Pt h Ω → ℝ) : 0 ≤ x ⬝ᵥ (A h Ω *ᵥ x) := by
  rw [A_energy]
  exact sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (forward_nonneg hh p q) (sq_nonneg _)

/-- Incoming minus outgoing mass paired with x² equals A[x] minus twice the pairing of x and drift. -/
lemma imbalance_identity (x : Pt h Ω → ℝ) :
    ∑ p, (a h Ω p - 2*outMass p)*x p^2 =
      x ⬝ᵥ (A h Ω *ᵥ x) - 2 * ∑ p, x p * drift x p := by
  have hx : ∑ p, (∑ q, forward q p)*x p^2 = ∑ p, neighborSquares x p := by
    simp only [sum_mul,neighborSquares]
    rw [sum_comm]
  simp only [A_energy,a_eq,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,hx]
  rw [← sum_add_distrib,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [Q_expand,drift]
  ring
end NLA.Statements.IE24Planar
end

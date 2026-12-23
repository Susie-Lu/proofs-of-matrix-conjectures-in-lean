import IE25ThreeD.Pivots3
/-! # Exact quadratic forms and the balance of injected mass -/

set_option autoImplicit false

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory Matrix Finset
open scoped Classical
variable {h : ℝ}

/-- Weighted sum of squared values at successors. -/
def neighborSquares (x : Pt h → ℝ) (p : Pt h) := ∑ q, forward p q * (x q)^2

/-- Expand Q into its diagonal, mixed and successor terms. -/
lemma Q_expand (x : Pt h → ℝ) (p : Pt h) :
    edgeEnergy x p = outMass p * x p ^ 2 - 2 * x p * neighborSum x p + neighborSquares x p := by
  unfold edgeEnergy outMass neighborSum neighborSquares
  rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

/-- A row of the Neumann operator sums the incident weighted differences. -/
lemma A_row (x : Pt h → ℝ) (p : Pt h) :
    (A h *ᵥ x) p = ∑ q : Pt h, w h p.val q.val * (x p - x q) := by
  have he (q : Pt h) : A h p q * x q =
      (if p = q then a h p * x p else 0) - w h p.val q.val * x q := by
    by_cases hz : p = q
    · subst q; simp [A,w,Prod.ext_iff]
    · simp [A,hz]
  simp only [mulVec,dotProduct,he,sum_sub_distrib,mul_sub, sum_ite_eq,mem_univ,
    ite_true,← sum_mul,a]

/-- Pairing the two orientations counts every edge square exactly once. -/
lemma A_energy (x : Pt h → ℝ) : x ⬝ᵥ (A h *ᵥ x) = ∑ p, edgeEnergy x p := by
  simp only [dotProduct,A_row,← forward_split,add_mul,sum_add_distrib,mul_add,mul_sum]
  rw [sum_comm (f := fun p q => x p * (forward q p * (x p - x q))),← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

/-- The lower triangular part is minus the transpose of the forward weights. -/
lemma L_eq (p q : Pt h) : L h q p = - forward p q := by
  by_cases hb : Before p q
  · have hn : q ≠ p := fun he => by subst q; exact lt_irrefl _ hb
    simp [L,A,hb,hn,forward,w_symm q.val p.val]
  · simp [L,forward,hb]

/-- The upper factor acts by pivot scaling minus the weighted successor sum. -/
lemma factor_row (x e : Pt h → ℝ) (p : Pt h) :
    ((diagonal e + (L h)ᵀ) *ᵥ x) p = e p * x p - neighborSum x p := by
  rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
  simp [mulVec,dotProduct,L_eq,neighborSum,sub_eq_add_neg]

/-- The quadratic form of M is a sum of squares divided by the pivots. -/
lemma M_energy (x e : Pt h → ℝ) :
    x ⬝ᵥ (M h e *ᵥ x) = ∑ p, (e p * x p - neighborSum x p)^2 / e p := by
  have he : L h + diagonal e = (diagonal e + (L h)ᵀ)ᵀ := by
    rw [transpose_add, transpose_transpose, add_comm]; simp
  rw [M,he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold dotProduct
  apply sum_congr rfl
  intro p _
  rw [mulVec_diagonal,factor_row]
  ring

variable {e : Pt h → ℝ} {r : ℝ}

/-- Row contribution from normalized surplus and squared drift over pivot. -/
def rowEnergy (e x : Pt h → ℝ) (p : Pt h) :=
  ((e p - outMass p) * edgeEnergy x p + drift x p ^ 2) / e p

/-- After subtracting the row contributions, the residual is diagonal with coefficient k minus propagated surplus. -/
lemma energy_eq (hp : ∀ p, 0 < e p) (x : Pt h → ℝ) :
    x ⬝ᵥ (M h e *ᵥ x) = (∑ p, rowEnergy e x p) +
      ∑ p, (e p - outMass p - ∑ q, forward q p / e q * (e q - outMass q)) * (x p)^2 := by
  have hf (p : Pt h) : (∑ q, forward p q / e p * (e p - outMass p) * x q ^ 2) =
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

/-- Applying the preconditioner to the constant one gives the injection vector. -/
lemma M_one (hp : ∀ p, 0 < e p)
    (hk : ∀ p, surplusK e p = inj r p + ∑ q, forward q p * normZ e q) :
    M h e *ᵥ (fun _ => 1) = inj r := by
  have h1 : (diagonal e + (L h)ᵀ) *ᵥ (fun _ => 1) = surplusK e := by
    ext p
    rw [factor_row]
    simp [surplusK,neighborSum,outMass]
  have h2 : diagonal (fun p => (e p)⁻¹) *ᵥ surplusK e = normZ e := by
    ext p
    rw [mulVec_diagonal,normZ,div_eq_inv_mul]
  rw [M,← mulVec_mulVec,← mulVec_mulVec,h1,h2,add_mulVec]
  ext p
  rw [Pi.add_apply,mulVec_diagonal]
  have hz : e p * normZ e p = surplusK e p := by
    rw [normZ,mul_div_cancel₀ _ (hp p).ne']
  rw [hz,hk]
  simp [mulVec,dotProduct,L_eq]

/-- Total squared surplus divided by pivot equals total injection, and the two energies split into row
sums. -/
theorem energy_identities : EnergyPart := by
  intro h r hh hs hr e he
  have hpi := pivot_bounds hh hs hr he
  have hp := fun p => (hpi p).1
  have hk := fun p => (hpi p).2.2.2.1
  have ho := M_one hp hk
  refine ⟨ho,?_,?_⟩
  · have hm := M_energy (fun _ : Pt h => 1) e
    rw [ho] at hm
    simpa [surplusK,neighborSum,outMass,dotProduct] using hm.symm
  intro x
  refine ⟨A_energy x,?_⟩
  rw [qm, energy_eq hp]
  apply congrArg₂ (· + ·)
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold rowEnergy normZ surplusK
    ring
  · apply sum_congr rfl
    intro p _
    have hz : (∑ q, forward q p / e q * (e q - outMass q)) =
        ∑ q, forward q p * normZ e q := by
      apply sum_congr rfl
      intros
      unfold normZ surplusK
      ring
    rw [hz,← show surplusK e p = e p - outMass p from rfl,hk,add_sub_cancel_right]

end NLA.Statements.IE25ThreeD
end

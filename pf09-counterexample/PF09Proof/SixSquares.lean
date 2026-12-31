import PF09Proof.Defs

/-!
# The witness and its six squares

`fWit` is a biquadratic form (its coefficient tensor is `cWit`), it is nonnegative and invariant under independent
permutations, and it is a sum of six squares of bilinear forms. In the orthogonal basis `(1,1,1)`, `(1,−1,0)`,
`(1,1,−2)` of `ℝ³`, with coordinates `u₀ = Σx/3`, `u₁ = (x₁ − x₂)/2`, `u₂ = (x₁ + x₂ − 2x₃)/6` (and `v` for `y`),

`fWit = 54u₀²v₁² + 162u₀²v₂² + 54u₁²v₀² + 162u₂²v₀² + 9(2u₁v₁ + 6u₂v₂)² + 108(u₁v₂ − u₂v₁)²`.
-/

set_option autoImplicit false

namespace NLA.Statements.PF09

open Matrix

/-- The coefficient tensor of the witness: `9·[i = j]·[k = l] − 1`. -/
def cWit : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k l => 9 * (if i = j then 1 else 0) * (if k = l then 1 else 0) - 1

/-- The witness is a biquadratic form, with tensor `cWit`. -/
theorem fWit_biquad : ∀ x y, biquad cWit x y = fWit x y := by
  intro x y
  simp only [biquad, cWit, fWit, Fin.sum_univ_three, Fin.isValue]
  simp
  ring

/-- The witness is invariant under independent permutations. -/
theorem fWit_permInvariant : PermInvariant fWit := by
  intro σ τ x y
  simp only [fWit, Function.comp]
  rw [Equiv.sum_comp σ (fun i => x i ^ 2), Equiv.sum_comp τ (fun j => y j ^ 2), Equiv.sum_comp σ x,
    Equiv.sum_comp τ y]

/-- The witness is nonnegative (Cauchy–Schwarz: `(Σ x_i)² ≤ 3 Σ x_i²`). -/
theorem fWit_nonneg : Nonneg fWit := by
  intro x y
  simp only [fWit, Fin.sum_univ_three]
  have hx : (x 0 + x 1 + x 2) ^ 2 ≤ 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  have hy : (y 0 + y 1 + y 2) ^ 2 ≤ 3 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 - y 2), sq_nonneg (y 1 - y 2)]
  have h0 : 0 ≤ (x 0 + x 1 + x 2) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (y 0 + y 1 + y 2) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul hx hy h1 (by positivity)]

/-- Coefficient vectors of the coordinates `u₀ = Σx/3`, `u₁ = (x₁ − x₂)/2`, `u₂ = (x₁ + x₂ − 2x₃)/6`. -/
noncomputable def U0 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
noncomputable def U1 : Fin 3 → ℝ := ![1 / 2, -1 / 2, 0]
noncomputable def U2 : Fin 3 → ℝ := ![1 / 6, 1 / 6, -1 / 3]

theorem dot_U0 (x : Fin 3 → ℝ) : x ⬝ᵥ U0 = (x 0 + x 1 + x 2) / 3 := by
  simp [dotProduct, U0, Fin.sum_univ_three]
  ring

theorem dot_U1 (x : Fin 3 → ℝ) : x ⬝ᵥ U1 = (x 0 - x 1) / 2 := by
  simp [dotProduct, U1, Fin.sum_univ_three]
  ring

theorem dot_U2 (x : Fin 3 → ℝ) : x ⬝ᵥ U2 = (x 0 + x 1 - 2 * x 2) / 6 := by
  simp [dotProduct, U2, Fin.sum_univ_three]
  ring

/-- The bilinear form of the rank-one matrix `c·a bᵀ`. -/
theorem dot_rankOne (c : ℝ) (a b x y : Fin 3 → ℝ) :
    x ⬝ᵥ ((Matrix.of fun i j => c * (a i * b j)) *ᵥ y) = c * ((x ⬝ᵥ a) * (b ⬝ᵥ y)) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_three]
  ring

/-- The bilinear form of `c·(a bᵀ + s·a' b'ᵀ)`. -/
theorem dot_rankTwo (c s : ℝ) (a b a' b' x y : Fin 3 → ℝ) :
    x ⬝ᵥ ((Matrix.of fun i j => c * (a i * b j + s * (a' i * b' j))) *ᵥ y)
      = c * ((x ⬝ᵥ a) * (b ⬝ᵥ y) + s * ((x ⬝ᵥ a') * (b' ⬝ᵥ y))) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_three]
  ring

/-- The six matrices: `√54·U₀U₁ᵀ`, `√162·U₀U₂ᵀ`, `√54·U₁U₀ᵀ`, `√162·U₂U₀ᵀ`, `3·(2U₁U₁ᵀ + 6U₂U₂ᵀ)` and
`√108·(U₁U₂ᵀ − U₂U₁ᵀ)`. -/
noncomputable def sixB : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
  if k = 0 then Matrix.of fun i j => √54 * (U0 i * U1 j)
  else if k = 1 then Matrix.of fun i j => √162 * (U0 i * U2 j)
  else if k = 2 then Matrix.of fun i j => √54 * (U1 i * U0 j)
  else if k = 3 then Matrix.of fun i j => √162 * (U2 i * U0 j)
  else if k = 4 then Matrix.of fun i j => 3 * ((2 * U1 i) * U1 j + 3 * ((2 * U2 i) * U2 j))
  else Matrix.of fun i j => √108 * (U1 i * U2 j + (-1) * (U2 i * U1 j))

/-- The witness is a sum of six squares of bilinear forms (the identity in the module docstring). -/
theorem six_squares : SumOfSquares 6 fWit := by
  refine ⟨sixB, fun x y => ?_⟩
  have h54 : √54 ^ 2 = 54 := Real.sq_sqrt (by norm_num)
  have h162 : √162 ^ 2 = 162 := Real.sq_sqrt (by norm_num)
  have h108 : √108 ^ 2 = 108 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_six]
  simp only [sixB, Fin.isValue, ite_true, show ((1 : Fin 6) = 0) = False by decide,
    show ((2 : Fin 6) = 0) = False by decide, show ((3 : Fin 6) = 0) = False by decide,
    show ((4 : Fin 6) = 0) = False by decide, show ((5 : Fin 6) = 0) = False by decide,
    show ((2 : Fin 6) = 1) = False by decide, show ((3 : Fin 6) = 1) = False by decide,
    show ((4 : Fin 6) = 1) = False by decide, show ((5 : Fin 6) = 1) = False by decide,
    show ((3 : Fin 6) = 2) = False by decide, show ((4 : Fin 6) = 2) = False by decide,
    show ((5 : Fin 6) = 2) = False by decide, show ((4 : Fin 6) = 3) = False by decide,
    show ((5 : Fin 6) = 3) = False by decide, show ((5 : Fin 6) = 4) = False by decide, ite_false]
  rw [dot_rankOne, dot_rankOne, dot_rankOne, dot_rankOne,
    dot_rankTwo 3 3 (fun i => 2 * U1 i) U1 (fun i => 2 * U2 i) U2 x y,
    dot_rankTwo √108 (-1) U1 U2 U2 U1 x y]
  have s1 : x ⬝ᵥ (fun i => 2 * U1 i) = 2 * (x ⬝ᵥ U1) := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  have s2 : x ⬝ᵥ (fun i => 2 * U2 i) = 2 * (x ⬝ᵥ U2) := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  rw [s1, s2, dotProduct_comm U0 y, dotProduct_comm U1 y, dotProduct_comm U2 y, dot_U0, dot_U1, dot_U2, dot_U0,
    dot_U1, dot_U2]
  simp only [fWit, Fin.sum_univ_three]
  ring_nf
  rw [h54, h162, h108]
  ring

end NLA.Statements.PF09

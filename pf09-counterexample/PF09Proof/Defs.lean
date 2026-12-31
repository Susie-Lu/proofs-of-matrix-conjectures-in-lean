import Mathlib

/-!
# PF-09: definitions and the catalog's statement

The question (OpenProblemsInNLA, PF-09): is every real biquadratic form in `x, y ∈ ℝ³` that is nonnegative everywhere
and invariant under independent permutations of the `x` and `y` coordinates a sum of at most five squares
`(xᵀ B_j y)²`?

Source of the problem: Xu, Cui, Qi, *Sum of Squares Decompositions for Structured Biquadratic Forms*,
arXiv:2512.02734v2, Definition 4.1 (x-symmetric and y-symmetric forms) and Conjecture 4.7 ("A 3 × 3 symmetric PSD
biquadratic form can always be expressed as the sum of at most five squares of bilinear forms").

Conventions. A biquadratic form is given by an arbitrary real coefficient tensor `c`, as
`P(x, y) = Σ_{i,j,k,l} c i j k l · x_i x_j y_k y_l`; every polynomial that is homogeneous of degree two in `x` and in
`y` has this form. "A sum of at most `k` squares" is `SumOfSquares k`: `k` matrices, zero matrices allowed. The
answer is no (`PF09Proof/Final.lean`): `FiveSquares` is false, through the explicit form
`fWit x y = 9‖x‖²‖y‖² − (x₁+x₂+x₃)²(y₁+y₂+y₃)²`, which is nonnegative, invariant, a sum of six squares, and not a sum
of five.
-/

set_option autoImplicit false

namespace NLA.Statements.PF09

open Matrix

/-- The biquadratic form with coefficient tensor `c`: `Σ_{i,j,k,l} c i j k l · x i · x j · y k · y l`. -/
def biquad (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * x i * x j * y k * y l

/-- `P` is nonnegative everywhere. -/
def Nonneg (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x y, 0 ≤ P x y

/-- `P` is invariant under independent permutations of the `x` and of the `y` coordinates. -/
def PermInvariant (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → ℝ), P (x ∘ σ) (y ∘ τ) = P x y

/-- `P` is a sum of `k` squares of bilinear forms `(xᵀ B_j y)²`. Zero matrices are allowed, so this is
"at most `k` squares". -/
def SumOfSquares (k : ℕ) (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ B : Fin k → Matrix (Fin 3) (Fin 3) ℝ, ∀ x y, P x y = ∑ j, (x ⬝ᵥ (B j *ᵥ y)) ^ 2

/-- **The catalog's statement (PF-09; Conjecture 4.7 of Xu–Cui–Qi)**: every nonnegative, separately
permutation-invariant biquadratic form on ℝ³ × ℝ³ is a sum of at most five squares of bilinear forms. -/
def FiveSquares : Prop :=
  ∀ c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
    Nonneg (biquad c) → PermInvariant (biquad c) → SumOfSquares 5 (biquad c)

/-- The witness `9‖x‖²‖y‖² − (x₁+x₂+x₃)²(y₁+y₂+y₃)²`. -/
def fWit (x y : Fin 3 → ℝ) : ℝ :=
  9 * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) - (∑ i, x i) ^ 2 * (∑ j, y j) ^ 2

end NLA.Statements.PF09

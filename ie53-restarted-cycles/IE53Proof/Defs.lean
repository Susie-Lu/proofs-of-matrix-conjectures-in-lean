import Mathlib

/-!
# IE-53: definitions and the catalog's statement

The question (OpenProblemsInNLA, IE-53): for a nonsingular real symmetric `A`, set `F(v) = (I − A)(I − α(v)A)v` with
`α(v) = vᵀAv/‖Av‖₂²`. Can `F(F(v)) = λv` with `v ≠ 0`, `λ ≠ 0` occur when `v` has components in three or four
distinct eigenspaces of `A`? Characterize the attainable `λ` for a given spectrum in those cases.

Source of the problem: He, *The worst-case root-convergence factor of GMRES(1)*, arXiv:2501.10248, §2.3 following
Thm. 2.19 (Thm. 2.32 in later versions), the four-step eigenproblem (2.23).

Conventions. "`v` has components in the eigenspaces of the eigenvalues in `S`" is `SupportedOn A v S`: `v` is a sum of
nonzero eigenvectors, one for each `μ ∈ S`. For symmetric `A` the eigenvectors of distinct eigenvalues are independent,
so the decomposition, and with it `S`, is unique. Division is Lean's (`x / 0 = 0`); for `v ≠ 0` and nonsingular `A`
the denominator `‖Av‖²` is positive. The answer is `Answer` (`IE53Proof/Final.lean`): cycles with three and with four
components exist; `Characterization` decides, for every set `S` of eigenvalues and every `λ ≠ 0`, whether a cycle with
support exactly `S` exists; and `AtMostFour`, `ThreeCondition`, and `FourCondition` are its explicit consequences: at
most four components, never the eigenvalue `1`, and the single possible `λ` for three and for four components.
-/

set_option autoImplicit false

namespace NLA.Statements.IE53

open Matrix

/-- `α(v) = vᵀAv / ‖Av‖₂²`. -/
noncomputable def alpha {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  (v ⬝ᵥ (A *ᵥ v)) / ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))

/-- The memory-one restarted map `F(v) = (I − A)(I − α(v)A)v`. -/
noncomputable def F {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  (1 - A) *ᵥ ((1 - alpha A v • A) *ᵥ v)

/-- `A` is real symmetric and nonsingular. -/
def SymmNonsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ IsUnit A.det

/-- `v` has a nonzero component in the eigenspace of each eigenvalue in `S`, and no other component:
`v = Σ_{μ ∈ S} w μ` with each `w μ` a nonzero eigenvector of `A` for `μ`. -/
def SupportedOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) : Prop :=
  ∃ w : ℝ → Fin n → ℝ, (∀ μ ∈ S, w μ ≠ 0 ∧ A *ᵥ w μ = μ • w μ) ∧ v = ∑ μ ∈ S, w μ

/-- A two-step cycle `F(F(v)) = λv`, `v ≠ 0`, `λ ≠ 0`, with components in exactly `k` distinct eigenspaces of a
symmetric nonsingular matrix, exists. -/
def CycleExists (k : ℕ) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A ∧ v ≠ 0 ∧ lam ≠ 0 ∧ S.card = k ∧ SupportedOn A v S ∧ F A (F A v) = lam • v

/-- The condition on a set `S` of eigenvalues and a value `λ`: real `α, β` with `(1−a)²(1−αa)(1−βa) = λ` for all
`a ∈ S`, and `a(1−αa)` taking both strict signs on `S`. -/
def Attainable (S : Finset ℝ) (lam : ℝ) : Prop :=
  ∃ α β : ℝ, (∀ a ∈ S, (1 - a) ^ 2 * (1 - α * a) * (1 - β * a) = lam) ∧
    (∃ a ∈ S, 0 < a * (1 - α * a)) ∧ (∃ b ∈ S, b * (1 - α * b) < 0)

/-- **The characterization of the attainable λ.** For every symmetric nonsingular `A`, every set `S` of eigenvalues
of `A` and every `λ ≠ 0`: some `v ≠ 0` with components in exactly the eigenspaces of `S` has `F(F(v)) = λv` iff
`Attainable S λ`. -/
def Characterization : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), SymmNonsing A →
    ∀ S : Finset ℝ, (∀ μ ∈ S, ∃ w : Fin n → ℝ, w ≠ 0 ∧ A *ᵥ w = μ • w) →
      ∀ lam : ℝ, lam ≠ 0 →
        ((∃ v : Fin n → ℝ, v ≠ 0 ∧ SupportedOn A v S ∧ F A (F A v) = lam • v) ↔ Attainable S lam)

/-- Every two-step cycle with `λ ≠ 0` has components in at most four eigenspaces, and never in the eigenspace of 1. -/
def AtMostFour : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A → v ≠ 0 → lam ≠ 0 → SupportedOn A v S → F A (F A v) = lam • v → S.card ≤ 4 ∧ (1 : ℝ) ∉ S

/-- With three components, `λ` is determined by the eigenvalues (elementary symmetric functions `e_k`):
`(1 − e₁ + e₂)² − (e₁ − 2)e₃ ≠ 0` and `λ = (1 − e₁ + e₂ − e₃)² / ((1 − e₁ + e₂)² − (e₁ − 2)e₃)`. -/
def ThreeCondition : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A → v ≠ 0 → lam ≠ 0 → SupportedOn A v S → F A (F A v) = lam • v → S.card = 3 →
      (1 - S.val.esymm 1 + S.val.esymm 2) ^ 2 - (S.val.esymm 1 - 2) * S.val.esymm 3 ≠ 0 ∧
      lam = (1 - S.val.esymm 1 + S.val.esymm 2 - S.val.esymm 3) ^ 2 /
        ((1 - S.val.esymm 1 + S.val.esymm 2) ^ 2 - (S.val.esymm 1 - 2) * S.val.esymm 3)

/-- With four components, the eigenvalues satisfy `2e₂ − 3e₁ − e₃ + 4 = 0` (elementary symmetric functions `e_k`),
and `λ = 1 − e₄ / (e₂ − 2e₁ + 3)` with `e₂ − 2e₁ + 3 ≠ 0`. -/
def FourCondition : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A → v ≠ 0 → lam ≠ 0 → SupportedOn A v S → F A (F A v) = lam • v → S.card = 4 →
      2 * S.val.esymm 2 - 3 * S.val.esymm 1 - S.val.esymm 3 + 4 = 0 ∧
      S.val.esymm 2 - 2 * S.val.esymm 1 + 3 ≠ 0 ∧
      lam = 1 - S.val.esymm 4 / (S.val.esymm 2 - 2 * S.val.esymm 1 + 3)

/-- The full answer: cycles with three and with four components exist, the characterization holds, and its explicit
consequences for the support size and for three and four components. -/
def Answer : Prop :=
  CycleExists 3 ∧ CycleExists 4 ∧ Characterization ∧ AtMostFour ∧ ThreeCondition ∧ FourCondition

end NLA.Statements.IE53

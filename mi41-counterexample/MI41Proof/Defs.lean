import Mathlib

/-!
# MI-41: can three positive definite factors beat every grouped order in dimension two?

The question (OpenProblemsInNLA, MI-41): do real symmetric or complex Hermitian positive definite 2×2 matrices
A₁, A₂, A₃, an integer d ≥ 2, and a word with d copies of each exist whose spectral norm exceeds
max_{π ∈ S₃} ‖A_{π(1)}^d A_{π(2)}^d A_{π(3)}^d‖₂?

Source of the problem: Lavault, "Exact Classification, Unitarily Invariant Norms, Multi-Matrix Breakdown, and Extremal
Ratios for Matrix Product Rearrangements", Hexagon 2612.05301v1, §8, question 2.

**The answer is yes.** `MI41Proof/Final.lean` proves `mi41_counterexample : CounterexampleExists` with an explicit
example (complex Hermitian factors, d = 2), and `mi41_answer`, the same answer stated as the negation of
"`NoWordBeatsGrouping d` for every d ≥ 2".

Conventions. The three factors are `A 0, A 1, A 2 : Matrix (Fin 2) (Fin 2) ℂ`, each `PosDef` (Hermitian and positive
definite). The question allows real symmetric or complex Hermitian factors, so complex Hermitian factors answer it.
A word with d copies of each factor is a list `w : List (Fin 3)` in which each letter occurs exactly `d` times; its
product is `A w₁ * ⋯ * A w_L` (`wordProd`). The grouped product for a permutation `π` of the three letters is
`A (π 0) ^ d * A (π 1) ^ d * A (π 2) ^ d` (`groupedProd`). `specNorm M` is the spectral norm of `M`: the operator norm
of `M` acting on ℂ² with the Euclidean norm.
-/

set_option autoImplicit false

namespace NLA.Statements.MI41

open Matrix

-- The order on ℂ in which `0 < z` means that `z` is a positive real (the one `Matrix.PosDef` uses).
open scoped ComplexOrder

/-- The spectral norm of a complex `2 × 2` matrix: the operator norm of the matrix acting on `ℂ²` with the Euclidean
norm (its largest singular value). -/
noncomputable def specNorm (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- The product of a word: the list `[i₁, …, i_L]` of letters gives `A i₁ * ⋯ * A i_L`. -/
def wordProd (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (w.map A).prod

/-- The grouped product `A_{π 0}^d A_{π 1}^d A_{π 2}^d` for a permutation `π` of the three letters. -/
def groupedProd (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (d : ℕ) (π : Equiv.Perm (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  A (π 0) ^ d * A (π 1) ^ d * A (π 2) ^ d

/-- For this `d`: for all positive definite `2 × 2` factors `A 0, A 1, A 2`, every word with `d` copies of each factor
has spectral norm at most that of some grouped product, i.e. at most the maximum over the six grouped orders. -/
def NoWordBeatsGrouping (d : ℕ) : Prop :=
  ∀ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (A i).PosDef) →
    ∀ w : List (Fin 3), (∀ i, w.count i = d) →
      ∃ π : Equiv.Perm (Fin 3), specNorm (wordProd A w) ≤ specNorm (groupedProd A d π)

/-- The answer "yes" to MI-41: positive definite `2 × 2` factors, an integer `d ≥ 2` and a word with `d` copies of
each factor whose spectral norm strictly exceeds that of every grouped product (hence the maximum over the six grouped
orders). -/
def CounterexampleExists : Prop :=
  ∃ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (d : ℕ) (w : List (Fin 3)),
    2 ≤ d ∧ (∀ i, (A i).PosDef) ∧ (∀ i, w.count i = d) ∧
      ∀ π : Equiv.Perm (Fin 3), specNorm (groupedProd A d π) < specNorm (wordProd A w)

end NLA.Statements.MI41

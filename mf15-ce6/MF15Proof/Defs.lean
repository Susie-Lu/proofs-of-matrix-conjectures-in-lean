import Mathlib
/-
MF-15 (critical exponent for generalized doubly nonnegative matrices): definitions and statements.
Source: OpenProblemsInNLA, `matrix-functions-and-stability/MF-15/README.md`.

Catalog statement (verbatim in substance). For `n ≥ 3`, `𝒢ₙ` is the set of `A ∈ ℝ^{n×n}` that are entrywise
nonnegative, diagonalizable, and have only nonnegative real eigenvalues. If `A = S diag(λ₁,…,λₙ) S⁻¹`, then for
`t > 0`, `A^t = S diag(λ₁^t,…,λₙ^t) S⁻¹` with `0^t = 0`. `CEₙ = inf {c ≥ 0 : A^t ≥ 0 entrywise for every A ∈ 𝒢ₙ and
every real t > c}`. Question (Han–Johnson–Paparella, Question 4.7): is `CEₙ = 2(n − 2)` for every `n ≥ 3`?

Known for `n = 6` before this proof:
* upper bound `CE₆ ≤ 12`: X. Han, C. R. Johnson, P. Paparella, "The critical exponent for generalized doubly
  nonnegative matrices", Linear Multilinear Algebra 65 (2017) 1035–1044, doi:10.1080/03081087.2016.1223009,
  arXiv:1407.7059v3, Theorem 3.3 (`CEₙ ≤ (n² − 2n)/2` for even `n`);
* lower bound `CE₆ ≥ 8`: M. J. Colbrook (OpenProblemsInNLA reference `colbrook-matrix-functions-2026-09-11`,
  MF-15.tex, Theorem 1: `CEₙ ≥ 2n − 4` for every `n ≥ 3`). So the best possible upper bound is `8`.

`CE6UpperFrom N` writes the threshold in thousandths: every 6×6 GDN matrix has `A^t ≥ 0` entrywise for every real
`t > N/1000`. `N = 12000` is Han–Johnson–Paparella's bound, and `N = 8000` is best possible by Colbrook's lower bound.
The proof gives `N = 8000` (`Final.lean`).
-/set_option autoImplicit false

namespace NLA.Statements.MF15

open Matrix

variable {n : ℕ}

/-- `A = S diag(λ) S⁻¹` with `S` invertible (real) and every `λ i ≥ 0`. The `λ i` are then the eigenvalues of `A`
with multiplicity. Real `S` loses nothing: a real matrix with only real eigenvalues that is diagonalizable over `ℂ` is
diagonalizable over `ℝ` (each real eigenspace has the same dimension over `ℝ` as over `ℂ`). -/
def IsNonnegDiagonalization (A S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  IsUnit S ∧ (∀ i, 0 ≤ lam i) ∧ A = S * diagonal lam * S⁻¹

/-- The class `𝒢ₙ`: entrywise nonnegative, diagonalizable, with only nonnegative real eigenvalues. -/
def IsGDN (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∃ S lam, IsNonnegDiagonalization A S lam

/-- The conventional power `S diag(λ^t) S⁻¹` along a given diagonalization. `λ ^ t` is `Real.rpow`, so `0 ^ t = 0`
for every `t ≠ 0` (in particular for every `t > 0`, as in the catalog) and `λ ^ t = exp (t log λ)` for `λ > 0`. It does
not depend on the diagonalization (`powAlong_indep` in `StatementFacts.lean`). -/
noncomputable def powAlong (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  S * diagonal (fun i => lam i ^ t) * S⁻¹

/-- `A^t` is entrywise nonnegative. Stated for every nonnegative diagonalization of `A`; since `A^t` is independent of
the diagonalization (`powAlong_indep`), this is the same as for one (`powNonneg_iff_exists`; both in
`StatementFacts.lean`). -/
def PowNonneg (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Prop :=
  ∀ S lam, IsNonnegDiagonalization A S lam → ∀ i j, 0 ≤ powAlong S lam t i j

/-- `c` belongs to the catalog's set: `c ≥ 0` and `A^t ≥ 0` entrywise for every `A ∈ 𝒢ₙ` and every real `t > c`. -/
def Admissible (n : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, IsGDN A → ∀ t : ℝ, c < t → PowNonneg A t

/-- `CEₙ`, the infimum of the admissible thresholds. The main theorem is stated `sInf`-free, as `Admissible 6 8`;
`mf15_CE6_le_eight` in `Final.lean` states it for `CE 6`. -/
noncomputable def CE (n : ℕ) : ℝ := sInf {c : ℝ | Admissible n c}

/-- Closed, `sInf`-free form of `CEₙ = c`: `c` is admissible and nothing smaller is. For `c > 0` this is equivalent to
`CE n = c ∧ Admissible n c` (`ceEq_iff`). -/
def CEEq (n : ℕ) (c : ℝ) : Prop :=
  Admissible n c ∧ ∀ c' < c, ∃ A : Matrix (Fin n) (Fin n) ℝ, IsGDN A ∧
    ∃ t : ℝ, c' < t ∧ ¬ PowNonneg A t

/-- Colbrook's lower bound (catalog reference, Theorem 1), `CEₙ ≥ 2n − 4`, in closed form. For context only: the
target is an upper bound and does not use it. -/
def ColbrookLower : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ c' < 2 * (n : ℝ) - 4, ∃ A : Matrix (Fin n) (Fin n) ℝ, IsGDN A ∧
    ∃ t : ℝ, c' < t ∧ ¬ PowNonneg A t

/-- `CE6UpperFrom N` asserts that the threshold `(N : ℝ) / 1000` is admissible in order six: every 6×6 generalized
doubly nonnegative matrix has entrywise nonnegative conventional powers at all real exponents `t > (N : ℝ) / 1000`.
Han–Johnson–Paparella's bound 12 corresponds to `N = 12000`. The threshold `N = 8000` is sharp by Colbrook's
Theorem 1. -/
def CE6UpperFrom (N : ℕ) : Prop := Admissible 6 ((N : ℝ) / 1000)

end NLA.Statements.MF15

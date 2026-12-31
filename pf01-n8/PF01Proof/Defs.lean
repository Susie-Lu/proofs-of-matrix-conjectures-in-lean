import Mathlib
/-!
# PF-01: the real positive semidefinite rank of the subset-intersection matrices

For `n ≥ 5`, the rows of `M⁽ⁿ⁾` are the `⌊n/2⌋`-subsets `I` of `{1,…,n}` (here `Fin n`), its columns the
`⌈n/2⌉`-subsets `J`, and `M⁽ⁿ⁾_{I,J} = |I ∩ J|`. The real PSD rank of `M⁽ⁿ⁾` is the least `k` for which there are
real symmetric positive semidefinite `k × k` matrices `A_I`, `B_J` with `M⁽ⁿ⁾_{I,J} = tr(A_I B_J)` for all `I, J`.

Source: problem PF-01 of the OpenProblemsInNLA catalog, from Fawzi, Gouveia, Parrilo, Robinson and Thomas,
*Positive semidefinite rank*, Math. Program. 153 (2015), Problem 9.2.
-/

set_option autoImplicit false

namespace NLA.Statements.PF01

open Matrix

/-- Rows of `M⁽ⁿ⁾`: the `⌊n/2⌋`-element subsets of `Fin n`. -/
abbrev RowIdx (n : ℕ) : Type := {I : Finset (Fin n) // I.card = n / 2}

/-- Columns of `M⁽ⁿ⁾`: the `⌈n/2⌉`-element subsets of `Fin n` (`n - n / 2 = ⌈n/2⌉` in `ℕ`). -/
abbrev ColIdx (n : ℕ) : Type := {J : Finset (Fin n) // J.card = n - n / 2}

/-- The PF-01 matrix, `M⁽ⁿ⁾_{I,J} = |I ∩ J|`. -/
def M (n : ℕ) (I : RowIdx n) (J : ColIdx n) : ℝ := ((I.1 ∩ J.1).card : ℝ)

/-- `X` has a real positive semidefinite factorization of size `k`: real `k × k` positive semidefinite (in Mathlib,
`PosSemidef` includes symmetric) matrices `A i`, `B j` with `X i j = tr(A i * B j)` for every `i, j`. -/
def HasPSDFactorization {ι κ : Type} (X : ι → κ → ℝ) (k : ℕ) : Prop :=
  ∃ (A : ι → Matrix (Fin k) (Fin k) ℝ) (B : κ → Matrix (Fin k) (Fin k) ℝ),
    (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, X i j = (A i * B j).trace

/-- The real PSD rank: the infimum of the sizes of real PSD factorizations. -/
noncomputable def psdRank {ι κ : Type} (X : ι → κ → ℝ) : ℕ := sInf {k : ℕ | HasPSDFactorization X k}

/-- No `M⁽ⁿ⁾` with `n ≥ N` has a real PSD factorization of size 4. With zero padding (`Facts.pad_to`), this says that
the real PSD rank of `M⁽ⁿ⁾` is at least 5 for every `n ≥ N` (`Facts.psdRank_ge_five_of_fiveFrom`). -/
def FiveFrom (N : ℕ) : Prop := ∀ n : ℕ, N ≤ n → ¬ HasPSDFactorization (M n) 4

end NLA.Statements.PF01

import Mathlib
/-
SP-08 (Fallat–Xing conjecture): the definitions and statements only; the proof is in the other modules.
Source: OpenProblemsInNLA, eigenvalues-and-inverse-problems/SP-08/README.md.
Lean 4.34.1, Mathlib d13f23b. The layout follows the tracker's `lean-statements` convention (one namespace, a closed
`def Target : Prop`).
-/

set_option autoImplicit false

namespace NLA.Statements.SP08

/-- The source's class `𝒮ₙ[a,1]`: real symmetric `n × n` matrices with every entry, the diagonal included,
in the closed interval `[a, 1]`. -/
def EntryInterval (a : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ i j, A i j ∈ Set.Icc a 1

/-- The spread `s(A) = λ_max(A) − λ_min(A)`: the supremum minus the infimum of the real spectrum of `A`.
For a real symmetric matrix the spectrum is its (finite, nonempty for `n ≥ 1`) set of eigenvalues. -/
noncomputable def spread {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (spectrum ℝ A) - sInf (spectrum ℝ A)

/-- The conjecture at one order `n` and one parameter `a`: some matrix `B` of rank exactly two, every entry of
which is `a` or `1`, has spread at least that of every matrix in `𝒮ₙ[a,1]`. When `a ≤ 1` (as `Target` ensures), `B` is
itself in `𝒮ₙ[a,1]`, so it is an attained maximizer; the statement does not claim that every maximizer has rank two. -/
def FallatXingAt (n : ℕ) (a : ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧ (∀ i j, B i j = a ∨ B i j = 1) ∧ B.rank = 2 ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A → spread A ≤ spread B

/-- **SP-08, the full target**: for every order `n ≥ 2` and every `a ∈ [-1, 1)`. -/
def Target : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, a ∈ Set.Ico (-1 : ℝ) 1 → FallatXingAt n a

/-- The `a = 0` case for every order. -/
def TargetAtZero : Prop := ∀ n : ℕ, 2 ≤ n → FallatXingAt n 0

/-- The `a = 0` case for every order `n ≥ max N 2` (orders below 2 are excluded, as in `Target`). -/
def TargetAtZeroFrom (N : ℕ) : Prop := ∀ n : ℕ, max N 2 ≤ n → FallatXingAt n 0

/-- The source's candidate `B_{n,k}(a) = J − (1−a) e_S e_Sᵀ` with `S` the first `k` indices: entries `a` on the
leading `k × k` block and `1` elsewhere. -/
def candidate (n k : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val < k ∧ j.val < k then a else 1



/-- The `a = 0` statement: the value, attainment, the equality case, and rank two, for every `n ≥ N`. -/
def ExactFrom (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n →
    let spread := fun A : Matrix (Fin n) (Fin n) ℝ => sSup (spectrum ℝ A) - sInf (spectrum ℝ A)
    let k := (n+1)/3
    let target := Real.sqrt ((4*n^2/3 : ℕ) : ℝ)
    let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if i.val < k ∧ j.val < k then 0 else 1
    spread B = target ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → (∀ i j, A i j ∈ Set.Icc 0 1) →
      spread A ≤ target ∧
      (spread A = target ↔ ∃ e : Equiv.Perm (Fin n), ∀ i j, A i j = B (e i) (e j)) ∧
      (spread A = target → A.rank = 2)



end NLA.Statements.SP08


/-! ## SP-08 on the interval 0 < a ≤ 43/50

The same refinement as `ExactNegFrom` (in `NegHalf/Statement.lean`) and `ExactRightFrom` (in `TailStatement.lean`), on
the middle range `0 < a ≤ 43/50`, the range treated for `n ≥ 21` in López-Alfonso's preprint. With `b = 1 − a`, the candidate with a
`k × k` block of `a`'s has squared spread `n² + 2bnk − b(3+a)k²`; the best integer sizes are the integers nearest
`n/(3+a)`. -/

namespace NLA.Statements.SP08

/-- The squared spread of `candidate n k a` for `n ≥ 2`, `k ≤ n`, and `a ≤ 1`. -/
noncomputable def candSq (n k : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ)^2 + 2*(1 - a)*(n : ℝ)*(k : ℝ) - (1 - a)*(3 + a)*(k : ℝ)^2

/-- `k` is a best block size for order `n` at parameter `a`: it maximizes `candSq n · a` over `0 ≤ k ≤ n`. -/
def IsBestSize (n k : ℕ) (a : ℝ) : Prop :=
  k ≤ n ∧ ∀ j : ℕ, j ≤ n → candSq n j a ≤ candSq n k a

/-- A refinement of the Fallat–Xing existence conjecture, including the exact value and classification of all
maximizers, for every `a ∈ (0, 43/50]` and every order `n ≥ max N 2`, with one threshold for the whole interval: for each
best block size `k`, the candidate has spread `√(candSq n k a)`; every matrix in `𝒮ₙ[a,1]` has spread at most that; a
matrix attains it if and only if it is a simultaneous permutation of the candidate of some best size; and every
maximizer has rank two. Identical to `ExactNegFrom` except for the range of `a`. -/
def ExactMidFrom (N : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 43/50 → ∀ n : ℕ, max N 2 ≤ n → ∀ k : ℕ, IsBestSize n k a →
    let target := Real.sqrt (candSq n k a)
    spread (candidate n k a) = target ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      spread A ≤ target ∧
      (spread A = target ↔ ∃ j : ℕ, IsBestSize n j a ∧
        ∃ e : Equiv.Perm (Fin n), ∀ i i', A i i' = candidate n j a (e i) (e i')) ∧
      (spread A = target → A.rank = 2)

/-- The Perron–Moment bound (N. Sahraneshinsamani, preprint, Dec 2026, §4.1). Proved in `NegHalf/Inputs.lean`. -/
def PerronMomentBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), -1 ≤ a → a ≤ (Real.sqrt 17 - 3) / 2 →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A → spread A ≤ 2 * (n : ℝ) / Real.sqrt (3 + a)




/-- **Unified positive target.** The same refinement on the whole of `(0,1)`, which subsumes both
`ExactMidFrom` on `(0, 43/50]` and `ExactRightFrom` on `(43/50, 1)`. Identical body; only the
upper constraint on `a` changes from `a ≤ 43/50` to `a < 1`. -/
def ExactPosFrom (N : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ n : ℕ, max N 2 ≤ n → ∀ k : ℕ, IsBestSize n k a →
    let target := Real.sqrt (candSq n k a)
    spread (candidate n k a) = target ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      spread A ≤ target ∧
      (spread A = target ↔ ∃ j : ℕ, IsBestSize n j a ∧
        ∃ e : Equiv.Perm (Fin n), ∀ i i', A i i' = candidate n j a (e i) (e i')) ∧
      (spread A = target → A.rank = 2)



end NLA.Statements.SP08

namespace NLA.Statements.SP08.Published
open NLA.Statements.SP08

/-- Biborski, "Note on the spread of real symmetric matrices with entries in fixed interval", Linear Algebra Appl. 632
(2022) 246–257, Theorem 5 (a maximizer of the spread over `𝒮ₙ[a,b]` lies in the set of extreme points, i.e. every
entry is an endpoint), for `[a,1]` with `0 < a ≤ 43/50` and orders `n ≥ 2`. Proved in Lean for every `a < 1`
(`biborski_general`, in `TailInputs.lean`). -/
def BiborskiEndpointsMid : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 43/50 → ∀ (n : ℕ), 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
    (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) →
    ∀ i j, A i j = a ∨ A i j = 1

end NLA.Statements.SP08.Published

/-- The inputs a proof may assume: the Perron–Moment bound (on its range `a ≤ (√17−3)/2 ≈ 0.56`; proved in
`NegHalf/Inputs.lean`) and Biborski's Theorem 5 on the interval (proved in `TailInputs.lean`). -/
def NLA.Statements.SP08.PublishedInputs : Prop :=
  NLA.Statements.SP08.PerronMomentBound ∧ NLA.Statements.SP08.Published.BiborskiEndpointsMid

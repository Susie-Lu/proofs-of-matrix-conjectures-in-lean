import NegHalf.Statement

/-! The definitions for the left endpoint `a = −1`. -/

/-! ## SP-08 at the left endpoint a = −1

At `a = −1` the conjecture is stated in its own existential form `FallatXingAt n (-1)`: some ±1 matrix of rank two
has spread at least that of every symmetric matrix with entries in `[−1, 1]`. The exact form `ExactMinusOneFrom` also
gives the value and every maximizer. At this endpoint changing the signs of a set of rows and of the same columns keeps
a matrix in `[−1, 1]` and keeps its spectrum, so the maximizers are the candidates of best size up to such sign changes
and a simultaneous permutation. -/

namespace NLA.Statements.SP08

/-- SP-08 at `a = −1` for every order `n ≥ max N 2`. -/
def TargetMinusOneFrom (N : ℕ) : Prop :=
  ∀ n : ℕ, max N 2 ≤ n → FallatXingAt n (-1)

/-- The one input: `ExactNegFrom 2`, the theorem `sp08_negative` for `−1 < a ≤ 0` (proved with no hypotheses in
`NegHalf/`). It is taken as a hypothesis so that the endpoint argument is stated on its own; `Full.lean` supplies
`sp08_negative`. -/
def MinusOneInputs : Prop :=
  ExactNegFrom 2

/-- The exact statement at `a = −1`, for every order `n ≥ max N 2`. For each best block size `k`: the candidate has
spread `√(candSq n k (-1))`; every matrix in `𝒮ₙ[−1,1]` has spread at most that; a matrix attains it if and only if it
is obtained from the candidate of some best size by a simultaneous permutation and by changing the signs of a set of
rows and of the same columns (`A i i' = d i * d i' * B (e i) (e i')` with every `d i = ±1`); and every maximizer has
rank two. -/
def ExactMinusOneFrom (N : ℕ) : Prop :=
  ∀ n : ℕ, max N 2 ≤ n → ∀ k : ℕ, IsBestSize n k (-1) →
    let target := Real.sqrt (candSq n k (-1))
    spread (candidate n k (-1)) = target ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval (-1) A →
      spread A ≤ target ∧
      (spread A = target ↔ ∃ j : ℕ, IsBestSize n j (-1) ∧ ∃ e : Equiv.Perm (Fin n), ∃ d : Fin n → ℝ,
        (∀ i, d i = 1 ∨ d i = -1) ∧ ∀ i i', A i i' = d i * d i' * candidate n j (-1) (e i) (e i')) ∧
      (spread A = target → A.rank = 2)

end NLA.Statements.SP08

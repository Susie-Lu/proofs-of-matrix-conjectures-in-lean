import SP08Tail.Assembly
import SP08Tail.Inputs

/-! SP-08 (Fallat–Xing) for every `a ∈ (43/50, 1)` and every order `n ≥ 2`, with no assumptions.
`exactRightFrom_two_of_inputs` (in `Assembly`) is the main argument; its one input, Biborski's endpoint theorem, is proved in
`Inputs`. -/

open NLA.Statements.SP08

/-- SP-08 for every `a ∈ (43/50, 1)` and every order `n ≥ 2`, with no assumptions. -/
theorem sp08_tail : ExactRightFrom 2 :=
  exactRightFrom_two_of_inputs publishedInputsRight_verified trivial

/-- The conjecture's own form (`FallatXingAt`) for every `a ∈ (43/50, 1)` and every `n ≥ 2`. -/
theorem sp08_tail_fallatXing :
    ∀ a : ℝ, 43/50 < a → a < 1 → ∀ n : ℕ, 2 ≤ n → FallatXingAt n a :=
  fun a h1 h2 n hn => exactRightFrom_implies_fallatXing 2 sp08_tail a h1 h2 n (by simpa using hn)

#print axioms sp08_tail
#print axioms sp08_tail_fallatXing

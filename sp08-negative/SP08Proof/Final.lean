import SP08Proof.Proof
import SP08Proof.Inputs

/-! SP-08 (Fallat–Xing) for every `a ∈ (−1, 0]` and every order `n ≥ 2`, with no assumptions.
`exactNegFrom_two_of_inputs` (in `Proof`) is one argument for the whole interval; the two inputs it uses (the Perron–Moment bound
and Biborski's endpoint theorem) are proved in `Inputs`. -/

open NLA.Statements.SP08

/-- SP-08 for every `a ∈ (−1, 0]` and every order `n ≥ 2`, with no assumptions. -/
theorem sp08_negative : ExactNegFrom 2 :=
  exactNegFrom_two_of_inputs publishedInputs_verified trivial

/-- The conjecture's own form (`FallatXingAt`) for every `a ∈ (−1, 0]` and every `n ≥ 2`. -/
theorem sp08_negative_fallatXing :
    ∀ a : ℝ, -1 < a → a ≤ 0 → ∀ n : ℕ, 2 ≤ n → FallatXingAt n a :=
  fun a h1 h2 n hn => exactNegFrom_implies_fallatXing 2 sp08_negative a h1 h2 n (by simpa using hn)

#print axioms sp08_negative
#print axioms sp08_negative_fallatXing

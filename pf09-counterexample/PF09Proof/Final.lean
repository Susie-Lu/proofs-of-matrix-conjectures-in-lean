import PF09Proof.SixSquares
import PF09Proof.NotFive

/-!
# PF-09: the final theorems

`pf09_fiveSquares_false` answers the catalog's question: not every nonnegative, separately permutation-invariant
biquadratic form on `ℝ³ × ℝ³` is a sum of at most five squares of bilinear forms. `pf09_witness` records the explicit
counterexample `fWit x y = 9‖x‖²‖y‖² − (x₁+x₂+x₃)²(y₁+y₂+y₃)²`: it is a biquadratic form (tensor `cWit`), nonnegative,
invariant, a sum of six squares, and not a sum of five, so it needs exactly six.
-/

set_option autoImplicit false

open NLA.Statements.PF09

/-- **The witness needs exactly six squares.** It is a biquadratic form, nonnegative, invariant under independent
permutations, a sum of six squares of bilinear forms, and not a sum of five. -/
theorem pf09_witness :
    (∀ x y, biquad cWit x y = fWit x y) ∧ Nonneg fWit ∧ PermInvariant fWit ∧
      SumOfSquares 6 fWit ∧ ¬ SumOfSquares 5 fWit :=
  ⟨fWit_biquad, fWit_nonneg, fWit_permInvariant, six_squares, not_five_witness⟩

/-- **PF-09 is false (Conjecture 4.7 of Xu–Cui–Qi fails).** Not every nonnegative, separately permutation-invariant
biquadratic form on `ℝ³ × ℝ³` is a sum of at most five squares of bilinear forms. -/
theorem pf09_fiveSquares_false : ¬ FiveSquares := by
  intro hall
  have heq : biquad cWit = fWit := funext fun x => funext (fWit_biquad x)
  have h := hall cWit
  rw [heq] at h
  exact not_five_witness (h fWit_nonneg fWit_permInvariant)

#print axioms pf09_fiveSquares_false
#print axioms pf09_witness

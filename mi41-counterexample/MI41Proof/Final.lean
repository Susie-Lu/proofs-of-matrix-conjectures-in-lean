import MI41Proof.Certificate

/-!
# MI-41: the final theorems

`mi41_counterexample` answers the catalog's question: there are positive definite 2×2 complex matrices, an integer
d ≥ 2 (here d = 2) and a word with d copies of each whose spectral norm strictly exceeds that of every grouped product.
`mi41_witness` is the explicit example (`MI41Proof.Certificate`), and `mi41_answer` states the same answer as the
negation of "no word beats every grouped order, for every d ≥ 2".
-/

set_option autoImplicit false

open NLA.Statements.MI41 MI41Proof
open scoped ComplexOrder

/-- **The explicit example.** The factors A₀ = [[4, 2+2i], [2−2i, 4]], A₁ = [[25, −4−i], [−4+i, 24]],
A₂ = [[22, −1−i], [−1+i, 25]] are positive definite, the word A₂A₁A₂A₁A₀A₀ has two copies of each, and its spectral
norm is strictly larger than that of each of the six grouped products. -/
theorem mi41_witness :
    (∀ i, (AA i).PosDef) ∧ (∀ i, wcert.count i = 2) ∧
      ∀ π : Equiv.Perm (Fin 3), specNorm (groupedProd AA 2 π) < specNorm (wordProd AA wcert) :=
  ⟨AA_posDef, wcert_count, fun π => lt_of_le_of_lt (grouped_bound π) word_bound⟩

/-- **MI-41: yes.** Positive definite 2×2 factors, an integer d ≥ 2 and a word with d copies of each exist whose
spectral norm exceeds the maximum over the six grouped orders. -/
theorem mi41_counterexample : CounterexampleExists :=
  ⟨AA, 2, wcert, le_refl 2, mi41_witness.1, mi41_witness.2.1, mi41_witness.2.2⟩

/-- The same answer: it is not true that, for every d ≥ 2, no word beats every grouped order. -/
theorem mi41_answer : ¬ ∀ d : ℕ, 2 ≤ d → NoWordBeatsGrouping d := by
  intro hall
  obtain ⟨A, d, w, hd, hA, hw, h⟩ := mi41_counterexample
  obtain ⟨π, hπ⟩ := hall d hd A hA w hw
  exact absurd (h π) (not_lt.mpr hπ)

#print axioms mi41_witness
#print axioms mi41_counterexample
#print axioms mi41_answer

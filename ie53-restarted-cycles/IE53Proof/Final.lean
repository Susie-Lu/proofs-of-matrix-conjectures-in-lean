import IE53Proof.Examples
import IE53Proof.Characterization
import IE53Proof.Consequences

/-!
# IE-53: the final theorem

`ie53_answer` answers the catalog's question: cycles `F(F(v)) = λv` with `v ≠ 0` and `λ ≠ 0` occur with
components in three and in four distinct eigenspaces; for every set `S` of eigenvalues and every `λ ≠ 0`, a cycle with
support exactly `S` exists iff `Attainable S λ`; there are at most four components and never the eigenvalue `1`; and
for three and for four components `λ` is the single value given by the eigenvalues.
-/

set_option autoImplicit false

open NLA.Statements.IE53

/-- **The answer to IE-53.** -/
theorem ie53_answer : Answer :=
  ⟨cycle_three, cycle_four, characterize_cycles, support_bound, three_formula, four_formula⟩

#print axioms ie53_answer

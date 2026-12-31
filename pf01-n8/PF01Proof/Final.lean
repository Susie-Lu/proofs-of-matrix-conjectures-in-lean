import PF01Proof.Matching
import PF01Proof.Finish
import PF01Proof.StatementFacts
import PF01Proof.Witness

/-!
# The main results

* `pf01_fiveFrom_eight`: no `M⁽ⁿ⁾` with `n ≥ 8` has a real PSD factorization of size four.
* `pf01_psdRank_ge_five`: the real PSD rank of `M⁽ⁿ⁾` is at least five for every `n ≥ 8`.

The statement is not vacuous at size four: `Witness.hasPSD_five_four` is an exact real PSD factorization of `M⁽⁵⁾`
of size four.
-/

/-- No subset-intersection matrix `M⁽ⁿ⁾` with `n ≥ 8` has a real PSD factorization of size four. -/
theorem pf01_fiveFrom_eight : NLA.Statements.PF01.FiveFrom 8 :=
  NLA.Statements.PF01.Eight.fiveFrom_eight

/-- The real PSD rank of `M⁽ⁿ⁾` is at least five for every `n ≥ 8`. -/
theorem pf01_psdRank_ge_five (n : ℕ) (hn : 8 ≤ n) :
    5 ≤ NLA.Statements.PF01.psdRank (NLA.Statements.PF01.M n) :=
  NLA.Statements.PF01.Facts.psdRank_ge_five_of_fiveFrom pf01_fiveFrom_eight hn

#print axioms pf01_fiveFrom_eight
#print axioms pf01_psdRank_ge_five
#print axioms NLA.Statements.PF01.Witness.hasPSD_five_four

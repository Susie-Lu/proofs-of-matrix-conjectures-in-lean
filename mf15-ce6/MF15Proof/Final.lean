import MF15Proof.Conclusion
import MF15Proof.StatementFacts

/-!
# CE₆ ≤ 8

`mf15_ce6_le_eight` is the main theorem: `8` is an admissible threshold in order six, so `CE 6 ≤ 8`
(`mf15_CE6_le_eight`). Every real `6 × 6` entrywise nonnegative matrix that is diagonalizable with nonnegative real
eigenvalues has entrywise nonnegative conventional powers `A^t` for every real `t > 8`. With Colbrook's lower bound
`CEₙ ≥ 2n − 4` (cited, not formalized here), this gives `CE₆ = 8`.

The proof ends at `NLA.Statements.MF15.solved8 : CE6UpperFrom 8000` in `Conclusion.lean`, where `CE6UpperFrom N`
(in `Defs.lean`) writes the threshold in thousandths. It assumes no published results.
-/

/-- **CE₆ ≤ 8.** Every real `6 × 6` generalized doubly nonnegative matrix `A` has `A^t` entrywise nonnegative for every
real `t > 8`. -/
theorem mf15_ce6_le_eight : NLA.Statements.MF15.Admissible 6 8 := by
  have h : NLA.Statements.MF15.CE6UpperFrom 8000 := NLA.Statements.MF15.solved8
  have e : ((8000 : ℕ) : ℝ) / 1000 = 8 := by norm_num
  unfold NLA.Statements.MF15.CE6UpperFrom at h
  rwa [e] at h

/-- `CE₆ ≤ 8`, stated for the infimum `CE 6` itself. -/
theorem mf15_CE6_le_eight : NLA.Statements.MF15.CE 6 ≤ 8 :=
  NLA.Statements.MF15.ce_le_of_admissible 6 8 mf15_ce6_le_eight

#print axioms mf15_ce6_le_eight
#print axioms mf15_CE6_le_eight

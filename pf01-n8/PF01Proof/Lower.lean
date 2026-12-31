import PF01Proof.Exclude
import PF01Proof.Variation

namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- Both complementary sums cannot be fixed on the good cuts of a wide configuration. -/
theorem Pair.no_fixed {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {p : Fin 8 → D} {S T : Mat} (pairing : Pair a b) (wide : Wide p)
    (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T) : False := by
  obtain ⟨A,hA,d⟩ := pairing.affine_of_fixed wide rowFixed colFixed
  exact hA.ne_eight d

/-- The coupled space has dimension at least six. -/
theorem coupled_lower (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g) :
    6 ≤ finrank ℝ (coupled a b Z W) := by
  by_contra! hs
  obtain ⟨A,hA,d⟩ := affine_of_small pairing rowAxis colAxis (Nat.le_of_lt_succ hs)
  exact hA.ne_eight d

end
end NLA.Statements.PF01.Eight

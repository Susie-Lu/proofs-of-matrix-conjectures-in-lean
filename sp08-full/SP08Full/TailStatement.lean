import Defs

namespace NLA.Statements.SP08

theorem candidate_entryInterval (n k : ℕ) (a : ℝ) (ha : a ≤ 1) :
    EntryInterval a (candidate n k a) := by
  refine ⟨?_, fun i j => ?_⟩
  · ext i j
    simp only [candidate, Matrix.transpose_apply]
    by_cases h1 : i.val < k <;> by_cases h2 : j.val < k <;> simp [h1, h2]
  · simp only [candidate, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith

def ExactRightFrom (N : ℕ) : Prop :=
  ∀ a : ℝ, 43/50 < a → a < 1 → ∀ n : ℕ, max N 2 ≤ n → ∀ k : ℕ, IsBestSize n k a →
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
entry is an endpoint), for `[a,1]` with `43/50 < a < 1` and orders `n ≥ 2`. Proved in `TailInputs.lean` (for
every `a < 1`). -/
def BiborskiEndpointsRight : Prop :=
  ∀ a : ℝ, 43/50 < a → a < 1 → ∀ (n : ℕ), 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
    (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) →
    ∀ i j, A i j = a ∨ A i j = 1

end NLA.Statements.SP08.Published

/-- The one input the main proof uses: Biborski's Theorem 5 on the interval. Proved in `TailInputs.lean`. -/
def NLA.Statements.SP08.RightPublishedInputs : Prop :=
  NLA.Statements.SP08.Published.BiborskiEndpointsRight

import Positive
import NegHalf.Final
import MinusOne.Endpoint
import MinusOne.Classification
import BestSizes

/-! # SP-08 (Fallat–Xing), the full target: every order `n ≥ 2` and every `a ∈ [−1, 1)`

`NLA.Statements.SP08.Target` is defined in `Defs.lean`, the statement file shared by every range. The proof splits
`a` three ways, each range proved in its own verified piece:

| range          | theorem                                         | piece                                      |
|----------------|-------------------------------------------------|--------------------------------------------|
| `a = −1`       | `fallatXing_minus_one sp08_negative`            | `MinusOne/`, `NegHalf/`                    |
| `−1 < a ≤ 0`   | `sp08_negative_fallatXing`                      | `NegHalf/`                                 |
| `0 < a < 1`    | `sp08_positive` (`exact_pos_2`, in `Positive`)  | banks (`n ≤ 17`, `a ≤ 43/50`), the moment argument (`a ≤ 11/20`, `n ≥ 18`), the far proposition with the middle table (`11/20 < a ≤ 43/50`, `n ≥ 18`) and the tail argument (`43/50 < a`) |

This file adds the inputs of the positive range (`midInputs_verified`: the Perron–Moment bound and Biborski's theorem,
both proved in Lean) and the bridge from `ExactPosFrom` to the conjecture's own form, adapted from
`exactNegFrom_implies_fallatXing` (in `NegHalf/Statement.lean`). It also states the exact result at `a = −1`,
`sp08_minus_one`: the value and every maximizer, up to a simultaneous permutation and sign changes of rows and the same
columns (`MinusOne/Classification`). -/

open NLA.Statements.SP08

/-- The positive range's inputs, `PerronMomentBound ∧ BiborskiEndpointsMid`, with no assumptions: the Perron–Moment
bound (proved in `NegHalf/Inputs.lean`) and Biborski's endpoint theorem, proved once for every `a < 1`
(`biborski_general`, in `TailInputs.lean`). -/
theorem midInputs_verified : NLA.Statements.SP08.PublishedInputs :=
  ⟨SP08InputsNeg.perronMomentBound, fun a _ ha1 => NLA.Statements.SP08.biborski_general a (by linarith)⟩

/-- `ExactPosFrom N` gives the conjecture's own form at every `a ∈ (0, 1)` and `n ≥ max N 2`. Adapted from
`exactNegFrom_implies_fallatXing`; only the range of `a` changes. -/
theorem exactPosFrom_implies_fallatXing (N : ℕ) (h : ExactPosFrom N) :
    ∀ a : ℝ, 0 < a → a < 1 → ∀ n : ℕ, max N 2 ≤ n → FallatXingAt n a := by
  intro a ha0 ha1 n hn
  obtain ⟨k, hk, hkmax⟩ := (Finset.range (n+1)).exists_max_image (fun j => candSq n j a) ⟨0, by simp⟩
  have hbest : IsBestSize n k a :=
    ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),
      fun j hj => hkmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  obtain ⟨hB, hA⟩ := h a ha0 ha1 n hn k hbest
  have hBbox : EntryInterval a (candidate n k a) := candidate_entryInterval n k a (by linarith)
  refine ⟨candidate n k a, hBbox.1, fun i j => ?_, ?_, fun A hA' => ?_⟩
  · simp only [candidate]
    split_ifs <;> simp
  · exact ((hA _ hBbox).2.2) hB
  · rw [hB]; exact (hA A hA').1

/-- **SP-08 (Fallat–Xing conjecture), the full target**, with no hypotheses: for every order `n ≥ 2` and every
`a ∈ [−1, 1)`, some matrix of rank two with every entry `a` or `1` has spread at least that of every real symmetric
`n × n` matrix with entries in `[a, 1]`. -/
theorem sp08_full : NLA.Statements.SP08.Target := by
  intro n hn a ha
  obtain ⟨hlo, hhi⟩ := ha
  rcases hlo.eq_or_lt with h | h
  · subst h
    exact fallatXing_minus_one sp08_negative n (by simpa using hn)
  · rcases le_or_gt a 0 with h0 | h0
    · exact sp08_negative_fallatXing a h h0 n hn
    · exact exactPosFrom_implies_fallatXing 2 (exact_pos_2 midInputs_verified) a h0 hhi n (by simpa using hn)

/-- SP-08 on `0 < a < 1`, every order `n ≥ 2`, with no assumptions. -/
theorem sp08_positive : NLA.Statements.SP08.ExactPosFrom 2 := exact_pos_2 midInputs_verified

/-- SP-08 at `a = −1`, every order `n ≥ 2`, exactly, with no assumptions: the value, and every maximizer up to a
simultaneous permutation and sign changes of rows and the same columns. -/
theorem sp08_minus_one : NLA.Statements.SP08.ExactMinusOneFrom 2 := MinusOne.exact_minus_one sp08_negative

#print axioms sp08_full
#print axioms sp08_negative
#print axioms sp08_positive
#print axioms sp08_minus_one
#print axioms sp08_best_sizes

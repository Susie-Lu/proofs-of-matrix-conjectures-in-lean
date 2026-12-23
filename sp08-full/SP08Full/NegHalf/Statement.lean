/-
SP-08 (Fallat–Xing conjecture): the definitions and statements only; the proof is in `Proof.lean` and `Inputs.lean`.
Source: OpenProblemsInNLA, eigenvalues-and-inverse-problems/SP-08/README.md.
Lean 4.34.1, Mathlib d13f23b. The layout follows the tracker's `lean-statements` convention (one namespace, a closed
`def Target : Prop`).
-/
import Defs
import TailStatement

set_option autoImplicit false

/-! The statement file of the proof for `−1 < a ≤ 0`. The definitions it shares with `Defs.lean` (EntryInterval,
spread, FallatXingAt, Target, candidate, candSq, IsBestSize, PerronMomentBound) and `candidate_entryInterval` (in
`TailStatement.lean`) are imported from there; its own inputs are named `NegPublishedInputs`. -/

namespace NLA.Statements.SP08







end NLA.Statements.SP08

/-! Audit: the only axioms should be the standard three. -/
#print axioms NLA.Statements.SP08.candidate_entryInterval

/-! ## SP-08 on the interval −1 < a ≤ 0

With `b = 1 − a`, the candidate with a `k × k` block of `a`'s has squared spread `n² + 2bnk − b(3+a)k²` for `n ≥ 2` and
`0 ≤ k ≤ n`. This is a concave quadratic in `k`, maximized over the reals at `k = n/(3+a)`, so the best integer sizes
are the integers nearest `n/(3+a)`: one size, or two tied sizes when `n/(3+a)` is a half-integer. The endpoint `a = −1`
is excluded here: there sign changes produce maximizers that are not candidates (`ExactMinusOneFrom` treats it). -/

namespace NLA.Statements.SP08



/-- A refinement of the Fallat–Xing conjecture that gives the exact value and all maximizers, for every `a ∈ (−1, 0]`
and every order `n ≥ max N 2` (one threshold for the whole interval). For each best block size `k`: the candidate has
spread `√(candSq n k a)`; every matrix in `𝒮ₙ[a,1]` has spread at most that; a matrix attains it if and only if it is
a simultaneous permutation of the candidate of some best size; and every maximizer has rank two. Orders 0 and 1 are
excluded. -/
def ExactNegFrom (N : ℕ) : Prop :=
  ∀ a : ℝ, -1 < a → a ≤ 0 → ∀ n : ℕ, max N 2 ≤ n → ∀ k : ℕ, IsBestSize n k a →
    let target := Real.sqrt (candSq n k a)
    spread (candidate n k a) = target ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      spread A ≤ target ∧
      (spread A = target ↔ ∃ j : ℕ, IsBestSize n j a ∧
        ∃ e : Equiv.Perm (Fin n), ∀ i i', A i i' = candidate n j a (e i) (e i')) ∧
      (spread A = target → A.rank = 2)


/-- Sanity check: `ExactNegFrom N` gives the conjecture's own form at every `a ∈ (−1, 0]` and `n ≥ max N 2`. -/
theorem exactNegFrom_implies_fallatXing (N : ℕ) (h : ExactNegFrom N) :
    ∀ a : ℝ, -1 < a → a ≤ 0 → ∀ n : ℕ, max N 2 ≤ n → FallatXingAt n a := by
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

end NLA.Statements.SP08

namespace NLA.Statements.SP08.Published
open NLA.Statements.SP08

/-- Biborski, "Note on the spread of real symmetric matrices with entries in fixed interval", Linear Algebra Appl. 632
(2022) 246–257, Theorem 5 (a maximizer of the spread over `𝒮ₙ[a,b]` lies in the set of extreme points, i.e. every
entry is an endpoint), for `[a,1]` with `−1 < a ≤ 0` and orders `n ≥ 2` (order one must be excluded: every singleton
has spread zero). Proved in `NegHalf/Inputs.lean`. -/
def BiborskiEndpointsNeg : Prop :=
  ∀ a : ℝ, -1 < a → a ≤ 0 → ∀ (n : ℕ), 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
    (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) →
    ∀ i j, A i j = a ∨ A i j = 1

end NLA.Statements.SP08.Published

/-- The two inputs the main proof uses: the Perron–Moment bound and Biborski's Theorem 5 on the interval. Both are
proved in `NegHalf/Inputs.lean`. -/
def NLA.Statements.SP08.NegPublishedInputs : Prop :=
  NLA.Statements.SP08.PerronMomentBound ∧ NLA.Statements.SP08.Published.BiborskiEndpointsNeg

#print axioms NLA.Statements.SP08.exactNegFrom_implies_fallatXing

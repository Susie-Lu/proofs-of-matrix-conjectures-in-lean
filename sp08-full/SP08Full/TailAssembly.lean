import TailMixed
import TailTinyBound

/-!
The tail argument on `43/50 < a < 1` (`b = 1 − a < 7/50`), for every order `n ≥ 2`.

A maximizer is endpoint-valued (`biborski_general`) and its rows can be put in order (`orderedWords_of_max`). A mixed
pattern loses to the candidate: by `WordFlow.Finite.tiny_loss` for `n ≤ 10`, and by `mixed_max_loses` above it (the
near regime, or the far proposition `far_mixed_max_loses` with the tail table). So no maximizer is mixed, every
maximizer is a single block (`single_of_noMixed`), and `exact_of_single` concludes. The same reduction
(`exact_of_loss`) serves the middle table in `UpperInterval`.
-/

namespace RightSpread
open Matrix NLA.Statements.SP08

/-- If every ordered endpoint-valued maximizer carrying a mixed pattern has spread strictly below the candidate's,
then a maximizer has no mixed pattern: otherwise it would lose to a matrix it dominates. -/
theorem no_mixed_of_loss {a : ℝ} (hl : 0 < a) (hu : a < 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : IsBestSize n k a)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A)
    (lose : ∀ (_ends : ∀ i j, A i j=a ∨ A i j=1), OrderedWords A → ¬NoMixed a A →
      spread A<Real.sqrt (candSq n k a)) : NoMixed a A := by
  by_contra mixed
  have w := orderedWords_of_max hn hl hu ha hmax
  have ep := biborski_general a hu n hn A ha hmax
  have loss := lose ep w mixed
  obtain ⟨pos,lt⟩ := best_interior (by linarith : -1<a) hu hn hk
  have lower := hmax _ (cand_mem hu.le n k)
  rw [candidate_value hu pos lt] at lower
  exact (not_lt_of_ge lower) loss

/-- Exactness at one best size on `0 < a < 1`, given that every ordered endpoint-valued maximizer with a mixed
pattern loses to the candidate. -/
theorem exact_of_loss {a : ℝ} (hl : 0 < a) (hu : a < 1) {n k : ℕ} (hn : 2 ≤ n) (hk : IsBestSize n k a)
    (lose : ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) →
      (∀ i j, A i j=a ∨ A i j=1) → OrderedWords A → ¬NoMixed a A →
      spread A<Real.sqrt (candSq n k a)) :
    IntervalSpread.ExactAtSize n k a :=
  IntervalSpread.exact_of_single (by linarith) hu hn hk fun A ha hm =>
    single_of_noMixed hl hu hn hk ha hm (no_mixed_of_loss hl hu hn hk ha hm (lose A ha hm))

end RightSpread

open NLA.Statements.SP08 RightSpread in
/-- **The tail argument**: SP-08 with ties for `43/50 < a < 1` and every order `n ≥ 2`. -/
theorem exact_tail {a : ℝ} {n k : ℕ} (hl : 43/50 < a) (hu : a < 1) (hn : 2 ≤ n)
    (hk : IsBestSize n k a) : IntervalSpread.ExactAtSize n k a := by
  apply exact_of_loss (by linarith) hu hn hk
  intro A ha hm ends word mixed
  have eq : 1-(1-a)=a := by ring
  by_cases tiny : n ≤ 10
  · have lose := WordFlow.Finite.tiny_loss (b:=1-a) (by linarith) (by linarith) hn tiny
      (eq.symm ▸ hk) ha.1 (by simpa only [eq] using ends) word (by simpa only [eq] using mixed)
    simpa only [eq] using lose
  have lose := mixed_max_loses (b:=1-a) (by omega) (by linarith) (by linarith)
    (eq.symm ▸ hk) (eq.symm ▸ ha) (by simpa only [eq] using ends) word
    (by simpa only [eq] using hm) (by simpa only [eq] using mixed)
  simpa only [eq] using lose

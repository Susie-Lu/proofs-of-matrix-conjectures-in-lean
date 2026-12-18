import SP08Tail.Mixed
import SP08Tail.TinyBound

/-!
The top of the argument. `exactRightFrom_two_of_inputs` takes Biborski's endpoint theorem as `PublishedInputs` and
returns `ExactRightFrom 2`: for every `a` with `43/50 < a < 1` and every order `n ≥ 2`, the maximum spread
over `𝒮ₙ[a,1]` is attained exactly at the best-size candidates, and only there.

The engine below works in `b = 1 - a`, so the two branches are applied through `simpa only [eq]` rewrites.
-/
section
/-- Nothing beyond `PublishedInputs` is assumed from the literature, so this is `True`. -/
def CitedInputs : Prop := True
/-- The least order the proof reaches. -/
def N_reached : ℕ := 2

namespace IntervalSpread
open Matrix NLA.Statements.SP08

/-- The spread is unchanged by a simultaneous permutation of rows and columns, because that is an
algebra equivalence and so preserves the spectrum. -/
private theorem perm_spread {n k : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, A i j = candidate n k a (e i) (e j)) :
    spread A=spread (candidate n k a) := by
  have eq : A = (Matrix.reindexAlgEquiv ℝ ℝ e.symm) (candidate n k a) := by ext i j; exact he i j
  have hs : spectrum ℝ A = spectrum ℝ (candidate n k a) := eq ▸ AlgEquiv.spectrum_eq _ _
  unfold spread; rw [hs]

/-- If every ordered maximizer carrying a mixed pattern would have spread strictly below the candidate's,
then a maximizer has no mixed pattern: otherwise it would lose to a matrix it is assumed to dominate.
`lose` is the hypothesis the two branches of `exactRightFrom_two_of_inputs` supply. -/
theorem no_mixed_of_loss {a : ℝ} (hl : 43/50 < a) (hu : a < 1)
    {n k : ℕ} (hn : N_reached  ≤  n) (pub : PublishedInputs) (hk : IsBestSize n k a)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B  ≤  spread A)
    (lose : ∀ (_ends : ∀ i j, A i j=a ∨ A i j=1), OrderedWords A → ¬NoMixed a A →
      spread A<Real.sqrt (candSq n k a)) : NoMixed a A := by
  have hn2 : 2  ≤  n := by unfold N_reached at hn; omega
  by_contra mixed
  let b := 1-a
  have ha' : 1-b=a := by dsimp [b];ring
  have w := orderedWords_of_max hn2 hl hu pub ha hmax
  have ep := pub a hl hu n hn2 A ha hmax
  have loss := lose ep w mixed
  obtain ⟨pos,lt⟩ := best_interior (by linarith : -1<a) hu hn2 hk
  have lower := hmax _ (cand_mem hu.le n k)
  rw [candidate_value hu pos lt] at lower
  exact (not_lt_of_ge lower) loss

/-- A maximizer with no mixed pattern is pinned down completely: its spread is exactly
`√(candSq n k a)`, it is a simultaneous row–column permutation of a best-size candidate, and its rank
is two. The best-size value does not depend on which best `k` is chosen, which is what `heq` establishes. -/
private theorem classify_noMixed {a : ℝ} (hl : 43/50 < a) (hu : a < 1)
    {n : ℕ} (hn : N_reached  ≤  n) (pub : PublishedInputs)
    {k : ℕ} (hk : IsBestSize n k a) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B  ≤  spread A) (no : NoMixed a A) :
    spread A=Real.sqrt (candSq n k a) ∧
      (∃ j : ℕ, IsBestSize n j a ∧ ∃ e : Equiv.Perm (Fin n), ∀ u v, A u v=candidate n j a (e u) (e v)) ∧
      A.rank=2 := by
  have hn2 : 2  ≤  n := by unfold N_reached at hn; omega
  have hOne : a<1 := by linarith
  obtain ⟨j,hj,hjn,e,he⟩ := single_of_noMixed hl hu hn2 pub hk ha hmax no
  obtain ⟨hkl,hku⟩ := best_interior (by linarith : -1<a) hu hn2 hk
  have hval := (perm_spread e he).trans (candidate_value hOne hj hjn)
  have hle := hmax _ (cand_mem hOne.le n k)
  rw [candidate_value hOne hkl hku,hval] at hle
  have heq := le_antisymm hle (Real.sqrt_le_sqrt (hk.2 j hjn.le))
  have hk0 : 0  ≤  candSq n k a := by
    have H := hk.2 0 (Nat.zero_le n)
    simpa [candSq] using (show 0  ≤  candSq n 0 a by simp [candSq]).trans H
  have hj0 : 0  ≤  candSq n j a := by
    have eq : candSq n j a=((n:ℝ)-(1-a)*j)^2+4*(1-a)*j*((n:ℝ)-j) := by unfold candSq; ring
    rw [eq]; have hj' : (j:ℝ)  ≤  n := by exact_mod_cast hjn.le
    have := sub_nonneg.mpr hj'; have := sub_nonneg.mpr hOne.le; positivity
  have eq := congrArg (fun x : ℝ => x^2) heq
  simp only [Real.sq_sqrt hk0,Real.sq_sqrt hj0] at eq
  refine ⟨hval.trans heq.symm,⟨j,⟨hjn.le,fun u hu => (hk.2 u hu).trans_eq eq⟩,e,he⟩,?_⟩
  have eq' : A = Matrix.submatrix (candidate n j a) e e := by ext u v; exact he u v
  rw [eq',Matrix.rank_submatrix,candidate_rank hOne hj hjn]
/-- The conclusion at one order, one parameter and one best block size: the candidate attains
`√(candSq n k a)`, every matrix in `𝒮ₙ[a,1]` is bounded by it, equality holds exactly for the permuted
best-size candidates, and equality forces rank two. -/
def ExactAtBest (n k : ℕ) (a : ℝ) : Prop :=
  let target := Real.sqrt (candSq n k a)
  spread (candidate n k a) = target ∧
  ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
    spread A  ≤  target ∧
    (spread A = target ↔ ∃ j : ℕ, IsBestSize n j a ∧ ∃ e : Equiv.Perm (Fin n), ∀ i i', A i i'=candidate n j a (e i) (e i')) ∧
    (spread A = target → A.rank=2)

/-- Upgrades "no maximizer has a mixed pattern" to `ExactAtBest`. A maximizer exists by
`interval_attains`, `classify_noMixed` identifies it, and its value transfers to every other matrix. -/
theorem exact_of_no_mixed {a : ℝ} (hl : 43/50<a) (hu : a<1)
    {n k : ℕ} (hn : N_reached ≤ n) (pub : PublishedInputs) (hk : IsBestSize n k a)
    (nomix : ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) → NoMixed a A) :
    ExactAtBest n k a := by
  have hn2 : 2 ≤ n := by unfold N_reached at hn; omega
  have hOne : a<1 := by linarith
  obtain ⟨hkl,hku⟩ := best_interior (by linarith : -1<a) hu hn2 hk
  refine ⟨candidate_value hOne hkl hku,?_⟩
  intro A ha
  obtain ⟨B,hB,hm⟩ := interval_attains hOne.le (by omega : 0<n)
  have hval := (classify_noMixed hl hu hn pub hk hB hm (nomix B hB hm)).1
  refine ⟨(hm A ha).trans_eq hval,?_,?_⟩
  · constructor
    · intro he
      exact (classify_noMixed hl hu hn pub hk ha (fun C hc => (hm C hc).trans_eq (hval.trans he.symm)) (nomix A ha (fun C hc => (hm C hc).trans_eq (hval.trans he.symm)))).2.1
    · rintro ⟨j,hj,e,he⟩
      obtain ⟨hjl,hju⟩ := best_interior (by linarith : -1<a) hu hn2 hj
      have eq := le_antisymm (hk.2 j hj.1) (hj.2 k hk.1)
      exact (perm_spread e he).trans ((candidate_value hOne hjl hju).trans (congrArg Real.sqrt eq))
  · intro he
    exact (classify_noMixed hl hu hn pub hk ha (fun C hc => (hm C hc).trans_eq (hval.trans he.symm)) (nomix A ha (fun C hc => (hm C hc).trans_eq (hval.trans he.symm)))).2.2

end IntervalSpread

open NLA.Statements.SP08 IntervalSpread in
/-- **The main argument.** Given the endpoint theorem, every maximizer has entries in `{a,1}` and its rows
can be put in order; a mixed pattern then loses to the candidate — by `WordFlow.Finite.tiny_loss` for
`n ≤ 10` and by `mixed_max_loses` above it — so no maximizer is mixed, and `exact_of_no_mixed` concludes. -/
theorem exactRightFrom_two_of_inputs : NLA.Statements.SP08.PublishedInputs → CitedInputs →
    NLA.Statements.SP08.ExactRightFrom N_reached := by
  intro pub _ a hl hu n hn k hk
  have hn' := (le_max_left N_reached 2).trans hn
  apply exact_of_no_mixed hl hu hn' pub hk
  intro A ha hm
  apply no_mixed_of_loss hl hu hn' pub hk ha hm
  intro ends word mixed
  have eq : 1-(1-a)=a := by ring
  unfold N_reached at hn'
  by_cases tiny : n ≤ 10
  · have lose := WordFlow.Finite.tiny_loss (b:=1-a) (by linarith) (by linarith) hn' tiny
      (eq.symm ▸ hk) ha.1 (by simpa only [eq] using ends) word (by simpa only [eq] using mixed)
    simpa only [eq] using lose
  have lose := mixed_max_loses (b:=1-a) (by omega) (by linarith) (by linarith)
    (eq.symm ▸ hk) (eq.symm ▸ ha) (by simpa only [eq] using ends) word
    (by simpa only [eq] using hm) (by simpa only [eq] using mixed)
  simpa only [eq] using lose
end

#check exactRightFrom_two_of_inputs
#print axioms exactRightFrom_two_of_inputs

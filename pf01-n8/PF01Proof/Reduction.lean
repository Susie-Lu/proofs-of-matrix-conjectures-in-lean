import PF01Proof.Normalize

namespace NLA.Statements.PF01.Eight
open Nine Finset Matrix Module
noncomputable section

/-- Complementing columns and possibly transposing produces a pair with ordered span dimensions. -/
theorem of_factor (hf : HasPSDFactorization (M 8) 4) :
    ∃ a b, Pair a b ∧ dim a ≤ dim b := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hf
  have rc (s : Finset (Fin 8)) (hs : s.card = 4) : s.card = 8 / 2 := by rw [hs]
  have cc (t : Finset (Fin 8)) (ht : t.card = 4) : tᶜ.card = 8 - 8 / 2 := by
    rw [card_compl, ht]; rfl
  let a : Finset (Fin 8) → Mat := fun s => if hs : s.card = 4 then A ⟨s, rc s hs⟩ else 0
  let b : Finset (Fin 8) → Mat := fun t => if ht : t.card = 4 then B ⟨tᶜ, cc t ht⟩ else 0
  have h : Pair a b := by
    refine ⟨fun s hs => ?_, fun t ht => ?_, fun s t hs ht => ?_⟩
    · simpa only [a, hs, ↓reduceDIte] using hA ⟨s, rc s hs⟩
    · simpa only [b, ht, ↓reduceDIte] using hB ⟨tᶜ, cc t ht⟩
    · simp only [a, b, hs, ht, ↓reduceDIte]
      rw [← hAB, M, miss_sum]
  rcases le_total (dim a) (dim b) with hab | hba
  · exact ⟨_,_,h,hab⟩
  · exact ⟨_,_,h.flip,hba⟩

/-- Undoing column complementation gives a size-four factorization at order eight. -/
theorem Pair.factor {a b : Family} (pairing : Pair a b) : HasPSDFactorization (M 8) 4 := by
  refine ⟨fun i => a i.val, fun j => b j.valᶜ, fun i => pairing.psdA _ i.property,
    fun j => pairing.psdB _ (card_compl8 j.property), ?_⟩
  intro i j
  rw [pairing.entry _ _ i.property (card_compl8 j.property), miss_sum, compl_compl]
  rfl

/-- Ordered span dimensions leave only (8,10) with noncollinear column sums or (9,9) with both sums
collinear. -/
theorem Pair.table {a b : Family} (pairing : Pair a b) (hab : dim a ≤ dim b) :
    (dim a = 8 ∧ dim b = 10 ∧ ¬ Line b) ∨
    (dim a = 9 ∧ dim b = 9 ∧ Line a ∧ Line b) := by
  have dh := pairing.sylvester
  have da := pairing.split_dim
  by_cases ha : dim a = 8
  · have ne := pairing.no_line ha
    have hb : ¬ dim b ≤ 9 := fun he => ne (pairing.flip.line he)
    exact .inl ⟨ha,by omega,ne⟩
  exact .inr ⟨by omega,by omega,pairing.line (by omega),pairing.flip.line (by omega)⟩

/-- The assertion that no pair realizes the remaining (8,10) case. -/
def ExcludePlane : Prop :=
  ∀ a b, Pair a b → dim a = 8 → dim b = 10 → ¬ Line b → False

/-- The assertion that no pair realizes the (9,9) case. -/
def ExcludeLines : Prop :=
  ∀ a b, Pair a b → dim a = 9 → dim b = 9 → Line a → Line b → False

/-- The lower bound from order eight is equivalent to excluding the two remaining dimension cases. -/
theorem fiveFrom_eight_iff : FiveFrom 8 ↔ ExcludePlane ∧ ExcludeLines := by
  constructor
  · exact fun h => ⟨fun _ _ p _ _ _ => h 8 le_rfl p.factor,
      fun _ _ p _ _ _ _ => h 8 le_rfl p.factor⟩
  rintro ⟨hp,hl⟩ n hn hf
  by_cases he : n = 8
  · subst n
    obtain ⟨a,b,h,hab⟩ := of_factor hf
    rcases h.table hab with ⟨ha,hb,hb'⟩ | ⟨ha,hb,la,lb⟩
    · exact hp a b h ha hb hb'
    · exact hl a b h ha hb la lb
  exact fiveFrom_nine n (by omega) hf

end
end NLA.Statements.PF01.Eight

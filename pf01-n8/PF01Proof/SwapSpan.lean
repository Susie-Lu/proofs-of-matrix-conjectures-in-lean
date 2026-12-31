import Mathlib
import PF01Proof.Defs

namespace NLA.Statements.PF01.Eight
open Finset Module
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The span of pairwise differences on the specified indices. -/
def diffs (K : Type) [Field K] [Module K V] (p : Fin 8 → V) (s : Finset (Fin 8)) :=
  Submodule.span K {x | ∃ a ∈ s, ∃ b ∈ s, p a - p b = x}

omit [FiniteDimensional K V] in
/-- Every difference on the index set lies in its difference span. -/
lemma diff_mem (p : Fin 8 → V) {s : Finset (Fin 8)} {i j} (hi : i ∈ s) (hj : j ∈ s) :
    p i - p j ∈ diffs K p s := Submodule.subset_span ⟨i,hi,j,hj,rfl⟩

omit [FiniteDimensional K V] in
/-- To contain all differences it suffices to contain those from a single base point. -/
lemma diffs_le {p : Fin 8 → V} {s : Finset (Fin 8)} {U : Submodule K V} (z : Fin 8)
    (h : ∀ i ∈ s, p i - p z ∈ U) : diffs K p s ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  simpa using U.sub_mem (h a ha) (h b hb)

/-- Affine dimension at least three is witnessed by a four-point subset. -/
lemma extract_four (p : Fin 8 → V) (big : 3 ≤ finrank K (diffs K p univ)) :
    ∃ s : Finset (Fin 8), s.card = 4 ∧ 3 ≤ finrank K (diffs K p s) := by
  have aux (n : ℕ) (hn : n ≤ 3) : ∃ s : Finset (Fin 8),
      s.card = n+1 ∧ n ≤ finrank K (diffs K p s) := by
    induction n with
    | zero => exact ⟨{0},rfl,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨s,hc,hd⟩ := ih (by omega)
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by omega)
      have ex : ∃ i, i ∉ s ∧ n+1 ≤ finrank K (diffs K p (insert i s)) := by
        by_contra! bad
        have le : diffs K p univ ≤ diffs K p s := by
          apply diffs_le z
          intro i _
          by_cases hi : i ∈ s
          · exact diff_mem p hi hz
          have inc : diffs K p s ≤ diffs K p (insert i s) :=
            diffs_le z fun j hj => diff_mem p (mem_insert_of_mem hj) (mem_insert_of_mem hz)
          have eq := Submodule.eq_of_le_of_finrank_le inc ((Nat.le_of_lt_succ (bad i hi)).trans hd)
          rw [eq]
          exact diff_mem p (mem_insert_self ..) (mem_insert_of_mem hz)
        obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card
          (show s.card < (univ : Finset (Fin 8)).card by simp [hc]; omega)
        have inc : diffs K p univ ≤ diffs K p (insert i s) := le.trans
          (diffs_le z fun j hj => diff_mem p (mem_insert_of_mem hj) (mem_insert_of_mem hz))
        have := (big.trans (Submodule.finrank_mono inc)).trans_lt (bad i hi.2)
        omega
      obtain ⟨i,hi,he⟩ := ex
      exact ⟨insert i s,by rw [card_insert_of_notMem hi,hc],he⟩
  exact aux 3 le_rfl

/-- Deleting one vertex from an affinely independent quadruple leaves affine dimension at least two.
-/
lemma remove_point (p : Fin 8 → V) {s : Finset (Fin 8)} (cutSize : s.card = 4)
    (h : 3 ≤ finrank K (diffs K p s)) (i : Fin 8) :
    2 ≤ finrank K (diffs K p (s.erase i)) := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (s.erase i).card by
    rw [card_erase_eq_ite]; split <;> omega)
  let U := diffs K p (s.erase i)
  let W : Submodule K V := Submodule.span K {p i - p z}
  have hw : finrank K W ≤ 1 := by
    by_cases he : p i - p z = 0
    · unfold W; rw [he, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le _
    · exact (finrank_span_singleton he).le
  have inc : diffs K p s ≤ U ⊔ W := by
    apply diffs_le z
    intro j hj
    by_cases ji : j = i
    · subst j
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left (diff_mem p (mem_erase.mpr ⟨ji,hj⟩) hz)
  have he := h.trans (Submodule.finrank_mono inc)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U W
  change 2 ≤ finrank K U
  omega

/-- Vanishing test for quadratic forms on differences. -/
theorem test_edges (p : Fin 8 → V) (big : 3 ≤ finrank K (diffs K p univ))
    (q : Fin 8 → Fin 8 → V) (diag : ∀ i, q i i = 0)
    (rect : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      q i j + q k l = q i k + q j l)
    (bad : ∀ i j, q i j ≠ 0 → ∃ U : Submodule K V, finrank K U ≤ 2 ∧
      p i - p j ∈ U ∧ ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → p k - p l ∈ U) :
    ∀ i j, q i j = 0 := by
  obtain ⟨s,hs,hd⟩ := extract_four p big
  have out (i j : Fin 8) (hi : i ∉ s) (hj : j ∉ s) : q i j = 0 := by
    by_contra hn
    obtain ⟨U,hU,_,hu⟩ := bad i j hn
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < s.card)
    have le : diffs K p s ≤ U := diffs_le z fun k hk => hu k z (by grind) (by grind) (by grind) (by grind)
    exact (by decide : ¬ 3 ≤ 2) (hd.trans ((Submodule.finrank_mono le).trans hU))
  have room (i j : Fin 8) : ∃ k ∉ s, k ≠ i ∧ k ≠ j := by
    have aux := le_card_sdiff (insert i (insert j s)) univ
    have h1 := card_insert_le i (insert j s)
    have h2 := card_insert_le j s
    rw [card_univ,Fintype.card_fin] at aux
    obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < (univ \ insert i (insert j s)).card)
    simp at hk
    exact ⟨k, by tauto, by tauto⟩
  have one (i j : Fin 8) (hj : j ∉ s) : q i j = 0 := by
    by_cases hi : i ∈ s
    case neg => exact out i j hi hj
    obtain ⟨k,hk,ki,kj⟩ := room i j
    obtain ⟨l,hl,lj,lk⟩ := room j k
    have eq := rect i j k l (by grind) ki.symm (by grind) kj.symm lj.symm lk.symm
    rw [out k l hk hl, out j l hj hl, add_zero, add_zero] at eq
    by_contra hn
    obtain ⟨U,hU,dj,hu⟩ := bad i j hn
    obtain ⟨W,hW,dk,hw⟩ := bad i k (eq ▸ hn)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (s.erase i).card by rw [card_erase_of_mem hi,hs]; decide)
    have dim := remove_point p hs hd i
    have cu : diffs K p (s.erase i) ≤ U := diffs_le z fun a ha =>
      hu a z (by grind) (by grind) (by grind) (by grind)
    have cw : diffs K p (s.erase i) ≤ W := diffs_le z fun a ha =>
      hw a z (by grind) (by grind) (by grind) (by grind)
    have same : U = W := (Submodule.eq_of_le_of_finrank_le cu (hU.trans dim)).symm.trans
      (Submodule.eq_of_le_of_finrank_le cw (hW.trans dim))
    have le : diffs K p s ≤ U := by
      apply diffs_le z
      intro a ha
      by_cases ai : a = i
      · subst a
        rw [same] at dj ⊢
        simpa using W.add_mem dj (hw j z (by grind) kj.symm (by grind) (by grind))
      exact cu (diff_mem p (mem_erase.mpr ⟨ai,ha⟩) hz)
    exact (by decide : ¬ 3 ≤ 2) (hd.trans ((Submodule.finrank_mono le).trans hU))
  intro i j
  by_cases hij : i = j
  · subst j; exact diag i
  by_cases hj : j ∈ s
  case neg => exact one i j hj
  obtain ⟨k,hk,ki,kj⟩ := room i j
  obtain ⟨l,hl,li,lk⟩ := room i k
  have eq := rect i j k l hij ki.symm li.symm kj.symm (by grind) lk.symm
  simpa only [one k l hl, one i k hk, one j l hl, add_zero] using eq
end
end NLA.Statements.PF01.Eight

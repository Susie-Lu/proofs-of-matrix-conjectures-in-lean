import Mathlib
namespace NLA.Statements.PF01.Eight.Slice
open Finset
noncomputable section

abbrev I := Fin 8
abbrev C := Finset I

/-- A function invariant under single exchanges is constant on the specified slice. -/
lemma constant_swap (U : C) (n : ℕ) (F : C → ℝ)
    (h : ∀ s : C, s ⊆ U → s.card + 1 = n → ∀ i ∈ U, i ∉ s → ∀ j ∈ U, j ∉ s →
      F (insert i s) = F (insert j s))
    (s t : C) (su : s ⊆ U) (tu : t ⊆ U) (ds : s.card = n) (dt : t.card = n) :
    F s = F t := by
  suffices aux : ∀ m : ℕ, ∀ r : C, r ⊆ U → r.card = n → (r \ t).card ≤ m → F r = F t by
    exact aux _ s su ds le_rfl
  intro m
  induction m with
  | zero =>
    intro r _ dr e
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero e))
    rw [eq_of_subset_of_card_le sub (by omega)]
  | succ m ih =>
    intro r ru dr e
    by_cases sub : r ⊆ t
    · rw [eq_of_subset_of_card_le sub (by omega)]
    obtain ⟨i,ir,it⟩ := not_subset.mp sub
    have ts : ¬ t ⊆ r := fun z => sub (eq_of_subset_of_card_le z (by omega)).ge
    obtain ⟨j,jt,jr⟩ := not_subset.mp ts
    have eq := h (r.erase i) ((erase_subset _ _).trans ru)
      (by rw [card_erase_of_mem ir]; have := card_pos.mpr ⟨_,ir⟩; omega)
      i (ru ir) (notMem_erase _ _) j (tu jt) (fun hj => jr (mem_of_mem_erase hj))
    rw [insert_erase ir] at eq
    rw [eq]
    apply ih
    · exact insert_subset_iff.mpr ⟨tu jt, (erase_subset _ _).trans ru⟩
    · rw [card_insert_of_notMem (fun hj => jr (mem_of_mem_erase hj)),card_erase_of_mem ir]
      have := card_pos.mpr ⟨_,ir⟩
      omega
    have sub' : insert j (r.erase i) \ t ⊆ (r \ t).erase i := by
      intro k hk
      simp only [mem_sdiff,mem_insert,mem_erase] at hk ⊢
      rcases hk with ⟨rfl|hp,hn⟩
      · contradiction
      exact ⟨hp.1,hp.2,hn⟩
    apply (card_le_card sub').trans
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ir,it⟩)]
    omega

/-- All disjoint mixed exchange differences vanish. -/
def Flat (F : C → ℝ) : Prop :=
  ∀ i j k l : I, i ≠ j → k ≠ l → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
    ∀ s : C, s.card = 2 → i ∉ s → j ∉ s → k ∉ s → l ∉ s →
      F (insert i (insert k s)) - F (insert j (insert k s)) =
      F (insert i (insert l s)) - F (insert j (insert l s))

/-- A three-set can be chosen outside three specified indices. -/
lemma room (i j k : I) : ∃ s : C, s.card = 3 ∧ i ∉ s ∧ j ∉ s ∧ k ∉ s := by
  have b : ({i,j,k} : C).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ (card_singleton _).le)))
  obtain ⟨s,hs,ds⟩ := exists_subset_card_eq (s := ({i,j,k} : C)ᶜ)
    (n := 3) (by rw [card_compl,show Fintype.card I = 8 by rfl]; omega)
  exact ⟨s,ds,fun h => mem_compl.mp (hs h) (by simp),
    fun h => mem_compl.mp (hs h) (by simp),fun h => mem_compl.mp (hs h) (by simp)⟩

/-- Vanishing mixed exchange differences make a function affine on the four-set slice. -/
lemma flat_affine {F : C → ℝ} (hf : Flat F) :
    ∃ a : I → ℝ, ∃ b : ℝ, ∀ s : C, s.card = 4 → F s = (∑ i ∈ s, a i) + b := by
  have aux (i j : I) : ∃ d : ℝ, ∀ s : C, s.card = 3 → i ∉ s → j ∉ s →
      F (insert i s) - F (insert j s) = d := by
    obtain ⟨t,dt,it,jt,_⟩ := room i j j
    refine ⟨F (insert i t) - F (insert j t),fun s ds is' js => ?_⟩
    by_cases ij : i = j
    · simp [ij]
    let U : C := ({i,j} : C)ᶜ
    have sub (r : C) (hi : i ∉ r) (hj : j ∉ r) : r ⊆ U := by
      intro k hk
      simp only [U,mem_compl,mem_insert,mem_singleton,not_or]
      exact ⟨fun e => hi (e ▸ hk), fun e => hj (e ▸ hk)⟩
    apply constant_swap U 3 (fun r => F (insert i r) - F (insert j r)) _
      s t (sub s is' js) (sub t it jt) ds dt
    intro r hr dr k hk kr l hl lr
    by_cases kl : k = l
    · rw [kl]
    simp only [U,mem_compl,mem_insert,mem_singleton,not_or] at hk hl
    exact hf i j k l ij kl hk.1 hk.2 hl.1 hl.2 r (by omega)
      (fun h => mem_compl.mp (hr h) (by simp)) (fun h => mem_compl.mp (hr h) (by simp)) kr lr
  choose d hd using aux
  let a := fun i => d i 0
  have dif (i j : I) : d i j = a i - a j := by
    obtain ⟨r,dr,ir,jr,zr⟩ := room i j 0
    unfold a
    rw [← hd i j r dr ir jr,← hd i 0 r dr ir zr,← hd j 0 r dr jr zr]
    ring
  let G := fun s : C => F s - ∑ i ∈ s, a i
  let t : C := {0,1,2,3}
  refine ⟨a,G t,fun s ds => ?_⟩
  have he : G s = G t := by
    apply constant_swap univ 4 G _ s t (subset_univ _) (subset_univ _) ds (by decide)
    intro r _ dr i _ ir j _ jr
    have eq := hd i j r (by omega) ir jr
    rw [dif] at eq
    unfold G
    rw [sum_insert ir,sum_insert jr]
    linarith
  unfold G at he ⊢
  linarith
end
end NLA.Statements.PF01.Eight.Slice

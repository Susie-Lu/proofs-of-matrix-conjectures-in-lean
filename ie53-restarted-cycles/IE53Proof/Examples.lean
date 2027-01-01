import IE53Proof.Defs

/-!
# Cycles with three and with four components

Two exact examples with diagonal `A`. Three components: `A = diag(1/6, 3, 6)`, `v = (2, 1, 1)`, `α(v) = 3/14`,
`α(F v) = 2/11`, and `F(F(v)) = (50/77) v`. Four components: `A = diag(−11, −8, 10, 13)`, `v = (8, 7, 4, 4/3)`,
`α(v) = −1/14`, `α(F v) = 1/16`, and `F(F(v)) = (729/14) v`. For diagonal `A` with distinct entries, the components of
`v` in the eigenspaces are its coordinates (`diagonal_support`).
-/

set_option autoImplicit false

namespace NLA.Statements.IE53

open Matrix

/-- For `A = diag(d)` with every `d i` in `S` and every element of `S` taken by some `d i`, a vector with no zero
coordinate has components in exactly the eigenspaces of `S`: the component for `a` keeps the coordinates with
`d i = a`. -/
lemma diagonal_support {n : ℕ} (d v : Fin n → ℝ) (S : Finset ℝ)
    (hd : ∀ i, d i ∈ S) (hs : ∀ a ∈ S, ∃ i, d i = a) (hv : ∀ i, v i ≠ 0) :
    SupportedOn (diagonal d) v S := by
  refine ⟨fun a i => if d i = a then v i else 0, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,hj⟩ := hs a ha
    constructor
    · intro h
      exact hv j (by simpa [hj] using congrFun h j)
    · funext i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : d i = a <;> simp [hi]
  · funext i
    simp [Finset.sum_apply, hd i]

/-- The three-component example: `A = diag(1/6, 3, 6)`, `v = (2, 1, 1)`, `α(v) = 3/14`, `α(F v) = 2/11`,
`F(F(v)) = (50/77) v`. -/
theorem example_three :
    F (diagonal ![1 / 6, 3, 6]) (F (diagonal ![1 / 6, 3, 6]) ![2, 1, 1]) = (50 / 77 : ℝ) • ![2, 1, 1] := by
  have h1 : alpha (diagonal ![(1 : ℝ) / 6, 3, 6]) ![2, 1, 1] = 3 / 14 := by
    simp [alpha, mulVec, dotProduct, Fin.sum_univ_three, diagonal]
    norm_num
  have hF : F (diagonal ![(1 : ℝ) / 6, 3, 6]) ![2, 1, 1] = ![45 / 28, -5 / 7, 10 / 7] := by
    rw [F, h1]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, diagonal, Matrix.sub_apply,
      Matrix.one_apply] <;> norm_num
  have h2 : alpha (diagonal ![(1 : ℝ) / 6, 3, 6]) ![45 / 28, -5 / 7, 10 / 7] = 2 / 11 := by
    simp [alpha, mulVec, dotProduct, Fin.sum_univ_three, diagonal]
    norm_num
  rw [hF, F, h2]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, diagonal, Matrix.sub_apply, Matrix.one_apply] <;>
    norm_num

/-- The four-component example: `A = diag(−11, −8, 10, 13)`, `v = (8, 7, 4, 4/3)`, `α(v) = −1/14`, `α(F v) = 1/16`,
`F(F(v)) = (729/14) v`. -/
theorem example_four :
    F (diagonal ![-11, -8, 10, 13]) (F (diagonal ![-11, -8, 10, 13]) ![8, 7, 4, 4/3]) =
      (729 / 14 : ℝ) • ![8, 7, 4, 4/3] := by
  have h1 : alpha (diagonal ![-11, -8, 10, 13]) ![8, 7, 4, 4/3] = -1 / 14 := by
    norm_num [alpha, dotProduct, Fin.sum_univ_four, mulVec_diagonal]
  have hF : F (diagonal ![-11, -8, 10, 13]) ![8, 7, 4, 4/3] =
      ![144/7, 27, -432/7, -216/7] := by
    rw [F, h1]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, diagonal, Matrix.sub_apply, Matrix.one_apply]
  have h2 : alpha (diagonal ![-11, -8, 10, 13]) ![144/7, 27, -432/7, -216/7] = 1/16 := by
    norm_num [alpha, dotProduct, Fin.sum_univ_four, mulVec_diagonal]
  rw [hF, F, h2]
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, diagonal, Matrix.sub_apply, Matrix.one_apply]

/-- A cycle with components in three eigenspaces exists (`example_three`). -/
theorem cycle_three : CycleExists 3 := by
  refine ⟨3, diagonal ![1/6, 3, 6], ![2, 1, 1], {1/6, 3, 6}, 50/77,
    ⟨isSymm_diagonal _, ?_⟩, ?_, by norm_num, ?_, ?_, example_three⟩
  · norm_num [det_diagonal, Fin.prod_univ_three]
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · norm_num [Finset.card_insert_of_notMem]
  · apply diagonal_support
    · intro i
      fin_cases i <;> norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · intro i
      fin_cases i <;> norm_num

/-- A cycle with components in four eigenspaces exists (`example_four`). -/
theorem cycle_four : CycleExists 4 := by
  refine ⟨4, diagonal ![-11, -8, 10, 13], ![8, 7, 4, 4/3], {-11, -8, 10, 13}, 729/14,
    ⟨isSymm_diagonal _, ?_⟩, ?_, by norm_num, ?_, ?_, example_four⟩
  · norm_num [det_diagonal, Fin.prod_univ_four]
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · norm_num [Finset.card_insert_of_notMem]
  · apply diagonal_support
    · intro i
      fin_cases i <;> norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · intro i
      fin_cases i <;> norm_num

end NLA.Statements.IE53

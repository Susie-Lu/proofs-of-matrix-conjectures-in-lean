import PF01Proof.Defs

/-!
# Facts about the definitions

* `zero_padding`, `pad_to`: a real PSD factorization of size `k` gives one of every larger size. So
  `FiveFrom N` excludes every size at most four, not only size four.
* `diagonal_factors`, `rank_attained`: `M⁽ⁿ⁾` has a factorization of size `n`, so the infimum defining
  `psdRank (M n)` is attained.
* `psdRank_ge_five_of_fiveFrom`: `FiveFrom N` gives `5 ≤ psdRank (M n)` for every `n ≥ N`.
-/

set_option autoImplicit false

namespace NLA.Statements.PF01.Facts

open Matrix Finset

noncomputable section

/-- A real PSD factorization of size `k` gives one of size `k + 1`, by padding every factor with a zero row and
column. -/
theorem zero_padding {ι κ : Type} {D : ι → κ → ℝ} {k : ℕ}
    (h : HasPSDFactorization D k) : HasPSDFactorization D (k+1) := by
  let E : Matrix (Fin (k+1)) (Fin k) ℝ :=
    (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ).submatrix id Fin.castSucc
  have hi : Eᴴ * E = 1 := by
    unfold E
    rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      one_mul, submatrix_one _ (Fin.castSucc_injective k)]
  obtain ⟨A, B, ha, hb, h⟩ := h
  refine ⟨fun i => E * A i * Eᴴ, fun j => E * B j * Eᴴ,
    fun i => (ha i).mul_mul_conjTranspose_same E, fun j => (hb j).mul_mul_conjTranspose_same E, ?_⟩
  intro i j
  dsimp only
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (E * A i) Eᴴ E, hi, Matrix.mul_one,
    trace_mul_cycle, ← Matrix.mul_assoc, hi, Matrix.one_mul]

/-- A real PSD factorization of size `k` gives one of every size `l ≥ k`. -/
theorem pad_to {ι κ : Type} {D : ι → κ → ℝ} {k l : ℕ}
    (h : HasPSDFactorization D k) (hkl : k ≤ l) : HasPSDFactorization D l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact zero_padding ih

/-- The diagonal incidence factorization: `M⁽ⁿ⁾` has a real PSD factorization of size `n`. -/
lemma diagonal_factors (n : ℕ) : HasPSDFactorization (M n) n := by
  let d := fun (s : Finset (Fin n)) (i : Fin n) => if i ∈ s then (1 : ℝ) else 0
  have hp (s : Finset (Fin n)) : (diagonal (d s)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    unfold d
    split <;> norm_num
  refine ⟨fun I => diagonal (d I.val), fun J => diagonal (d J.val), fun _ => hp _,
    fun _ => hp _, ?_⟩
  intro I J
  rw [diagonal_mul_diagonal, trace_diagonal]
  simp only [M, d, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter,
    sum_const, nsmul_eq_mul, mul_one]

/-- The infimum defining `psdRank (M n)` is attained. -/
lemma rank_attained (n : ℕ) : HasPSDFactorization (M n) (psdRank (M n)) :=
  Nat.sInf_mem (s := {k | HasPSDFactorization (M n) k}) ⟨n, diagonal_factors n⟩

/-- If no `M⁽ⁿ⁾` with `n ≥ N` has a factorization of size four, then the real PSD rank of `M⁽ⁿ⁾` is at least five
for every `n ≥ N`. -/
theorem psdRank_ge_five_of_fiveFrom {N n : ℕ} (hF : FiveFrom N) (hn : N ≤ n) : 5 ≤ psdRank (M n) := by
  by_contra! h
  exact hF n hn (pad_to (rank_attained n) (by omega))

end

end NLA.Statements.PF01.Facts

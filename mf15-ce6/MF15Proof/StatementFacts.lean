import MF15Proof.Spectrum

/-!
# Facts about the statement

Bridge lemmas for the definitions in `Defs.lean`. They are not needed for the proof of `CE₆ ≤ 8`, which uses
`PowNonneg` as defined. They justify reading the definitions as the catalog's:
* `powAlong_indep`: `A^t` does not depend on the nonnegative diagonalization used;
* `powNonneg_iff_exists`: `PowNonneg` (for every diagonalization) is the same as for one;
* `powAlong_natCast`: at natural exponents `A^t` is the ordinary matrix power;
* `ce_le_of_admissible`, `admissible_ce`, `ce6UpperFrom_iff`, `ceEq_iff`: admissible thresholds and the infimum `CE`.
`conj_pow_aux` is in `Spectrum.lean`.
-/
set_option autoImplicit false

namespace NLA.Statements.MF15

open Matrix

variable {n : ℕ}

/-- A polynomial in `S diag(λ) S⁻¹` is `S diag(p(λ)) S⁻¹`. -/
theorem aeval_conj_diagonal (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S) (lam : Fin n → ℝ)
    (p : Polynomial ℝ) :
    Polynomial.aeval (S * diagonal lam * S⁻¹) p = S * diagonal (fun i => p.eval (lam i)) * S⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have : (fun i => (p + q).eval (lam i)) = fun i => p.eval (lam i) + q.eval (lam i) := by
      funext i; simp
    rw [this, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, conj_pow_aux S _ hS, diagonal_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      Matrix.one_mul]
    have : (fun i => (Polynomial.monomial k a).eval (lam i)) = a • (lam ^ k) := by
      funext i; simp [Polynomial.eval_monomial]
    rw [this, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Well-definedness of `A^t`**: any two diagonalizations of `A` give the same `S diag(λ^t) S⁻¹`. Proof: take the
Lagrange interpolant `p` of `x ↦ x^t` on the (finite) union of the two eigenvalue lists; both sides equal `p(A)`. -/
theorem powAlong_indep (A S S' : Matrix (Fin n) (Fin n) ℝ) (lam lam' : Fin n → ℝ) (t : ℝ)
    (h : IsNonnegDiagonalization A S lam) (h' : IsNonnegDiagonalization A S' lam') :
    powAlong S lam t = powAlong S' lam' t := by
  classical
  set s : Finset ℝ := Finset.univ.image lam ∪ Finset.univ.image lam' with hs
  set p : Polynomial ℝ := Lagrange.interpolate s id (fun x => x ^ t) with hp
  have key : ∀ x ∈ s, p.eval x = x ^ t := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) (r := fun x : ℝ => x ^ t) (Set.injOn_id _) hx
  have e1 : powAlong S lam t = Polynomial.aeval A p := by
    rw [h.2.2, aeval_conj_diagonal S h.1 lam p, powAlong]
    have hfun : (fun i => lam i ^ t) = fun i => p.eval (lam i) :=
      funext fun i => (key (lam i) (by simp [hs])).symm
    rw [hfun]
  have e2 : powAlong S' lam' t = Polynomial.aeval A p := by
    rw [h'.2.2, aeval_conj_diagonal S' h'.1 lam' p, powAlong]
    have hfun : (fun i => lam' i ^ t) = fun i => p.eval (lam' i) :=
      funext fun i => (key (lam' i) (by simp [hs])).symm
    rw [hfun]
  rw [e1, e2]

/-- `PowNonneg` (every diagonalization) agrees with the catalog's reading (one diagonalization) on `𝒢ₙ`. -/
theorem powNonneg_iff_exists (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsGDN A) (t : ℝ) :
    PowNonneg A t ↔ ∃ S lam, IsNonnegDiagonalization A S lam ∧ ∀ i j, 0 ≤ powAlong S lam t i j := by
  constructor
  · intro h
    obtain ⟨S, lam, hd⟩ := hA.2
    exact ⟨S, lam, hd, h S lam hd⟩
  · rintro ⟨S, lam, hd, hnn⟩ S' lam' hd' i j
    rw [← powAlong_indep A S S' lam lam' t hd hd']
    exact hnn i j

/-- At natural exponents `A^t` is the ordinary power (so the definition extends `A^k`; here `0^0 = 1`). -/
theorem powAlong_natCast (A S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (h : IsNonnegDiagonalization A S lam)
    (k : ℕ) : powAlong S lam (k : ℝ) = A ^ k := by
  rw [h.2.2, conj_pow_aux S _ h.1, diagonal_pow, powAlong]
  have hfun : (fun i => lam i ^ (k : ℝ)) = lam ^ k := funext fun i => by simp [Real.rpow_natCast]
  rw [hfun]

/-- The catalog's convention `0^t = 0` for `t > 0` holds for `Real.rpow`. -/
theorem zero_rpow_of_pos (t : ℝ) (ht : 0 < t) : (0 : ℝ) ^ t = 0 := Real.zero_rpow ht.ne'

/-- The class is nonempty (the identity is GDN), so `Admissible` is not vacuous. -/
theorem isGDN_one : IsGDN (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j => ?_, 1, fun _ => 1, isUnit_one, fun _ => zero_le_one, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> norm_num
  · simp

/-- Non-vacuity: `PowNonneg` can fail. `A = [[1,1,0],[0,4,1],[0,0,9]]` is GDN (eigenvalues 1, 4, 9) and the `(0,2)`
entry of `A^(1/2)` is the divided difference `f[1,4,9] = −1/60` of `√x`; so `0` is not admissible in order three. -/
theorem not_admissible_three_zero : ¬ Admissible 3 0 := by
  intro h
  set S : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 0, 3, 8; 0, 0, 40] with hSdef
  set Si : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1/3, 1/24; 0, 1/3, -1/15; 0, 0, 1/40] with hSidef
  set lam : Fin 3 → ℝ := ![1, 4, 9] with hlam
  set A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 4, 1; 0, 0, 9] with hAdef
  have hSSi : S * Si = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hSdef, hSidef, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hinv : S⁻¹ = Si := Matrix.inv_eq_right_inv hSSi
  have hunit : IsUnit S :=
    (isUnit_iff_isUnit_det S).mpr (Matrix.isUnit_det_of_right_inverse hSSi)
  have hd : IsNonnegDiagonalization A S lam := by
    refine ⟨hunit, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hlam]
    · rw [hinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hAdef, hSdef, hSidef, hlam, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
          Matrix.vecMul, dotProduct] <;> norm_num
  have hA : IsGDN A := ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [hAdef], S, lam, hd⟩
  have hneg := h.2 A hA (1/2) (by norm_num) S lam hd 0 2
  rw [powAlong, hinv] at hneg
  -- `hneg : 0 ≤ 24⁻¹ + 4 ^ 2⁻¹ * (-1 / 15) + 9 ^ 2⁻¹ * 40⁻¹`, i.e. `0 ≤ 1/24 − 2/15 + 3/40 = −1/60`
  simp [hSdef, hSidef, hlam, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.vecMul,
    dotProduct] at hneg
  norm_num at hneg

/-- Admissible thresholds are upward closed. -/
theorem admissible_mono (n : ℕ) (c c' : ℝ) (h : Admissible n c) (hc : c ≤ c') : Admissible n c' :=
  ⟨h.1.trans hc, fun A hA t ht => h.2 A hA t (lt_of_le_of_lt hc ht)⟩

/-- The target is monotone in `N`. -/
theorem ce6UpperFrom_mono (N N' : ℕ) (h : CE6UpperFrom N) (hN : N ≤ N') : CE6UpperFrom N' :=
  admissible_mono 6 _ _ h (by gcongr)

/-- An admissible threshold bounds the catalog's `CEₙ` (the infimum). -/
theorem ce_le_of_admissible (n : ℕ) (c : ℝ) (h : Admissible n c) : CE n ≤ c :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ h

/-- The target gives the catalog's quantity: `CE6UpperFrom N → CE₆ ≤ N/1000`. -/
theorem ce6_le_of_ce6UpperFrom (N : ℕ) (h : CE6UpperFrom N) : CE 6 ≤ (N : ℝ) / 1000 :=
  ce_le_of_admissible 6 _ h

/-- The catalog's set is closed: once some threshold is admissible (HJP Theorem 3.1), the infimum `CEₙ` is itself
admissible. -/
theorem admissible_ce (n : ℕ) (hne : ∃ c, Admissible n c) : Admissible n (CE n) := by
  obtain ⟨c0, hc0⟩ := hne
  refine ⟨le_csInf ⟨c0, hc0⟩ (fun _ hx => hx.1), fun A hA t ht => ?_⟩
  obtain ⟨c', hc'mem, hc'lt⟩ := exists_lt_of_csInf_lt ⟨c0, hc0⟩ ht
  exact hc'mem.2 A hA t hc'lt

/-- The target in terms of the catalog's `CE₆`: `CE6UpperFrom N` iff some threshold is admissible and `CE₆ ≤ N/1000`.
(The nonemptiness clause matters in Lean, where `sInf ∅ = 0`.) -/
theorem ce6UpperFrom_iff (N : ℕ) : CE6UpperFrom N ↔ (∃ c, Admissible 6 c) ∧ CE 6 ≤ (N : ℝ) / 1000 := by
  constructor
  · intro h
    exact ⟨⟨_, h⟩, ce6_le_of_ce6UpperFrom N h⟩
  · rintro ⟨hne, hle⟩
    exact admissible_mono 6 _ _ (admissible_ce 6 hne) hle

/-- The closed form `CEEq` agrees with `CE n = c` (plus admissibility, i.e. the infimum is attained) for `c > 0`. -/
theorem ceEq_iff (n : ℕ) (c : ℝ) (hc : 0 < c) : CEEq n c ↔ CE n = c ∧ Admissible n c := by
  have hbdd : BddBelow {c : ℝ | Admissible n c} := ⟨0, fun _ hx => hx.1⟩
  constructor
  · rintro ⟨hadm, hlow⟩
    refine ⟨le_antisymm (ce_le_of_admissible n c hadm) ?_, hadm⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨c'', hc''mem, hc''lt⟩ := exists_lt_of_csInf_lt ⟨c, hadm⟩ hlt
    obtain ⟨A, hA, t, ht, hneg⟩ := hlow c'' hc''lt
    exact hneg (hc''mem.2 A hA t ht)
  · rintro ⟨hce, hadm⟩
    refine ⟨hadm, fun c' hc' => ?_⟩
    by_contra hno
    push Not at hno
    have hadm' : Admissible n (max c' 0) :=
      ⟨le_max_right _ _, fun A hA t ht => hno A hA t (lt_of_le_of_lt (le_max_left _ _) ht)⟩
    have := ce_le_of_admissible n _ hadm'
    rw [hce] at this
    exact absurd this (not_le.mpr (max_lt hc' hc))

end NLA.Statements.MF15

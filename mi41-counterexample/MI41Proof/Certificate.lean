import MI41Proof.Norms

/-!
# MI-41: the certificate

The factors (Gaussian integers) and the word, with d = 2:
  A₀ = [[4, 2+2i], [2−2i, 4]],  A₁ = [[25, −4−i], [−4+i, 24]],  A₂ = [[22, −1−i], [−1+i, 25]],
  word A₂ A₁ A₂ A₁ A₀ A₀ (`wcert = [2, 1, 2, 1, 0, 0]`).
- Each factor is Hermitian with positive (1,1) entry and positive determinant (8, 583, 548), so positive definite.
- The word's product W is computed exactly (`word_eq`); with the test vector v = (−70, −48+53i),
  |W v|² > t |v|² for t = 111438958654820, so √t < ‖W‖ (`word_bound`).
- For each of the six grouped products G = A_{π 0}² A_{π 1}² A_{π 2}², the product is computed exactly and
  t·I − GᴴG is positive semidefinite (`quad_bound`), so ‖G‖ ≤ √t (`bound012` … `bound210`, `grouped_bound`).
-/

set_option autoImplicit false

namespace MI41Proof

open NLA.Statements.MI41 Matrix
open scoped ComplexOrder

/-- `A₀ = [[4, 2+2i], [2−2i, 4]]`. -/
def A0 : Matrix (Fin 2) (Fin 2) ℂ := !![(⟨4, 0⟩ : ℂ), ⟨2, 2⟩; ⟨2, -2⟩, ⟨4, 0⟩]
/-- `A₁ = [[25, −4−i], [−4+i, 24]]`. -/
def A1 : Matrix (Fin 2) (Fin 2) ℂ := !![(⟨25, 0⟩ : ℂ), ⟨-4, -1⟩; ⟨-4, 1⟩, ⟨24, 0⟩]
/-- `A₂ = [[22, −1−i], [−1+i, 25]]`. -/
def A2 : Matrix (Fin 2) (Fin 2) ℂ := !![(⟨22, 0⟩ : ℂ), ⟨-1, -1⟩; ⟨-1, 1⟩, ⟨25, 0⟩]

/-- The three factors. -/
def AA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![A0, A1, A2]

/-- The word `A₂ A₁ A₂ A₁ A₀ A₀`. -/
def wcert : List (Fin 3) := [2, 1, 2, 1, 0, 0]

/-- The threshold `t` with `‖G‖² ≤ t < ‖W‖²`. -/
noncomputable def tBound : ℝ := 111438958654820

lemma tBound_nonneg : 0 ≤ tBound := by norm_num [tBound]

lemma A0_posDef : A0.PosDef := posDef_two 4 4 2 2 (-2) (by norm_num) (by norm_num) (by norm_num)
lemma A1_posDef : A1.PosDef := posDef_two 25 24 (-4) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
lemma A2_posDef : A2.PosDef := posDef_two 22 25 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)

lemma AA_posDef (i : Fin 3) : (AA i).PosDef := by
  fin_cases i
  · exact A0_posDef
  · exact A1_posDef
  · exact A2_posDef

lemma wcert_count (i : Fin 3) : wcert.count i = 2 := by
  fin_cases i <;> rfl


lemma sq0 : AA 0 ^ 2 = !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AA, A0, sq, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma sq1 : AA 1 ^ 2 = !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AA, A1, sq, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma sq2 : AA 2 ^ 2 = !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AA, A2, sq, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma w0 : A1 * !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] = !![(⟨520, 48⟩ : ℂ), ⟨304, 376⟩; ⟨288, -360⟩, ⟨496, -48⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma w1 : A2 * !![(⟨520, 48⟩ : ℂ), ⟨304, 376⟩; ⟨288, -360⟩, ⟨496, -48⟩] = !![(⟨10792, 1128⟩ : ℂ), ⟨6144, 7824⟩; ⟨6632, -8528⟩, ⟨11720, -1272⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma w2 : A1 * !![(⟨10792, 1128⟩ : ℂ), ⟨6144, 7824⟩; ⟨6632, -8528⟩, ⟨11720, -1272⟩] = !![(⟨234744, 55680⟩ : ℂ), ⟨105448, 188968⟩; ⟨114872, -198392⟩, ⟨248880, -55680⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma w3 : A2 * !![(⟨234744, 55680⟩ : ℂ), ⟨105448, 188968⟩; ⟨114872, -198392⟩, ⟨248880, -55680⟩] = !![(⟨4851104, 1308480⟩ : ℂ), ⟨2015296, 3964096⟩; ⟨2581376, -4780736⟩, ⟨5927584, -1475520⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g01 : !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] * !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] = !![(⟨11488, -2352⟩ : ℂ), ⟨4784, 8312⟩; ⟨5568, -9096⟩, ⟨10312, 2352⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g012 : !![(⟨11488, -2352⟩ : ℂ), ⟨4784, 8312⟩; ⟨5568, -9096⟩, ⟨10312, 2352⟩] * !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] = !![(⟨4967656, -1308888⟩ : ℂ), ⟨2349088, 4782232⟩; ⟨2110840, -4046536⟩, ⟨5776416, 1640520⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma bound012 : specNorm (AA 0 ^ 2 * AA 1 ^ 2 * AA 2 ^ 2) ≤ Real.sqrt tBound := by
  rw [sq0, sq1, sq2, g01, g012]
  exact specNorm_le_sqrt _ _ tBound_nonneg
    (quad_bound ⟨4967656, -1308888⟩ ⟨2349088, 4782232⟩ ⟨2110840, -4046536⟩ ⟨5776416, 1640520⟩ tBound (by norm_num [tBound]) (by norm_num [tBound]))

lemma g02 : !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] * !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] = !![(⟨10160, 0⟩ : ℂ), ⟨8904, 8904⟩; ⟨6648, -6648⟩, ⟨13544, 0⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g021 : !![(⟨10160, 0⟩ : ℂ), ⟨8904, 8904⟩; ⟨6648, -6648⟩, ⟨13544, 0⟩] * !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] = !![(⟨4341240, -1308888⟩ : ℂ), ⟨3288712, 4782232⟩; ⟨1613392, -3604360⟩, ⟨6402832, 977256⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma bound021 : specNorm (AA 0 ^ 2 * AA 2 ^ 2 * AA 1 ^ 2) ≤ Real.sqrt tBound := by
  rw [sq0, sq2, sq1, g02, g021]
  exact specNorm_le_sqrt _ _ tBound_nonneg
    (quad_bound ⟨4341240, -1308888⟩ ⟨3288712, 4782232⟩ ⟨1613392, -3604360⟩ ⟨6402832, 977256⟩ tBound (by norm_num [tBound]) (by norm_num [tBound]))

lemma g10 : !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] * !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] = !![(⟨11488, 2352⟩ : ℂ), ⟨5568, 9096⟩; ⟨4784, -8312⟩, ⟨10312, -2352⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g102 : !![(⟨11488, 2352⟩ : ℂ), ⟨5568, 9096⟩; ⟨4784, -8312⟩, ⟨10312, -2352⟩] * !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] = !![(⟨4893960, 977256⟩ : ℂ), ⟨3061744, 5052712⟩; ⟨1950904, -3444424⟩, ⟨5850112, -1308888⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma bound102 : specNorm (AA 1 ^ 2 * AA 0 ^ 2 * AA 2 ^ 2) ≤ Real.sqrt tBound := by
  rw [sq1, sq0, sq2, g10, g102]
  exact specNorm_le_sqrt _ _ tBound_nonneg
    (quad_bound ⟨4893960, 977256⟩ ⟨3061744, 5052712⟩ ⟨1950904, -3444424⟩ ⟨5850112, -1308888⟩ tBound (by norm_num [tBound]) (by norm_num [tBound]))

lemma g12 : !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] * !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] = !![(⟨323527, -6909⟩ : ℂ), ⟨-153066, -60897⟩; ⟨-123127, 51685⟩, ⟨383326, 6909⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g120 : !![(⟨323527, -6909⟩ : ℂ), ⟨-153066, -60897⟩; ⟨-123127, 51685⟩, ⟨383326, 6909⟩] * !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] = !![(⟨4341240, 1308888⟩ : ℂ), ⟨1613392, 3604360⟩; ⟨3288712, -4782232⟩, ⟨6402832, -977256⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma bound120 : specNorm (AA 1 ^ 2 * AA 2 ^ 2 * AA 0 ^ 2) ≤ Real.sqrt tBound := by
  rw [sq1, sq2, sq0, g12, g120]
  exact specNorm_le_sqrt _ _ tBound_nonneg
    (quad_bound ⟨4341240, 1308888⟩ ⟨1613392, 3604360⟩ ⟨3288712, -4782232⟩ ⟨6402832, -977256⟩ tBound (by norm_num [tBound]) (by norm_num [tBound]))

lemma g20 : !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] * !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] = !![(⟨10160, 0⟩ : ℂ), ⟨6648, 6648⟩; ⟨8904, -8904⟩, ⟨13544, 0⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g201 : !![(⟨10160, 0⟩ : ℂ), ⟨6648, 6648⟩; ⟨8904, -8904⟩, ⟨13544, 0⟩] * !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] = !![(⟨4893960, -977256⟩ : ℂ), ⟨1950904, 3444424⟩; ⟨3061744, -5052712⟩, ⟨5850112, 1308888⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma bound201 : specNorm (AA 2 ^ 2 * AA 0 ^ 2 * AA 1 ^ 2) ≤ Real.sqrt tBound := by
  rw [sq2, sq0, sq1, g20, g201]
  exact specNorm_le_sqrt _ _ tBound_nonneg
    (quad_bound ⟨4893960, -977256⟩ ⟨1950904, 3444424⟩ ⟨3061744, -5052712⟩ ⟨5850112, 1308888⟩ tBound (by norm_num [tBound]) (by norm_num [tBound]))

lemma g21 : !![(⟨486, 0⟩ : ℂ), ⟨-47, -47⟩; ⟨-47, 47⟩, ⟨627, 0⟩] * !![(⟨642, 0⟩ : ℂ), ⟨-196, -49⟩; ⟨-196, 49⟩, ⟨593, 0⟩] = !![(⟨323527, 6909⟩ : ℂ), ⟨-123127, -51685⟩; ⟨-153066, 60897⟩, ⟨383326, -6909⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma g210 : !![(⟨323527, 6909⟩ : ℂ), ⟨-123127, -51685⟩; ⟨-153066, 60897⟩, ⟨383326, -6909⟩] * !![(⟨24, 0⟩ : ℂ), ⟨16, 16⟩; ⟨16, -16⟩, ⟨24, 0⟩] = !![(⟨4967656, 1308888⟩ : ℂ), ⟨2110840, 4046536⟩; ⟨2349088, -4782232⟩, ⟨5776416, -1640520⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

lemma bound210 : specNorm (AA 2 ^ 2 * AA 1 ^ 2 * AA 0 ^ 2) ≤ Real.sqrt tBound := by
  rw [sq2, sq1, sq0, g21, g210]
  exact specNorm_le_sqrt _ _ tBound_nonneg
    (quad_bound ⟨4967656, 1308888⟩ ⟨2110840, 4046536⟩ ⟨2349088, -4782232⟩ ⟨5776416, -1640520⟩ tBound (by norm_num [tBound]) (by norm_num [tBound]))


lemma word_eq : wordProd AA wcert = !![(⟨4851104, 1308480⟩ : ℂ), ⟨2015296, 3964096⟩; ⟨2581376, -4780736⟩, ⟨5927584, -1475520⟩] := by
  have h : wordProd AA wcert = A2 * (A1 * (A2 * (A1 * AA 0 ^ 2))) := by
    simp [wordProd, wcert, AA, sq]
  rw [h, sq0, w0, w1, w2, w3]

/-- The word beats the threshold: `√t < ‖W‖` (test vector `v = (−70, −48+53i)`). -/
lemma word_bound : Real.sqrt tBound < specNorm (wordProd AA wcert) := by
  rw [word_eq]
  apply sqrt_lt_specNorm _ _ tBound_nonneg ⟨-70, 0⟩ ⟨-48, 53⟩
  simp [Complex.sq_norm, Complex.normSq_apply, tBound]
  norm_num

/-- Every grouped product is below the threshold: `‖G‖ ≤ √t`. -/
lemma grouped_bound (π : Equiv.Perm (Fin 3)) :
    specNorm (groupedProd AA 2 π) ≤ Real.sqrt tBound := by
  unfold groupedProd
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      specNorm (AA i ^ 2 * AA j ^ 2 * AA k ^ 2) ≤ Real.sqrt tBound := by
    intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | exact (hij rfl).elim
      | exact (hik rfl).elim
      | exact (hjk rfl).elim
      | skip
    · exact bound012
    · exact bound021
    · exact bound102
    · exact bound120
    · exact bound201
    · exact bound210
  exact key _ _ _ (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide))

end MI41Proof

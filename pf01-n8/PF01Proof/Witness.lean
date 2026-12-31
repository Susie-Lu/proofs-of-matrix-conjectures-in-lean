import PF01Proof.Defs

set_option autoImplicit false

/-!
# Nonvacuity witness: `M⁽⁵⁾` has a size-4 PSD factorization

An exact rational factorization (no square roots). It adapts Colbrook's construction (Theorem 1 of
`PF-01_subset_intersection`): the constant block weights are replaced by per-index scalars `g_I` and
fixed diagonal block weights, chosen so that every entry is rational.

For a 2-subset `I` of `Fin 5` with indicator `x`, put `m = x₃ + x₄`, `s = 2 - m`,
`Z_I = [[s(x₀-x₁)/2, x₃-x₄], [s(x₀+x₁-2x₂)/6, s²/3]]` and `g_I = (1+m)/4`. Then
`A_I = g_I [Z_I; I₂] diag(4,1) [Z_Iᵀ I₂]` and, for a 3-subset `J` with `K = Jᶜ`,
`B_J = g_K [I₂; -Z_Kᵀ] diag(1,3) [I₂ -Z_K]`. Both are PSD, and
`tr(A_I B_J) = g_I g_K (4Δ₁₁² + Δ₁₂² + 12Δ₂₁² + 3Δ₂₂²) = 2 - |I ∩ K| = |I ∩ J|` with `Δ = Z_I - Z_K`.
-/

namespace NLA.Statements.PF01.Witness

open Matrix Finset

noncomputable section

/-- Left frame `[Z; I₂]`. -/
def XL (z : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![z 0 0, z 0 1; z 1 0, z 1 1; 1, 0; 0, 1]

/-- Right frame `[I₂; -Zᵀ]`. -/
def YR (w : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 0, 1; -w 0 0, -w 1 0; -w 0 1, -w 1 1]

/-- Row factor shape `g • [Z; I₂] diag(4,1) [Z; I₂]ᵀ`. -/
def AF (g : ℝ) (z : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  g • (XL z * diagonal ![(4 : ℝ), 1] * (XL z)ᵀ)

/-- Column factor shape `h • [I₂; -Wᵀ] diag(1,3) [I₂; -Wᵀ]ᵀ`. -/
def BF (h : ℝ) (w : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h • (YR w * diagonal ![(1 : ℝ), 3] * (YR w)ᵀ)

lemma AF_psd {g : ℝ} (hg : 0 ≤ g) (z : Matrix (Fin 2) (Fin 2) ℝ) : (AF g z).PosSemidef := by
  have hd : (diagonal ![(4 : ℝ), 1]).PosSemidef :=
    posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have h := hd.mul_mul_conjTranspose_same (XL z)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul hg

lemma BF_psd {g : ℝ} (hg : 0 ≤ g) (w : Matrix (Fin 2) (Fin 2) ℝ) : (BF g w).PosSemidef := by
  have hd : (diagonal ![(1 : ℝ), 3]).PosSemidef :=
    posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have h := hd.mul_mul_conjTranspose_same (YR w)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul hg

lemma trace_AF_BF (g h : ℝ) (z w : Matrix (Fin 2) (Fin 2) ℝ) :
    (AF g z * BF h w).trace = g * h * (4 * (z 0 0 - w 0 0) ^ 2 + (z 0 1 - w 0 1) ^ 2
      + 12 * (z 1 0 - w 1 0) ^ 2 + 3 * (z 1 1 - w 1 1) ^ 2) := by
  simp only [AF, BF, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  simp [XL, YR]
  ring

/-- The 100 identities, in indicator coordinates (each `a`, `b` is a 0/1 vector with two ones). -/
lemma key0 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ)
    (ha0 : a0 = 0 ∨ a0 = 1) (ha1 : a1 = 0 ∨ a1 = 1) (ha2 : a2 = 0 ∨ a2 = 1)
    (ha3 : a3 = 0 ∨ a3 = 1) (ha4 : a4 = 0 ∨ a4 = 1)
    (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) (hb2 : b2 = 0 ∨ b2 = 1)
    (hb3 : b3 = 0 ∨ b3 = 1) (hb4 : b4 = 0 ∨ b4 = 1)
    (sa : a0 + a1 + a2 + a3 + a4 = 2) (sb : b0 + b1 + b2 + b3 + b4 = 2) :
    (1 + a3 + a4) / 4 * ((1 + b3 + b4) / 4) *
      (4 * ((2 - a3 - a4) * (a0 - a1) / 2 - (2 - b3 - b4) * (b0 - b1) / 2) ^ 2
        + (a3 - a4 - (b3 - b4)) ^ 2
        + 12 * ((2 - a3 - a4) * (a0 + a1 - 2 * a2) / 6 - (2 - b3 - b4) * (b0 + b1 - 2 * b2) / 6) ^ 2
        + 3 * ((2 - a3 - a4) ^ 2 / 3 - (2 - b3 - b4) ^ 2 / 3) ^ 2)
      = 2 - (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) := by
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
    rcases ha3 with rfl | rfl <;> rcases ha4 with rfl | rfl <;> norm_num at sa <;>
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
    rcases hb3 with rfl | rfl <;> rcases hb4 with rfl | rfl <;> norm_num at sb <;> norm_num

/-- The rational point `Z` attached to a 0/1 vector. -/
def zm (x : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 - x 3 - x 4) * (x 0 - x 1) / 2, x 3 - x 4;
     (2 - x 3 - x 4) * (x 0 + x 1 - 2 * x 2) / 6, (2 - x 3 - x 4) ^ 2 / 3]

/-- The rational weight `g` attached to a 0/1 vector. -/
def gw (x : Fin 5 → ℝ) : ℝ := (1 + x 3 + x 4) / 4

lemma key (x y : Fin 5 → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (sx : ∑ i, x i = 2) (sy : ∑ i, y i = 2) :
    (AF (gw x) (zm x) * BF (gw y) (zm y)).trace = 2 - ∑ i, x i * y i := by
  rw [trace_AF_BF, Fin.sum_univ_five]
  rw [Fin.sum_univ_five] at sx sy
  exact key0 (x 0) (x 1) (x 2) (x 3) (x 4) (y 0) (y 1) (y 2) (y 3) (y 4)
    (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) sx sy

lemma gw_nonneg {x : Fin 5 → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) : 0 ≤ gw x := by
  unfold gw
  rcases hx 3 with h3 | h3 <;> rcases hx 4 with h4 | h4 <;> rw [h3, h4] <;> norm_num

/-- Indicator vector of a subset. -/
def ind (s : Finset (Fin 5)) (i : Fin 5) : ℝ := if i ∈ s then 1 else 0

/-- Indicator vector of the complement. -/
def cind (s : Finset (Fin 5)) (i : Fin 5) : ℝ := 1 - ind s i

lemma ind_01 (s : Finset (Fin 5)) (i : Fin 5) : ind s i = 0 ∨ ind s i = 1 := by
  unfold ind; split_ifs <;> simp

lemma cind_01 (s : Finset (Fin 5)) (i : Fin 5) : cind s i = 0 ∨ cind s i = 1 := by
  unfold cind ind; split_ifs <;> simp

lemma sum_ind (s : Finset (Fin 5)) : ∑ i, ind s i = (s.card : ℝ) := by
  simp [ind]

lemma sum_ind_mul (s t : Finset (Fin 5)) : ∑ i, ind s i * ind t i = ((s ∩ t).card : ℝ) := by
  have h : ∀ i, ind s i * ind t i = ind (s ∩ t) i := by
    intro i; unfold ind; simp only [mem_inter]; split_ifs <;> simp_all
  simp only [h, sum_ind]

lemma sum_cind (s : Finset (Fin 5)) : ∑ i, cind s i = 5 - (s.card : ℝ) := by
  simp only [cind, Finset.sum_sub_distrib, sum_ind, sum_const, card_univ, Fintype.card_fin]
  norm_num

lemma sum_ind_cind (s t : Finset (Fin 5)) :
    ∑ i, ind s i * cind t i = (s.card : ℝ) - ((s ∩ t).card : ℝ) := by
  simp only [cind, mul_sub, mul_one, Finset.sum_sub_distrib, sum_ind, sum_ind_mul]

/-- `M⁽⁵⁾` has a real PSD factorization of size 4. -/
theorem hasPSD_five_four : NLA.Statements.PF01.HasPSDFactorization (NLA.Statements.PF01.M 5) 4 := by
  refine ⟨fun I => AF (gw (ind I.1)) (zm (ind I.1)),
    fun J => BF (gw (cind J.1)) (zm (cind J.1)), ?_, ?_, ?_⟩
  · intro I
    exact AF_psd (gw_nonneg (ind_01 I.1)) _
  · intro J
    exact BF_psd (gw_nonneg (cind_01 J.1)) _
  · intro I J
    have hI : I.1.card = 2 := I.2
    have hJ : J.1.card = 3 := J.2
    have sx : ∑ i, ind I.1 i = 2 := by rw [sum_ind, hI]; norm_num
    have sy : ∑ i, cind J.1 i = 2 := by rw [sum_cind, hJ]; norm_num
    rw [key _ _ (ind_01 I.1) (cind_01 J.1) sx sy, sum_ind_cind, hI]
    simp only [NLA.Statements.PF01.M]
    push_cast
    ring

/-- Hence `FiveFrom 5` fails: the predicate is not vacuous at size 4. -/
theorem not_fiveFrom_five : ¬ NLA.Statements.PF01.FiveFrom 5 :=
  fun h => h 5 le_rfl hasPSD_five_four

end

end NLA.Statements.PF01.Witness

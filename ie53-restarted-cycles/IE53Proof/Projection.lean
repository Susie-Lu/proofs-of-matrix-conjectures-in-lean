import IE53Proof.Defs

/-!
# Eigenvector components and the cycle criterion

Write `v = Σ_{a ∈ S} w a` with `w a` an eigenvector for `a`. Eigenvectors of distinct eigenvalues are orthogonal
(`eigen_orthogonal`), so `α(v) = t` is the balance equation `Σ_a ‖w a‖² · a(1 − t a) = 0` (`alpha_iff_balance`), and
`F` multiplies each component by `(1 − a)(1 − α(v) a)` (`step_sum`). Hence `F(F(v)) = λv` holds iff
`(1 − a)²(1 − α(v) a)(1 − α(F v) a) = λ` for every `a ∈ S` (`cycle_iff`). Conversely, if this holds with any `β` in
place of `α(F v)`, then `β = α(F v)` (`second_alpha`).
-/

set_option autoImplicit false

namespace NLA.Statements.IE53

open Matrix

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {S : Finset ℝ}
  {w : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {lam : ℝ}

/-- A nonzero vector has positive squared length. -/
lemma self_pos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- Eigenvectors of a symmetric matrix for distinct eigenvalues are orthogonal. -/
lemma eigen_orthogonal (h : A.IsSymm) {a b : ℝ} {x y : Fin n → ℝ}
    (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (hab : a ≠ b) : x ⬝ᵥ y = 0 := by
  have e := h.dotProduct_mulVec_comm (x := x) (y := y)
  rw [hx, hy, dotProduct_smul, dotProduct_smul, dotProduct_comm y x,
    smul_eq_mul, smul_eq_mul] at e
  exact (mul_eq_zero.mp (show (a-b) * (x ⬝ᵥ y) = 0 by rw [sub_mul, e, sub_self])).resolve_left
    (sub_ne_zero.mpr hab)

/-- Pairing with the eigenvector `w a` picks out the `a`-term of a combination of the `w b`. -/
lemma project_sum (h : A.IsSymm) (hw : ∀ a ∈ S, A *ᵥ w a = a • w a)
    {a : ℝ} (ha : a ∈ S) (c : ℝ → ℝ) :
    w a ⬝ᵥ (∑ b ∈ S, c b • w b) = c a * (w a ⬝ᵥ w a) := by
  rw [dotProduct_sum, Finset.sum_eq_single_of_mem a ha]
  · rw [dotProduct_smul, smul_eq_mul]
  · intro b hb hba
    rw [dotProduct_smul, eigen_orthogonal h (hw a ha) (hw b hb) (Ne.symm hba), smul_zero]

/-- A sum of nonzero eigenvectors for the distinct eigenvalues of a nonempty set is nonzero. -/
lemma eigen_sum_ne (h : A.IsSymm) (hw : ∀ a ∈ S, w a ≠ 0 ∧ A *ᵥ w a = a • w a)
    (hne : S.Nonempty) : ∑ a ∈ S, w a ≠ 0 := by
  obtain ⟨a,ha⟩ := hne
  intro he
  have hp := project_sum h (fun b hb => (hw b hb).2) ha (fun _ => 1)
  simp only [one_smul, one_mul, he, dotProduct_zero] at hp
  exact (self_pos (hw a ha).1).ne hp

/-- **The balance equation.** For `v = Σ_{a ∈ S} w a`, `α(v) = t` iff `Σ_a ‖w a‖² · a(1 − t a) = 0`. -/
lemma alpha_iff_balance (h : SymmNonsing A) (hv : v ≠ 0)
    (hw : ∀ a ∈ S, A *ᵥ w a = a • w a) (hs : v = ∑ a ∈ S, w a) (t : ℝ) :
    alpha A v = t ↔ ∑ a ∈ S, (w a ⬝ᵥ w a) * (a * (1 - t * a)) = 0 := by
  have hn : A *ᵥ v ≠ 0 := fun he =>
    h.2.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, he⟩)
  have hav : A *ᵥ v = ∑ a ∈ S, a • w a := by
    rw [hs, mulVec_sum]
    exact Finset.sum_congr rfl hw
  rw [alpha, div_eq_iff (self_pos hn).ne', ← sub_eq_zero]
  apply iff_of_eq
  congr 1
  rw [hav, hs, sum_dotProduct, sum_dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_dotProduct, project_sum h.1 hw ha (fun b => b), smul_eq_mul]
  ring

/-- The factor `(1 − a)(1 − t a)` by which `F` multiplies the component for `a` when `α(v) = t`. -/
noncomputable def stepFactor (t a : ℝ) := (1 - a) * (1 - t * a)

/-- `F` acts on each eigenvector component by its factor: `F(v) = Σ_a (1 − a)(1 − α(v) a) · w a`. -/
lemma step_sum (hw : ∀ a ∈ S, A *ᵥ w a = a • w a) (hs : v = ∑ a ∈ S, w a) :
    F A v = ∑ a ∈ S, stepFactor (alpha A v) a • w a := by
  rw [F, hs, mulVec_sum, mulVec_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sub_mulVec, one_mulVec, sub_mulVec, one_mulVec, smul_mulVec, hw a ha, smul_smul,
    ← one_smul ℝ (w a)] 
  simp only [smul_smul, mul_one]
  rw [← sub_smul, mulVec_smul, hw a ha, smul_smul, ← sub_smul]
  unfold stepFactor
  congr 1
  ring

/-- Rescaled eigenvectors are eigenvectors. -/
lemma scaled_eigen (hw : ∀ a ∈ S, A *ᵥ w a = a • w a) (c : ℝ → ℝ) :
    ∀ a ∈ S, A *ᵥ (c a • w a) = a • (c a • w a) := by
  intro a ha
  rw [mulVec_smul, hw a ha, smul_comm]

/-- **The cycle criterion.** `F(F(v)) = λv` iff `(1 − a)²(1 − α(v) a)(1 − α(F v) a) = λ` for every `a ∈ S`. -/
lemma cycle_iff (h : A.IsSymm) (hs : SupportedOn A v S) :
    F A (F A v) = lam • v ↔
      ∀ a ∈ S, (1-a)^2 * (1-alpha A v*a) * (1-alpha A (F A v)*a) = lam := by
  obtain ⟨w,hw,hs⟩ := hs
  have he := fun a ha => (hw a ha).2
  let c := stepFactor (alpha A v)
  let d := stepFactor (alpha A (F A v))
  have eq : F A (F A v) = ∑ a ∈ S, (d a * c a) • w a := by
    rw [step_sum (scaled_eigen he c) (step_sum he hs)]
    simp only [smul_smul, d, c]
  have el : lam • v = ∑ a ∈ S, lam • w a := by rw [hs, Finset.smul_sum]
  have factor (a : ℝ) : d a * c a =
      (1-a)^2 * (1-alpha A v*a) * (1-alpha A (F A v)*a) := by
    unfold d c stepFactor
    ring
  rw [eq, el]
  constructor
  · intro H a ha
    have hp := congrArg (fun z => w a ⬝ᵥ z) H
    rw [project_sum h he ha, project_sum h he ha, factor] at hp
    exact mul_right_cancel₀ (self_pos (hw a ha).1).ne' hp
  · intro H
    apply Finset.sum_congr rfl
    intro a ha
    rw [factor, H a ha]

/-- If `(1 − a)²(1 − α(v) a)(1 − β a) = λ` on `S` with `λ ≠ 0`, then `β = α(F v)`: the balance equation of `F(v)`
is `λ` times that of `v`. -/
lemma second_alpha (h : SymmNonsing A) (hv : v ≠ 0) (hs : SupportedOn A v S)
    (hl : lam ≠ 0) {β : ℝ} (hq : ∀ a ∈ S, (1-a)^2 * (1-alpha A v*a) * (1-β*a) = lam) :
    alpha A (F A v) = β := by
  obtain ⟨w,hw,hs⟩ := hs
  have he := fun a ha => (hw a ha).2
  let c := stepFactor (alpha A v)
  have hf := step_sum he hs
  have hc := scaled_eigen he c
  have hn : F A v ≠ 0 := by
    rw [hf]
    apply eigen_sum_ne h.1
    · intro a ha
      refine ⟨smul_ne_zero ?_ (hw a ha).1, hc a ha⟩
      have hne := (hq a ha).trans_ne hl
      simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
        not_false_eq_true, not_or] at hne
      exact mul_ne_zero hne.1.1 hne.1.2
    · by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hs
      exact hv hs
  apply (alpha_iff_balance h hn hc hf β).mpr
  have hz := (alpha_iff_balance h hv he hs (alpha A v)).mp rfl
  rw [← mul_zero lam, ← hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hq a ha]
  unfold c stepFactor
  ring

end NLA.Statements.IE53

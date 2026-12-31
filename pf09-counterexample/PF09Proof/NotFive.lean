import PF09Proof.Defs

/-!
# The witness is not a sum of five squares

Suppose `fWit = Σ_{j<5} (xᵀB_j y)²`. Polarizing twice turns this into dot-product identities between the vectors
`A i k = ((t_i)ᵀ B_j t_k)_{j<5} ∈ ℝ⁵`, where `t₀, t₁, t₂` are the orthogonal test vectors `(1,1,1)/3`,
`(1,−1,0)/√6` and `(1,1,−2)/(3√2)`, each of squared length `1/3` (`GridEq`, `five_grid`). These identities say that
the four vectors `A 0 1, A 0 2, A 1 0, A 2 0` are orthonormal, and they fix their dot products with
`A 1 1, A 1 2, A 2 1, A 2 2` up to four parameters `p, q, r, s` (`Blocks`, `grid_blocks`). Four orthonormal vectors in
`ℝ⁵` leave room for only one more direction (`complete_four`). So the remaining Gram data would have to be the square
of a single vector `(a, b, c, d)`, and the equations of `impossible_schur` have no real solution.
-/

set_option autoImplicit false

namespace NLA.Statements.PF09

open Matrix

/-- The three orthogonal test vectors `(1,1,1)/3`, `(1,−1,0)/√6` and `(1,1,−2)/(3√2)`, each of squared length `1/3`.
The length absorbs the factor `9` of the witness. -/
noncomputable def testVec : Fin 3 → Fin 3 → ℝ :=
  ![![1/3,1/3,1/3], ![√6/6,-√6/6,0], ![√2/6,√2/6,-√2/3]]

theorem test_dot (i k : Fin 3) :
    testVec i ⬝ᵥ testVec k = if i = k then 1/3 else 0 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases k <;>
    norm_num [testVec, dotProduct, Fin.sum_univ_three] <;> ring_nf <;>
    simp [h6, h2] <;> norm_num

theorem test_sum (i : Fin 3) : (∑ j, testVec i j) = if i = 0 then 1 else 0 := by
  fin_cases i <;> norm_num [testVec, Fin.sum_univ_three] <;> ring

/-- The five values `xᵀB_j y`, as a vector in `ℝ⁵`. -/
noncomputable def evalFive (B : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ)
    (x y : Fin 3 → ℝ) : Fin 5 → ℝ := fun j => x ⬝ᵥ (B j *ᵥ y)

/-- Polarize first in the left variable and then in the right variable. -/
theorem polar_five (B : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ x y, fWit x y = ∑ j, (x ⬝ᵥ (B j *ᵥ y)) ^ 2) (x z y t : Fin 3 → ℝ) :
    evalFive B x y ⬝ᵥ evalFive B z t + evalFive B x t ⬝ᵥ evalFive B z y =
    2 * (9 * (x ⬝ᵥ z) * (y ⬝ᵥ t) - (∑ i, x i) * (∑ i, z i) * (∑ i, y i) * (∑ i, t i)) := by
  have L (u v w : Fin 3 → ℝ) : evalFive B (u + v) w = evalFive B u w + evalFive B v w := by
    funext j
    simp only [evalFive, add_dotProduct, Pi.add_apply]
  have R (u v w : Fin 3 → ℝ) : evalFive B u (v + w) = evalFive B u v + evalFive B u w := by
    funext j
    simp only [evalFive, mulVec_add, dotProduct_add, Pi.add_apply]
  have diag (u v : Fin 3 → ℝ) : evalFive B u v ⬝ᵥ evalFive B u v =
      9 * (u ⬝ᵥ u) * (v ⬝ᵥ v) - (∑ i, u i)^2 * (∑ i, v i)^2 := by
    simpa only [evalFive, fWit, dotProduct, sq] using (hB u v).symm
  have half (v : Fin 3 → ℝ) : evalFive B x v ⬝ᵥ evalFive B z v =
      9 * (x ⬝ᵥ z) * (v ⬝ᵥ v) - (∑ i, x i) * (∑ i, z i) * (∑ i, v i)^2 := by
    have e := diag (x + z) v
    rw [L] at e
    simp only [add_dotProduct, dotProduct_add, Pi.add_apply, Finset.sum_add_distrib,
      dotProduct_comm z x, dotProduct_comm (evalFive B z v) (evalFive B x v)] at e
    linear_combination (e - diag x v - diag z v) / 2
  have e := half (y + t)
  simp only [R, add_dotProduct, dotProduct_add, Pi.add_apply, Finset.sum_add_distrib,
    dotProduct_comm t y] at e
  linear_combination e - half y - half t

/-- The double polarization evaluated on the three test vectors. -/
def GridEq (A : Fin 3 → Fin 3 → Fin 5 → ℝ) : Prop :=
  ∀ i k j l, A i j ⬝ᵥ A k l + A i l ⬝ᵥ A k j =
    2 * (((if i = k then 1 else 0) : ℝ) * (if j = l then 1 else 0) -
      (if i = 0 then 1 else 0) * (if k = 0 then 1 else 0) *
      (if j = 0 then 1 else 0) * (if l = 0 then 1 else 0))

theorem five_grid (h : SumOfSquares 5 fWit) :
    ∃ A, GridEq A ∧ A 0 0 = 0 := by
  obtain ⟨B, hB⟩ := h
  let A := fun i j => evalFive B (testVec i) (testVec j)
  have eq : GridEq A := by
    intro i k j l
    unfold A
    rw [polar_five B hB]
    simp only [test_dot, test_sum]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp only [hi, hj, ↓reduceIte] <;> ring
  refine ⟨A, eq, ?_⟩
  have h0 := eq 0 0 0 0
  norm_num at h0
  exact h0

/-- A 4 × 5 real matrix has a unit vector in its kernel. -/
theorem unit_kernel (D : Matrix (Fin 4) (Fin 5) ℝ) :
    ∃ z : Fin 5 → ℝ, D *ᵥ z = 0 ∧ z ⬝ᵥ z = 1 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := D.mulVecLin) (by simp)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hD : D *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  have hp : 0 < v ⬝ᵥ v := by
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, by rw [mulVec_smul, hD, smul_zero], ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- Four orthonormal vectors `a, b, c, d` in `ℝ⁵`, completed by a unit kernel vector `z` to an orthonormal basis
(the rows of `Q`, with `QᵀQ = 1`), give a dot-product expansion whose last term has rank at most one. -/
theorem complete_four (a b c d : Fin 5 → ℝ)
    (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1) (hcc : c ⬝ᵥ c = 1) (hdd : d ⬝ᵥ d = 1)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (had : a ⬝ᵥ d = 0)
    (hbc : b ⬝ᵥ c = 0) (hbd : b ⬝ᵥ d = 0) (hcd : c ⬝ᵥ d = 0) :
    ∃ w : (Fin 5 → ℝ) → ℝ, ∀ x y, x ⬝ᵥ y =
      (a ⬝ᵥ x)*(a ⬝ᵥ y) + (b ⬝ᵥ x)*(b ⬝ᵥ y) + (c ⬝ᵥ x)*(c ⬝ᵥ y) +
      (d ⬝ᵥ x)*(d ⬝ᵥ y) + w x * w y := by
  obtain ⟨z, hz, hzz⟩ := unit_kernel (Matrix.of ![a,b,c,d])
  have haz : a ⬝ᵥ z = 0 := congrFun hz 0
  have hbz : b ⬝ᵥ z = 0 := congrFun hz 1
  have hcz : c ⬝ᵥ z = 0 := congrFun hz 2
  have hdz : d ⬝ᵥ z = 0 := congrFun hz 3
  let Q : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![a,b,c,d,z]
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    change Q i ⬝ᵥ Q j = (1 : Matrix (Fin 5) (Fin 5) ℝ) i j
    rw [Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Q] <;>
      first | assumption | rwa [dotProduct_comm]
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  refine ⟨fun x => z ⬝ᵥ x, fun x y => ?_⟩
  calc
    x ⬝ᵥ y = x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ y)) := by rw [mulVec_mulVec, hQt, one_mulVec]
    _ = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) := by rw [dotProduct_mulVec, vecMul_transpose]
    _ = _ := by rw [dotProduct, Fin.sum_univ_five]; rfl

/-- The rank-one equations force the vector to vanish: two sums of squares give `ab = ac = 0`; the first two
relations then kill `cd` and `bd`, so the product of the two equal diagonal sums vanishes. -/
theorem vanish_four (a b c d : ℝ)
    (h₁ : a*b = c*d) (h₂ : a*c = b*d) (h₃ : a*d = -(b*c))
    (h₄ : a^2 + d^2 = b^2 + c^2) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have u : (a*d)^2 + (a*b)^2 = 0 := by
    linear_combination a*d*h₃ + a*b*h₁
  have v : (a*d)^2 + (a*c)^2 = 0 := by
    linear_combination a*d*h₃ + a*c*h₂
  have ab : a*b = 0 := by nlinarith [sq_nonneg (a*d)]
  have ac : a*c = 0 := by nlinarith [sq_nonneg (a*d)]
  have T : (a^2 + d^2)^2 = 0 := by
    calc
      _ = (a^2 + d^2)*(a^2 + d^2 - (b^2 + c^2)) +
          (a*b)^2 + (a*c)^2 + (b*d)^2 + (c*d)^2 := by ring
      _ = 0 := by rw [h₄, ← h₁, ← h₂, ab, ac]; ring
  have t := sq_eq_zero_iff.mp T
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The Schur-complement equations: the four diagonal equations and five off-diagonal constraints. The last equation
adds the two opposite entries, which eliminates the free parameter `μ`. They have no real solution. -/
theorem impossible_schur (p q r s a b c d : ℝ)
    (h₁ : 1 = p^2 + r^2 + a^2) (h₂ : 1 = p^2 + s^2 + b^2)
    (h₃ : 1 = q^2 + r^2 + c^2) (h₄ : 1 = q^2 + s^2 + d^2)
    (h₅ : 0 = r*s + a*b) (h₆ : 0 = r*s + c*d)
    (h₇ : 0 = p*q + a*c) (h₈ : 0 = p*q + b*d)
    (h₉ : 0 = a*d + b*c) : False := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vanish_four a b c d (by linarith) (by linarith)
    (by linarith) (by linarith)
  have rs : r*s = 0 := by linarith
  have pq : p*q = 0 := by linarith
  rcases mul_eq_zero.mp rs with rfl | rfl <;>
    rcases mul_eq_zero.mp pq with rfl | rfl <;> linarith

/-- The Gram data of the coefficient vectors, in the order `01, 02, 10, 20, 11, 12, 21, 22`. The first four are
orthonormal; the middle four lines give the cross block, with parameters `p, q, r, s`. -/
def Blocks (a b c d x y z t : Fin 5 → ℝ) (p q r s : ℝ) : Prop :=
  a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧ d ⬝ᵥ d = 1 ∧
  a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ a ⬝ᵥ d = 0 ∧
  b ⬝ᵥ c = 0 ∧ b ⬝ᵥ d = 0 ∧ c ⬝ᵥ d = 0 ∧
  a ⬝ᵥ x = 0 ∧ a ⬝ᵥ y = p ∧ a ⬝ᵥ z = 0 ∧ a ⬝ᵥ t = q ∧
  b ⬝ᵥ x = -p ∧ b ⬝ᵥ y = 0 ∧ b ⬝ᵥ z = -q ∧ b ⬝ᵥ t = 0 ∧
  c ⬝ᵥ x = 0 ∧ c ⬝ᵥ y = 0 ∧ c ⬝ᵥ z = r ∧ c ⬝ᵥ t = s ∧
  d ⬝ᵥ x = -r ∧ d ⬝ᵥ y = -s ∧ d ⬝ᵥ z = 0 ∧ d ⬝ᵥ t = 0 ∧
  x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ z ⬝ᵥ z = 1 ∧ t ⬝ᵥ t = 1 ∧
  x ⬝ᵥ y = 0 ∧ z ⬝ᵥ t = 0 ∧ x ⬝ᵥ z = 0 ∧ y ⬝ᵥ t = 0 ∧
  x ⬝ᵥ t + y ⬝ᵥ z = 0

/-- The test-vector identities give the Gram data `Blocks`. The parameters `p, q, r, s` are four of the dot products
(so four conjuncts hold by definition); every other conjunct is one instance of `GridEq`. -/
theorem grid_blocks (A : Fin 3 → Fin 3 → Fin 5 → ℝ) (h : GridEq A) (hz : A 0 0 = 0) :
    ∃ p q r s, Blocks (A 0 1) (A 0 2) (A 1 0) (A 2 0)
      (A 1 1) (A 1 2) (A 2 1) (A 2 2) p q r s := by
  refine ⟨A 0 1 ⬝ᵥ A 1 2, A 0 1 ⬝ᵥ A 2 2, A 1 0 ⬝ᵥ A 2 1, A 1 0 ⬝ᵥ A 2 2, ?_⟩
  unfold Blocks
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have E := h 0 0 1 1
    norm_num at E
    linarith only [E]
  · have E := h 0 0 2 2
    norm_num at E
    linarith only [E]
  · have E := h 1 1 0 0
    norm_num at E
    linarith only [E]
  · have E := h 2 2 0 0
    norm_num at E
    linarith only [E]
  · have E := h 0 0 1 2
    norm_num [dotProduct_comm (A 0 2) (A 0 1)] at E
    linarith only [E]
  · have E := h 0 1 1 0
    norm_num [hz] at E
    linarith only [E]
  · have E := h 0 2 1 0
    norm_num [hz] at E
    linarith only [E]
  · have E := h 0 1 2 0
    norm_num [hz] at E
    linarith only [E]
  · have E := h 0 2 2 0
    norm_num [hz] at E
    linarith only [E]
  · have E := h 1 2 0 0
    norm_num at E
    linarith only [E]
  · have E := h 0 1 1 1
    norm_num at E
    linarith only [E]
  · have E := h 0 2 1 1
    norm_num at E
    linarith only [E]
  · have E := h 0 1 2 1
    norm_num at E
    linarith only [E]
  · have E := h 0 1 2 2
    norm_num at E
    linarith only [E]
  · have E := h 0 2 2 1
    norm_num at E
    linarith only [E]
  · have E := h 0 2 2 2
    norm_num at E
    linarith only [E]
  · have E := h 1 1 0 1
    norm_num [dotProduct_comm (A 1 1) (A 1 0)] at E
    linarith only [E]
  · have E := h 1 1 0 2
    norm_num [dotProduct_comm (A 1 2) (A 1 0)] at E
    linarith only [E]
  · have E := h 2 1 0 1
    norm_num [dotProduct_comm (A 2 1) (A 1 0)] at E
    linarith only [E]
  · have E := h 2 1 0 2
    norm_num [dotProduct_comm (A 2 2) (A 1 0)] at E
    linarith only [E]
  · have E := h 2 2 0 1
    norm_num [dotProduct_comm (A 2 1) (A 2 0)] at E
    linarith only [E]
  · have E := h 2 2 0 2
    norm_num [dotProduct_comm (A 2 2) (A 2 0)] at E
    linarith only [E]
  · have E := h 1 1 1 1
    norm_num at E
    linarith only [E]
  · have E := h 1 1 2 2
    norm_num at E
    linarith only [E]
  · have E := h 2 2 1 1
    norm_num at E
    linarith only [E]
  · have E := h 2 2 2 2
    norm_num at E
    linarith only [E]
  · have E := h 1 1 1 2
    norm_num [dotProduct_comm (A 1 2) (A 1 1)] at E
    linarith only [E]
  · have E := h 2 2 1 2
    norm_num [dotProduct_comm (A 2 2) (A 2 1)] at E
    linarith only [E]
  · have E := h 1 2 1 1
    norm_num at E
    linarith only [E]
  · have E := h 1 2 2 2
    norm_num at E
    linarith only [E]
  · simpa using h 1 2 1 2

/-- Apply the dot-product expansion to the last four vectors. Their components along the fifth direction would
solve the impossible Schur-complement equations. -/
theorem blocks_false (a b c d x y z t : Fin 5 → ℝ) (p q r s : ℝ)
    (H : Blocks a b c d x y z t p q r s) : False := by
  obtain ⟨haa, hbb, hcc, hdd, hab, hac, had, hbc, hbd, hcd,
    hax, hay, haz, hat, hbx, hby, hbz, hbt, hcx, hcy, hcz, hct, hdx, hdy, hdz, hdt,
    hxx, hyy, hzz, htt, hxy, hzt, hxz, hyt, hcross⟩ := H
  obtain ⟨w, hw⟩ := complete_four a b c d haa hbb hcc hdd hab hac had hbc hbd hcd
  refine impossible_schur p q r s (w x) (w y) (w z) (w t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have E := hw x x
    rw [hxx, hax, hbx, hcx, hdx] at E
    linear_combination E
  · have E := hw y y
    rw [hyy, hay, hby, hcy, hdy] at E
    linear_combination E
  · have E := hw z z
    rw [hzz, haz, hbz, hcz, hdz] at E
    linear_combination E
  · have E := hw t t
    rw [htt, hat, hbt, hct, hdt] at E
    linear_combination E
  · have E := hw x y
    rw [hxy, hax, hay, hbx, hby, hcx, hcy, hdx, hdy] at E
    linear_combination E
  · have E := hw z t
    rw [hzt, haz, hat, hbz, hbt, hcz, hct, hdz, hdt] at E
    linear_combination E
  · have E := hw x z
    rw [hxz, hax, haz, hbx, hbz, hcx, hcz, hdx, hdz] at E
    linear_combination E
  · have E := hw y t
    rw [hyt, hay, hat, hby, hbt, hcy, hct, hdy, hdt] at E
    linear_combination E
  · rw [hw x t, hw y z, hax, hat, hbx, hbt, hcx, hct, hdx, hdt,
      hay, haz, hby, hbz, hcy, hcz, hdy, hdz] at hcross
    linear_combination -hcross

theorem impossible_grid (A : Fin 3 → Fin 3 → Fin 5 → ℝ)
    (h : GridEq A) (hz : A 0 0 = 0) : False := by
  obtain ⟨p,q,r,s,H⟩ := grid_blocks A h hz
  exact blocks_false _ _ _ _ _ _ _ _ p q r s H

/-- **The witness is not a sum of five squares of bilinear forms.** -/
theorem not_five_witness : ¬ SumOfSquares 5 fWit := by
  intro h
  obtain ⟨A, hA, hz⟩ := five_grid h
  exact impossible_grid A hA hz

end NLA.Statements.PF09

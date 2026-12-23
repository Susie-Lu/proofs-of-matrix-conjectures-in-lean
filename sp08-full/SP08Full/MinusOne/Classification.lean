import Mathlib
import MinusOne.Endpoint

/-! # The maximizers at the endpoint a = −1

At `a = −1` the box `[−1, 1]` is symmetric: changing the signs of a set of rows and of the same columns (`D A D` with
`D` diagonal, `D² = 1`) keeps a matrix in the box and keeps its spectrum. The maximizers are therefore classified only
up to such sign changes (X. Zhan, SIAM J. Matrix Anal. Appl. 27 (2006)).

The proof. A maximizer `A` has every entry `±1` (Biborski's theorem), so `∑ λᵢ² = ‖A‖² = n²`, and its spread is at
least `√(2n² − 1)`, so `λ_max² + λ_min² ≥ n² − 1/2`. Hence no third eigenvalue has modulus at least one. A principal
`3 × 3` block with two eigenvalues `≥ 1` (or two `≤ −1`) would give one (`no_third`). After a sign change that makes
the first row of the block positive, eight of the sixteen `±1` blocks are of that kind (`triple_pattern`). The other
eight force, with one more sign change, the block form of a candidate (`sign_structure`), and the spread then forces a
best size. -/

open NLA.Statements.SP08 Matrix SP08Neg

namespace MinusOne

variable {n : ℕ}

/-! ## Sign changes -/

/-- The sign change `D A D` with `D = diag d`. -/
def signed (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => d i * d j * A i j

theorem sign_mul_self {d : Fin n → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1) (i : Fin n) : d i * d i = 1 := by
  rcases hd i with h | h <;> rw [h] <;> norm_num

theorem diagonal_sign_sq {d : Fin n → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1) :
    diagonal d * diagonal d = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact sign_mul_self hd i

theorem signed_eq (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    signed d A = diagonal d * A * diagonal d := by
  ext i j
  simp only [signed, mul_diagonal, diagonal_mul]
  ring

theorem spread_signed {d : Fin n → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1) (A : Matrix (Fin n) (Fin n) ℝ) :
    spread (signed d A) = spread A := by
  have hD := diagonal_sign_sq hd
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨diagonal d, diagonal d, hD, hD⟩
  have hu : signed d A = (u : Matrix (Fin n) (Fin n) ℝ) * A * ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
      Matrix (Fin n) (Fin n) ℝ) := signed_eq d A
  unfold spread
  rw [hu, spectrum.units_conjugate]

theorem rank_signed {d : Fin n → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1) (A : Matrix (Fin n) (Fin n) ℝ) :
    (signed d A).rank = A.rank := by
  have hdet : IsUnit (diagonal d).det := by
    have h1 := congrArg det (diagonal_sign_sq hd)
    rw [det_mul, det_one] at h1
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1)
  rw [signed_eq, rank_mul_eq_left_of_isUnit_det _ _ hdet, rank_mul_eq_right_of_isUnit_det _ _ hdet]

/-! ## The value at a = −1 -/

theorem candSq_minus_one (n k : ℕ) : candSq n k (-1) = (n:ℝ)^2 + 4*(k:ℝ)*((n:ℝ)-k) := by
  unfold candSq; ring

theorem half_value (n : ℕ) : 2*(n:ℝ)^2 - 1 ≤ candSq n (n/2) (-1) := by
  rw [candSq_minus_one]
  have h := Nat.div_add_mod n 2
  have hr : n % 2 ≤ 1 := by omega
  have hn : (n:ℝ) = 2*((n/2 : ℕ):ℝ) + ((n%2 : ℕ):ℝ) := by exact_mod_cast h.symm
  have hr1 : ((n%2 : ℕ):ℝ) ≤ 1 := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ ((n%2 : ℕ):ℝ) := Nat.cast_nonneg _
  rw [hn]
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]

theorem best_value {n k : ℕ} (hk : IsBestSize n k (-1)) : 2*(n:ℝ)^2 - 1 ≤ candSq n k (-1) :=
  (half_value n).trans (hk.2 _ (Nat.div_le_self n 2))

theorem best_interior {n k : ℕ} (hn : 2 ≤ n) (hk : IsBestSize n k (-1)) : 0 < k ∧ k < n := by
  have hv := best_value hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [candSq_minus_one, h, Nat.cast_zero] at hv
      exfalso; nlinarith
    · exact h
  · rcases lt_or_eq_of_le hk.1 with h | h
    · exact h
    · rw [candSq_minus_one, h, sub_self, mul_zero, add_zero] at hv
      exfalso; nlinarith

theorem candidate_target {n k : ℕ} (hn : 2 ≤ n) (hk : IsBestSize n k (-1)) :
    spread (candidate n k (-1)) = Real.sqrt (candSq n k (-1)) := by
  obtain ⟨h0, h1⟩ := best_interior hn hk
  exact IntervalSpreadNeg.candidate_value (by norm_num) h0 h1

theorem upper (h : ExactNegFrom 2) {n k : ℕ} (hn : 2 ≤ n) (hk : IsBestSize n k (-1))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : EntryInterval (-1) A) :
    spread A ≤ Real.sqrt (candSq n k (-1)) := by
  have hb := endpoint_compare h hn hA
  have h0 : 0 < n / 2 := Nat.div_pos hn (by norm_num)
  have h1 : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
  rw [IntervalSpreadNeg.candidate_value (by norm_num) h0 h1] at hb
  exact hb.trans (Real.sqrt_le_sqrt (hk.2 _ (Nat.div_le_self n 2)))

/-! ## The extreme eigenvalues of a maximizer -/

theorem sqsum_of_signs {A : Matrix (Fin n) (Fin n) ℝ} (hs : ∀ i j, A i j = -1 ∨ A i j = 1) :
    ∑ i, ∑ j, (A i j)^2 = (n:ℝ)^2 := by
  have h1 : ∀ i j, (A i j)^2 = 1 := fun i j => by rcases hs i j with h | h <;> rw [h] <;> norm_num
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- At a matrix with `‖A‖² = n²` and spread at least `√(2n² − 1)`, the extreme eigenvalues have opposite signs and
carry all but less than one of the squared norm. -/
theorem extremes (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (hsq : ∑ i, ∑ j, (A i j)^2 = (n:ℝ)^2) (hbig : 2*(n:ℝ)^2 - 1 ≤ (spread A)^2) :
    sInf (spectrum ℝ A) < 0 ∧ 0 < sSup (spectrum ℝ A) ∧
      (n:ℝ)^2 < (sSup (spectrum ℝ A))^2 + (sInf (spectrum ℝ A))^2 + 1 := by
  have hn0 : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  obtain ⟨_, hi⟩ := spectrum_extremes hn0 ha
  obtain ⟨u, hu, eu⟩ := unit_eigenvector ha hi
  have hle := (rayleigh_bounds ha u).1
  rw [quadratic_eigen eu, hu] at hle
  simp only [mul_one] at hle
  have hs0 : 0 ≤ spread A := by unfold spread; linarith
  have hspos : 0 < spread A := by nlinarith
  have hE := IntervalSpreadNeg.spread_energy hn0 ha hspos
  rw [hsq] at hE
  unfold spread at hE hbig hs0
  set S := sSup (spectrum ℝ A)
  set I := sInf (spectrum ℝ A)
  have h1 : (S+I)^2 ≤ 1 := by linarith
  have h2 : 2 ≤ S - I := by nlinarith
  have h3 : S + I ≤ 1 := by nlinarith [sq_nonneg (S+I-1)]
  have h4 : -1 ≤ S + I := by nlinarith [sq_nonneg (S+I+1)]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [sq_nonneg (S+I)]

/-- If a unit-free test vector `z` with no component along the eigenvector `t` has `τ·zᵀAz ≥ |z|²`, some other
eigenvalue `λ_r` has `τ·λ_r ≥ 1`. -/
theorem third_eigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian) {t : Fin n} {τ : ℝ}
    {z : Fin n → ℝ} (hzt : SP08InputsNeg.eigCoord ha.eigenvectorUnitary z t = 0) (hz : 0 < normSq z)
    (hq : normSq z ≤ τ * quadratic A z) :
    ∃ r, r ≠ t ∧ 1 ≤ τ * ha.eigenvalues r := by
  have hn : normSq z = ∑ i, (SP08InputsNeg.eigCoord ha.eigenvectorUnitary z i) ^ 2 := by
    change z ⬝ᵥ z = _
    rw [← SP08InputsNeg.eigCoord_dot ha.eigenvectorUnitary z z]
    simp only [dotProduct, pow_two]
  have hquad : quadratic A z =
      ∑ i, ha.eigenvalues i * (SP08InputsNeg.eigCoord ha.eigenvectorUnitary z i) ^ 2 := by
    have h := SP08InputsNeg.eigCoord_dot ha.eigenvectorUnitary z (A *ᵥ z)
    change z ⬝ᵥ (A *ᵥ z) = _
    rw [← h]
    simp only [dotProduct, SP08InputsNeg.eigCoord_apply ha]
    apply Finset.sum_congr rfl
    intro i _
    ring
  generalize SP08InputsNeg.eigCoord ha.eigenvectorUnitary z = c at hn hquad hzt
  by_contra! hall
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h0
    have : normSq z = 0 := by rw [hn]; simp [h0]
    linarith
  have hi0t : i0 ≠ t := fun h => hi0 (by rw [h]; exact hzt)
  have key : ∑ i, (τ * ha.eigenvalues i - 1) * c i ^ 2 < ∑ _i : Fin n, (0:ℝ) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hit : i = t
      · rw [hit, hzt]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hall i hit]) (sq_nonneg _)
    · exact ⟨i0, Finset.mem_univ _, mul_neg_of_neg_of_pos (by linarith [hall i0 hi0t])
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi0)))⟩
  have hsum : ∑ i, (τ * ha.eigenvalues i - 1) * c i ^ 2 = τ * quadratic A z - normSq z := by
    rw [hquad, hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [Finset.sum_const_zero] at key
  linarith

/-- A maximizer has no plane of test vectors on which `τ·A ≥ 1` (`τ = ±1`): that would give a third eigenvalue of
modulus at least one. -/
theorem no_third (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (hsq : ∑ i, ∑ j, (A i j)^2 = (n:ℝ)^2) (hbig : 2*(n:ℝ)^2 - 1 ≤ (spread A)^2)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (w₁ w₂ : Fin n → ℝ)
    (hpos : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → 0 < normSq (α • w₁ + β • w₂))
    (hform : ∀ α β : ℝ, normSq (α • w₁ + β • w₂) ≤ τ * quadratic A (α • w₁ + β • w₂)) : False := by
  have hn0 : 0 < n := by omega
  obtain ⟨hI, hS, hmass⟩ := extremes hn ha hsq hbig
  obtain ⟨lo, hi⟩ := spectrum_extremes hn0 ha
  rw [ha.spectrum_real_eq_range_eigenvalues] at lo hi
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := lo
  rw [← ha.spectrum_real_eq_range_eigenvalues] at hp hq
  have hF := SP08InputsNeg.spectralMatrix_sqsum ha.eigenvectorUnitary ha.eigenvalues
  rw [← SP08InputsNeg.spectralMatrix_eq ha, hsq] at hF
  -- the pivot `t` (the extreme on the side of `τ`) and the other extreme `o`
  obtain ⟨t, o, hto, ho, hext⟩ : ∃ t o : Fin n, t ≠ o ∧ τ * ha.eigenvalues o < 0 ∧
      (ha.eigenvalues t)^2 + (ha.eigenvalues o)^2 =
        (sSup (spectrum ℝ A))^2 + (sInf (spectrum ℝ A))^2 := by
    rcases hτ with h | h
    · refine ⟨p, q, fun e => by rw [e] at hp; linarith, by rw [h, hq]; linarith, by rw [hp, hq]⟩
    · refine ⟨q, p, fun e => by rw [e] at hq; linarith, by rw [h, hp]; linarith, by rw [hp, hq]; ring⟩
  obtain ⟨α, β, hne, hc⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * SP08InputsNeg.eigCoord ha.eigenvectorUnitary w₁ t +
        β * SP08InputsNeg.eigCoord ha.eigenvectorUnitary w₂ t = 0 := by
    generalize SP08InputsNeg.eigCoord ha.eigenvectorUnitary w₁ t = c₁
    generalize SP08InputsNeg.eigCoord ha.eigenvectorUnitary w₂ t = c₂
    by_cases h0 : c₁ = 0 ∧ c₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h0.1, h0.2]; ring⟩
    · refine ⟨c₂, -c₁, ?_, by ring⟩
      by_contra! hh
      exact h0 ⟨by linarith [hh.2], hh.1⟩
  have hzt : SP08InputsNeg.eigCoord ha.eigenvectorUnitary (α • w₁ + β • w₂) t = 0 := by
    simp only [SP08InputsNeg.eigCoord, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hc ⊢
    exact hc
  obtain ⟨r, hrt, hr⟩ := third_eigenvalue ha hzt (hpos α β hne) (hform α β)
  have hro : r ≠ o := fun e => by rw [e] at hr; linarith
  have hr2 : 1 ≤ (ha.eigenvalues r)^2 := by
    rcases hτ with h | h <;> rw [h] at hr <;> nlinarith
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (ha.eigenvalues i)^2)
    (Finset.subset_univ ({r, t, o} : Finset (Fin n))) (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simp [hrt, hro]), Finset.sum_pair hto] at hsub
  linarith

/-! ## Principal 3 × 3 blocks -/

/-- The vector with entries `x, y, z` at `a, b, c` and `0` elsewhere. -/
def vec3 (a b c : Fin n) (x y z : ℝ) : Fin n → ℝ := Pi.single a x + Pi.single b y + Pi.single c z

theorem vec3_combo (a b c : Fin n) (x₁ y₁ z₁ x₂ y₂ z₂ α β : ℝ) :
    α • vec3 a b c x₁ y₁ z₁ + β • vec3 a b c x₂ y₂ z₂ =
      vec3 a b c (α*x₁+β*x₂) (α*y₁+β*y₂) (α*z₁+β*z₂) := by
  ext i
  simp only [vec3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

theorem normSq_vec3 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z : ℝ) :
    normSq (vec3 a b c x y z) = x^2 + y^2 + z^2 := by
  simp only [normSq, vec3, add_dotProduct, dotProduct_add, single_dotProduct,
    Pi.single_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, ite_true, ite_false]
  ring

theorem quadratic_vec3 {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A j i = A i j)
    (a b c : Fin n) (x y z : ℝ) :
    quadratic A (vec3 a b c x y z) =
      x^2*A a a + y^2*A b b + z^2*A c c + 2*x*y*A a b + 2*x*z*A a c + 2*y*z*A b c := by
  simp only [quadratic, vec3, mulVec, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single]
  rw [hA a b, hA a c, hA b c]
  ring

theorem pos_combo {α β u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : α ≠ 0 ∨ β ≠ 0) : 0 < u*α^2 + v*β^2 := by
  rcases hne with h | h
  · have := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg β]
  · have := lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg α]

/-- A principal block on `a, b, c` with a plane of test vectors on which `τ·A ≥ 1`, written in the coordinates
where the first row of the block is positive: the second and third coordinates are multiplied by `A a b` and
`A a c`. -/
theorem bad_pattern (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (hs : ∀ i j, A i j = -1 ∨ A i j = 1)
    (hsq : ∑ i, ∑ j, (A i j)^2 = (n:ℝ)^2) (hbig : 2*(n:ℝ)^2 - 1 ≤ (spread A)^2)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ)
    (hpos : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      0 < (α*x₁+β*x₂)^2 + (α*y₁+β*y₂)^2 + (α*z₁+β*z₂)^2)
    (hform : ∀ α β : ℝ,
      (α*x₁+β*x₂)^2 + (α*y₁+β*y₂)^2 + (α*z₁+β*z₂)^2 ≤ τ * ((α*x₁+β*x₂)^2*A a a + (α*y₁+β*y₂)^2*A b b
        + (α*z₁+β*z₂)^2*A c c + 2*(α*x₁+β*x₂)*(α*y₁+β*y₂) + 2*(α*x₁+β*x₂)*(α*z₁+β*z₂)
        + 2*(α*y₁+β*y₂)*(α*z₁+β*z₂)*(A a b*A a c*A b c))) : False := by
  have hsymm : ∀ i j, A j i = A i j := fun i j => (show A.IsSymm from ha).apply i j
  have sab : A a b ^ 2 = 1 := by rcases hs a b with h | h <;> rw [h] <;> norm_num
  have sac : A a c ^ 2 = 1 := by rcases hs a c with h | h <;> rw [h] <;> norm_num
  have hlin (α β : ℝ) : α • vec3 a b c x₁ (A a b*y₁) (A a c*z₁) + β • vec3 a b c x₂ (A a b*y₂) (A a c*z₂) =
      vec3 a b c (α*x₁+β*x₂) (A a b*(α*y₁+β*y₂)) (A a c*(α*z₁+β*z₂)) := by
    rw [vec3_combo]; congr 1 <;> ring
  apply no_third hn ha hsq hbig hτ (vec3 a b c x₁ (A a b*y₁) (A a c*z₁)) (vec3 a b c x₂ (A a b*y₂) (A a c*z₂))
  · intro α β hne
    rw [hlin, normSq_vec3 hab hac hbc]
    have h := hpos α β hne
    have e : (α*x₁+β*x₂)^2 + (A a b*(α*y₁+β*y₂))^2 + (A a c*(α*z₁+β*z₂))^2 =
        (α*x₁+β*x₂)^2 + (α*y₁+β*y₂)^2 + (α*z₁+β*z₂)^2 := by
      linear_combination (α*y₁+β*y₂)^2*sab + (α*z₁+β*z₂)^2*sac
    rw [e]; exact h
  · intro α β
    rw [hlin, normSq_vec3 hab hac hbc, quadratic_vec3 hsymm a b c]
    have h := hform α β
    generalize α*x₁+β*x₂ = X at h ⊢
    generalize α*y₁+β*y₂ = Y at h ⊢
    generalize α*z₁+β*z₂ = Z at h ⊢
    have e1 : X^2 + (A a b*Y)^2 + (A a c*Z)^2 = X^2 + Y^2 + Z^2 := by
      linear_combination Y^2*sab + Z^2*sac
    have e2 : X^2*A a a + (A a b*Y)^2*A b b + (A a c*Z)^2*A c c + 2*X*(A a b*Y)*A a b
        + 2*X*(A a c*Z)*A a c + 2*(A a b*Y)*(A a c*Z)*A b c =
        X^2*A a a + Y^2*A b b + Z^2*A c c + 2*X*Y + 2*X*Z + 2*Y*Z*(A a b*A a c*A b c) := by
      linear_combination (Y^2*A b b + 2*X*Y)*sab + (Z^2*A c c + 2*X*Z)*sac
    rw [e1, e2]; exact h

/-- The sign of `A a b · A a c · A b c` that a maximizer's principal block on `a, b, c` must have, given its
diagonal. -/
noncomputable def pat (da db dc : ℝ) : ℝ :=
  if da = 1 then (if db = -1 ∧ dc = -1 then -1 else 1) else (if db = 1 ∧ dc = 1 then 1 else -1)

section Bad
variable (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (hs : ∀ i j, A i j = -1 ∨ A i j = 1)
    (hsq : ∑ i, ∑ j, (A i j)^2 = (n:ℝ)^2) (hbig : 2*(n:ℝ)^2 - 1 ≤ (spread A)^2)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hn ha hs hsq hbig hab hac hbc

-- The eight blocks with the wrong sign. In the positive-row coordinates each has two orthogonal eigenvectors
-- with eigenvalues `≥ 1` (`τ = 1`) or `≤ −1` (`τ = −1`).

theorem bad1 (h1 : A a a = 1) (h2 : A b b = 1) (h3 : A c c = 1) (h4 : A a b * A a c * A b c = -1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inl rfl) 0 1 (-1) 2 1 1
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 6) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad2 (h1 : A a a = 1) (h2 : A b b = 1) (h3 : A c c = -1) (h4 : A a b * A a c * A b c = -1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inl rfl) 1 1 0 (-1) 1 (-1)
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 3) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad3 (h1 : A a a = 1) (h2 : A b b = -1) (h3 : A c c = 1) (h4 : A a b * A a c * A b c = -1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inl rfl) 1 0 1 (-1) (-1) 1
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 3) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad4 (h1 : A a a = 1) (h2 : A b b = -1) (h3 : A c c = -1) (h4 : A a b * A a c * A b c = 1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inr rfl) 0 1 (-1) 1 (-1) (-1)
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 3) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad5 (h1 : A a a = -1) (h2 : A b b = 1) (h3 : A c c = 1) (h4 : A a b * A a c * A b c = -1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inl rfl) 0 1 (-1) 1 1 1
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 3) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad6 (h1 : A a a = -1) (h2 : A b b = 1) (h3 : A c c = -1) (h4 : A a b * A a c * A b c = 1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inr rfl) 1 0 (-1) 1 (-1) 1
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 3) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad7 (h1 : A a a = -1) (h2 : A b b = -1) (h3 : A c c = 1) (h4 : A a b * A a c * A b c = 1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inr rfl) 1 (-1) 0 1 1 (-1)
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 3) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

theorem bad8 (h1 : A a a = -1) (h2 : A b b = -1) (h3 : A c c = -1) (h4 : A a b * A a c * A b c = 1) : False :=
  bad_pattern hn ha hs hsq hbig hab hac hbc (Or.inr rfl) 1 (-1) 0 1 1 (-2)
    (fun α β hne => by nlinarith [pos_combo (u := 2) (v := 6) (by norm_num) (by norm_num) hne])
    (fun α β => by rw [h1, h2, h3, h4]; nlinarith [sq_nonneg α, sq_nonneg β])

/-- Every principal `3 × 3` block of a maximizer has the sign pattern `pat` of its diagonal. -/
theorem triple_pattern : A a b * A a c * A b c = pat (A a a) (A b b) (A c c) := by
  have hσ : A a b * A a c * A b c = -1 ∨ A a b * A a c * A b c = 1 := by
    rcases hs a b with h1 | h1 <;> rcases hs a c with h2 | h2 <;> rcases hs b c with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num
  rcases hs a a with h1 | h1 <;> rcases hs b b with h2 | h2 <;> rcases hs c c with h3 | h3 <;>
    rcases hσ with h4 | h4 <;> rw [h4, h1, h2, h3] <;> (try norm_num [pat]) <;> exfalso
  all_goals first
    | exact bad1 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad2 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad3 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad4 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad5 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad6 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad7 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4
    | exact bad8 hn ha hs hsq hbig hab hac hbc h1 h2 h3 h4

end Bad

/-! ## The block form -/

/-- If every principal block through `a` has the pattern `pat`, then `A` is a sign change of the matrix with `−1` on
the block of `−1` diagonal entries and `1` elsewhere. -/
theorem sign_structure {A : Matrix (Fin n) (Fin n) ℝ} (hsymm : ∀ i j, A j i = A i j)
    (hs : ∀ i j, A i j = -1 ∨ A i j = 1) (a : Fin n)
    (htri : ∀ b c, a ≠ b → a ≠ c → b ≠ c → A a b * A a c * A b c = pat (A a a) (A b b) (A c c)) :
    ∃ d : Fin n → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧
      ∀ i j, A i j = d i * d j * (if A i i = -1 ∧ A j j = -1 then -1 else 1) := by
  let d : Fin n → ℝ := fun i => A a i * (if A a a = 1 then 1 else A i i)
  have hd : ∀ i, d i = 1 ∨ d i = -1 := by
    intro i
    rcases hs a i with h1 | h1 <;> rcases hs a a with h2 | h2 <;> rcases hs i i with h3 | h3 <;>
      norm_num [d, h1, h2, h3]
  refine ⟨d, hd, fun i j => ?_⟩
  -- the entries in play are all signs; the identity is checked case by case
  have hda : d a = 1 := by
    rcases hs a a with h | h <;> norm_num [d, h]
  by_cases hij : i = j
  · rw [← hij, sign_mul_self hd i]
    rcases hs i i with h | h <;> norm_num [h]
  by_cases hia : i = a
  · rw [hia, hda]
    rcases hs a a with h1 | h1 <;> rcases hs j j with h2 | h2 <;> rcases hs a j with h3 | h3 <;>
      norm_num [d, h1, h2, h3]
  by_cases hja : j = a
  · rw [hja, hda, hsymm a i]
    rcases hs a a with h1 | h1 <;> rcases hs i i with h2 | h2 <;> rcases hs a i with h3 | h3 <;>
      norm_num [d, h1, h2, h3]
  have ht := htri i j (Ne.symm hia) (Ne.symm hja) hij
  unfold pat at ht
  rcases hs a a with h1 | h1 <;> rcases hs i i with h2 | h2 <;> rcases hs j j with h3 | h3 <;>
    rcases hs a i with h4 | h4 <;> rcases hs a j with h5 | h5 <;> rcases hs i j with h6 | h6 <;>
    simp only [d, h1, h2, h3, h4, h5, h6] at ht ⊢ <;> (try norm_num at ht) <;> norm_num

/-- A simultaneous permutation that moves a given set to the first indices. -/
theorem perm_to_front (K : Finset (Fin n)) : ∃ e : Equiv.Perm (Fin n), ∀ i, (e i).val < K.card ↔ i ∈ K := by
  classical
  have hK : K.card ≤ n := by simpa using K.card_le_univ
  have cardL : Fintype.card {i // i ∈ K} = K.card := Fintype.card_coe K
  have cardR : Fintype.card {i : Fin n // i.val < K.card} = K.card := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hK]
  let b := Fintype.equivOfCardEq (cardL.trans cardR.symm)
  exact ⟨b.extendSubtype, fun i =>
    ⟨fun h => by_contra fun hn => b.extendSubtype_not_mem i hn h, b.extendSubtype_mem i⟩⟩

/-! ## The classification -/

/-- A maximizer at `a = −1` is a sign change of a simultaneous permutation of a candidate of best size. -/
theorem classify (h : ExactNegFrom 2) {n k : ℕ} (hn : 2 ≤ n) (hk : IsBestSize n k (-1))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : EntryInterval (-1) A)
    (heq : spread A = Real.sqrt (candSq n k (-1))) :
    ∃ j : ℕ, IsBestSize n j (-1) ∧ 0 < j ∧ j < n ∧ ∃ e : Equiv.Perm (Fin n), ∃ d : Fin n → ℝ,
      (∀ i, d i = 1 ∨ d i = -1) ∧ ∀ i i', A i i' = d i * d i' * candidate n j (-1) (e i) (e i') := by
  classical
  have ha : A.IsHermitian := hA.1
  have hsymm : ∀ i j, A j i = A i j := fun i j => hA.1.apply i j
  have hs : ∀ i j, A i j = -1 ∨ A i j = 1 :=
    biborski_general (-1) (by norm_num) n hn A hA (fun B hB => (upper h hn hk hB).trans_eq heq.symm)
  have hsq := sqsum_of_signs hs
  have hv := best_value hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hbig : 2*(n:ℝ)^2 - 1 ≤ (spread A)^2 := by
    rw [heq, Real.sq_sqrt (by nlinarith)]; exact hv
  let a : Fin n := ⟨0, by omega⟩
  obtain ⟨d, hd, hrep⟩ := sign_structure hsymm hs a
    (fun b c hab hac hbc => triple_pattern hn ha hs hsq hbig hab hac hbc)
  let K : Finset (Fin n) := Finset.univ.filter (fun i => A i i = -1)
  obtain ⟨hI, hS, _⟩ := extremes hn ha hsq hbig
  -- `K` is neither empty nor everything: otherwise `A = ± d dᵀ` is semidefinite
  have hn0 : 0 < n := by omega
  obtain ⟨lo, hi⟩ := spectrum_extremes hn0 ha
  have hK0 : 0 < K.card := by
    by_contra! h0
    have hKe : K = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdiag : ∀ i, A i i ≠ -1 := fun i hi' => by
      have : i ∈ K := by simp [K, hi']
      rw [hKe] at this; simp at this
    obtain ⟨v, hv1, ev⟩ := unit_eigenvector ha lo
    have hq := quadratic_eigen ev
    rw [hv1, mul_one] at hq
    have hform : quadratic A v = (d ⬝ᵥ v)^2 := by
      have hA' : A = fun i j => d i * d j := by
        ext i j; rw [hrep i j]; simp [hdiag i]
      rw [hA']
      simp only [quadratic, mulVec, dotProduct]
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have : 0 ≤ sInf (spectrum ℝ A) := by rw [← hq, hform]; positivity
    linarith
  have hKn : K.card < n := by
    by_contra! h0
    have hK : K.card ≤ n := by simpa using K.card_le_univ
    have hKf : K = Finset.univ := Finset.eq_univ_of_card K (by simp; omega)
    have hdiag : ∀ i, A i i = -1 := fun i => by
      have : i ∈ K := by rw [hKf]; exact Finset.mem_univ i
      simpa [K] using this
    obtain ⟨v, hv1, ev⟩ := unit_eigenvector ha hi
    have hq := quadratic_eigen ev
    rw [hv1, mul_one] at hq
    have hform : quadratic A v = -(d ⬝ᵥ v)^2 := by
      have hA' : A = fun i j => -(d i * d j) := by
        ext i j; rw [hrep i j]; simp [hdiag i, hdiag j]
      rw [hA']
      simp only [quadratic, mulVec, dotProduct]
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have : sSup (spectrum ℝ A) ≤ 0 := by rw [← hq, hform]; exact neg_nonpos.mpr (sq_nonneg _)
    linarith
  obtain ⟨e, he⟩ := perm_to_front K
  have hrep' : ∀ i i', A i i' = d i * d i' * candidate n K.card (-1) (e i) (e i') := by
    intro i i'
    rw [hrep i i']
    simp only [candidate, he]
    simp [K]
  -- the spread forces a best size
  have hM : spread A = spread (candidate n K.card (-1)) := by
    have hAeq : A = signed d ((candidate n K.card (-1)).submatrix e e) := by
      ext i i'; exact hrep' i i'
    rw [hAeq, spread_signed hd]
    exact RightSpread.perm_spread e (fun i i' => rfl)
  rw [IntervalSpreadNeg.candidate_value (by norm_num) hK0 hKn, heq] at hM
  have hk0 : 0 ≤ candSq n k (-1) := by nlinarith
  have hj0 : 0 ≤ candSq n K.card (-1) := by
    rw [candSq_minus_one]
    have : (K.card : ℝ) ≤ n := by exact_mod_cast hKn.le
    have : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
    nlinarith
  have hsq' := congrArg (fun x : ℝ => x^2) hM
  simp only [Real.sq_sqrt hk0, Real.sq_sqrt hj0] at hsq'
  exact ⟨K.card, ⟨hKn.le, fun m hm => (hk.2 m hm).trans_eq hsq'⟩, hK0, hKn, e, d, hd, hrep'⟩

/-- **SP-08 at `a = −1`, exactly.** -/
theorem exact_minus_one (h : ExactNegFrom 2) : ExactMinusOneFrom 2 := by
  intro n hn k hk
  dsimp only
  have hn2 : 2 ≤ n := by simpa using hn
  refine ⟨candidate_target hn2 hk, fun A hA => ⟨upper h hn2 hk hA, ⟨fun heq => ?_, ?_⟩, fun heq => ?_⟩⟩
  · obtain ⟨j, hj, _, _, e, d, hd, hrep⟩ := classify h hn2 hk hA heq
    exact ⟨j, hj, e, d, hd, hrep⟩
  · rintro ⟨j, hj, e, d, hd, hrep⟩
    have hAeq : A = signed d ((candidate n j (-1)).submatrix e e) := by
      ext i i'; exact hrep i i'
    rw [hAeq, spread_signed hd,
      RightSpread.perm_spread (A := (candidate n j (-1)).submatrix e e) e (fun i i' => rfl),
      candidate_target hn2 hj]
    exact congrArg Real.sqrt (le_antisymm (hk.2 j hj.1) (hj.2 k hk.1))
  · obtain ⟨j, _, hj0, hjn, e, d, hd, hrep⟩ := classify h hn2 hk hA heq
    have hAeq : A = signed d ((candidate n j (-1)).submatrix e e) := by
      ext i i'; exact hrep i i'
    rw [hAeq, rank_signed hd, rank_submatrix, IntervalSpreadNeg.candidate_rank (by norm_num) hj0 hjn]

end MinusOne

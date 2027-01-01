import MI41Proof.Defs

/-!
# MI-41: spectral-norm bounds for 2×2 complex matrices

General lemmas used by the certificate:
- `norm_sq_apply`, `norm_sq_vec`: ‖M x‖² and ‖x‖² in coordinates on ℂ².
- `specNorm_le_sqrt`: if ‖M x‖² ≤ t ‖x‖² for all x, then `specNorm M ≤ √t` (upper bound, via `opNorm_le_bound`).
- `sqrt_lt_specNorm`: one test vector with t ‖x‖² < ‖M x‖² gives `√t < specNorm M` (lower bound, via `le_opNorm`).
- `quad_bound`: a 2×2 positive semidefiniteness certificate for t·I − GᴴG (nonnegative (1,1) entry and determinant)
  gives ‖G x‖² ≤ t ‖x‖², through the sum-of-squares identity
  p·(t‖x‖² − ‖Gx‖²) = |p x₀ − H₀₁ x₁|² + D |x₁|² with H = GᴴG, p = t − H₀₀, D = p(t − H₁₁) − |H₀₁|².
- `posDef_two`: a Hermitian [[p, z], [z̄, r]] with p > 0 and pr − |z|² > 0 is positive definite.
-/

set_option autoImplicit false

namespace MI41Proof

open NLA.Statements.MI41 Matrix
open scoped ComplexOrder

lemma ofLp_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x).ofLp = M *ᵥ x.ofLp :=
  Matrix.ofLp_toEuclideanCLM M x

lemma norm_sq_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖ ^ 2 =
      ‖M 0 0 * x 0 + M 0 1 * x 1‖ ^ 2 + ‖M 1 0 * x 0 + M 1 1 * x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ofLp_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma norm_sq_vec (x : EuclideanSpace ℂ (Fin 2)) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Upper bound: if `‖M x‖² ≤ t ‖x‖²` in coordinates, then `specNorm M ≤ √t`. -/
lemma specNorm_le_sqrt (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ x y : ℂ, ‖M 0 0 * x + M 0 1 * y‖ ^ 2 + ‖M 1 0 * x + M 1 1 * y‖ ^ 2 ≤
      t * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    specNorm M ≤ Real.sqrt t := by
  unfold specNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg t) (fun x => ?_)
  have h1 := h (x 0) (x 1)
  rw [← norm_sq_apply, ← norm_sq_vec] at h1
  have h2 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖ ^ 2 ≤
      (Real.sqrt t * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht]
    exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- Lower bound from a test vector. -/
lemma sqrt_lt_specNorm (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (ht : 0 ≤ t) (x y : ℂ)
    (h : t * (‖x‖ ^ 2 + ‖y‖ ^ 2) <
      ‖M 0 0 * x + M 0 1 * y‖ ^ 2 + ‖M 1 0 * x + M 1 1 * y‖ ^ 2) :
    Real.sqrt t < specNorm M := by
  by_contra hle
  push Not at hle
  set v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![x, y] with hv
  have h1 := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm v
  have h2 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v‖ ≤ Real.sqrt t * ‖v‖ :=
    h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  have h3 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v‖ ^ 2 ≤
      (Real.sqrt t * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, Real.sq_sqrt ht, norm_sq_apply, norm_sq_vec] at h3
  have hv0 : v 0 = x := rfl
  have hv1 : v 1 = y := rfl
  rw [hv0, hv1] at h3
  linarith


/-- `t I - Gᴴ G ⪰ 0` (via its (1,1) entry and determinant) gives `‖G x‖² ≤ t ‖x‖²`. -/
lemma quad_bound (g00 g01 g10 g11 : ℂ) (t : ℝ)
    (hp : 0 < t - (g00.re ^ 2 + g00.im ^ 2 + g10.re ^ 2 + g10.im ^ 2))
    (hD : 0 ≤ (t - (g00.re ^ 2 + g00.im ^ 2 + g10.re ^ 2 + g10.im ^ 2)) *
        (t - (g01.re ^ 2 + g01.im ^ 2 + g11.re ^ 2 + g11.im ^ 2)) -
        ((g00.re * g01.re + g00.im * g01.im + g10.re * g11.re + g10.im * g11.im) ^ 2 +
         (g00.re * g01.im - g00.im * g01.re + g10.re * g11.im - g10.im * g11.re) ^ 2))
    (x y : ℂ) :
    ‖g00 * x + g01 * y‖ ^ 2 + ‖g10 * x + g11 * y‖ ^ 2 ≤ t * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  set p := t - (g00.re ^ 2 + g00.im ^ 2 + g10.re ^ 2 + g10.im ^ 2) with hpdef
  set hr := g00.re * g01.re + g00.im * g01.im + g10.re * g11.re + g10.im * g11.im with hhr
  set hi := g00.re * g01.im - g00.im * g01.re + g10.re * g11.im - g10.im * g11.re with hhi
  set D := p * (t - (g01.re ^ 2 + g01.im ^ 2 + g11.re ^ 2 + g11.im ^ 2)) - (hr ^ 2 + hi ^ 2)
    with hDdef
  -- p x - H01 y, with H01 = hr + i hi
  have key : p * (t * (x.re * x.re + x.im * x.im + (y.re * y.re + y.im * y.im)) -
      ((g00.re * x.re - g00.im * x.im + (g01.re * y.re - g01.im * y.im)) *
          (g00.re * x.re - g00.im * x.im + (g01.re * y.re - g01.im * y.im)) +
        (g00.re * x.im + g00.im * x.re + (g01.re * y.im + g01.im * y.re)) *
          (g00.re * x.im + g00.im * x.re + (g01.re * y.im + g01.im * y.re)) +
       ((g10.re * x.re - g10.im * x.im + (g11.re * y.re - g11.im * y.im)) *
          (g10.re * x.re - g10.im * x.im + (g11.re * y.re - g11.im * y.im)) +
        (g10.re * x.im + g10.im * x.re + (g11.re * y.im + g11.im * y.re)) *
          (g10.re * x.im + g10.im * x.re + (g11.re * y.im + g11.im * y.re))))) =
      (p * x.re - (hr * y.re - hi * y.im)) ^ 2 + (p * x.im - (hr * y.im + hi * y.re)) ^ 2 +
        D * (y.re ^ 2 + y.im ^ 2) := by
    simp only [hpdef, hhr, hhi, hDdef]
    ring
  have hS : 0 ≤ (p * x.re - (hr * y.re - hi * y.im)) ^ 2 + (p * x.im - (hr * y.im + hi * y.re)) ^ 2 +
        D * (y.re ^ 2 + y.im ^ 2) := by positivity
  rw [← key] at hS
  have h3 := (mul_nonneg_iff_of_pos_left hp).mp hS
  linarith

/-- A 2×2 Hermitian matrix with positive (1,1) entry and positive determinant is positive definite. -/
lemma posDef_two (p r zr zi zi' : ℝ) (hzi : zi' = -zi) (hp : 0 < p)
    (hd : 0 < p * r - zr ^ 2 - zi ^ 2) :
    (!![(⟨p, 0⟩ : ℂ), ⟨zr, zi⟩; ⟨zr, zi'⟩, ⟨r, 0⟩] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  subst hzi
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]
  · intro x hx
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [Complex.lt_def]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_re,
      Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    constructor
    · have key : p * ((x 0).re * (p * (x 0).re - 0 * (x 0).im + (zr * (x 1).re - zi * (x 1).im)) -
          -(x 0).im * (p * (x 0).im + 0 * (x 0).re + (zr * (x 1).im + zi * (x 1).re)) +
          ((x 1).re * (zr * (x 0).re - -zi * (x 0).im + (r * (x 1).re - 0 * (x 1).im)) -
          -(x 1).im * (zr * (x 0).im + -zi * (x 0).re + (r * (x 1).im + 0 * (x 1).re)))) =
          (p * (x 0).re + zr * (x 1).re - zi * (x 1).im) ^ 2 +
          (p * (x 0).im + zr * (x 1).im + zi * (x 1).re) ^ 2 +
          (p * r - zr ^ 2 - zi ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by ring
      rw [← mul_pos_iff_of_pos_left hp, key]
      have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        funext i
        fin_cases i
        · exact h.1
        · exact h.2
      have hpos : ∀ z : ℂ, z ≠ 0 → 0 < z.re ^ 2 + z.im ^ 2 := by
        intro z hz
        have := Complex.normSq_pos.mpr hz
        rw [Complex.normSq_apply] at this
        nlinarith
      rcases hnz with h0 | h1
      · by_cases h1 : x 1 = 0
        · rw [h1]
          simp only [Complex.zero_re, Complex.zero_im]
          have := hpos _ h0
          have : 0 < p ^ 2 * ((x 0).re ^ 2 + (x 0).im ^ 2) := by positivity
          nlinarith
        · have := hpos _ h1
          have : 0 < (p * r - zr ^ 2 - zi ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by positivity
          nlinarith [sq_nonneg (p * (x 0).re + zr * (x 1).re - zi * (x 1).im),
            sq_nonneg (p * (x 0).im + zr * (x 1).im + zi * (x 1).re)]
      · have := hpos _ h1
        have : 0 < (p * r - zr ^ 2 - zi ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by positivity
        nlinarith [sq_nonneg (p * (x 0).re + zr * (x 1).re - zi * (x 1).im),
          sq_nonneg (p * (x 0).im + zr * (x 1).im + zi * (x 1).re)]
    · ring

end MI41Proof

import IE25ThreeD.TrialCosts
/-! # Product differences and cancellation on a full stencil -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real Finset
open scoped Classical
variable {h H K : ℝ}

/-- The drift is the outgoing sum of weighted differences. -/
lemma drift_as_sum (p : Pt h) (f : Pt h → ℝ) :
    drift f p = ∑ q, forward p q * (f p - f q) := by
  simp only [drift,outMass,neighborSum,sum_mul,mul_sub,sum_sub_distrib]

/-- An absolute bound on successor values gives the same bound times outgoing mass on their weighted sum.
-/
lemma drift_bound {p : Pt h} (hn : ∀ q, 0 ≤ forward p q) (g : Pt h → ℝ)
    {U : ℝ} (hg : ∀ q, 0 < forward p q → |g q| ≤ U) :
    |∑ q, forward p q * g q| ≤ outMass p*U := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [outMass,sum_mul]
  apply sum_le_sum
  intro q _
  rw [abs_mul,abs_of_nonneg (hn q)]
  rcases (hn q).eq_or_lt with hz|hz
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (hg q hz) hz.le

/-- The error in the product rule is bounded by outgoing mass times the two increment bounds. -/
lemma drift_product {p : Pt h} (hn : ∀ q, 0 ≤ forward p q) (g : Pt h → ℝ)
    (hg : ∀ q, 0 < forward p q → |g p-g q| ≤ theta h)
    (ha : ∀ q, 0 < forward p q → |amp p-amp q| ≤ H*lam h*env p) :
    |drift (fun q => amp q*g q) p - (g p*drift amp p + amp p*drift g p)| ≤
      outMass p*(H*lam h*env p*theta h) := by
  have he : drift (fun q => amp q*g q) p - (g p*drift amp p + amp p*drift g p) =
      ∑ q, forward p q * ((amp q-amp p)*(g p-g q)) := by
    rw [drift_as_sum,drift_as_sum,drift_as_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intros; ring
  rw [he]
  apply drift_bound hn
  intro q hw
  rw [abs_mul,abs_sub_comm (amp q)]
  exact mul_le_mul (ha q hw) (hg q hw) (abs_nonneg _) ((abs_nonneg _).trans (ha q hw))

/-- At angle t/√2 twice the cosine defect differs from t²/2 by at most t⁴, with sine bounded by t. -/
lemma phase_cos_error {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |2*(1-cos (t/Real.sqrt 2))-t^2/2| ≤ t^4 ∧
    |1-cos (t/Real.sqrt 2)| ≤ t^2 ∧ |sin (t/Real.sqrt 2)| ≤ t := by
  have hr : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hb : |t/Real.sqrt 2| ≤ t := by rw [abs_of_nonneg (by positivity)]; exact div_le_self ht hr
  have hq : (t/Real.sqrt 2)^2 = t^2/2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]
  refine ⟨?_,?_,abs_sin_le_abs.trans hb⟩
  · have hh := abs_le.mp (cos_bound (hb.trans hu))
    rw [abs_le]
    constructor <;> linarith [pow_le_pow_left₀ (abs_nonneg _) hb 4,show 0 ≤ t^4 by positivity]
  · rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x:=t/Real.sqrt 2),sq_nonneg t]

/-- The quadratic cosine defect cancels the leading amplitude drift up to fourth order and the amplitude
error. -/
lemma full_cancel {a b g r F t U : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : |a| ≤ U) (hg : |g| ≤ 1) (hb : |b+t^2/2*a| ≤ F)
    (hr : r = 2*(1-cos (t/Real.sqrt 2))*g) :
    |g*b+a*r| ≤ F+U*t^4 := by
  rw [hr,show g*b+a*(2*(1-cos (t/Real.sqrt 2))*g) =
    (b+t^2/2*a)*g+a*g*(2*(1-cos (t/Real.sqrt 2))-t^2/2) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have h1 := (mul_le_mul hb hg (abs_nonneg _) ((abs_nonneg _).trans hb))
  have h2 := (mul_le_mul ha hg (abs_nonneg _) ((abs_nonneg _).trans ha))
  rw [mul_one] at h1 h2
  exact add_le_add h1 (mul_le_mul h2 (phase_cos_error ht hu).1 (abs_nonneg _) ((abs_nonneg _).trans ha))

/-- Transverse balance bounds the carrier drift by a quadratic phase term plus a linear imbalance term. -/
lemma cut_carrier {t s V Z v g r : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hg : |g| ≤ 1)
    (hr : |r| ≤ 1) (hvs : |V+Z| ≤ s) (hvk : |V-Z| ≤ K*s*|v|) :
    |(V+Z)*(1-cos (t/Real.sqrt 2))*g + (V-Z)*sin (t/Real.sqrt 2)*r| ≤
      s*t^2+K*s*|v| *t := by
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  obtain ⟨_,h1,h2⟩ := phase_cos_error ht hu
  exact add_le_add ((mul_le_of_le_one_right (by positivity) hg).trans
    (mul_le_mul hvs h1 (abs_nonneg _) ((abs_nonneg _).trans hvs)))
    ((mul_le_of_le_one_right (by positivity) hr).trans
      (mul_le_mul hvk h2 (abs_nonneg _) ((abs_nonneg _).trans hvk)))

/-- The full row drift after cancellation is bounded by five times the envelope bound times t¹⁸. -/
lemma full_drift_est {t a b g r U X : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hU : 0 ≤ U) (ha : |a| ≤ U) (hg : |g| ≤ 1) (hb : |b+(t^7)^2/2*a| ≤ U*t^18)
    (hr : r = 2*(1-cos (t^7/Real.sqrt 2))*g)
    (hX : |X-(g*b+a*r)| ≤ 3*(U*t^12*t^7)) :
    |X| ≤ 5*U*t^18 := by
  have h1 := full_cancel (by positivity) (pow_le_one₀ ht hu) ha hg hb hr
  have h2 := abs_add_le (X-(g*b+a*r)) (g*b+a*r)
  rw [sub_add_cancel] at h2
  have h3 : t^28 ≤ t^18 := pow_le_pow_of_le_one ht hu (by decide)
  have h4 : t^19 ≤ t^18 := pow_le_pow_of_le_one ht hu (by decide)
  linarith only [hX,h1,h2,mul_le_mul_of_nonneg_left h3 hU,mul_le_mul_of_nonneg_left h4 hU]

/-- The cut row drift is bounded by (3+2K) times the envelope bound, outgoing mass and t¹². -/
lemma cut_drift_est {t a b g r U X s : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hU : 0 ≤ U) (ha : |a| ≤ U) (hg : |g| ≤ 1) (hb : |b| ≤ s*(U*t^12))
    (hr : |r| ≤ s*(t^7)^2+K*s*(2*t^5)*t^7) (hs : 0 ≤ s)
    (hX : |X-(g*b+a*r)| ≤ s*(U*t^12*t^7)) :
    |X| ≤ (3+2*K)*U*s*t^12 := by
  have h1 := abs_add_le (g*b) (a*r)
  rw [abs_mul,abs_mul] at h1
  have h2 := abs_add_le (X-(g*b+a*r)) (g*b+a*r)
  rw [sub_add_cancel] at h2
  have h3 : t^14 ≤ t^12 := pow_le_pow_of_le_one ht hu (by decide)
  have h4 : t^19 ≤ t^12 := pow_le_pow_of_le_one ht hu (by decide)
  have h5 := mul_le_mul ha hr (abs_nonneg _) hU
  have h6 := mul_le_mul hg hb (abs_nonneg _) zero_le_one
  linarith only [h1,h2,hX,h5,h6,mul_le_mul_of_nonneg_left h3 (mul_nonneg hU hs),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hU hs)]

end NLA.Statements.IE25ThreeD
end

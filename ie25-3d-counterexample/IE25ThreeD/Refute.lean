import IE25ThreeD.Growth
/-! # Contradiction with the conjectured order of growth -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Matrix

/-- A power lower bound with exponent strictly above one contradicts the conjectured upper bound. -/
theorem growth_refutes {N : ℕ} (hN : N ≤ 9) (hG : GrowthFrom N) : ¬ ConjBall := by
  rintro ⟨c, hc, K, hK, h₀, hh₀, hconj⟩
  obtain ⟨C, hC, h₁, hh₁, hg⟩ := hG c hc
  have hN' : (N : ℝ) ≤ 9 := by exact_mod_cast hN
  have hγpos : 0 < (10 - (N : ℝ)) / 100 := by
    apply div_pos _ (by norm_num); linarith
  set γ : ℝ := (10 - (N : ℝ)) / 100 with hγ
  set t : ℝ := (C / (2 * K)) ^ γ⁻¹ with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  set hh : ℝ := min (min h₀ h₁) t / 2 with hhdef
  have hmin : 0 < min (min h₀ h₁) t := lt_min (lt_min hh₀ hh₁) htpos
  have hhpos : 0 < hh := by rw [hhdef]; linarith
  have hle : min (min h₀ h₁) t ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle1 : min (min h₀ h₁) t ≤ h₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hlet : min (min h₀ h₁) t ≤ t := min_le_right _ _
  have hh0 : hh < h₀ := by rw [hhdef]; linarith
  have hh1 : hh < h₁ := by rw [hhdef]; linarith
  have hht : hh ≤ t := by rw [hhdef]; linarith
  obtain ⟨e, he⟩ := exists_isPMILU hh (c * hh ^ 2)
  obtain ⟨-, hkap⟩ := hconj hh hhpos hh0 e he
  obtain ⟨x, y, hker, hMx, hAy, hineq⟩ := hg hh hhpos hh1 e he
  have hk := hkap x y hker
  have hsplit : hh ^ ((1 : ℝ) + γ) = hh * hh ^ γ := by
    rw [Real.rpow_add hhpos, Real.rpow_one]
  have hpow : hh ^ γ ≤ C / (2 * K) := by
    calc hh ^ γ ≤ t ^ γ := Real.rpow_le_rpow hhpos.le hht hγpos.le
      _ = C / (2 * K) := by
        rw [ht, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγpos.ne', Real.rpow_one]
  have hpowpos : 0 ≤ hh ^ γ := Real.rpow_nonneg hhpos.le _
  rw [hsplit] at hineq
  have hP : 0 < (x ⬝ᵥ (M hh e *ᵥ x)) * (y ⬝ᵥ (A hh *ᵥ y)) := mul_pos hMx hAy
  have h2 := mul_le_mul_of_nonneg_left hk hpowpos
  have h3 : hh ^ γ * K ≤ C / 2 := by
    have := mul_le_mul_of_nonneg_right hpow hK.le
    rw [div_mul_eq_mul_div, mul_comm 2 K, ← div_div, mul_div_assoc, div_self hK.ne', mul_one] at this
    linarith
  have h4 : C * ((x ⬝ᵥ (M hh e *ᵥ x)) * (y ⬝ᵥ (A hh *ᵥ y))) ≤
      (hh ^ γ * K) * ((x ⬝ᵥ (M hh e *ᵥ x)) * (y ⬝ᵥ (A hh *ᵥ y))) := by
    nlinarith [hineq, h2]
  have h5 := mul_le_mul_of_nonneg_right h3 hP.le
  nlinarith [h4, h5, hP, hC]

/-- PMILU with perturbation proportional to h² fails the conjectured bound on the unit ball. -/
theorem conj_ball_false : ¬ NLA.Statements.IE25ThreeD.ConjBall :=
  growth_refutes (N := 0) (by decide) ball_growth

end NLA.Statements.IE25ThreeD
end

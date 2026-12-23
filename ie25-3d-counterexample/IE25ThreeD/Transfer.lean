import IE25ThreeD.Parts
/-! # Weighted surplus balance and a fourth-power localization estimate -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset
open scoped Classical
variable {h r : ℝ} {e : Pt h → ℝ}

/-- Fourth power of the positive part. -/
def fourth (a : ℝ) := max a 0 ^ 4

/-- Upper bound for the nonlinear remainder of a fourth-power increment. -/
def err4 (x R : ℝ) := 10*x^2*R^2 + 5*R^4

/-- A bounded step of the positive fourth power is controlled by its tangent and a quadratic and quartic
error. -/
lemma fourth_inc {a b R : ℝ} (hb : |b-a| ≤ R) :
    fourth b - fourth a ≤ 4*(max a 0)^3*(b-a) + err4 (max a 0) R := by
  have hr := (abs_nonneg _).trans hb
  unfold fourth err4
  rcases le_total a 0 with ha|ha
  · rw [max_eq_right ha]
    have h : max b 0 ≤ R := max_le (by linarith [(abs_le.mp hb).2]) hr
    norm_num
    nlinarith [pow_le_pow_left₀ (le_max_right b 0) h 4,show 0 ≤ R^4 by positivity]
  rw [max_eq_left ha]
  have h0 : max b 0 ^ 4 ≤ b^4 := by
    rcases le_total b 0 with hz|hz
    · rw [max_eq_right hz]; norm_num; positivity
    · rw [max_eq_left hz]
  have h2 : (b-a)^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h4 : (b-a)^4 ≤ R^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) h2 2
  linarith only [h0,mul_le_mul_of_nonneg_left h2 (sq_nonneg a),h4,
    sq_nonneg (a*(b-a)-(b-a)^2),sq_nonneg (a*R),sq_nonneg (R^2)]

/-- Weighted sum of forward increments. -/
def deltaW (f : Pt h → ℝ) (p : Pt h) := ∑ q, forward p q * (f q - f p)

/-- Nonpositive drift on the positive set bounds the drift of the fourth power by the accumulated
remainder. -/
lemma fourth_drift (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    (f : Pt h → ℝ) (p : Pt h) {R : ℝ}
    (hl : ∀ q, 0 < forward p q → |f q - f p| ≤ R)
    (hd : 0 < f p → deltaW f p ≤ 0) :
    deltaW (fourth ∘ f) p ≤ outMass p * err4 (max (f p) 0) R := by
  have ht : 4*max (f p) 0 ^ 3 * deltaW f p ≤ 0 := by
    rcases le_or_gt (f p) 0 with hp|hp
    · simp [max_eq_right hp]
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hd hp)
  apply le_trans _ (add_le_of_nonpos_left ht)
  unfold deltaW outMass
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rcases (hn p q).eq_or_lt with hz|hz
  · simp [← hz]
  exact (mul_le_mul_of_nonneg_left (fourth_inc (hl q hz)) hz.le).trans_eq (by ring)

/-- The weighted remainder is absorbed by a squared surplus term and 110 times the fourth power of the step
bound. -/
lemma absorb4 {z x R : ℝ} (hz : z ≤ 1) :
    2*z*err4 x R ≤ z^2*x^4 + 110*R^4 := by
  unfold err4
  linarith only [sq_nonneg (z*x^2-10*R^2),
    mul_le_mul_of_nonneg_right hz (show 0 ≤ R^4 by positivity)]

/-- Weighted loss equals weighted injection plus normalized surplus paired with forward weight increments.
-/
lemma weighted_loss (e : Pt h → ℝ) (hp : ∀ p, 0 < e p)
    (hk : ∀ p, surplusK e p = inj r p + ∑ q, forward q p * normZ e q) (g : Pt h → ℝ) :
    (∑ p, g p * (surplusK e p ^ 2 / e p)) =
      (∑ p, g p * inj r p) + ∑ p, normZ e p * deltaW g p := by
  have hm (p : Pt h) : inj r p = surplusK e p - ∑ q, forward q p * normZ e q :=
    by linarith only [hk p]
  simp only [hm,deltaW,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (f := fun p q => g p * (forward q p * normZ e q))]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have hc : (∑ q, g q * (forward p q * normZ e p)) =
      ∑ q, normZ e p * (forward p q * g q) := sum_congr rfl (by intros; ring)
  rw [hc,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul]
  change _ = _ - _ + (_ - normZ e p * (outMass p * g p))
  have he := hp p
  unfold normZ surplusK
  field_simp
  ring

/-- The localized loss is bounded by twice the localized injection and a fourth-order error times total
pivot mass. -/
theorem localized_loss (pi3 : PivotPart) (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    (hh : 0 < h) (hs : h < 1/2) (hr : 0 < r) (he : IsPMILU h r e)
    (f : Pt h → ℝ) {R : ℝ} (hl : ∀ p q, 0 < forward p q → |f q - f p| ≤ R)
    (hd : ∀ p, 0 < f p → deltaW f p ≤ 0) :
    (∑ p, fourth (f p) * (surplusK e p ^ 2 / e p)) ≤
      2*(∑ p, fourth (f p) * inj r p) + 110*R^4*∑ p, e p := by
  have hp := pi3 hh hs hr he
  have hm := weighted_loss e (fun p => (hp p).1) (fun p => (hp p).2.2.2.1) (fourth ∘ f)
  have hstep (p : Pt h) : 2 * (normZ e p * deltaW (fourth ∘ f) p) ≤
      fourth (f p)*(surplusK e p ^ 2 / e p) + 110*R^4*e p := by
    obtain ⟨hep,hsp,_,_,hz,hz1⟩ := hp p
    have hu := (fourth_drift hn f p (hl p) (hd p)).trans
      (mul_le_mul_of_nonneg_right hsp (by unfold err4; positivity))
    have ha := mul_le_mul_of_nonneg_right (absorb4 (x:=max (f p) 0) (R:=R) hz1) hep.le
    have hid : normZ e p ^ 2 * e p = surplusK e p ^ 2 / e p := by
      unfold normZ
      field_simp
    rw [← hid,fourth]
    linarith only [ha,mul_le_mul_of_nonneg_left hu hz]
  have hsum := sum_le_sum (s:=univ) (fun p _ => hstep p)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  simp only [Function.comp_apply] at hm
  linarith only [hsum,hm]

end NLA.Statements.IE25ThreeD
end

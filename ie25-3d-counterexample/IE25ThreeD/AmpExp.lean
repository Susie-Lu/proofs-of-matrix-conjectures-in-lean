import IE25ThreeD.Parts
/-! # Taylor estimates relative to an exponential envelope -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real
variable {t x y z R m : ℝ}

/-- A bound on the half exponent controls both exponentials and the exponential times the absolute
exponent. -/
lemma amp_exp_bound (hz : z ≤ 0) (hx : x/2 ≤ 50+z) :
    exp (x/2) ≤ exp 100*exp z ∧ exp x ≤ exp 100*exp z ∧
    |x| *exp x ≤ 200*(exp 100*exp z) := by
  rw [← exp_add]
  have h1 : exp (x/2) ≤ exp (100+z) := exp_le_exp.mpr (by linarith)
  have h2 : exp x ≤ exp (100+z) := exp_le_exp.mpr (by linarith)
  refine ⟨h1,h2,?_⟩
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact mul_le_mul (by linarith) h2 (exp_pos _).le (by norm_num)
  · rw [abs_of_nonpos h]
    have hh : -(x/2) ≤ exp (-(x/2)) := by linarith [add_one_le_exp (-(x/2))]
    have hh' := mul_le_mul_of_nonneg_right hh (exp_pos x).le
    rw [← exp_add,show -(x/2)+x = x/2 by ring] at hh'
    linarith [exp_pos (100+z)]

/-- At exponents below −1/(4t⁴) the exponential is at most 4000000t¹⁸ times the half-exponential bound. -/
lemma amp_exp_tail (ht : 0 < t) (hu : t ≤ 1) (hx : x ≤ -(1/(4*t^4)))
    (he : exp (x/2) ≤ R) : exp x ≤ 4000000*t^18*R := by
  have h1 : x/2 ≤ -(1/(8*t^4)) := by
    have h2 : 1/(4*t^4) = 2*(1/(8*t^4)) := by field_simp; norm_num
    linarith
  have h2 : exp (x/2) ≤ 4000000*t^18 := by
    apply (exp_le_exp.mpr h1).trans
    rw [exp_neg,← one_div]
    have h3 := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 1/(8*t^4)) 5
    apply (one_div_le_one_div_of_le (by positivity) h3).trans
    calc
      _ = 3932160*t^20 := by norm_num [Nat.factorial]; field_simp; ring
      _ ≤ _ := mul_le_mul (by norm_num) (pow_le_pow_of_le_one ht.le hu (by decide))
        (by positivity) (by norm_num)
  exact (show exp x = exp (x/2)*exp (x/2) by rw [← exp_add]; congr 1; ring).le.trans
    (mul_le_mul h2 he (exp_pos _).le (by positivity))

/-- A controlled exponent increment gives an exponential ratio at most three and scaled remainder at most
2000t¹⁸. -/
lemma amp_exp_linear (ht : 0 < t) (hu : t ≤ 1)
    (he : exp x ≤ R) (hf : |x| *exp x ≤ 200*R)
    (hd : |y-x| ≤ 40*t^12) (hd' : |y-x| ≤ 1)
    (hr : |y-x-m| ≤ t^18*(1+|y|)) :
    exp y ≤ 3*exp x ∧ |exp y-exp x-exp x*m| ≤ 2000*t^18*R := by
  have hR := (exp_pos x).trans_le he
  have h1 := Real.abs_exp_sub_one_sub_id_le hd'
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hd' 2
  rw [sq_abs] at h2 h3
  have h4 : exp x*exp (y-x) = exp y := by rw [← exp_add]; congr 1; ring
  constructor
  · rw [← h4,mul_comm (exp x)]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h1).2,(abs_le.mp hd').2]) (exp_pos _).le
  have hy : |y| ≤ 1+|x| := by
    calc
      _ = |y-x+x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hd' le_rfl)
  have h5 : |exp (y-x)-1-(y-x)| ≤ 1600*t^18 := by
    have hh : t^24 ≤ t^18 := pow_le_pow_of_le_one ht.le hu (by decide)
    linarith only [h1,h2,hh]
  have h6 := mul_le_mul h5 he (exp_pos _).le (by positivity)
  rw [← abs_of_pos (exp_pos x),← abs_mul] at h6
  have h7 := mul_le_mul_of_nonneg_right hr (exp_pos x).le
  have h8 := mul_le_mul_of_nonneg_right hy (exp_pos x).le
  have h9 : t^18*(1+|y|)*exp x ≤ 202*t^18*R := by
    have h10 : (1+|y|)*exp x ≤ 202*R := by linarith only [hf,h8,he]
    linarith only [mul_le_mul_of_nonneg_left h10 (show 0 ≤ t^18 by positivity)]
  have h10 := h7.trans h9
  rw [← abs_of_pos (exp_pos x),← abs_mul] at h10
  rw [abs_le] at h6 h10 ⊢
  constructor <;> linarith only [h6.1,h6.2,h10.1,h10.2,h4,show 0 ≤ t^18*R by positivity]

end NLA.Statements.IE25ThreeD
end
